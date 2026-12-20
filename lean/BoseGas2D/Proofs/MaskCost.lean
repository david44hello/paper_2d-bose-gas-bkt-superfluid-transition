-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fintype.Pi
public import BoseGas2D.Defs.Discrete

@[expose] public section
noncomputable section

namespace BoseGas2D

open Finset

private lemma monomialProd_nonneg {E : Type*} (S : Finset E) (m : E → Bool) :
    0 ≤ monomialProd S m := by
  unfold monomialProd
  exact Finset.prod_nonneg (fun e _ => by split_ifs <;> norm_num)

private lemma monomialProd_empty {E : Type*} (m : E → Bool) :
    monomialProd (∅ : Finset E) m = 1 := by
  simp [monomialProd]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga0 : 0 ≤ g a := le_trans hfa0 hfag
    have hps0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
    have hps := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfag hps hps0 hga0

private lemma expect_le_of_isMaskBound {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} (μ : MaskLaw E p) {f : (E → Bool) → ℝ} {a : Finset E → ℝ}
    (ha : IsMaskBound f a) :
    μ.expect f ≤ ∑ S : Finset E, a S * p ^ S.card := by
  calc
    μ.expect f = ∑ m : E → Bool, μ.prob m * f m := rfl
    _ ≤ ∑ m : E → Bool, μ.prob m * (∑ S : Finset E, a S * monomialProd S m) := by
      refine Finset.sum_le_sum (fun m _ => ?_)
      exact mul_le_mul_of_nonneg_left (ha.2 m) (μ.prob_nonneg m)
    _ = ∑ m : E → Bool, ∑ S : Finset E, a S * (μ.prob m * monomialProd S m) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      ring
    _ = ∑ S : Finset E, ∑ m : E → Bool, a S * (μ.prob m * monomialProd S m) :=
      Finset.sum_comm
    _ = ∑ S : Finset E, a S * (∑ m : E → Bool, μ.prob m * monomialProd S m) := by
      refine Finset.sum_congr rfl (fun S _ => (Finset.mul_sum _ _ _).symm)
    _ ≤ ∑ S : Finset E, a S * p ^ S.card := by
      refine Finset.sum_le_sum (fun S _ => ?_)
      exact mul_le_mul_of_nonneg_left (μ.dominates S) (ha.1 S)

private lemma maskBoundSet_nonempty_of_le_one {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} {f : (E → Bool) → ℝ} (hf : ∀ m, f m ≤ 1) :
    { c : ℝ | ∃ a : Finset E → ℝ, IsMaskBound f a ∧ c = ∑ S : Finset E, a S * p ^ S.card }.Nonempty := by
  refine ⟨∑ S : Finset E, (if S = ∅ then (1 : ℝ) else 0) * p ^ S.card,
    fun S => if S = ∅ then (1 : ℝ) else 0, ⟨?_, ?_⟩, rfl⟩
  · intro S
    dsimp
    split_ifs <;> norm_num
  · intro m
    simp [monomialProd_empty, hf m]

private lemma expect_le_maskCost {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} (μ : MaskLaw E p) {f : (E → Bool) → ℝ} (hf : ∀ m, f m ≤ 1) :
    μ.expect f ≤ maskCost p f := by
  unfold maskCost
  refine le_csInf (maskBoundSet_nonempty_of_le_one hf) ?_
  rintro c ⟨a, ha, rfl⟩
  exact expect_le_of_isMaskBound μ ha

private lemma exists_supported_maskBound {E : Type*} [Fintype E] [DecidableEq E]
    {p : ℝ} (hp : 0 ≤ p) {f : (E → Bool) → ℝ} {B : Finset E}
    (hf_le : ∀ m, f m ≤ 1) (hdep : DependsOnlyOn B f)
    {t : ℝ} (ht : maskCost p f < t) :
    ∃ a : Finset E → ℝ,
      (∀ S, 0 ≤ a S) ∧
      (∀ S, ¬ S ⊆ B → a S = 0) ∧
      (∀ m, f m ≤ ∑ S ∈ B.powerset, a S * monomialProd S m) ∧
      ∑ S ∈ B.powerset, a S * p ^ S.card < t := by
  unfold maskCost at ht
  obtain ⟨c, ⟨a₀, ha₀, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt (maskBoundSet_nonempty_of_le_one hf_le) ht
  let a : Finset E → ℝ := fun S => if S ⊆ B then a₀ S else 0
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro S
    dsimp [a]
    split_ifs
    · exact ha₀.1 S
    · exact le_rfl
  · intro S hS
    simp [a, hS]
  · intro m
    let m' : E → Bool := fun e => if e ∈ B then m e else false
    have hfm : f m = f m' := hdep m m' (fun e he => by simp [m', he])
    rw [hfm]
    calc
      f m' ≤ ∑ S : Finset E, a₀ S * monomialProd S m' := ha₀.2 m'
      _ = ∑ S ∈ B.powerset, a S * monomialProd S m := by
        rw [← Finset.sum_subset (Finset.subset_univ B.powerset)]
        · refine Finset.sum_congr rfl (fun S hS => ?_)
          have hSB : S ⊆ B := Finset.mem_powerset.mp hS
          have hprod : monomialProd S m' = monomialProd S m := by
            unfold monomialProd
            refine Finset.prod_congr rfl (fun e he => ?_)
            simp [m', hSB he]
          simp [a, hSB, hprod]
        · intro S _ hS
          have hnot : ¬ S ⊆ B := by simpa [Finset.mem_powerset] using hS
          obtain ⟨e, heS, heB⟩ := Finset.not_subset.mp hnot
          have hzero : monomialProd S m' = 0 := by
            unfold monomialProd
            exact Finset.prod_eq_zero heS (by simp [m', heB])
          simp [hzero]
  · calc
      ∑ S ∈ B.powerset, a S * p ^ S.card
        = ∑ S ∈ B.powerset, a₀ S * p ^ S.card := by
          refine Finset.sum_congr rfl (fun S hS => ?_)
          simp [a, Finset.mem_powerset.mp hS]
      _ ≤ ∑ S : Finset E, a₀ S * p ^ S.card := by
        refine Finset.sum_le_univ_sum_of_nonneg (fun S => ?_)
        exact mul_nonneg (ha₀.1 S) (pow_nonneg hp _)
      _ < t := hc_lt

private lemma exp_le_linear_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + (Real.exp 1 - 1) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

private lemma monomialProd_biUnion_of_pairwiseDisjoint {E ι : Type*} [DecidableEq E]
    (s : Finset ι) (f : ι → Finset E)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (m : E → Bool) :
    ∏ i ∈ s, monomialProd (f i) m = monomialProd (s.biUnion f) m := by
  unfold monomialProd
  exact (Finset.prod_biUnion hdisj).symm

private lemma expect_prod_exp_class_le {E : Type*} [Fintype E] [DecidableEq E]
    {p a : ℝ} {M : ℕ} (μ : MaskLaw E p)
    (b : Fin M → (E → Bool) → ℝ)
    (supp : Fin M → Finset E)
    (I : Finset (Fin M))
    (hb_nonneg : ∀ i m, 0 ≤ b i m)
    (hb_le_one : ∀ i m, b i m ≤ 1)
    (hb_dep : ∀ i, DependsOnlyOn (supp i) (b i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (supp i) (supp j))
    (hcost : ∀ i, maskCost p (b i) ≤ a) :
    μ.expect (fun m => ∏ i ∈ I, Real.exp (b i m)) ≤
      (1 + (Real.exp 1 - 1) * a) ^ I.card := by
  have he1 : 0 ≤ Real.exp 1 - 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    linarith
  have hstep : ∀ ε > 0,
      μ.expect (fun m => ∏ i ∈ I, Real.exp (b i m)) ≤
        (1 + (Real.exp 1 - 1) * (a + ε)) ^ I.card := by
    intro ε hε
    have hexists : ∀ i : Fin M, ∃ c : Finset E → ℝ,
        (∀ S, 0 ≤ c S) ∧
        (∀ m, b i m ≤ ∑ S ∈ (supp i).powerset, c S * monomialProd S m) ∧
        ∑ S ∈ (supp i).powerset, c S * p ^ S.card < a + ε := by
      intro i
      obtain ⟨c, hc0, _, hcm, hcp⟩ := exists_supported_maskBound μ.p_nonneg
        (hb_le_one i) (hb_dep i) (lt_of_le_of_lt (hcost i) (lt_add_of_pos_right a hε))
      exact ⟨c, hc0, hcm, hcp⟩
    choose c hc0 hcm hcp using hexists
    let d : Fin M → Finset E → ℝ := fun i S =>
      (if S = ∅ then (1 : ℝ) else 0) + (Real.exp 1 - 1) * c i S
    have hd0 : ∀ i S, 0 ≤ d i S := fun i S => by
      dsimp [d]
      have h1 : (0 : ℝ) ≤ if S = ∅ then 1 else 0 := by split_ifs <;> norm_num
      exact add_nonneg h1 (mul_nonneg he1 (hc0 i S))
    have hd_bound : ∀ i m, Real.exp (b i m) ≤
        ∑ S ∈ (supp i).powerset, d i S * monomialProd S m := by
      intro i m
      calc
        Real.exp (b i m) ≤ 1 + (Real.exp 1 - 1) * b i m :=
          exp_le_linear_on_unit (hb_nonneg i m) (hb_le_one i m)
        _ ≤ 1 + (Real.exp 1 - 1) * (∑ S ∈ (supp i).powerset, c i S * monomialProd S m) := by
          gcongr
          exact hcm i m
        _ = ∑ S ∈ (supp i).powerset, d i S * monomialProd S m := by
          have hempty : (∅ : Finset E) ∈ (supp i).powerset := Finset.empty_mem_powerset (supp i)
          simp only [d, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          have h1 : ∑ S ∈ (supp i).powerset,
              (if S = ∅ then (1 : ℝ) else 0) * monomialProd S m = 1 := by
            rw [Finset.sum_eq_single ∅]
            · simp [monomialProd_empty]
            · intro S _ hS; simp [hS]
            · intro h; exact absurd hempty h
          rw [h1]
          congr 1
          refine Finset.sum_congr rfl (fun S _ => by ring)
    have hd_cost : ∀ i, ∑ S ∈ (supp i).powerset, d i S * p ^ S.card ≤
        1 + (Real.exp 1 - 1) * (a + ε) := by
      intro i
      have hempty : (∅ : Finset E) ∈ (supp i).powerset := Finset.empty_mem_powerset (supp i)
      simp only [d, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ S ∈ (supp i).powerset, (if S = ∅ then (1 : ℝ) else 0) * p ^ S.card = 1 := by
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro S _ hS; simp [hS]
        · intro h; exact absurd hempty h
      rw [h1]
      have h2 : ∑ S ∈ (supp i).powerset, (Real.exp 1 - 1) * c i S * p ^ S.card =
          (Real.exp 1 - 1) * ∑ S ∈ (supp i).powerset, c i S * p ^ S.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => by ring)
      rw [h2]
      gcongr
      exact le_of_lt (hcp i)
    let Pset := Fintype.piFinset (fun i : I => (supp i.1).powerset)
    have hprod_expand : ∀ m : E → Bool,
        ∏ i ∈ I, Real.exp (b i m) ≤
          ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) * monomialProd (Finset.univ.biUnion f) m := by
      intro m
      calc
        ∏ i ∈ I, Real.exp (b i m)
          ≤ ∏ i ∈ I, ∑ S ∈ (supp i).powerset, d i S * monomialProd S m :=
            finset_prod_le_prod_nonneg I _ _ (fun i _ => le_of_lt (Real.exp_pos _))
              (fun i _ => hd_bound i m)
        _ = ∏ i : I, ∑ S ∈ (supp i.1).powerset, d i.1 S * monomialProd S m :=
          (Finset.prod_attach I (fun i => ∑ S ∈ (supp i).powerset, d i S * monomialProd S m)).symm
        _ = ∑ f ∈ Pset, ∏ i : I, (d i.1 (f i) * monomialProd (f i) m) :=
          Finset.prod_univ_sum (t := fun i : I => (supp i.1).powerset)
            (f := fun (i : I) (S : Finset E) => d i.1 S * monomialProd S m)
        _ = ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) * monomialProd (Finset.univ.biUnion f) m := by
          refine Finset.sum_congr rfl (fun f hf => ?_)
          rw [Finset.prod_mul_distrib]
          congr 1
          have hpw : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint f := by
            intro i _ j _ hij
            have hi : f i ⊆ supp i.1 := Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hf) i)
            have hj : f j ⊆ supp j.1 := Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hf) j)
            have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
            exact Disjoint.mono hi hj (hdisj i.1 i.2 j.1 j.2 hne)
          exact monomialProd_biUnion_of_pairwiseDisjoint Finset.univ f hpw m
    have hprod_p : ∀ f ∈ Pset, p ^ (Finset.univ.biUnion f).card = ∏ i : I, p ^ (f i).card := by
      intro f hf
      have hpw : ((Finset.univ : Finset I) : Set I).PairwiseDisjoint f := by
        intro i _ j _ hij
        have hi : f i ⊆ supp i.1 := Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hf) i)
        have hj : f j ⊆ supp j.1 := Finset.mem_powerset.mp ((Fintype.mem_piFinset.mp hf) j)
        have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
        exact Disjoint.mono hi hj (hdisj i.1 i.2 j.1 j.2 hne)
      rw [Finset.card_biUnion (fun i hi j hj hij => hpw hi hj hij)]
      rw [Finset.prod_pow_eq_pow_sum]
    calc
      μ.expect (fun m => ∏ i ∈ I, Real.exp (b i m))
        ≤ ∑ m : E → Bool, μ.prob m *
            ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) * monomialProd (Finset.univ.biUnion f) m := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact mul_le_mul_of_nonneg_left (hprod_expand m) (μ.prob_nonneg m)
      _ = ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) *
            ∑ m : E → Bool, μ.prob m * monomialProd (Finset.univ.biUnion f) m := by
          calc
            ∑ m : E → Bool, μ.prob m *
                ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) * monomialProd (Finset.univ.biUnion f) m
              = ∑ m : E → Bool, ∑ f ∈ Pset,
                  (∏ i : I, d i.1 (f i)) * (μ.prob m * monomialProd (Finset.univ.biUnion f) m) := by
                refine Finset.sum_congr rfl (fun m _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun f _ => by ring)
            _ = ∑ f ∈ Pset, ∑ m : E → Bool,
                  (∏ i : I, d i.1 (f i)) * (μ.prob m * monomialProd (Finset.univ.biUnion f) m) :=
                Finset.sum_comm
            _ = ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) *
                  ∑ m : E → Bool, μ.prob m * monomialProd (Finset.univ.biUnion f) m := by
                refine Finset.sum_congr rfl (fun f _ => (Finset.mul_sum _ _ _).symm)
      _ ≤ ∑ f ∈ Pset, (∏ i : I, d i.1 (f i)) * p ^ (Finset.univ.biUnion f).card := by
          refine Finset.sum_le_sum (fun f _ => ?_)
          exact mul_le_mul_of_nonneg_left (μ.dominates _)
            (Finset.prod_nonneg (fun i _ => hd0 i.1 (f i)))
      _ = ∑ f ∈ Pset, ∏ i : I, (d i.1 (f i) * p ^ (f i).card) := by
          refine Finset.sum_congr rfl (fun f hf => ?_)
          rw [hprod_p f hf, Finset.prod_mul_distrib]
      _ = ∏ i : I, ∑ S ∈ (supp i.1).powerset, d i.1 S * p ^ S.card :=
          (Finset.prod_univ_sum (t := fun i : I => (supp i.1).powerset)
            (f := fun (i : I) (S : Finset E) => d i.1 S * p ^ S.card)).symm
      _ ≤ ∏ i : I, (1 + (Real.exp 1 - 1) * (a + ε)) :=
          finset_prod_le_prod_nonneg Finset.univ _ _
            (fun i _ => Finset.sum_nonneg (fun S _ =>
              mul_nonneg (hd0 i.1 S) (pow_nonneg μ.p_nonneg _)))
            (fun i _ => hd_cost i.1)
      _ = (1 + (Real.exp 1 - 1) * (a + ε)) ^ I.card := by
          simp
  have hcont : Continuous (fun ε : ℝ => (1 + (Real.exp 1 - 1) * (a + ε)) ^ I.card) := by
    fun_prop
  have htend : Filter.Tendsto (fun n : ℕ => (1 + (Real.exp 1 - 1) * (a + (1 / ((n : ℝ) + 1)))) ^ I.card)
      Filter.atTop (nhds ((1 + (Real.exp 1 - 1) * (a + 0)) ^ I.card)) := by
    refine hcont.continuousAt.tendsto.comp ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall (fun n => hstep _ (by positivity)))

/-- Proof of Section 4.1 monomial mask-cost tail inequality (4.1). -/
theorem mask_cost_tail_proof {E : Type*} [Fintype E] [DecidableEq E]
    {p a z : ℝ} {M K : ℕ} (μ : MaskLaw E p)
    (b : Fin M → (E → Bool) → ℝ)
    (supp : Fin M → Finset E)
    (cls : Fin M → Fin K)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hb_nonneg : ∀ i m, 0 ≤ b i m)
    (hb_le_one : ∀ i m, b i m ≤ 1)
    (hb_dep : ∀ i, DependsOnlyOn (supp i) (b i))
    (hdisj : ∀ i j, i ≠ j → cls i = cls j → Disjoint (supp i) (supp j))
    (hcost : ∀ i, maskCost p (b i) ≤ a)
    (hz_pos : 0 < z) (_hz_le : z ≤ 1)
    (_ha_nonneg : 0 ≤ a)
    (ha_small : a ≤ z / (2 * (K : ℝ) * (Real.exp 1 - 1))) :
    μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) ≤
      min (a / z) ((K : ℝ) * Real.exp (-z * (M : ℝ) / (2 * (K : ℝ)))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  have he1_pos : 0 < Real.exp 1 - 1 := by
    have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero)
      linarith
    linarith
  refine le_min ?_ ?_
  · -- First bound: Markov's inequality `≤ a / z`.
    have hmarkov : z * (M : ℝ) * μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) ≤
        ∑ i : Fin M, μ.expect (b i) := by
      unfold MaskLaw.probEvent MaskLaw.expect
      rw [Finset.mul_sum]
      calc
        ∑ m : E → Bool, z * (M : ℝ) * (if z * (M : ℝ) < ∑ i : Fin M, b i m then μ.prob m else 0)
          ≤ ∑ m : E → Bool, μ.prob m * ∑ i : Fin M, b i m := by
            refine Finset.sum_le_sum (fun m _ => ?_)
            split_ifs with hm
            · calc
                z * (M : ℝ) * μ.prob m = μ.prob m * (z * (M : ℝ)) := by ring
                _ ≤ μ.prob m * ∑ i : Fin M, b i m :=
                  mul_le_mul_of_nonneg_left (le_of_lt hm) (μ.prob_nonneg m)
            · simp only [mul_zero]
              exact mul_nonneg (μ.prob_nonneg m)
                (Finset.sum_nonneg (fun i _ => hb_nonneg i m))
        _ = ∑ m : E → Bool, ∑ i : Fin M, μ.prob m * b i m := by
            refine Finset.sum_congr rfl (fun m _ => Finset.mul_sum _ _ _)
        _ = ∑ i : Fin M, ∑ m : E → Bool, μ.prob m * b i m := Finset.sum_comm
    have hsum_le : ∑ i : Fin M, μ.expect (b i) ≤ (M : ℝ) * a := by
      calc
        ∑ i : Fin M, μ.expect (b i) ≤ ∑ _i : Fin M, a := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact le_trans (expect_le_maskCost μ (hb_le_one i)) (hcost i)
        _ = (M : ℝ) * a := by simp
    have hle : z * (M : ℝ) * μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) ≤
        (M : ℝ) * a := le_trans hmarkov hsum_le
    rw [le_div_iff₀ hz_pos]
    have hle' : μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) * z * (M : ℝ) ≤
        a * (M : ℝ) := by linarith
    exact le_of_mul_le_mul_right hle' hM_pos
  · -- Second bound: split into `K` disjoint-support classes and use exponential Markov.
    let I : Fin K → Finset (Fin M) := fun k => Finset.univ.filter (fun i => cls i = k)
    have hunion : μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) ≤
        ∑ k : Fin K, μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m) := by
      unfold MaskLaw.probEvent
      rw [← Finset.sum_comm]
      refine Finset.sum_le_sum (fun m _ => ?_)
      split_ifs with hm
      · have hex : ∃ k : Fin K, z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m := by
          by_contra hall
          push Not at hall
          have hpart : ∑ i : Fin M, b i m = ∑ k : Fin K, ∑ i ∈ I k, b i m := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := cls) (t := Finset.univ)
              (fun i _ => Finset.mem_univ _)]
          have htot : ∑ i : Fin M, b i m ≤ z * (M : ℝ) := by
            rw [hpart]
            calc
              ∑ k : Fin K, ∑ i ∈ I k, b i m ≤ ∑ _k : Fin K, z * (M : ℝ) / (K : ℝ) :=
                Finset.sum_le_sum (fun k _ => hall k)
              _ = (K : ℝ) * (z * (M : ℝ) / (K : ℝ)) := by simp
              _ = z * (M : ℝ) := by field_simp
          linarith
        obtain ⟨k₀, hk₀⟩ := hex
        calc
          μ.prob m = if z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k₀, b i m then μ.prob m else 0 := by
            simp [hk₀]
          _ ≤ ∑ k : Fin K, if z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m then μ.prob m else 0 := by
            exact Finset.single_le_sum
              (f := fun k : Fin K => if z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m then μ.prob m else 0)
              (fun k _ => by split_ifs; exact μ.prob_nonneg m; exact le_rfl)
              (Finset.mem_univ k₀)
      · refine Finset.sum_nonneg (fun k _ => ?_)
        split_ifs
        · exact μ.prob_nonneg m
        · exact le_rfl
    have hclass : ∀ k : Fin K,
        μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m) ≤
          Real.exp (-z * (M : ℝ) / (2 * (K : ℝ))) := by
      intro k
      have hdisj_k : ∀ i ∈ I k, ∀ j ∈ I k, i ≠ j → Disjoint (supp i) (supp j) := by
        intro i hi j hj hij
        have hci : cls i = k := (Finset.mem_filter.mp hi).2
        have hcj : cls j = k := (Finset.mem_filter.mp hj).2
        exact hdisj i j hij (hci.trans hcj.symm)
      have hexp_markov :
          Real.exp (z * (M : ℝ) / (K : ℝ)) *
            μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m) ≤
          μ.expect (fun m => ∏ i ∈ I k, Real.exp (b i m)) := by
        unfold MaskLaw.probEvent MaskLaw.expect
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun m _ => ?_)
        dsimp only
        rw [← Real.exp_sum]
        split_ifs with hm
        · calc
            Real.exp (z * (M : ℝ) / (K : ℝ)) * μ.prob m
              = μ.prob m * Real.exp (z * (M : ℝ) / (K : ℝ)) := by ring
            _ ≤ μ.prob m * Real.exp (∑ i ∈ I k, b i m) := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hm)) (μ.prob_nonneg m)
        · simp only [mul_zero]
          exact mul_nonneg (μ.prob_nonneg m) (le_of_lt (Real.exp_pos _))
      have hprod_le := expect_prod_exp_class_le μ b supp (I k) hb_nonneg hb_le_one hb_dep
        hdisj_k hcost
      have ha_prod : (Real.exp 1 - 1) * a ≤ z / (2 * (K : ℝ)) := by
        have h1 : a * (2 * (K : ℝ) * (Real.exp 1 - 1)) ≤ z :=
          (le_div_iff₀ (by positivity)).mp ha_small
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hcard_le : ((I k).card : ℝ) ≤ (M : ℝ) := by
        have hle : (I k).card ≤ Fintype.card (Fin M) := Finset.card_le_univ (I k)
        simpa using (Nat.cast_le (α := ℝ)).mpr hle
      have hpow_le : (1 + (Real.exp 1 - 1) * a) ^ (I k).card ≤
          Real.exp (z * (M : ℝ) / (2 * (K : ℝ))) := by
        have hbase : 0 ≤ 1 + (Real.exp 1 - 1) * a := by
          have := mul_nonneg (le_of_lt he1_pos) _ha_nonneg
          linarith
        calc
          (1 + (Real.exp 1 - 1) * a) ^ (I k).card
            ≤ (Real.exp ((Real.exp 1 - 1) * a)) ^ (I k).card := by
              gcongr
              have := Real.add_one_le_exp ((Real.exp 1 - 1) * a)
              linarith
          _ = Real.exp (((I k).card : ℝ) * ((Real.exp 1 - 1) * a)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((M : ℝ) * (z / (2 * (K : ℝ)))) := by
              apply Real.exp_le_exp.mpr
              exact mul_le_mul hcard_le ha_prod (mul_nonneg (le_of_lt he1_pos) _ha_nonneg)
                (le_of_lt hM_pos)
          _ = Real.exp (z * (M : ℝ) / (2 * (K : ℝ))) := by
              congr 1; ring
      have hcomb : Real.exp (z * (M : ℝ) / (K : ℝ)) *
          μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m) ≤
          Real.exp (z * (M : ℝ) / (2 * (K : ℝ))) :=
        le_trans hexp_markov (le_trans hprod_le hpow_le)
      have hmul := mul_le_mul_of_nonneg_left hcomb
        (le_of_lt (Real.exp_pos (-(z * (M : ℝ) / (K : ℝ)))))
      calc
        μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m)
          = Real.exp (-(z * (M : ℝ) / (K : ℝ))) *
              (Real.exp (z * (M : ℝ) / (K : ℝ)) *
                μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m)) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
        _ ≤ Real.exp (-(z * (M : ℝ) / (K : ℝ))) * Real.exp (z * (M : ℝ) / (2 * (K : ℝ))) := hmul
        _ = Real.exp (-z * (M : ℝ) / (2 * (K : ℝ))) := by
            rw [← Real.exp_add]
            congr 1
            ring
    calc
      μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m)
        ≤ ∑ k : Fin K, μ.probEvent (fun m => z * (M : ℝ) / (K : ℝ) < ∑ i ∈ I k, b i m) := hunion
      _ ≤ ∑ _k : Fin K, Real.exp (-z * (M : ℝ) / (2 * (K : ℝ))) :=
          Finset.sum_le_sum (fun k _ => hclass k)
      _ = (K : ℝ) * Real.exp (-z * (M : ℝ) / (2 * (K : ℝ))) := by simp

end BoseGas2D
