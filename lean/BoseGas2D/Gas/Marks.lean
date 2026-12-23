-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Independent marks

Every index is marked independently with the probability `α = J/μ`. In many groups `S v` of about `μ`
indices there are then at least `M₁` marks and in the neighbourhoods of the groups at most `K` marks.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Gas

/-- The probability that exactly the indices in `σ` are marked. -/
def markWeight (α : ℝ) {ι : Type} [Fintype ι] (σ : Finset ι) : ℝ :=
  α ^ σ.card * (1 - α) ^ (Fintype.card ι - σ.card)

namespace Marks

lemma markWeight_nonneg {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) {ι : Type} [Fintype ι] (σ : Finset ι) :
    0 ≤ markWeight α σ :=
  mul_nonneg (pow_nonneg hα _) (pow_nonneg (by linarith) _)

/-- Independence of the marks: the mean of a product is the product of the means. -/
lemma sum_markWeight_mul_prod (α : ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℝ) :
    ∑ σ : Finset ι, markWeight α σ * ∏ i ∈ σ, t i = ∏ i, (α * t i + (1 - α)) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.subset_univ σ), Finset.card_univ, markWeight]
  ring

/-- The number of `v ∈ T` whose set `S v` contains the index `i`. -/
def cnt {ι κ : Type} [DecidableEq ι] (T : Finset κ) (S : κ → Finset ι) (i : ι) : ℝ :=
  ((T.filter fun v => i ∈ S v).card : ℝ)

lemma cnt_nonneg {ι κ : Type} [DecidableEq ι] (T : Finset κ) (S : κ → Finset ι) (i : ι) :
    0 ≤ cnt T S i := Nat.cast_nonneg _

/-- Double counting. -/
lemma sum_card_inter {ι κ : Type} [DecidableEq ι] (T : Finset κ) (S : κ → Finset ι)
    (σ : Finset ι) : ∑ v ∈ T, ((σ ∩ S v).card : ℝ) = ∑ i ∈ σ, cnt T S i := by
  have h1 : ∀ v ∈ T, ((σ ∩ S v).card : ℝ) = ∑ i ∈ σ, if i ∈ S v then (1 : ℝ) else 0 := by
    intro v _
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  have h2 : ∀ i ∈ σ, cnt T S i = ∑ v ∈ T, if i ∈ S v then (1 : ℝ) else 0 := by
    intro i _
    rw [Finset.sum_boole, cnt]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

lemma sum_card {ι κ : Type} [Fintype ι] [DecidableEq ι] (T : Finset κ) (S : κ → Finset ι) :
    ∑ v ∈ T, ((S v).card : ℝ) = ∑ i, cnt T S i := by
  rw [← sum_card_inter T S Finset.univ]
  exact Finset.sum_congr rfl fun v _ => by rw [Finset.univ_inter]

lemma cnt_le {ι κ : Type} [DecidableEq ι] {T V : Finset κ} (hT : T ⊆ V) (A : κ → Finset ι) (i : ι)
    {D : ℕ} (hD : (V.filter fun v => i ∈ A v).card ≤ D) : cnt T A i ≤ D := by
  unfold cnt
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hT)).trans hD

/-- Every index lies in at most one of the disjoint groups. -/
lemma cnt_eq_zero_or_one {ι κ : Type} [DecidableEq ι] {T V : Finset κ} (hT : T ⊆ V)
    (S : κ → Finset ι) (hS : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (S v) (S v')) (i : ι) :
    cnt T S i = 0 ∨ cnt T S i = 1 := by
  have h : (T.filter fun v => i ∈ S v).card ≤ 1 := by
    refine Finset.card_le_one.2 fun v hv v' hv' => ?_
    rw [Finset.mem_filter] at hv hv'
    by_contra hne
    exact Finset.disjoint_left.1 (hS v (hT hv.1) v' (hT hv'.1) hne) hv.2 hv'.2
  unfold cnt
  interval_cases (T.filter fun v => i ∈ S v).card <;> simp

/-- A count is zero or at least one. -/
lemma cnt_eq_zero_or_one_le {ι κ : Type} [DecidableEq ι] (T : Finset κ) (A : κ → Finset ι) (i : ι) :
    cnt T A i = 0 ∨ 1 ≤ cnt T A i := by
  unfold cnt
  rcases Nat.eq_zero_or_pos (T.filter fun v => i ∈ A v).card with h | h
  · left; rw [h, Nat.cast_zero]
  · right; exact_mod_cast h

lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ two_pos h

/-- The one-index estimate behind both the bound for few and the bound for many marks. -/
lemma exp_sub_one_le {s a b : ℝ} {D : ℕ} (hs : s = 0 ∨ s = 1) (ha : a = 0 ∨ 1 ≤ a)
    (hb : b = 0 ∨ 1 ≤ b) (haD : a ≤ D) (hbD : b ≤ D) :
    Real.exp (-s + (a + b)) - 1 ≤ -(s / 2) + Real.exp (2 * D) * (a + b) := by
  have ha0 : 0 ≤ a := by rcases ha with h | h <;> linarith
  have hb0 : 0 ≤ b := by rcases hb with h | h <;> linarith
  have hs0 : 0 ≤ s := by rcases hs with h | h <;> linarith
  have hs1 : s ≤ 1 := by rcases hs with h | h <;> linarith
  have hE : 0 < Real.exp (2 * (D : ℝ)) := Real.exp_pos _
  by_cases hab : 1 ≤ a + b
  · have h1 : Real.exp (-s + (a + b)) ≤ Real.exp (2 * D) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (2 * (D : ℝ)) * 1 ≤ Real.exp (2 * D) * (a + b) :=
      mul_le_mul_of_nonneg_left hab hE.le
    linarith
  · have ha' : a = 0 := by
      rcases ha with h | h
      · exact h
      · exact absurd (by linarith) hab
    have hb' : b = 0 := by
      rcases hb with h | h
      · exact h
      · exact absurd (by linarith) hab
    subst ha' hb'
    rcases hs with h | h
    · subst h; simp
    · subst h
      have := exp_neg_one_le_half
      simp only [add_zero, mul_zero]
      linarith

/-- The joint exponential moment for three given sets of failing groups. -/
lemma sum_markWeight_mul_exp_le {c₁ C₂ J μ : ℝ} {D M₁ K : ℕ} (hJ : 0 < J) (hμ : J ≤ μ)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {V T U W : Finset κ} {S A B : κ → Finset ι}
    (hT : T ⊆ V) (hU : U ⊆ V) (hW : W ⊆ V)
    (hS : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (S v) (S v'))
    (hSc : ∀ v ∈ V, c₁ * μ ≤ (S v).card) (hA : ∀ v ∈ V, ((A v).card : ℝ) ≤ C₂ * μ)
    (hB : ∀ v ∈ V, ((B v).card : ℝ) ≤ C₂ * μ)
    (hAD : ∀ i, (V.filter fun v => i ∈ A v).card ≤ D)
    (hBD : ∀ i, (V.filter fun v => i ∈ B v).card ≤ D) :
    ∑ σ : Finset ι, markWeight (J / μ) σ *
        ((∏ v ∈ T, Real.exp (M₁ - (σ ∩ S v).card)) *
          ((∏ v ∈ U, Real.exp ((σ ∩ A v).card - K)) * ∏ v ∈ W, Real.exp ((σ ∩ B v).card - K))) ≤
      (∏ _v ∈ T, Real.exp (M₁ - c₁ * J / 2)) *
        ((∏ _v ∈ U, Real.exp (Real.exp (2 * D) * C₂ * J - K)) *
          ∏ _v ∈ W, Real.exp (Real.exp (2 * D) * C₂ * J - K)) := by
  have hμ0 : 0 < μ := hJ.trans_le hμ
  have hα : 0 ≤ J / μ := (div_pos hJ hμ0).le
  have hα' : J / μ ≤ 1 := (div_le_one hμ0).2 hμ
  have hαμ : J / μ * μ = J := div_mul_cancel₀ J hμ0.ne'
  have hE : 0 < Real.exp (2 * (D : ℝ)) := Real.exp_pos _
  set α : ℝ := J / μ with hαdef
  set t : ι → ℝ := fun i => Real.exp (-cnt T S i + (cnt U A i + cnt W B i)) with ht
  set L : ℝ := T.card * M₁ - U.card * K - W.card * K with hL
  -- the product of the exponentials is a product over the marked indices
  have hfac : ∀ σ : Finset ι, (∏ v ∈ T, Real.exp ((M₁ : ℝ) - (σ ∩ S v).card)) *
      ((∏ v ∈ U, Real.exp (((σ ∩ A v).card : ℝ) - K)) *
        ∏ v ∈ W, Real.exp (((σ ∩ B v).card : ℝ) - K)) = Real.exp L * ∏ i ∈ σ, t i := by
    intro σ
    simp only [ht, ← Real.exp_sum, ← Real.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      sum_card_inter, Finset.sum_const, nsmul_eq_mul, hL]
    ring
  have hlhs : ∑ σ : Finset ι, markWeight α σ *
        ((∏ v ∈ T, Real.exp ((M₁ : ℝ) - (σ ∩ S v).card)) *
          ((∏ v ∈ U, Real.exp (((σ ∩ A v).card : ℝ) - K)) *
            ∏ v ∈ W, Real.exp (((σ ∩ B v).card : ℝ) - K))) =
      Real.exp L * ∏ i, (α * t i + (1 - α)) := by
    rw [← sum_markWeight_mul_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hfac σ]
    ring
  -- the product of the means
  have hprod : ∏ i, (α * t i + (1 - α)) ≤ Real.exp (∑ i, α * (t i - 1)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · have : 0 ≤ α * t i := mul_nonneg hα (Real.exp_pos _).le
      linarith
    · have := Real.add_one_le_exp (α * (t i - 1))
      linarith
  have hsum : ∑ i, (t i - 1) ≤ -((T.card * (c₁ * μ)) / 2) +
      Real.exp (2 * D) * (U.card * (C₂ * μ) + W.card * (C₂ * μ)) := by
    have h1 : ∑ i, (t i - 1) ≤
        ∑ i, (-(cnt T S i / 2) + Real.exp (2 * D) * (cnt U A i + cnt W B i)) :=
      Finset.sum_le_sum fun i _ => exp_sub_one_le (cnt_eq_zero_or_one hT S hS i)
        (cnt_eq_zero_or_one_le U A i) (cnt_eq_zero_or_one_le W B i)
        (cnt_le hU A i (hAD i)) (cnt_le hW B i (hBD i))
    have h2 : ∑ i, (-(cnt T S i / 2) + Real.exp (2 * D) * (cnt U A i + cnt W B i)) =
        -((∑ v ∈ T, ((S v).card : ℝ)) / 2) +
          Real.exp (2 * D) * (∑ v ∈ U, ((A v).card : ℝ) + ∑ v ∈ W, ((B v).card : ℝ)) := by
      rw [sum_card, sum_card, sum_card, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h3 : (T.card : ℝ) * (c₁ * μ) ≤ ∑ v ∈ T, ((S v).card : ℝ) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v hv => hSc v (hT hv)
    have h4 : ∑ v ∈ U, ((A v).card : ℝ) ≤ U.card * (C₂ * μ) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v hv => hA v (hU hv)
    have h5 : ∑ v ∈ W, ((B v).card : ℝ) ≤ W.card * (C₂ * μ) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun v hv => hB v (hW hv)
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h4 h5) hE.le
    rw [h2] at h1
    linarith
  rw [hlhs]
  calc Real.exp L * ∏ i, (α * t i + (1 - α))
      ≤ Real.exp L * Real.exp (∑ i, α * (t i - 1)) :=
        mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le
    _ ≤ Real.exp L * Real.exp (α * (-((T.card * (c₁ * μ)) / 2) +
          Real.exp (2 * D) * (U.card * (C₂ * μ) + W.card * (C₂ * μ)))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum hα
    _ = _ := by
        have h7 : α * (-((T.card * (c₁ * μ)) / 2) +
            Real.exp (2 * D) * (U.card * (C₂ * μ) + W.card * (C₂ * μ))) =
            -((T.card * (c₁ * J)) / 2) +
              Real.exp (2 * D) * (U.card * (C₂ * J) + W.card * (C₂ * J)) := by
          rw [← hαμ]; ring
        rw [h7]
        simp only [← Real.exp_sum, ← Real.exp_add, Finset.sum_const, nsmul_eq_mul, hL]
        congr 1
        ring

/-- Three causes of failure for every group, summed over all the ways to distribute them. -/
lemma sum_markWeight_mul_prod_add_le {c₁ C₂ J μ : ℝ} {D M₁ K : ℕ} (hJ : 0 < J) (hμ : J ≤ μ)
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {V : Finset κ} {S A B : κ → Finset ι}
    (hS : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (S v) (S v'))
    (hSc : ∀ v ∈ V, c₁ * μ ≤ (S v).card) (hA : ∀ v ∈ V, ((A v).card : ℝ) ≤ C₂ * μ)
    (hB : ∀ v ∈ V, ((B v).card : ℝ) ≤ C₂ * μ)
    (hAD : ∀ i, (V.filter fun v => i ∈ A v).card ≤ D)
    (hBD : ∀ i, (V.filter fun v => i ∈ B v).card ≤ D) :
    ∑ σ : Finset ι, markWeight (J / μ) σ *
        ∏ v ∈ V, (Real.exp (M₁ - (σ ∩ S v).card) +
          (Real.exp ((σ ∩ A v).card - K) + Real.exp ((σ ∩ B v).card - K))) ≤
      (Real.exp (M₁ - c₁ * J / 2) + (Real.exp (Real.exp (2 * D) * C₂ * J - K) +
        Real.exp (Real.exp (2 * D) * C₂ * J - K))) ^ V.card := by
  rw [← Finset.prod_const]
  simp only [Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T hT => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun U hU => ?_
  have hT' : T ⊆ V := Finset.mem_powerset.1 hT
  have hU' : U ⊆ V \ T := Finset.mem_powerset.1 hU
  exact sum_markWeight_mul_exp_le hJ hμ hT' (hU'.trans Finset.sdiff_subset)
    (Finset.sdiff_subset.trans Finset.sdiff_subset) hS hSc hA hB hAD hBD

/-- If all groups fail, the product of the exponential weights is at least one. -/
lemma one_le_prod_of_fail {M₁ K : ℕ} {ι κ : Type} [DecidableEq ι] {V : Finset κ}
    {S A B : κ → Finset ι} {σ : Finset ι}
    (h : ∀ v ∈ V, (σ ∩ S v).card < M₁ ∨ K < (σ ∩ A v).card ∨ K < (σ ∩ B v).card) :
    1 ≤ ∏ v ∈ V, (Real.exp (M₁ - (σ ∩ S v).card) +
      (Real.exp ((σ ∩ A v).card - K) + Real.exp ((σ ∩ B v).card - K))) := by
  rw [← Finset.prod_const_one (s := V)]
  refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v hv => ?_
  have h1 := Real.exp_pos ((M₁ : ℝ) - (σ ∩ S v).card)
  have h2 := Real.exp_pos (((σ ∩ A v).card : ℝ) - K)
  have h3 := Real.exp_pos (((σ ∩ B v).card : ℝ) - K)
  rcases h v hv with h | h | h
  · have h' : ((σ ∩ S v).card : ℝ) ≤ M₁ := by exact_mod_cast h.le
    have := Real.one_le_exp (sub_nonneg.2 h')
    linarith
  · have h' : (K : ℝ) ≤ (σ ∩ A v).card := by exact_mod_cast h.le
    have := Real.one_le_exp (sub_nonneg.2 h')
    linarith
  · have h' : (K : ℝ) ≤ (σ ∩ B v).card := by exact_mod_cast h.le
    have := Real.one_le_exp (sub_nonneg.2 h')
    linarith

end Marks

/-- **Marks.** The probability that all groups fail is exponentially small in their number. -/
theorem exists_mark_bound (c₁ C₂ q : ℝ) (hc₁ : 0 < c₁) (hq : 0 < q) (D M₁ : ℕ) :
    ∃ (J : ℝ) (K : ℕ), 1 ≤ J ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ℝ), J ≤ μ →
      ∀ (κ : Type) [DecidableEq κ] (V : Finset κ) (S A B : κ → Finset ι),
        (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (S v) (S v')) → (∀ v ∈ V, c₁ * μ ≤ (S v).card) →
        (∀ v ∈ V, ((A v).card : ℝ) ≤ C₂ * μ) → (∀ v ∈ V, ((B v).card : ℝ) ≤ C₂ * μ) →
        (∀ i, (V.filter fun v => i ∈ A v).card ≤ D) → (∀ i, (V.filter fun v => i ∈ B v).card ≤ D) →
          ∑ σ : Finset ι with ∀ v ∈ V,
              (σ ∩ S v).card < M₁ ∨ K < (σ ∩ A v).card ∨ K < (σ ∩ B v).card,
            markWeight (J / μ) σ ≤ q ^ V.card := by
  have hq3 : 0 < q / 3 := by positivity
  set J : ℝ := max 1 (2 / c₁ * (M₁ - Real.log (q / 3))) with hJdef
  obtain ⟨K, hK⟩ := exists_nat_ge (Real.exp (2 * D) * C₂ * J - Real.log (q / 3))
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  refine ⟨J, K, hJ1, ?_⟩
  intro ι _ _ μ hμ κ _ V S A B hS hSc hA hB hAD hBD
  have hμ0 : 0 < μ := hJ0.trans_le hμ
  have hw : ∀ σ : Finset ι, 0 ≤ markWeight (J / μ) σ := fun σ =>
    Marks.markWeight_nonneg (div_pos hJ0 hμ0).le ((div_le_one hμ0).2 hμ) σ
  have ha : Real.exp (M₁ - c₁ * J / 2) ≤ q / 3 := by
    rw [← Real.le_log_iff_exp_le hq3]
    have h1 : 2 / c₁ * (M₁ - Real.log (q / 3)) ≤ J := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (half_pos hc₁).le
    have h3 : c₁ / 2 * (2 / c₁ * (M₁ - Real.log (q / 3))) = M₁ - Real.log (q / 3) := by
      field_simp
    linarith
  have hb : Real.exp (Real.exp (2 * D) * C₂ * J - K) ≤ q / 3 := by
    rw [← Real.le_log_iff_exp_le hq3]
    linarith
  set F : Finset ι → ℝ := fun σ => ∏ v ∈ V, (Real.exp (M₁ - (σ ∩ S v).card) +
    (Real.exp ((σ ∩ A v).card - K) + Real.exp ((σ ∩ B v).card - K))) with hF
  have hF0 : ∀ σ, 0 ≤ F σ := fun σ => Finset.prod_nonneg fun v _ => by positivity
  calc _ ≤ ∑ σ : Finset ι with ∀ v ∈ V,
              (σ ∩ S v).card < M₁ ∨ K < (σ ∩ A v).card ∨ K < (σ ∩ B v).card,
            markWeight (J / μ) σ * F σ := by
        refine Finset.sum_le_sum fun σ hσ => ?_
        exact le_mul_of_one_le_right (hw σ)
          (Marks.one_le_prod_of_fail (Finset.mem_filter.1 hσ).2)
    _ ≤ ∑ σ : Finset ι, markWeight (J / μ) σ * F σ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun σ _ _ => mul_nonneg (hw σ) (hF0 σ)
    _ ≤ _ := Marks.sum_markWeight_mul_prod_add_le hJ0 hμ hS hSc hA hB hAD hBD
    _ ≤ q ^ V.card := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        linarith

end BoseGas2D.Gas
