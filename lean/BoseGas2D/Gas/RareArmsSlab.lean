-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsKey
public import BoseGas2D.Gas.RareArmsField

/-!
# All tested particles

The bound for one tested particle holds in the field of all others. One particle after the other gets
the possibility to wait in the states.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds

/-- A change of the measure and of the weight of each variable, allowed for a class of functions. -/
theorem lintegral_pi_mono_weight {Y₁ Y₂ : Type*} [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    {μ₁ : Measure Y₁} [SigmaFinite μ₁] {μ₂ : Measure Y₂} [SigmaFinite μ₂] {q : Y₁ → Y₂}
    (hq : Measurable q) {𝓔 : (Y₂ → ℝ≥0∞) → Prop} : ∀ {n : ℕ} {A : Fin n → Y₁ → ℝ≥0∞}
    {B : Fin n → Y₂ → ℝ≥0∞} (_ : ∀ i, Measurable (A i)) (_ : ∀ i, Measurable (B i))
    (_ : ∀ i e, Measurable e → 𝓔 e → ∫⁻ z, A i z * e (q z) ∂μ₁ ≤ ∫⁻ z, B i z * e z ∂μ₂)
    {H : (Fin n → Y₂) → ℝ≥0∞} (_ : Measurable H)
    (_ : ∀ i Z, 𝓔 fun z => H (Function.update Z i z)),
    ∫⁻ Z : Fin n → Y₁, (∏ i, A i (Z i)) * H (fun i => q (Z i)) ∂(Measure.pi fun _ => μ₁) ≤
      ∫⁻ Z : Fin n → Y₂, (∏ i, B i (Z i)) * H Z ∂(Measure.pi fun _ => μ₂)
  | 0, A, B, _, _, _, H, _, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0, Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact le_of_eq (congrArg H (Subsingleton.elim _ _))
  | n + 1, A, B, hA, hB, h, H, hH, hc => by
    have hAp : Measurable fun Z : Fin n → Y₁ => ∏ i, A i.succ (Z i) :=
      Finset.measurable_fun_prod _ fun i _ => (hA i.succ).comp (measurable_pi_apply i)
    have hBp : Measurable fun Z : Fin n → Y₂ => ∏ i, B i.succ (Z i) :=
      Finset.measurable_fun_prod _ fun i _ => (hB i.succ).comp (measurable_pi_apply i)
    have hHc : Measurable fun p : Y₂ × (Fin n → Y₂) => H (Fin.cons p.1 p.2) :=
      hH.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    have hcons : ∀ (z : Y₁) (Z : Fin n → Y₁),
        (fun i => q ((Fin.cons z Z : Fin (n + 1) → Y₁) i)) =
          (Fin.cons (q z) fun i => q (Z i) : Fin (n + 1) → Y₂) := by
      intro z Z
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have hl : Measurable fun Z : Fin (n + 1) → Y₁ => (∏ i, A i (Z i)) * H fun i => q (Z i) :=
      (Finset.measurable_fun_prod _ fun i _ => (hA i).comp (measurable_pi_apply i)).mul
        (hH.comp (measurable_pi_iff.2 fun i => hq.comp (measurable_pi_apply i)))
    have hr : Measurable fun Z : Fin (n + 1) → Y₂ => (∏ i, B i (Z i)) * H Z :=
      (Finset.measurable_fun_prod _ fun i _ => (hB i).comp (measurable_pi_apply i)).mul hH
    rw [Unfold.lintegral_pi_cons _ hl, Unfold.lintegral_pi_cons _ hr]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hcons]
    rcases isEmpty_or_nonempty Y₂ with hY | hY
    · have : IsEmpty Y₁ := ⟨fun z => hY.elim (q z)⟩
      simp [lintegral_of_isEmpty]
    have hm : Measurable fun p : Y₁ × (Fin n → Y₂) =>
        A 0 p.1 * ((∏ i, B i.succ (p.2 i)) * H (Fin.cons (q p.1) p.2)) :=
      ((hA 0).comp measurable_fst).mul ((hBp.comp measurable_snd).mul
        (hHc.comp ((hq.comp measurable_fst).prodMk measurable_snd)))
    have hm' : Measurable fun p : Y₂ × (Fin n → Y₂) =>
        B 0 p.1 * ((∏ i, B i.succ (p.2 i)) * H (Fin.cons p.1 p.2)) :=
      ((hB 0).comp measurable_fst).mul ((hBp.comp measurable_snd).mul hHc)
    calc ∫⁻ z, ∫⁻ Z : Fin n → Y₁, A 0 z * (∏ i, A i.succ (Z i)) *
          H (Fin.cons (q z) fun i => q (Z i)) ∂(Measure.pi fun _ => μ₁) ∂μ₁
        ≤ ∫⁻ z, ∫⁻ Z : Fin n → Y₂, A 0 z * ((∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z))
            ∂(Measure.pi fun _ => μ₂) ∂μ₁ := by
          refine lintegral_mono fun z => ?_
          have hHz : Measurable fun Z : Fin n → Y₂ => H (Fin.cons (q z) Z) :=
            hHc.comp measurable_prodMk_left
          have hHz' : Measurable fun Z : Fin n → Y₁ =>
              (∏ i, A i.succ (Z i)) * H (Fin.cons (q z) fun i => q (Z i)) :=
            hAp.mul (hHz.comp (measurable_pi_iff.2 fun i => hq.comp (measurable_pi_apply i)))
          have hHz2 : Measurable fun Z : Fin n → Y₂ =>
              (∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z) := hBp.mul hHz
          simp_rw [mul_assoc]
          rw [lintegral_const_mul _ hHz', lintegral_const_mul _ hHz2]
          refine mul_le_mul_right (lintegral_pi_mono_weight hq (fun i => hA i.succ)
            (fun i => hB i.succ) (fun i => h i.succ) hHz fun i Z => ?_) _
          have h1 := hc i.succ (Fin.cons (q z) Z : Fin (n + 1) → Y₂)
          simpa only [Fin.cons_update] using h1
      _ = ∫⁻ Z : Fin n → Y₂, ∫⁻ z, A 0 z * ((∏ i, B i.succ (Z i)) * H (Fin.cons (q z) Z)) ∂μ₁
            ∂(Measure.pi fun _ => μ₂) := lintegral_lintegral_swap hm.aemeasurable
      _ ≤ ∫⁻ Z : Fin n → Y₂, ∫⁻ z, B 0 z * ((∏ i, B i.succ (Z i)) * H (Fin.cons z Z)) ∂μ₂
            ∂(Measure.pi fun _ => μ₂) := by
          refine lintegral_mono fun Z => ?_
          have hHZ : Measurable fun z : Y₂ => H (Fin.cons z Z) := hHc.comp measurable_prodMk_right
          have hl1 : Measurable fun z : Y₁ => A 0 z * H (Fin.cons (q z) Z) :=
            (hA 0).mul (hHZ.comp hq)
          have hr1 : Measurable fun z : Y₂ => B 0 z * H (Fin.cons z Z) := (hB 0).mul hHZ
          simp_rw [mul_left_comm _ (∏ i, B i.succ (Z i))]
          rw [lintegral_const_mul _ hl1, lintegral_const_mul _ hr1]
          refine mul_le_mul_right (h 0 _ hHZ ?_) _
          have h1 := hc 0 (Fin.cons (Classical.arbitrary Y₂) Z : Fin (n + 1) → Y₂)
          simpa only [Fin.update_cons_zero] using h1
      _ = _ := by
          rw [← lintegral_lintegral_swap hm'.aemeasurable]
          simp_rw [mul_assoc]

/-! ### The interaction as a function of one path -/

section Pair

variable {S : Type*}

/-- The pairs without the particle `i`. -/
def restSum (E : S → S → ℝ) {n : ℕ} (i : Fin n) (Z : Fin n → S) : ℝ :=
  2⁻¹ * ∑ k, ∑ l, if k = l ∨ k = i ∨ l = i then 0 else E (Z k) (Z l)

/-- The pairs with the particle `i`, which is at `z`. -/
def oneSum (E : S → S → ℝ) {n : ℕ} (i : Fin n) (Z : Fin n → S) (z : S) : ℝ :=
  2⁻¹ * ∑ l, if l = i then 0 else E z (Z l) + E (Z l) z

theorem pairSum_update (E : S → S → ℝ) {n : ℕ} (i : Fin n) (Z : Fin n → S) (z : S) :
    pairSum E (Function.update Z i z) = restSum E i Z + oneSum E i Z z := by
  have h1 : ∀ k l, (if k = l then 0 else E (Function.update Z i z k) (Function.update Z i z l)) =
      (if k = l ∨ k = i ∨ l = i then 0 else E (Z k) (Z l)) +
        ((if k = i then (if l = i then 0 else E z (Z l)) else 0) +
          if l = i then (if k = i then 0 else E (Z k) z) else 0) := by
    intro k l
    by_cases hk : k = i <;> by_cases hl : l = i
    · simp [hk, hl]
    · subst hk; simp [hl, Ne.symm hl]
    · subst hl; simp [hk]
    · by_cases hkl : k = l <;> simp [hk, hl, hkl]
  unfold pairSum restSum oneSum
  rw [← mul_add]
  congr 1
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  have h2 : ∑ k, ∑ l, (if k = i then (if l = i then 0 else E z (Z l)) else 0) =
      ∑ l, if l = i then 0 else E z (Z l) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_ite_eq' Finset.univ i]; simp
  have h3 : ∑ k, ∑ l, (if l = i then (if k = i then 0 else E (Z k) z) else 0) =
      ∑ l, if l = i then 0 else E (Z l) z :=
    Finset.sum_congr rfl fun k _ => by rw [Finset.sum_ite_eq' Finset.univ i]; simp
  rw [h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

end Pair

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem pairPot_period_left (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (x : Plane) (u : Fin 2 → ℤ) (η : Site σ) :
    pairPot v L m (Sum.inl (x + period L u)) η = pairPot v L m (Sum.inl x) η := by
  rcases η with y | s
  · rw [pairPot_inl, pairPot_inl, add_sub_right_comm, Unfold.torusNorm_add_period]
  · simp

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem pairPot_period_right (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (x : Plane) (u : Fin 2 → ℤ)
    (η : Site σ) : pairPot v L m η (Sum.inl (x + period L u)) = pairPot v L m η (Sum.inl x) := by
  rcases η with y | s
  · rw [pairPot_inl, pairPot_inl, ← Unfold.torusNorm_add_period L (y - x) (-u), Unfold.period_neg]
    congr 4
    abel
  · simp

/-- The factors that one path sees in the field of the others. -/
def IsPathWeight (L : ℝ) (j : ℕ) (e : (Fin j → Site σ) → ℝ≥0∞) : Prop :=
  ∃ (C : ℝ≥0∞) (φ : ℕ → Site σ → ℝ≥0∞), (∀ k, Measurable (φ k)) ∧ (∀ k ξ, φ k ξ ≤ 1) ∧
    (∀ k s, φ k (Sum.inr s) = 1) ∧ (∀ k, Periodic L fun x => φ k (Sum.inl x)) ∧
      ∀ ζ, e ζ = C * ∏ k : Fin j, φ (k + 1) (ζ k)

/-- The Boltzmann factor of all paths, with given starting points. -/
def pathBoltz (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n j : ℕ} (X : Fin n → Plane)
    (Z : Fin n → Fin j → Site σ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-pairSum (sitePair v L h m)
    fun i => (Fin.cons (Sum.inl (X i)) (Z i) : Fin (j + 1) → Site σ)))

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_pathBoltz {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) {n j : ℕ} :
    Measurable fun p : (Fin n → Plane) × (Fin n → Fin j → Site σ) => pathBoltz v L h m p.1 p.2 := by
  unfold pathBoltz
  have h1 : Measurable fun p : (Fin n → Plane) × (Fin n → Fin j → Site σ) => fun i =>
      (Fin.cons (Sum.inl (p.1 i)) (p.2 i) : Fin (j + 1) → Site σ) :=
    measurable_pi_iff.2 fun i => Unfold.measurable_cons
      (measurable_inl.comp ((measurable_pi_apply i).comp measurable_fst))
      ((measurable_pi_apply i).comp measurable_snd)
  exact (Real.measurable_exp.comp ((measurable_pairSum (measurable_sitePair hv L h m j)).comp
    h1).neg).ennreal_ofReal

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem isPathWeight_pathBoltz {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (m : ℕ) {n j : ℕ} (X : Fin n → Plane) (i : Fin n) (Z : Fin n → Fin j → Site σ) :
    IsPathWeight L j fun ζ => pathBoltz v L h m X (Function.update Z i ζ) := by
  -- the positions of all particles at the time `k + 1`
  let slice : Fin j → Fin n → Site σ := fun k l => Z l k
  let φ : ℕ → Site σ → ℝ≥0∞ := fun k z => if hk : k - 1 < j then
    ENNReal.ofReal (Real.exp (-(h * oneSum (pairPot v L m) i (slice ⟨k - 1, hk⟩) z))) else 1
  have hone0 : ∀ k z, 0 ≤ oneSum (pairPot v L m) i (slice k) z := fun k z =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact le_rfl
      · exact add_nonneg (pairPot_nonneg _ _ _ _ _) (pairPot_nonneg _ _ _ _ _))
  refine ⟨ENNReal.ofReal (Real.exp (-(h * pairSum (pairPot v L m)
      fun l => (Sum.inl (X l) : Site σ)))) *
    ∏ k, ENNReal.ofReal (Real.exp (-(h * restSum (pairPot v L m) i (slice k)))), φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [φ]
    split_ifs with hk
    · refine (Real.measurable_exp.comp (Measurable.neg (Measurable.const_mul ?_ _))).ennreal_ofReal
      unfold oneSum
      refine Measurable.const_mul (Finset.measurable_fun_sum _ fun l _ => ?_) _
      split_ifs
      · exact measurable_const
      · have hp := measurable_pairPot (σ := σ) hv L m
        exact (hp.comp measurable_prodMk_right).add (hp.comp measurable_prodMk_left)
    · exact measurable_const
  · intro k z
    simp only [φ]
    split_ifs with hk
    · exact ofReal_exp_neg_le_one (mul_nonneg hh (hone0 _ _))
    · exact le_rfl
  · intro k s
    simp only [φ]
    split_ifs with hk
    · simp [oneSum]
    · rfl
  · intro k u x
    simp only [φ, oneSum, pairPot_period_left, pairPot_period_right]
  · intro ζ
    beta_reduce
    unfold pathBoltz
    rw [pairSum_sitePair, Fin.sum_univ_succ]
    have h0 : (fun l => (Fin.cons (Sum.inl (X l)) (Function.update Z i ζ l) : Fin (j + 1) → Site σ) 0) =
        fun l => (Sum.inl (X l) : Site σ) := rfl
    have h1 : ∀ k : Fin j, (fun l => (Fin.cons (Sum.inl (X l)) (Function.update Z i ζ l) :
        Fin (j + 1) → Site σ) k.succ) = Function.update (slice k) i (ζ k) := by
      intro k
      funext l
      rw [Fin.cons_succ]
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl, slice]
    rw [h0]
    simp_rw [h1, pairSum_update]
    have h2 : ∀ k : Fin j, φ (k + 1) (ζ k) =
        ENNReal.ofReal (Real.exp (-(h * oneSum (pairPot v L m) i (slice k) (ζ k)))) := by
      intro k
      simp only [φ, Nat.add_sub_cancel, k.isLt, dite_true, Fin.eta]
    simp_rw [h2]
    rw [mul_assoc, ← Finset.prod_mul_distrib, mul_add, Finset.mul_sum, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_exp_neg_sum]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring

/-- **All tested particles.** -/
theorem lintegral_tested_le_symTr {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m n : ℕ) {j : ℕ} {G : σ → Plane → ℝ≥0∞} (hG : ∀ s, Measurable (G s))
    (hGp : ∀ s, Periodic L (G s)) {c : σ → ℝ≥0∞} (hc : ∀ s, c s ≤ 1)
    {K r r₀ : ℕ} (hr : 0 < r) (hrK : 4 * r + r₀ ≤ K) (hKj : K ≤ j)
    {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hB : ∀ i i' : ℕ, r ≤ i → i ≤ 2 * r → r ≤ i' → i' ≤ 2 * r → ∀ F : Plane → ℝ≥0∞, Measurable F →
      Periodic L F → ∀ q, ∫⁻ x', bridgeIntegral (1 / T / (j + 1)) (i * (1 / T / (j + 1)))
        (i' * (1 / T / (j + 1))) r₀ f q x' * F x' ≤
        (r : ℝ≥0∞) ^ 2 * ∑ s, G s q * (c s ^ (2 * K) * ∫⁻ x' in cell L, G s x' * F x')) :
    ∫⁻ w : Legs n j, legsWeight v L T m w * ∏ i, (1 + f fun k => w i ⟨2 * r + k, by omega⟩)
        ∂(Measure.pi fun _ => planeLegs L j) ≤
      (n.factorial : ℝ≥0∞) * symTr (Chessboard.rightProd j fun k => stepKer (siteM L σ)
        (isWeight_halfBoltz hv L (1 / T / (j + 1)) m n) (measurable_windowStep
          (L := L) (h := 1 / T / (j + 1)) hG c K k)) := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  set h := 1 / T / ((j : ℝ) + 1) with hhdef
  have hgw := measurable_windowStep (L := L) (h := h) hG c K
  have hfr0 : Measurable fun (w : Fin (j + 1) → Plane) (k : Fin (r₀ + 1)) =>
      w ⟨2 * r + k, by omega⟩ := measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hfr : Measurable fun w : Fin (j + 1) → Plane => 1 + f fun k => w ⟨2 * r + k, by omega⟩ :=
    (hf.comp hfr0).const_add 1
  have hliftm : Measurable (Function.uncurry fun w w' : Fin (j + 1) → Plane =>
      ∑' u, liftKernel L h u w w') := measurable_tsum_liftKernel L h j
  rw [symTr_steps_eq_part hv L h m n hgw j, part, ← mul_assoc, ENNReal.mul_inv_cancel
    (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _), one_mul]
  unfold legsWeight
  rw [← hhdef]
  -- one permutation at a time
  have hlm : ∀ π : Equiv.Perm (Fin n), Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      links (fun w w' => ∑' u, liftKernel L h u w w') π w *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) *
          ∏ i, (1 + f fun k => w i ⟨2 * r + k, by omega⟩) := fun π =>
    ((measurable_links hliftm π).mul (Real.measurable_exp.comp
      (measurable_pairSum (measurable_legEnergy hv L h m j)).neg).ennreal_ofReal).mul
        (Finset.measurable_fun_prod _ fun i _ => hfr.comp (measurable_pi_apply i))
  have hrm : ∀ π : Equiv.Perm (Fin n), Measurable fun w : Fin n → Fin (j + 1) → Site σ =>
      links (legProd (windowStep L h G c K)) π w *
        ENNReal.ofReal (Real.exp (-pairSum (sitePair v L h m) w)) := fun π =>
    (measurable_links (measurable_legProd hgw measurable_fst measurable_snd) π).mul
      (Real.measurable_exp.comp (measurable_pairSum (measurable_sitePair hv L h m j)).neg).ennreal_ofReal
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ fun π _ => hlm π, lintegral_finsetSum _ fun π _ => hrm π]
  refine Finset.sum_le_sum fun π _ => ?_
  -- the starting points first
  rw [Unfold.lintegral_family_planeLegs L (hlm π),
    Unfold.lintegral_pi_prod (Unfold.measurePreserving_cons fun _ : Fin (j + 1) => siteM L σ) (hrm π)]
  have hconsm : Measurable fun p : (Fin n → Site σ) × (Fin n → Fin j → Site σ) => fun i =>
      (Fin.cons (p.1 i) (p.2 i) : Fin (j + 1) → Site σ) :=
    measurable_pi_iff.2 fun i => Unfold.measurable_cons ((measurable_pi_apply i).comp measurable_fst)
      ((measurable_pi_apply i).comp measurable_snd)
  set Θ : (Fin n → Site σ) → ℝ≥0∞ := fun X => ∫⁻ Q : Fin n → Fin j → Site σ,
    links (legProd (windowStep L h G c K)) π (fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Site σ)) *
      ENNReal.ofReal (Real.exp (-pairSum (sitePair v L h m)
        fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Site σ)))
      ∂(Measure.pi fun _ => Measure.pi fun _ => siteM L σ) with hΘ
  have hΘm : Measurable Θ := ((hrm π).comp hconsm).lintegral_prod_right'
  have hstart : ∫⁻ X : Fin n → Plane, Θ (fun i => Sum.inl (X i))
        ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤
      ∫⁻ X, Θ X ∂(Measure.pi fun _ => siteM L σ) := by
    have h1 := lintegral_pi_mono_weight (μ₁ := (volume : Measure Plane).restrict (cell L))
      (μ₂ := siteM L σ) (q := Sum.inl) measurable_inl (𝓔 := fun _ => True) (n := n)
      (A := fun _ _ => 1) (B := fun _ _ => 1) (fun _ => measurable_const) (fun _ => measurable_const)
      (fun i e he _ => by
        simp only [one_mul]
        rw [lintegral_siteM L he]
        exact le_self_add) hΘm fun _ _ => trivial
    simpa using h1
  refine le_trans (lintegral_mono fun X => ?_) hstart
  -- the paths of the particles, one after the other
  have hA : ∀ i, Measurable fun Q : Fin j → Plane =>
      (∑' u, liftKernel L h u (Fin.cons (X i) Q : Fin (j + 1) → Plane) fun _ => X (π i)) *
        (1 + f fun k => (Fin.cons (X i) Q : Fin (j + 1) → Plane) ⟨2 * r + k, by omega⟩) := fun i =>
    (hliftm.comp (f := fun Q : Fin j → Plane => ((Fin.cons (X i) Q : Fin (j + 1) → Plane),
      fun _ : Fin (j + 1) => X (π i))) ((Unfold.measurable_cons measurable_const measurable_id).prodMk
        measurable_const)).mul (hfr.comp (Unfold.measurable_cons measurable_const measurable_id))
  have hB' : ∀ i, Measurable fun ζ : Fin j → Site σ => legProd (windowStep L h G c K)
      (Fin.cons (Sum.inl (X i)) ζ : Fin (j + 1) → Site σ) fun _ => Sum.inl (X (π i)) := fun i =>
    measurable_legProd hgw (Unfold.measurable_cons measurable_const measurable_id) measurable_const
  have hpaths := lintegral_pi_mono_weight (μ₁ := (volume : Measure (Fin j → Plane)))
    (μ₂ := Measure.pi fun _ : Fin j => siteM L σ) (q := fun Q k => Sum.inl (Q k)) (by fun_prop)
    (𝓔 := IsPathWeight L j) hA hB' (fun i e _ he => by
      obtain ⟨C, φ, hφ, hφ1, hφs, hφp, hφe⟩ := he
      have h1 := tested_le_mixing hL hh hG hGp hc hr hrK hKj hf hB hφ hφ1 hφs hφp (X i) (X (π i))
      have hm1 : Measurable fun Q : Fin j → Plane =>
          (∑' u, liftKernel L h u (Fin.cons (X i) Q : Fin (j + 1) → Plane) fun _ => X (π i)) *
          (1 + f fun k => (Fin.cons (X i) Q : Fin (j + 1) → Plane) ⟨2 * r + k, by omega⟩) *
            ∏ k : Fin j, φ (k + 1) (Sum.inl (Q k)) :=
        (hA i).mul (Finset.measurable_fun_prod _ fun k _ => (hφ _).comp
          (measurable_inl.comp (measurable_pi_apply k)))
      have hm2 : Measurable fun ζ : Fin j → Site σ => legProd (windowStep L h G c K)
          (Fin.cons (Sum.inl (X i)) ζ : Fin (j + 1) → Site σ) (fun _ => Sum.inl (X (π i))) *
            ∏ k : Fin j, φ (k + 1) (ζ k) :=
        (hB' i).mul (Finset.measurable_fun_prod _ fun k _ => (hφ _).comp (measurable_pi_apply k))
      simp_rw [hφe, mul_left_comm _ C]
      rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
      exact mul_le_mul_right h1 C)
    ((measurable_pathBoltz hv L h m).comp (measurable_prodMk_left (x := X)))
    (isPathWeight_pathBoltz hv L hh.le m X)
  refine Eq.trans_le (lintegral_congr fun Q => ?_) (hpaths.trans_eq (lintegral_congr fun ζ => ?_))
  · have h1 : pathBoltz v L h m X (fun i k => (Sum.inl (Q i k) : Site σ)) =
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane))) := by
      unfold pathBoltz
      have h2 : (fun i => (Fin.cons (Sum.inl (X i)) (fun k => Sum.inl (Q i k)) :
          Fin (j + 1) → Site σ)) = fun i => inlLeg (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane) := by
        funext i k
        unfold inlLeg
        refine Fin.cases ?_ (fun k => ?_) k <;> simp
      rw [h2]
      unfold pairSum
      simp_rw [sitePair_inlLeg]
    simp only [Function.comp_apply]
    rw [h1, Finset.prod_mul_distrib, mul_right_comm]
    congr 2
  · simp only [Function.comp_apply]
    unfold links pathBoltz
    congr 1

end BoseGas2D.Gas.RareArms
