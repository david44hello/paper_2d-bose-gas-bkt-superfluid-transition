-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Peierls' inequality for bounded kernels on a finite measure space

A family of symmetric kernels for the times `t / 2 ^ j` is given, each the square of the next one. If
the quadratic form of the kernel at small times is at least the square norm minus the time times the
energy, then the form at the time `t` is at least the square norm times the exponential of the mean
energy. All functions are measurable and bounded, so that every integral exists.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace BoseGas2D.Gas.IdealRegion

/-- Measurable and bounded functions. -/
structure Bdd {S : Type*} [MeasurableSpace S] (f : S → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ C, ∀ x, |f x| ≤ C

namespace Bdd

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {f g : S → ℝ}

theorem exists_nonneg (hf : Bdd f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x * g x := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg
  obtain ⟨C', _, hC'⟩ := hg.exists_nonneg
  refine ⟨hf.meas.mul hg.meas, C * C', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) hC0

theorem add (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨C', hC'⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd fun x => f x - g x := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨C', hC'⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas, C + C', fun x => (abs_sub _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem const (c : ℝ) : Bdd fun _ : S => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem sq (hf : Bdd f) : Bdd fun x => f x ^ 2 := by simpa [pow_two] using hf.mul hf

theorem sum {α : Type*} (s : Finset α) {F : α → S → ℝ} (hF : ∀ a, Bdd (F a)) :
    Bdd fun x => ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a).add ih

theorem comp (hf : Bdd f) {r : T → S} (hr : Measurable r) : Bdd fun x => f (r x) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨hf.meas.comp hr, C, fun x => hC _⟩

theorem integrable (hf : Bdd f) (μ : Measure S) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable C (.of_forall hC)

/-- An integral over a parameter. -/
theorem integral {F : S → T → ℝ} (hF : Bdd (Function.uncurry F)) (μ : Measure T) [IsFiniteMeasure μ] :
    Bdd fun x => ∫ y, F x y ∂μ := by
  obtain ⟨C, hC⟩ := hF.bound
  refine ⟨(hF.meas.stronglyMeasurable.integral_prod_right (ν := μ)).measurable,
    C * μ.real Set.univ, fun x => ?_⟩
  exact norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => F x y) (C := C)
    (.of_forall fun y => hC (x, y))

theorem integral_sub_add {h : S → ℝ} (hf : Bdd f) (hg : Bdd g) (hh : Bdd h) (c : ℝ) (μ : Measure S)
    [IsFiniteMeasure μ] : ∫ x, (f x - c * g x + h x) ∂μ =
      ∫ x, f x ∂μ - c * ∫ x, g x ∂μ + ∫ x, h x ∂μ := by
  have h1 : Integrable (fun x => f x - c * g x) μ :=
    (hf.integrable μ).sub ((hg.integrable μ).const_mul c)
  rw [integral_add h1 (hh.integrable μ), integral_sub (hf.integrable μ)
    ((hg.integrable μ).const_mul c), integral_const_mul]

end Bdd

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]

/-- The integral operator with the kernel `K`. -/
def opK (μ : Measure S) (K : S → S → ℝ) (ξ : S → ℝ) (x : S) : ℝ := ∫ y, K x y * ξ y ∂μ

/-- The quadratic form of the kernel `K`. -/
def formK (μ : Measure S) (K : S → S → ℝ) (ξ : S → ℝ) : ℝ := ∫ x, ξ x * opK μ K ξ x ∂μ

theorem bdd_kernel_mul {K : S → S → ℝ} (hK : Bdd (Function.uncurry K)) {ξ : S → ℝ} (hξ : Bdd ξ) :
    Bdd (Function.uncurry fun x y => K x y * ξ y) :=
  hK.mul (hξ.comp measurable_snd)

theorem bdd_opK {K : S → S → ℝ} (hK : Bdd (Function.uncurry K)) {ξ : S → ℝ} (hξ : Bdd ξ) :
    Bdd (opK μ K ξ) := (bdd_kernel_mul hK hξ).integral μ

/-- The square norm of the operator is the form of the squared kernel. -/
theorem integral_opK_sq {K K₂ : S → S → ℝ} (hK : Bdd (Function.uncurry K))
    (hKK : ∀ x y, ∫ q, K q x * K q y ∂μ = K₂ x y) {ξ : S → ℝ} (hξ : Bdd ξ) :
    ∫ q, opK μ K ξ q ^ 2 ∂μ = formK μ K₂ ξ := by
  have hT : Bdd (opK μ K ξ) := bdd_opK hK hξ
  have h1 : ∀ x, ∫ q, K q x * opK μ K ξ q ∂μ = opK μ K₂ ξ x := by
    intro x
    unfold opK
    simp_rw [← integral_const_mul]
    have hb : Bdd (Function.uncurry fun q y => K q x * (K q y * ξ y)) :=
      (hK.comp (r := fun p : S × S => (p.1, x)) (by fun_prop)).mul (bdd_kernel_mul hK hξ)
    rw [integral_integral_swap (hb.integrable _)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only
    rw [← hKK, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun q => ?_)
    simp only
    ring
  have hb : Bdd (Function.uncurry fun q x => K q x * ξ x * opK μ K ξ q) :=
    (bdd_kernel_mul hK hξ).mul (hT.comp measurable_fst)
  calc ∫ q, opK μ K ξ q ^ 2 ∂μ = ∫ q, ∫ x, K q x * ξ x * opK μ K ξ q ∂μ ∂μ := by
        refine integral_congr_ae (.of_forall fun q => ?_)
        simp only
        rw [integral_mul_const, pow_two]
        rfl
    _ = ∫ x, ∫ q, K q x * ξ x * opK μ K ξ q ∂μ ∂μ := integral_integral_swap (hb.integrable _)
    _ = formK μ K₂ ξ := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only
        rw [← h1, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun q => ?_)
        simp only
        ring

theorem formK_nonneg {K K₂ : S → S → ℝ} (hK : Bdd (Function.uncurry K))
    (hKK : ∀ x y, ∫ q, K q x * K q y ∂μ = K₂ x y) {ξ : S → ℝ} (hξ : Bdd ξ) : 0 ≤ formK μ K₂ ξ := by
  rw [← integral_opK_sq hK hKK hξ]
  exact integral_nonneg fun q => sq_nonneg _

/-- The Cauchy-Schwarz inequality for one doubling of the time. -/
theorem formK_sq_le {K K₂ : S → S → ℝ} (hK : Bdd (Function.uncurry K))
    (hKK : ∀ x y, ∫ q, K q x * K q y ∂μ = K₂ x y) {ξ : S → ℝ} (hξ : Bdd ξ) :
    formK μ K ξ ^ 2 ≤ (∫ x, ξ x ^ 2 ∂μ) * formK μ K₂ ξ := by
  have hT : Bdd (opK μ K ξ) := bdd_opK hK hξ
  set N := ∫ x, ξ x ^ 2 ∂μ with hN
  set a := formK μ K ξ with ha
  have key : ∀ l : ℝ, 0 ≤ formK μ K₂ ξ - 2 * l * a + l ^ 2 * N := by
    intro l
    have h : ∫ q, (opK μ K ξ q - l * ξ q) ^ 2 ∂μ = formK μ K₂ ξ - 2 * l * a + l ^ 2 * N := by
      have e : ∀ q, (opK μ K ξ q - l * ξ q) ^ 2 =
          opK μ K ξ q ^ 2 - 2 * l * (ξ q * opK μ K ξ q) + l ^ 2 * ξ q ^ 2 := fun q => by ring
      simp_rw [e]
      rw [Bdd.integral_sub_add hT.sq (hξ.mul hT) ((Bdd.const (l ^ 2)).mul hξ.sq),
        integral_const_mul, integral_opK_sq hK hKK hξ]
      rfl
    rw [← h]
    exact integral_nonneg fun q => sq_nonneg _
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0] at key ⊢
    have h1 := key ((formK μ K₂ ξ + 1) / (2 * a))
    by_contra hcon
    have ha0 : a ≠ 0 := by rintro h; rw [h] at hcon; simp at hcon
    have h2 : 2 * ((formK μ K₂ ξ + 1) / (2 * a)) * a = formK μ K₂ ξ + 1 := by field_simp
    rw [h2] at h1
    linarith
  · have h1 := key (a / N)
    have h2 : formK μ K₂ ξ - 2 * (a / N) * a + (a / N) ^ 2 * N = formK μ K₂ ξ - a ^ 2 / N := by
      field_simp; ring
    rw [h2, sub_nonneg, div_le_iff₀ hpos] at h1
    linarith

/-- **Peierls' inequality** for a dyadic family of kernels. -/
theorem exp_energy_le_formK {K : ℕ → S → S → ℝ} (hK : ∀ j, Bdd (Function.uncurry (K j)))
    (hKK : ∀ j x y, ∫ q, K (j + 1) q x * K (j + 1) q y ∂μ = K j x y) {ξ : S → ℝ} (hξ : Bdd ξ)
    {t E : ℝ} (hE : ∀ j, (∫ x, ξ x ^ 2 ∂μ) - t / 2 ^ j * E ≤ formK μ (K j) ξ) :
    (∫ x, ξ x ^ 2 ∂μ) * Real.exp (-t * (E / ∫ x, ξ x ^ 2 ∂μ)) ≤ formK μ (K 0) ξ := by
  set N := ∫ x, ξ x ^ 2 ∂μ with hN
  have hf0 : ∀ j, 0 ≤ formK μ (K j) ξ := fun j => formK_nonneg (hK (j + 1)) (hKK j) hξ
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hf0 0
  set a : ℕ → ℝ := fun j => formK μ (K j) ξ / N with ha
  have ha0 : ∀ j, 0 ≤ a j := fun j => div_nonneg (hf0 j) hN0
  have hstep : ∀ j, a (j + 1) ^ 2 ≤ a j := by
    intro j
    have h := formK_sq_le (hK (j + 1)) (hKK j) hξ
    simp only [ha]
    rw [div_pow, div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  have hpow : ∀ j, a j ^ 2 ^ j ≤ a 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      refine le_trans ?_ ih
      rw [pow_succ, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (hstep j) _
  set x := t * (E / N) with hx
  have hlow : ∀ j, 1 + -x / ((2 ^ j : ℕ) : ℝ) ≤ a j := by
    intro j
    simp only [ha]
    rw [le_div_iff₀ hpos]
    refine le_trans (le_of_eq ?_) (hE j)
    rw [hx]
    push_cast
    field_simp
    ring
  have h2 : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hlim : Tendsto (fun j : ℕ => (1 + -x / ((2 ^ j : ℕ) : ℝ)) ^ (2 ^ j)) atTop
      (𝓝 (Real.exp (-x))) := (Real.tendsto_one_add_div_pow_exp (-x)).comp h2
  have hsmall : Tendsto (fun j : ℕ => 1 + -x / ((2 ^ j : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h2))
  have hev : ∀ᶠ j : ℕ in atTop, (1 + -x / ((2 ^ j : ℕ) : ℝ)) ^ (2 ^ j) ≤ a 0 := by
    filter_upwards [hsmall.eventually_const_lt (show (0 : ℝ) < 1 + 0 by norm_num)] with j hj
    exact (pow_le_pow_left₀ hj.le (hlow j) _).trans (hpow j)
  have h := le_of_tendsto hlim hev
  simp only [ha] at h
  rw [le_div_iff₀ hpos] at h
  have e : -t * (E / N) = -x := by rw [hx]; ring
  rw [e]
  linarith

/-- **Bessel's inequality.** -/
theorem sum_sq_integral_le {α : Type*} [Fintype α] {ξ : α → S → ℝ} (hξ : ∀ a, Bdd (ξ a))
    (hb : ∀ c : α → ℝ, ∫ x, (∑ a, c a * ξ a x) ^ 2 ∂μ ≤ ∑ a, c a ^ 2) {g : S → ℝ} (hg : Bdd g) :
    ∑ a, (∫ x, g x * ξ a x ∂μ) ^ 2 ≤ ∫ x, g x ^ 2 ∂μ := by
  set c : α → ℝ := fun a => ∫ x, g x * ξ a x ∂μ with hc
  have hs : Bdd fun x => ∑ a, c a * ξ a x := Bdd.sum _ fun a => (Bdd.const (c a)).mul (hξ a)
  have h1 : ∫ x, g x * ∑ a, c a * ξ a x ∂μ = ∑ a, c a ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun a _ => (hg.mul ((Bdd.const (c a)).mul (hξ a))).integrable μ]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : ∀ x, g x * (c a * ξ a x) = c a * (g x * ξ a x) := fun x => by ring
    simp_rw [e]
    rw [integral_const_mul, pow_two]
  have h2 : ∫ x, (g x - ∑ a, c a * ξ a x) ^ 2 ∂μ =
      ∫ x, g x ^ 2 ∂μ - 2 * ∑ a, c a ^ 2 + ∫ x, (∑ a, c a * ξ a x) ^ 2 ∂μ := by
    have e : ∀ x, (g x - ∑ a, c a * ξ a x) ^ 2 =
        g x ^ 2 - 2 * (g x * ∑ a, c a * ξ a x) + (∑ a, c a * ξ a x) ^ 2 := fun x => by ring
    simp_rw [e]
    rw [Bdd.integral_sub_add hg.sq (hg.mul hs) hs.sq, h1]
  have h3 : 0 ≤ ∫ x, (g x - ∑ a, c a * ξ a x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h4 := hb c
  linarith

end BoseGas2D.Gas.IdealRegion
