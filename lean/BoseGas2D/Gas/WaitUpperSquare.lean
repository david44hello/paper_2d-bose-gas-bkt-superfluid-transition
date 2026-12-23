-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.Chessboard

/-!
# Completion of the square for one waiting state

A function on the torus and a number, the value in the waiting state, are mixed with a small amplitude
`a` on two sets `A` and `A'`. The square of the norm grows at most by a field of the order `a` on the two
sets and by a factor `1 + O(a)` for the state.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The indicator function of a set, with values in `[0,∞]`. -/
def ind (A : Set X) : X → ℝ≥0∞ := A.indicator 1

omit [MeasurableSpace X] in
theorem ind_sq (A : Set X) (x : X) : ind A x ^ 2 = ind A x := by
  by_cases hx : x ∈ A <;> simp [ind, hx]

omit [MeasurableSpace X] in
theorem ind_mul_self (A : Set X) (x : X) : ind A x * ind A x = ind A x := by
  rw [← sq, ind_sq]

theorem measurable_ind {A : Set X} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_one.indicator hA

theorem lintegral_ind {A : Set X} (hA : MeasurableSet A) : ∫⁻ x, ind A x ∂μ = μ A := by
  unfold ind
  rw [lintegral_indicator_one hA]

/-- The torus part. -/
theorem point_le {a i e e₀ χ χ₀ : ℝ≥0∞} (ha : a ≤ 1) (hi : i ^ 2 = i) (he : e ≤ e₀) :
    e * (χ + a * i * χ₀) ^ 2 ≤ e * ((1 + a * i) * χ ^ 2) + e₀ * χ₀ ^ 2 * (2 * a * i) := by
  have h1 : 2 * (χ * χ₀) ≤ χ ^ 2 + χ₀ ^ 2 := by simpa only [sq] using two_mul_le_sq_add_sq χ χ₀
  have h2 : a ^ 2 ≤ a := by
    calc a ^ 2 = a * a := sq a
      _ ≤ a * 1 := by gcongr
      _ = a := mul_one a
  calc e * (χ + a * i * χ₀) ^ 2
      = e * (χ ^ 2 + a * i * (2 * (χ * χ₀)) + a ^ 2 * i ^ 2 * χ₀ ^ 2) := by ring
    _ ≤ e * (χ ^ 2 + a * i * (χ ^ 2 + χ₀ ^ 2) + a * i * χ₀ ^ 2) := by rw [hi]; gcongr
    _ = e * ((1 + a * i) * χ ^ 2) + e * χ₀ ^ 2 * (2 * a * i) := by ring
    _ ≤ _ := by gcongr

/-- The Cauchy-Schwarz inequality on a set. -/
theorem sq_lintegral_ind_le {A : Set X} (hA : MeasurableSet A) {χ : X → ℝ≥0∞} (hχ : Measurable χ) :
    (∫⁻ x, ind A x * χ x ∂μ) ^ 2 ≤ μ A * ∫⁻ x, ind A x * χ x ^ 2 ∂μ := by
  have h := Chessboard.sq_lintegral_mul_le μ (measurable_ind hA) ((measurable_ind hA).mul hχ)
  simp only [Pi.mul_apply] at h
  calc (∫⁻ x, ind A x * χ x ∂μ) ^ 2 = (∫⁻ x, ind A x * (ind A x * χ x) ∂μ) ^ 2 := by
        congr 1
        exact lintegral_congr fun x => by rw [← mul_assoc, ind_mul_self]
    _ ≤ _ := h
    _ = _ := by
        simp_rw [ind_mul_self, lintegral_ind hA]
        congr 1
        refine lintegral_congr fun x => ?_
        calc ind A x * χ x * (ind A x * χ x) = ind A x * ind A x * χ x ^ 2 := by ring
          _ = _ := by rw [ind_mul_self]

/-- The state. -/
theorem state_le {A : Set X} (hA : MeasurableSet A) {a S : ℝ≥0∞} (haS : a * S ≤ 1) (hS : μ A ≤ S)
    {χ : X → ℝ≥0∞} (hχ : Measurable χ) (χ₀ : ℝ≥0∞) :
    (χ₀ + a * ∫⁻ x, ind A x * χ x ∂μ) ^ 2 ≤
      (1 + a * S) * χ₀ ^ 2 + 2 * a * ∫⁻ x, ind A x * χ x ^ 2 ∂μ := by
  set I := ∫⁻ x, ind A x * χ x ∂μ with hI
  set Q := ∫⁻ x, ind A x * χ x ^ 2 ∂μ with hQ
  have hm := measurable_ind hA
  have hmχ : Measurable fun x => ind A x * χ x := hm.mul hχ
  have h1 : 2 * (χ₀ * I) ≤ S * χ₀ ^ 2 + Q := by
    calc 2 * (χ₀ * I) = ∫⁻ x, 2 * χ₀ * (ind A x * χ x) ∂μ := by
          rw [lintegral_const_mul _ hmχ, mul_assoc]
      _ ≤ ∫⁻ x, (χ₀ ^ 2 * ind A x + ind A x * χ x ^ 2) ∂μ := by
          refine lintegral_mono fun x => ?_
          calc 2 * χ₀ * (ind A x * χ x) = ind A x * (2 * (χ₀ * χ x)) := by ring
            _ ≤ ind A x * (χ₀ * χ₀ + χ x * χ x) := by gcongr; exact two_mul_le_sq_add_sq _ _
            _ = _ := by ring
      _ = χ₀ ^ 2 * μ A + Q := by
          rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm, lintegral_ind hA]
      _ ≤ χ₀ ^ 2 * S + Q := by gcongr
      _ = _ := by ring
  have h2 : I ^ 2 ≤ S * Q := (sq_lintegral_ind_le hA hχ).trans (by gcongr)
  calc (χ₀ + a * I) ^ 2 = χ₀ ^ 2 + a * (2 * (χ₀ * I)) + a * a * I ^ 2 := by ring
    _ ≤ χ₀ ^ 2 + a * (S * χ₀ ^ 2 + Q) + a * a * (S * Q) := by gcongr
    _ = χ₀ ^ 2 + a * (S * χ₀ ^ 2 + Q) + a * S * (a * Q) := by ring
    _ ≤ χ₀ ^ 2 + a * (S * χ₀ ^ 2 + Q) + 1 * (a * Q) := by gcongr
    _ = _ := by ring

/-- **Completion of the square.** -/
theorem square_le {A A' : Set X} (hA : MeasurableSet A) (hA' : MeasurableSet A') {a S : ℝ≥0∞}
    (ha : a ≤ 1) (haS : a * S ≤ 1) (hS : μ A ≤ S) (hS' : μ A' ≤ S) {ω : X → ℝ≥0∞} (hω : Measurable ω)
    (hω2 : ∀ x, 1 + a * ind A x + 4 * a * ind A' x ≤ ω x ^ 2) {b : ℝ≥0∞} (hb : 1 + 3 * a * S ≤ b ^ 2)
    {e : X → ℝ≥0∞} (he : Measurable e) {e₀ : ℝ≥0∞} (he1 : ∀ x, e x ≤ e₀) (he2 : ∀ x, e₀ ≤ 2 * e x)
    {χ : X → ℝ≥0∞} (hχ : Measurable χ) (χ₀ : ℝ≥0∞) :
    (∫⁻ x, e x * (χ x + a * ind A x * χ₀) ^ 2 ∂μ) + e₀ * (χ₀ + a * ∫⁻ x, ind A' x * χ x ∂μ) ^ 2 ≤
      (∫⁻ x, e x * (ω x * χ x) ^ 2 ∂μ) + e₀ * (b * χ₀) ^ 2 := by
  have hm := measurable_ind hA
  have hm' := measurable_ind hA'
  have hmq : Measurable fun x => ind A' x * χ x ^ 2 := hm'.mul (hχ.pow_const 2)
  have hmf : Measurable fun x => e x * ((1 + a * ind A x) * χ x ^ 2) :=
    he.mul (((hm.const_mul a).const_add 1).mul (hχ.pow_const 2))
  have h1 : ∫⁻ x, e x * (χ x + a * ind A x * χ₀) ^ 2 ∂μ ≤
      (∫⁻ x, e x * ((1 + a * ind A x) * χ x ^ 2) ∂μ) + e₀ * χ₀ ^ 2 * (2 * a * S) := by
    refine (lintegral_mono fun x => point_le ha (ind_sq A x) (he1 x)).trans ?_
    rw [lintegral_add_left hmf,
      lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm, lintegral_ind hA]
    gcongr
  have h2 : e₀ * (2 * a * ∫⁻ x, ind A' x * χ x ^ 2 ∂μ) ≤
      ∫⁻ x, e x * (4 * a * ind A' x * χ x ^ 2) ∂μ := by
    rw [← mul_assoc, ← lintegral_const_mul _ hmq]
    refine lintegral_mono fun x => ?_
    calc e₀ * (2 * a) * (ind A' x * χ x ^ 2) ≤ 2 * e x * (2 * a) * (ind A' x * χ x ^ 2) := by
          gcongr; exact he2 x
      _ = _ := by ring
  calc (∫⁻ x, e x * (χ x + a * ind A x * χ₀) ^ 2 ∂μ) +
        e₀ * (χ₀ + a * ∫⁻ x, ind A' x * χ x ∂μ) ^ 2
      ≤ ((∫⁻ x, e x * ((1 + a * ind A x) * χ x ^ 2) ∂μ) + e₀ * χ₀ ^ 2 * (2 * a * S)) +
        e₀ * ((1 + a * S) * χ₀ ^ 2 + 2 * a * ∫⁻ x, ind A' x * χ x ^ 2 ∂μ) := by
        gcongr
        exact state_le hA' haS hS' hχ χ₀
    _ = ((∫⁻ x, e x * ((1 + a * ind A x) * χ x ^ 2) ∂μ) +
          e₀ * (2 * a * ∫⁻ x, ind A' x * χ x ^ 2 ∂μ)) + e₀ * ((1 + 3 * a * S) * χ₀ ^ 2) := by ring
    _ ≤ ((∫⁻ x, e x * ((1 + a * ind A x) * χ x ^ 2) ∂μ) +
          ∫⁻ x, e x * (4 * a * ind A' x * χ x ^ 2) ∂μ) + e₀ * (b ^ 2 * χ₀ ^ 2) := by gcongr
    _ = (∫⁻ x, e x * ((1 + a * ind A x + 4 * a * ind A' x) * χ x ^ 2) ∂μ) +
          e₀ * (b * χ₀) ^ 2 := by
        rw [← lintegral_add_left hmf,
          mul_pow]
        congr 1
        exact lintegral_congr fun x => by ring
    _ ≤ _ := by
        gcongr with x
        rw [mul_pow]
        gcongr
        exact hω2 x

end BoseGas2D.Gas.WaitUpper
