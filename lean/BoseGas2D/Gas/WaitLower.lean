-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitDefs
public import BoseGas2D.Gas.TiltPrice
import BoseGas2D.Gas.WaitLowerSum

/-!
# The one-particle density matrix and the gas with a waiting state

If the interaction of the open leg is dropped during a short time at its beginning and at its end, the
open leg becomes a leg that waits once.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Pointwise bound by the gas with a waiting state.** `t₀ = β/2^q`, `h = β/2^p`, `s = L/k`. The
amplitude `κ₂` may depend on the pair of boxes. -/
theorem exists_gridOpen_le_waitTrace : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n k q p : ℕ)
    [NeZero k] (κ₁ : ℝ) (κ₂ : (Fin 2 → ZMod k) → (Fin 2 → ZMod k) → ℝ) (E : ℝ), IsRepulsive v → 0 < L →
      0 < T → 3 ≤ q → q + 2 ≤ p → 1 / T / 2 ^ q ≤ L ^ 2 →
      0 < κ₁ → (∀ c c', 0 < κ₂ c c') → 0 ≤ E → ∀ x y : Plane,
        gridOpen v L T m (2 ^ p - 1) n x y ≤ ∑ c : Fin 2 → ZMod k, ∑ c' : Fin 2 → ZMod k,
          ENNReal.ofReal (C * Real.exp (4 * (1 / T / 2 ^ q) * E) /
              ((1 / T / 2 ^ q) ^ 3 * (1 / T) * κ₁ * κ₂ c c') *
            Real.exp (C * (L / k) ^ 2 / (1 / T / 2 ^ q)) *
            Real.exp (-((boxDist (boxOf L k x) c : ℝ) ^ 2 + (boxDist (boxOf L k y) c' : ℝ) ^ 2) *
              (L / k) ^ 2 / (C * (1 / T / 2 ^ q)))) *
          waitTrace v L (1 / T / 2 ^ p) (Real.exp (-(1 / T / 2 ^ p) * E))
            (boxAmplitude L k c' (1 / T / 2 ^ p * κ₁)) (boxAmplitude L k c (1 / T / 2 ^ p * κ₂ c c'))
            m (n + 1) (2 ^ p - 1) := by
  refine ⟨288, by norm_num, ?_⟩
  intro v L T m n k q p _ κ₁ κ₂ E hv hL hT hq hpq htL hκ₁ hκ₂ hE x y
  have hβ : 0 < 1 / T := one_div_pos.2 hT
  have hj : (((2 ^ p - 1 : ℕ) : ℝ) + 1) = 2 ^ p := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hjn : 2 ^ p - 1 + 1 = 2 ^ p := Nat.sub_add_cancel Nat.one_le_two_pow
  obtain ⟨r, rfl⟩ : ∃ r, p = q + r := ⟨p - q, by omega⟩
  set β := 1 / T with hβdef
  set h := β / 2 ^ (q + r) with hh
  have hh0 : 0 < h := by positivity
  have ht : ((2 ^ r : ℕ) : ℝ) * h = β / 2 ^ q := by
    rw [hh, pow_add]
    push_cast
    field_simp
  have hq8 : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have key := WaitLower.sum_open_le (n := n) (m := m) (h := h) (E := E) (a₀ := 2 ^ r)
    (j := 2 ^ (q + r) - 1) (K₁ := h * κ₁) (K₂ := fun c c' => h * κ₂ c c') hv.measurable hL hT hE
    (by rw [hj]) Nat.one_le_two_pow
    (by rw [hjn, pow_add]; exact Nat.mul_le_mul_right _ hq8) (by rw [ht]; exact htL)
    (mul_pos hh0 hκ₁) (fun c c' => mul_pos hh0 (hκ₂ c c')) x y
  rw [ht, hj] at key
  set t₀ := β / 2 ^ q with ht₀def
  have ht₀ : 0 < t₀ := by positivity
  set A : ℝ := ((2 ^ r : ℕ) : ℝ) * (2 ^ (q + r) / 2 * Real.exp (-(4 * t₀ * E))) with hA
  have hA0 : 0 < A := by positivity
  have hcancel : ∀ z : ℝ≥0∞, ENNReal.ofReal A⁻¹ * (ENNReal.ofReal A * z) = z := by
    intro z
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hA0.ne',
      ENNReal.ofReal_one, one_mul]
  rw [← hcancel (gridOpen v L T m (2 ^ (q + r) - 1) n x y)]
  refine (mul_le_mul_right key _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c' _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  have hσ : ∀ d : ℝ, 0 ≤ WaitLower.boxWeight (L / k) t₀ d := fun d => WaitLower.boxWeight_nonneg ht₀
  rw [WaitLower.coef, ← ENNReal.ofReal_mul (div_nonneg (hσ _) (mul_pos hh0 hκ₁).le),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set d : ℝ := (boxDist (boxOf L k x) c : ℝ)
  set d' : ℝ := (boxDist (boxOf L k y) c' : ℝ)
  set s := L / k
  have hκ := hκ₂ c c'
  -- the two time scales
  have hAh : A * (h * κ₁) * (h * κ₂ c c') =
      t₀ * β / 2 * κ₁ * κ₂ c c' * Real.exp (-(4 * t₀ * E)) := by
    have h1 : (2 : ℝ) ^ (q + r) * h = β := by rw [hh]; field_simp
    calc A * (h * κ₁) * (h * κ₂ c c') = (((2 ^ r : ℕ) : ℝ) * h) * ((2 : ℝ) ^ (q + r) * h) / 2 *
          κ₁ * κ₂ c c' * Real.exp (-(4 * t₀ * E)) := by rw [hA]; ring
      _ = _ := by rw [ht, h1]
  have hexp : Real.exp (-(4 * t₀ * E)) * Real.exp (4 * t₀ * E) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs0 : 0 ≤ s ^ 2 / t₀ := by positivity
  have hd0 : 0 ≤ (d ^ 2 + d' ^ 2) * s ^ 2 / t₀ := by positivity
  have hE1 : Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (s ^ 2 / (16 * t₀)) ≤
      Real.exp (288 * s ^ 2 / t₀) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : s ^ 2 / (16 * t₀) + s ^ 2 / (16 * t₀) = 1 / 8 * (s ^ 2 / t₀) := by field_simp; ring
    have h2 : 288 * s ^ 2 / t₀ = 288 * (s ^ 2 / t₀) := by ring
    rw [h1, h2]
    linarith
  have hE2 : Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀)) * Real.exp (-(d' ^ 2 * s ^ 2) / (32 * t₀)) ≤
      Real.exp (-(d ^ 2 + d' ^ 2) * s ^ 2 / (288 * t₀)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : -(d ^ 2 * s ^ 2) / (32 * t₀) + -(d' ^ 2 * s ^ 2) / (32 * t₀) =
        -(1 / 32) * ((d ^ 2 + d' ^ 2) * s ^ 2 / t₀) := by field_simp; ring
    have h2 : -(d ^ 2 + d' ^ 2) * s ^ 2 / (288 * t₀) =
        -(1 / 288) * ((d ^ 2 + d' ^ 2) * s ^ 2 / t₀) := by field_simp
    rw [h1, h2]
    linarith
  have hfront : A⁻¹ * (12 / t₀ / (h * κ₁) * (12 / t₀ / (h * κ₂ c c'))) =
      288 * Real.exp (4 * t₀ * E) / (t₀ ^ 3 * β * κ₁ * κ₂ c c') := by
    have h1 : A⁻¹ * (12 / t₀ / (h * κ₁) * (12 / t₀ / (h * κ₂ c c'))) =
        144 / t₀ ^ 2 / (A * (h * κ₁) * (h * κ₂ c c')) := by field_simp; norm_num
    rw [h1, hAh, div_eq_div_iff (by positivity) (by positivity)]
    calc 144 / t₀ ^ 2 * (t₀ ^ 3 * β * κ₁ * κ₂ c c') = 144 * (t₀ * β * κ₁ * κ₂ c c') := by
          field_simp
      _ = 144 * (t₀ * β * κ₁ * κ₂ c c') *
          (Real.exp (-(4 * t₀ * E)) * Real.exp (4 * t₀ * E)) := by rw [hexp, mul_one]
      _ = _ := by ring
  unfold WaitLower.boxWeight
  calc A⁻¹ * (12 / t₀ * Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (-(d' ^ 2 * s ^ 2) / (32 * t₀)) /
          (h * κ₁) * (12 / t₀ * Real.exp (s ^ 2 / (16 * t₀)) *
            Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀)) / (h * κ₂ c c')))
      = A⁻¹ * (12 / t₀ / (h * κ₁) * (12 / t₀ / (h * κ₂ c c'))) *
          (Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (s ^ 2 / (16 * t₀))) *
          (Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀)) * Real.exp (-(d' ^ 2 * s ^ 2) / (32 * t₀))) := by
        ring
    _ ≤ _ := by
        rw [hfront]
        gcongr

end BoseGas2D.Gas
