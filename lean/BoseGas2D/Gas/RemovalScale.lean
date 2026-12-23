-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs

/-!
# Scales for the removal of particles

The size of the temperature and of the energy scale at low density, and a fine grid of boxes with an area
of the order `1/ρ`.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas.Removal

theorem lt_log_inv {ρ c : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-c)) : c < Real.log (1 / ρ) := by
  have h1 := Real.log_lt_log hρ h
  rw [Real.log_exp] at h1
  rw [one_div, Real.log_inv]
  linarith

/-- At low density the temperature is far below the energy scale, and this one far below the density. -/
theorem low_facts {M ρ T : ℝ} (hM : 1 ≤ M) (hρ : 0 < ρ) (h : ρ < Real.exp (-Real.exp M))
    (hT : IsLow ρ T) : 0 < energyScale ρ ∧ M * T ≤ energyScale ρ ∧ M * energyScale ρ ≤ ρ := by
  have h1 := lt_log_inv hρ h
  have h3 : 0 < Real.log (1 / ρ) := (Real.exp_pos M).trans h1
  have h2 : M ≤ Real.log (Real.log (1 / ρ)) := (Real.le_log_iff_exp_le h3).2 h1.le
  have h4 : M ≤ Real.log (1 / ρ) := by linarith [Real.add_one_le_exp M]
  have hM0 : 0 < M := by linarith
  unfold energyScale
  refine ⟨by positivity, ?_, ?_⟩
  · calc M * T ≤ M * (ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ)))) := by
          gcongr; exact hT.2
      _ ≤ M * (ρ / (Real.log (1 / ρ) * M)) := by gcongr
      _ = _ := by field_simp
  · calc M * (ρ / Real.log (1 / ρ)) ≤ M * (ρ / M) := by gcongr
      _ = _ := by field_simp

theorem div_mul_log_ge {c a A B : ℝ} (hc : 0 < c) (ha : 1 < a) (hA : a ^ 2 ≤ A)
    (hB : Real.log a ≤ B) : c / (A * B) ≤ c / (a ^ 2 * Real.log a) := by
  have h1 : 0 < Real.log a := Real.log_pos ha
  have h2 : 0 < a := by linarith
  have h3 : 0 < A := (by positivity : 0 < a ^ 2).trans_le hA
  gcongr

theorem log_le_of_sq_le {a A : ℝ} (ha : 0 < a) (h : a ^ 2 ≤ A) : Real.log a ≤ Real.log A / 2 := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **The fine grid.** Every box is divided into `s²` boxes with an area of the order `1/(Hρ)`. -/
theorem exists_fine_grid {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 1 < a₀) {H : ℝ} (hH0 : 0 < H) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ a, 0 < a → 1 ≤ a ^ 2 * energyScale ρ →
      ∃ s : ℕ, 4 ≤ s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * a ^ 2 ∧ a₀ ≤ a / s ∧
        c * H * energyScale ρ ≤ c / ((a / s) ^ 2 * Real.log (a / s)) := by
  refine ⟨min (Real.exp (-(16 / H))) (1 / (4 * H * a₀ ^ 2)), by positivity,
    fun ρ hρ hρ1 a ha hau => ?_⟩
  have hl := lt_log_inv hρ (hρ1.trans_le (min_le_left _ _))
  have h1 := hρ1.trans_le (min_le_right _ _)
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := (by positivity : 0 < 16 / H).trans hl
  have hl16 : 16 < l * H := (div_lt_iff₀ hH0).1 hl
  have h2 : l ≤ a ^ 2 * ρ := by
    unfold energyScale at hau
    rw [← hldef, ← mul_div_assoc, le_div_iff₀ hl0] at hau
    linarith
  set x := √(H * ρ) * a with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ^ 2 = H * ρ * a ^ 2 := by rw [hx, mul_pow, Real.sq_sqrt (by positivity)]
  have hx4 : 4 ≤ x := by
    refine abs_le_of_sq_le_sq' ?_ hx0.le |>.2
    rw [hx2]
    have := mul_le_mul_of_nonneg_right h2 hH0.le
    linarith
  have hs1 := Nat.le_ceil x
  have hs2 := Nat.ceil_lt_add_one hx0.le
  set s := ⌈x⌉₊
  have hs0 : (0 : ℝ) < s := by linarith
  have hs3 : (s : ℝ) ^ 2 ≤ 4 * H * ρ * a ^ 2 := by
    calc (s : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by gcongr; linarith
      _ = _ := by rw [mul_pow, hx2]; ring
  have hlow : a₀ ≤ a / s := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc a₀ ^ 2 * s ^ 2 ≤ a₀ ^ 2 * (4 * H * ρ * a ^ 2) := by gcongr
      _ = (ρ * (4 * H * a₀ ^ 2)) * a ^ 2 := by ring
      _ ≤ 1 * a ^ 2 := by
        gcongr
        exact ((lt_div_iff₀ (by positivity)).1 h1).le
      _ = _ := one_mul _
  have hup : (a / s) ^ 2 ≤ 1 / (H * ρ) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc a ^ 2 * (H * ρ) = x ^ 2 := by rw [hx2]; ring
      _ ≤ _ := by gcongr
  have hlog : Real.log (a / s) ≤ l := by
    have h3 := log_le_of_sq_le (by positivity) hup
    have h4 : (1 : ℝ) / (H * ρ) = H⁻¹ * (1 / ρ) := by field_simp
    rw [h4, Real.log_mul (by positivity) (by positivity), ← hldef] at h3
    have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 hH0)
    have h6 : H⁻¹ ≤ 16 / H := by
      rw [inv_eq_one_div]
      gcongr
      norm_num
    linarith
  refine ⟨s, by exact_mod_cast hx4.trans hs1, hs3, hlow, ?_⟩
  refine le_trans (le_of_eq ?_) (div_mul_log_ge hc (ha₀.trans_le hlow) hup hlog)
  unfold energyScale
  rw [← hldef]
  field_simp

end BoseGas2D.Gas.Removal
