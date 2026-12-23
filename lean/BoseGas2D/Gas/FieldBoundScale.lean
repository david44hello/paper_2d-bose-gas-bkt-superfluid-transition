-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs

/-!
# Scales of the field bound

The choice of the grids: a fine grid of boxes with area of the order `1/ρ`, and a grid adapted to the
distance `ζ/√ρ`.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

theorem lt_log_inv {ρ c : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-c)) : c < Real.log (1 / ρ) := by
  have h1 := Real.log_lt_log hρ h
  rw [Real.log_exp] at h1
  rw [one_div, Real.log_inv]
  linarith

/-- The size of the temperature and of the energy scale. -/
theorem low_facts {ρ T : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-3)) (hT : IsLow ρ T) :
    0 < energyScale ρ ∧ T ≤ energyScale ρ ∧ energyScale ρ ≤ ρ := by
  have h1 := lt_log_inv hρ h
  have h2 : 1 ≤ Real.log (Real.log (1 / ρ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have h3 : 0 < Real.log (1 / ρ) := by linarith
  unfold energyScale
  refine ⟨by positivity, hT.2.trans ?_, div_le_self hρ.le (by linarith)⟩
  gcongr
  exact le_mul_of_one_le_right h3.le h2

theorem div_mul_log_ge {c a A B : ℝ} (hc : 0 < c) (ha : 1 < a) (hA : a ^ 2 ≤ A)
    (hB : Real.log a ≤ B) : c / (A * B) ≤ c / (a ^ 2 * Real.log a) := by
  have h1 : 0 < Real.log a := Real.log_pos ha
  have h2 : 0 < a := by linarith
  have h3 : 0 < A := (by positivity : 0 < a ^ 2).trans_le hA
  gcongr

/-- The distance `ζ/√ρ` is below the side of a box. -/
theorem pair_distance_lt {ρ ζ a : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-3)) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (ha : 0 < a) (hau : 1 ≤ a ^ 2 * energyScale ρ) : ζ / √ρ < a := by
  have hl := lt_log_inv hρ h
  have hl0 : 0 < Real.log (1 / ρ) := by linarith
  unfold energyScale at hau
  rw [← mul_div_assoc, le_div_iff₀ hl0] at hau
  have h1 : 0 < √ρ := Real.sqrt_pos.2 hρ
  rw [div_lt_iff₀ h1]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hρ.le]
  have h2 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ.le hζ1
  linarith

theorem log_le_of_sq_le {a A : ℝ} (ha : 0 < a) (h : a ^ 2 ≤ A) : Real.log a ≤ Real.log A / 2 := by
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

/-- **The fine grid.** Every box is divided into `s²` boxes with an area of the order `1/(Hρ)`. -/
theorem exists_fine_grid {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 1 < a₀) {H : ℝ} (hH : 1 ≤ H) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ a, 0 < a → 1 ≤ a ^ 2 * energyScale ρ →
      ∃ s : ℕ, 4 ≤ s ∧ (s : ℝ) ^ 2 ≤ 4 * H * ρ * a ^ 2 ∧ a₀ ≤ a / s ∧
        c * H * energyScale ρ ≤ c / ((a / s) ^ 2 * Real.log (a / s)) := by
  have hH0 : 0 < H := by linarith
  refine ⟨min (Real.exp (-16)) (1 / (4 * H * a₀ ^ 2)), by positivity, fun ρ hρ hρ1 a ha hau => ?_⟩
  have hl := lt_log_inv hρ (hρ1.trans_le (min_le_left _ _))
  have h1 := hρ1.trans_le (min_le_right _ _)
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := by linarith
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
    nlinarith [mul_pos hρ (pow_pos ha 2)]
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
    have h3 : (a / s) ^ 2 ≤ 1 / ρ := hup.trans (by
      gcongr
      exact le_mul_of_one_le_left hρ.le hH)
    linarith [log_le_of_sq_le (by positivity) h3]
  refine ⟨s, by exact_mod_cast hx4.trans hs1, hs3, hlow, ?_⟩
  refine le_trans (le_of_eq ?_) (div_mul_log_ge hc (ha₀.trans_le hlow) hup hlog)
  unfold energyScale
  rw [← hldef]
  field_simp

/-- **The grid for pairs** at the distance `r = ζ/√ρ`, with boxes of a side between `8r` and `16r`. -/
theorem exists_pair_grid {c a₀ : ℝ} (hc : 0 < c) (ha₀ : 1 < a₀) {ζ : ℝ} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ L, 0 < L → 1 ≤ L ^ 2 * energyScale ρ →
      ∃ k : ℕ, 4 ≤ k ∧ a₀ ≤ L / k ∧ ζ / √ρ < 1 / 2 * (L / k) ∧
        c / 256 * energyScale ρ / ζ ^ 2 ≤ c / ((L / k) ^ 2 * Real.log (L / k)) := by
  refine ⟨min (Real.exp (-1024)) (64 * ζ ^ 2 / a₀ ^ 2), by positivity,
    fun ρ hρ hρ1 L hL hLu => ?_⟩
  have hl := lt_log_inv hρ (hρ1.trans_le (min_le_left _ _))
  have h1 := hρ1.trans_le (min_le_right _ _)
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := by linarith
  have h2 : l ≤ L ^ 2 * ρ := by
    unfold energyScale at hLu
    rw [← hldef, ← mul_div_assoc, le_div_iff₀ hl0] at hLu
    linarith
  have hsq : √ρ ^ 2 = ρ := Real.sq_sqrt hρ.le
  have hsq0 : 0 < √ρ := Real.sqrt_pos.2 hρ
  set r := ζ / √ρ with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ^ 2 = ζ ^ 2 / ρ := by rw [hr, div_pow, hsq]
  set y := L / (8 * r) with hy
  have hy0 : 0 < y := by positivity
  have hy4 : 4 ≤ y := by
    rw [hy, le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ hL.le |>.2
    have h3 : (4 * (8 * r)) ^ 2 = 1024 * ζ ^ 2 / ρ := by rw [mul_pow, mul_pow, hr2]; ring
    rw [h3, div_le_iff₀ hρ]
    have h4 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ.le hζ1
    linarith
  have hk1 := Nat.floor_le hy0.le
  have hk2 := Nat.lt_floor_add_one y
  have hk4 : 4 ≤ ⌊y⌋₊ := Nat.le_floor hy4
  set k := ⌊y⌋₊
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hyL : L = y * (8 * r) := by rw [hy]; field_simp
  have hlow : 8 * r ≤ L / k := by
    rw [le_div_iff₀ hk0, hyL]
    calc _ ≤ 8 * r * y := by gcongr
      _ = _ := by ring
  have hup : L / k ≤ 16 * r := by
    rw [div_le_iff₀ hk0, hyL]
    calc y * (8 * r) ≤ (2 * k) * (8 * r) := by gcongr; linarith
      _ = _ := by ring
  have ha : a₀ ≤ L / k := by
    refine le_trans (abs_le_of_sq_le_sq' ?_ (by positivity) |>.2) hlow
    rw [mul_pow, hr2, ← mul_div_assoc, le_div_iff₀ hρ, mul_comm]
    have h3 := (lt_div_iff₀ (by positivity : (0 : ℝ) < a₀ ^ 2)).1 h1
    norm_num
    linarith
  have hup2 : (L / k) ^ 2 ≤ 256 * ζ ^ 2 / ρ := by
    calc _ ≤ (16 * r) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, hr2]; ring
  have hlog : Real.log (L / k) ≤ l := by
    have h3 : (L / k) ^ 2 ≤ 256 * (1 / ρ) := by
      refine hup2.trans ?_
      rw [mul_one_div]
      gcongr
      nlinarith
    have h4 := log_le_of_sq_le (by positivity) h3
    rw [Real.log_mul (by norm_num) (by positivity), ← hldef] at h4
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 256)
    linarith
  refine ⟨k, hk4, ha, by linarith, ?_⟩
  refine le_trans (le_of_eq ?_) (div_mul_log_ge hc (ha₀.trans_le ha) hup2 hlog)
  unfold energyScale
  rw [← hldef]
  field_simp

end BoseGas2D.Gas.FieldBound
