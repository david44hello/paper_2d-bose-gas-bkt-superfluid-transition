-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The cutoff of the logarithm

A smooth decreasing function of one variable that is constant below one, zero above `M`, and has a slope
between `-1` and `0`. Its value below one is at least `M - 3`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.TiltPrice

/-- The negative slope of the cutoff. -/
def slope (M r : ℝ) : ℝ := Real.smoothTransition (r - 1) * Real.smoothTransition (M - r)

/-- The cutoff of the logarithm. -/
def cutoff (M t : ℝ) : ℝ := ∫ r in t..M, slope M r

theorem contDiff_slope (M : ℝ) : ContDiff ℝ 2 (slope M) := by
  have h : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff (n := 2)
  exact (h.comp (contDiff_id.sub contDiff_const)).mul (h.comp (contDiff_const.sub contDiff_id))

theorem continuous_slope (M : ℝ) : Continuous (slope M) := (contDiff_slope M).continuous

theorem slope_nonneg (M r : ℝ) : 0 ≤ slope M r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem slope_le_one (M r : ℝ) : slope M r ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem slope_of_le_one {M r : ℝ} (h : r ≤ 1) : slope M r = 0 := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem slope_of_ge {M r : ℝ} (h : M ≤ r) : slope M r = 0 := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (by linarith : M - r ≤ 0), mul_zero]

theorem slope_eq_one {M r : ℝ} (h : 2 ≤ r) (h' : r ≤ M - 1) : slope M r = 1 := by
  rw [slope, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem intervalIntegrable_slope (M a b : ℝ) : IntervalIntegrable (slope M) volume a b :=
  (continuous_slope M).intervalIntegrable a b

theorem hasDerivAt_cutoff (M t : ℝ) : HasDerivAt (cutoff M) (-slope M t) t :=
  intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_slope M t M)
    (continuous_slope M).stronglyMeasurable.stronglyMeasurableAtFilter
    (continuous_slope M).continuousAt

theorem contDiff_cutoff (M : ℝ) : ContDiff ℝ 3 (cutoff M) := by
  have h : deriv (cutoff M) = fun t => -slope M t := funext fun t => (hasDerivAt_cutoff M t).deriv
  rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiff_succ_iff_deriv, h]
  refine ⟨fun t => (hasDerivAt_cutoff M t).differentiableAt, fun h => ?_, (contDiff_slope M).neg⟩
  exact absurd h (by decide)

/-- The cutoff vanishes above `M`. -/
theorem cutoff_of_ge {M t : ℝ} (h : M ≤ t) : cutoff M t = 0 := by
  rw [cutoff, intervalIntegral.integral_symm, intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro r hr
    rw [uIcc_of_le h] at hr
    exact slope_of_ge hr.1

/-- The cutoff is constant below one. -/
theorem cutoff_of_le_one {M t : ℝ} (h : t ≤ 1) : cutoff M t = cutoff M 1 := by
  rw [cutoff, cutoff, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_slope M t 1) (intervalIntegrable_slope M 1 M),
    intervalIntegral.integral_congr (g := fun _ => 0) (a := t)]
  · simp
  · intro r hr
    rw [uIcc_of_le h] at hr
    exact slope_of_le_one hr.2

theorem cutoff_nonneg (M t : ℝ) : 0 ≤ cutoff M t := by
  rcases le_total M t with h | h
  · rw [cutoff_of_ge h]
  · exact intervalIntegral.integral_nonneg h fun r _ => slope_nonneg M r

theorem cutoff_one_ge (M : ℝ) : M - 3 ≤ cutoff M 1 := by
  rcases le_total M 3 with h | h
  · linarith [cutoff_nonneg M 1]
  · have h1 : ∫ r in (2 : ℝ)..(M - 1), slope M r = M - 3 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 1)]
      · simp; ring
      · intro r hr
        rw [uIcc_of_le (by linarith)] at hr
        exact slope_eq_one hr.1 hr.2
    rw [← h1]
    exact intervalIntegral.integral_mono_interval (by norm_num) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun r => slope_nonneg M r) (intervalIntegrable_slope M 1 M)

end BoseGas2D.Gas.TiltPrice
