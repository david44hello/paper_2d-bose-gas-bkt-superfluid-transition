-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# The Gaussian law with density `heat s`

The density `heat s` has total mass one, the laws form a semigroup under convolution, and a disk
around the origin has mass at least of the order `1 / (1 + s)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace BoseGas2D.Gas.Sausage

/-- The law with density `heat s` in the plane. -/
def heatLaw (s : ℝ) : Measure Plane := volume.withDensity fun z => ENNReal.ofReal (heat s z)

theorem heat_pos {s : ℝ} (hs : 0 < s) (z : Plane) : 0 < heat s z := by
  unfold heat; positivity

theorem continuous_heat (s : ℝ) : Continuous (heat s) := by
  unfold heat; fun_prop

theorem measurable_ofReal_heat (s : ℝ) : Measurable fun z => ENNReal.ofReal (heat s z) :=
  (continuous_heat s).measurable.ennreal_ofReal

theorem integral_heat {s : ℝ} (hs : 0 < s) : ∫ z, heat s z = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Plane) (b := (4 * s)⁻¹)
    (by positivity)
  have h' : ∀ z : Plane, heat s z = (4 * Real.pi * s)⁻¹ * Real.exp (-(4 * s)⁻¹ * ‖z‖ ^ 2) := by
    intro z
    rw [heat]; congr 2; ring
  simp only [h']
  rw [integral_const_mul, h]
  have : (Module.finrank ℝ Plane / 2 : ℝ) = 1 := by simp
  rw [this, Real.rpow_one]
  field_simp

theorem integrable_heat {s : ℝ} (hs : 0 < s) : Integrable (heat s) := by
  by_contra h
  have := integral_heat hs
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem isProbabilityMeasure_heatLaw {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (heatLaw s) := by
  refine ⟨?_⟩
  rw [heatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_heat hs)
      (Filter.Eventually.of_forall fun z => (heat_pos hs z).le), integral_heat hs,
    ENNReal.ofReal_one]

theorem charFun_heatLaw {s : ℝ} (hs : 0 < s) (t : Plane) :
    charFun (heatLaw s) t = Complex.exp (-(s * ‖t‖ ^ 2 : ℝ)) := by
  have hb : 0 < (((4 * s)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Plane) hb Complex.I t
  rw [charFun_apply, heatLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_ofReal_heat s) (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have h' : ∀ z : Plane, (ENNReal.ofReal (heat s z)).toReal • Complex.exp (⟪z, t⟫ * Complex.I) =
      ((4 * Real.pi * s)⁻¹ : ℝ) *
        Complex.exp (-((4 * s)⁻¹ : ℝ) * ‖z‖ ^ 2 + Complex.I * ⟪t, z⟫) := by
    intro z
    rw [ENNReal.toReal_ofReal (heat_pos hs z).le, Complex.real_smul, heat, Complex.ofReal_mul,
      mul_assoc, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm z t]
    congr 2
    push_cast
    ring
  simp only [h']
  rw [integral_const_mul, h]
  have h1 : (Module.finrank ℝ Plane / 2 : ℂ) = 1 := by simp
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h1, Complex.cpow_one, Complex.I_sq, ← mul_assoc]
  have h2 : (((4 * Real.pi * s)⁻¹ : ℝ) : ℂ) * (Real.pi / ((4 * s)⁻¹ : ℝ)) = 1 := by
    push_cast; field_simp
  rw [h2, one_mul]
  congr 1
  push_cast
  field_simp

/-- The semigroup property of the heat kernel. -/
theorem heatLaw_conv_heatLaw {s u : ℝ} (hs : 0 < s) (hu : 0 < u) :
    (heatLaw s).conv (heatLaw u) = heatLaw (s + u) := by
  have := isProbabilityMeasure_heatLaw hs
  have := isProbabilityMeasure_heatLaw hu
  have := isProbabilityMeasure_heatLaw (add_pos hs hu)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_heatLaw hs, charFun_heatLaw hu, charFun_heatLaw (add_pos hs hu),
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The constant in the lower bound for the mass of a disk. -/
def diskConst (R : ℝ) : ℝ := R ^ 2 / 4 * Real.exp (-(R ^ 2 / 4))

theorem diskConst_pos {R : ℝ} (hR : 0 < R) : 0 < diskConst R := by
  unfold diskConst; positivity

theorem diskConst_le_one (R : ℝ) : diskConst R ≤ 1 := by
  have h : R ^ 2 / 4 ≤ Real.exp (R ^ 2 / 4) := by linarith [Real.add_one_le_exp (R ^ 2 / 4)]
  calc diskConst R ≤ Real.exp (R ^ 2 / 4) * Real.exp (-(R ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The mass of a disk around the origin is at least of the order `1 / (1 + s)`. -/
theorem le_heatLaw_closedBall {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ENNReal.ofReal (diskConst R / (1 + s)) ≤ heatLaw s (Metric.closedBall 0 R) := by
  set m := min 1 s with hm
  have hm0 : 0 < m := lt_min one_pos hs
  have hm1 : m ≤ 1 := min_le_left _ _
  have hms : m ≤ s := min_le_right _ _
  set q := R * √m with hq
  have hq2 : q ^ 2 = R ^ 2 * m := by rw [hq, mul_pow, Real.sq_sqrt hm0.le]
  have hq0 : 0 ≤ q := by positivity
  have hqR : q ≤ R := by
    have : √m ≤ 1 := Real.sqrt_le_one.2 hm1
    nlinarith
  set D := (4 * Real.pi * s)⁻¹ * Real.exp (-(R ^ 2 / 4)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hlow : ∀ z ∈ Metric.closedBall (0 : Plane) q, D ≤ heat s z := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : ‖z‖ ^ 2 ≤ R ^ 2 * m := hq2 ▸ pow_le_pow_left₀ (norm_nonneg z) hz 2
    have h2 : R ^ 2 * m ≤ R ^ 2 * s := mul_le_mul_of_nonneg_left hms (sq_nonneg R)
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfrac : 1 / (1 + s) ≤ m / s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    rcases min_cases 1 s with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [← hm] at h <;> rw [h] <;> nlinarith
  calc ENNReal.ofReal (diskConst R / (1 + s))
      ≤ ENNReal.ofReal (D * (q ^ 2 * Real.pi)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : D * (q ^ 2 * Real.pi) = diskConst R * (m / s) := by
          rw [hq2, hD, diskConst]; field_simp
        rw [this, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hfrac (diskConst_pos hR).le
    _ = ENNReal.ofReal D * volume (Metric.closedBall (0 : Plane) q) := by
        rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul hD0,
          ENNReal.ofReal_mul (p := q ^ 2) (by positivity), ENNReal.ofReal_pow hq0]
    _ = ∫⁻ _ in Metric.closedBall (0 : Plane) q, ENNReal.ofReal D := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in Metric.closedBall (0 : Plane) q, ENNReal.ofReal (heat s z) :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun z hz =>
          ENNReal.ofReal_le_ofReal (hlow z hz)
    _ = heatLaw s (Metric.closedBall 0 q) :=
        (withDensity_apply _ Metric.isClosed_closedBall.measurableSet).symm
    _ ≤ heatLaw s (Metric.closedBall 0 R) := measure_mono (Metric.closedBall_subset_closedBall hqR)

/-- A sum of the lower bounds is at least of the order `log(1 + r τ) / τ`. -/
theorem log_div_le_sum {τ : ℝ} (hτ : 0 < τ) (r : ℕ) :
    Real.log (1 + r * τ) / τ ≤ ∑ j ∈ Finset.range r, 1 / (1 + j * τ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hp : 0 < 1 + r * τ := by positivity
    have hp' : 0 < 1 + (r + 1 : ℕ) * τ := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos hp' hp)
    rw [Real.log_div hp'.ne' hp.ne'] at h
    have h2 : (1 + (r + 1 : ℕ) * τ) / (1 + r * τ) - 1 = τ * (1 / (1 + r * τ)) := by
      push_cast; field_simp; ring
    rw [h2] at h
    have h3 : (Real.log (1 + (r + 1 : ℕ) * τ) - Real.log (1 + r * τ)) / τ ≤ 1 / (1 + r * τ) := by
      rw [div_le_iff₀ hτ]; linarith
    rw [sub_div] at h3
    linarith

end BoseGas2D.Gas.Sausage
