-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs

/-!
# The function `e(s) = exp(2πis)` and the integrals of `exp(r cos(2πs))`

Elementary facts about `eTurn`, and the mean `expMean r` of `exp(r Re e(s))` over the circle, which
is larger than one for `r > 0`.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar.TurnExp

lemma continuous_eTurn : Continuous eTurn :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma eTurn_add (s t : UnitAddCircle) : eTurn (s + t) = eTurn s * eTurn t := by
  simp [eTurn, AddCircle.toCircle_add]

lemma eTurn_neg (s : UnitAddCircle) : eTurn (-s) = (starRingEnd ℂ) (eTurn s) := by
  rw [eTurn, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, eTurn]

lemma eTurn_sub (s t : UnitAddCircle) : eTurn (s - t) = eTurn s * (starRingEnd ℂ) (eTurn t) := by
  rw [sub_eq_add_neg, eTurn_add, eTurn_neg]

lemma norm_eTurn (s : UnitAddCircle) : ‖eTurn s‖ = 1 := by simp [eTurn]

lemma eTurn_zero : eTurn 0 = 1 := by simp [eTurn]

lemma eTurn_coe (s : ℝ) :
    eTurn (s : UnitAddCircle) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
  rw [eTurn, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  simp

lemma re_eTurn_coe (s : ℝ) : (eTurn (s : UnitAddCircle)).re = Real.cos (2 * Real.pi * s) := by
  rw [eTurn_coe, Complex.exp_ofReal_mul_I_re]

lemma re_eTurn_neg (s : UnitAddCircle) : (eTurn (-s)).re = (eTurn s).re := by
  rw [eTurn_neg, Complex.conj_re]

lemma abs_re_eTurn_le (s : UnitAddCircle) : |(eTurn s).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_eTurn s).le

lemma continuous_re_eTurn : Continuous fun s => (eTurn s).re :=
  Complex.continuous_re.comp continuous_eTurn

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

lemma integrable_of_continuous {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    [SecondCountableTopologyEither X F] {μ : Measure X} [IsFiniteMeasure μ] {f : X → F}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma integral_re_eTurn : ∫ s : UnitAddCircle, (eTurn s).re = 0 := by
  have half : ∀ s : UnitAddCircle, (eTurn (s + ((1 / 2 : ℝ) : UnitAddCircle))).re = -(eTurn s).re := by
    intro s
    have : eTurn ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
      rw [eTurn_coe, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
    rw [eTurn_add, this]; simp
  have h := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
    (fun s => (eTurn s).re) ((1 / 2 : ℝ) : UnitAddCircle)
  simp only [half, integral_neg] at h
  linarith

/-- The mean of `exp(r Re e(s))` over the circle, a Bessel function. -/
def expMean (r : ℝ) : ℝ := ∫ s : UnitAddCircle, Real.exp (r * (eTurn s).re)

lemma continuous_expRe (r : ℝ) : Continuous fun s => Real.exp (r * (eTurn s).re) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_re_eTurn)

lemma expMean_pos (r : ℝ) : 0 < expMean r :=
  (continuous_expRe r).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (HasCompactSupport.of_compactSpace _) (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

lemma one_lt_expMean {r : ℝ} (hr : 0 < r) : 1 < expMean r := by
  have hc : Continuous fun s => Real.exp (r * (eTurn s).re) - (r * (eTurn s).re + 1) :=
    (continuous_expRe r).sub ((continuous_const.mul continuous_re_eTurn).add continuous_const)
  have h := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (μ := (volume : Measure UnitAddCircle)) (HasCompactSupport.of_compactSpace _)
    (fun s => sub_nonneg.2 (Real.add_one_le_exp _)) (by
      have := Real.add_one_lt_exp hr.ne'
      simp only [eTurn_zero, Complex.one_re, mul_one]
      linarith [this])
  have hi : Integrable (fun s : UnitAddCircle => r * (eTurn s).re) :=
    integrable_of_continuous (continuous_const.mul continuous_re_eTurn)
  rw [integral_sub (integrable_of_continuous (continuous_expRe r))
    (by exact hi.add (integrable_const _)), integral_add hi (integrable_const _),
    integral_const_mul, integral_re_eTurn] at h
  simp only [mul_zero, integral_const, probReal_univ, smul_eq_mul, mul_one, zero_add] at h
  unfold expMean; linarith

end BoseGas2D.Planar.TurnExp
