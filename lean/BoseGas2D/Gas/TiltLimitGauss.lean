-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldHeat
public import BoseGas2D.Gas.SausageHeat

/-!
# Gaussian increments of a double step

The heat kernel at the time `h` is the law of `√h w`, where `w` has the density `heat 1`. All moments
of `w` are finite. A linear functional has the second moment `2 |ℓ|²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

open Unfold

/-- The law with the density `heat 1`. -/
def gauss : Measure Plane := Sausage.heatLaw 1

instance : IsProbabilityMeasure gauss := Sausage.isProbabilityMeasure_heatLaw one_pos

theorem lintegral_gauss {Φ : Plane → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ w, Φ w ∂gauss = ∫⁻ w, ENNReal.ofReal (heat 1 w) * Φ w := by
  unfold gauss Sausage.heatLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΦ]
  rfl

theorem integral_gauss_eq (φ : Plane → ℝ) : ∫ w, φ w ∂gauss = ∫ w, heat 1 w * φ w := by
  unfold gauss Sausage.heatLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (heat_nonneg one_pos w)]

/-! ### Scaling -/

theorem heat_scale {h : ℝ} (hh : 0 < h) (w : Plane) : heat 1 w = h * heat h (√h • w) := by
  have h1 : -(√h * ‖w‖) ^ 2 / (4 * h) = -‖w‖ ^ 2 / (4 * 1) := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    field_simp
  unfold heat
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h), h1]
  field_simp

/-- Integrals with the heat kernel in terms of the standard increment. -/
theorem lintegral_heat_scale {h : ℝ} (hh : 0 < h) (x : Plane) {Φ : Plane → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ y, ENNReal.ofReal (heat h (y - x)) * Φ y =
      ∫⁻ w, Φ (x + √h • w) ∂gauss := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 : Measurable fun y => ENNReal.ofReal (heat h y) * Φ (x + y) :=
    Measurable.mul (by fun_prop) (hΦ.comp (by fun_prop))
  have h2 := Measure.map_addHaar_smul (volume : Measure Plane) hs.ne'
  have h3 : ∫⁻ w : Plane, ENNReal.ofReal (heat h (√h • w)) * Φ (x + √h • w) =
      ENNReal.ofReal h⁻¹ * ∫⁻ y, ENNReal.ofReal (heat h y) * Φ (x + y) := by
    have h4 := lintegral_map (μ := (volume : Measure Plane)) (g := fun w => √h • w) h1 (by fun_prop)
    rw [← h4, h2, lintegral_smul_measure, smul_eq_mul]
    congr 2
    rw [finrank_euclideanSpace, Fintype.card_fin, Real.sq_sqrt hh.le, abs_of_pos (by positivity)]
  have h6 : Measurable fun w : Plane => Φ (x + √h • w) := hΦ.comp (by fun_prop)
  rw [lintegral_gauss h6]
  have h5 : ∀ w : Plane, ENNReal.ofReal (heat 1 w) * Φ (x + √h • w) =
      ENNReal.ofReal h * (ENNReal.ofReal (heat h (√h • w)) * Φ (x + √h • w)) := fun w => by
    rw [heat_scale hh, ENNReal.ofReal_mul hh.le, mul_assoc]
  simp_rw [h5]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h3, ← mul_assoc, ← ENNReal.ofReal_mul hh.le,
    mul_inv_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul,
    ← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (heat h (y - x)) * Φ y) x]
  simp_rw [add_sub_cancel_left]

/-! ### Moments -/

/-- The exponential moment of the length. -/
def gaussL : ℝ := ∫ w, Real.exp ‖w‖ ∂gauss

theorem integrable_exp_norm : Integrable (fun w : Plane => Real.exp ‖w‖) gauss := by
  unfold gauss Sausage.heatLaw
  rw [integrable_withDensity_iff (by fun_prop)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine ((integrable_heat (two_pos : (0 : ℝ) < 2)).const_mul (2 * Real.exp 2)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
  rw [ENNReal.toReal_ofReal (heat_nonneg one_pos w), Real.norm_of_nonneg
    (mul_nonneg (Real.exp_pos _).le (heat_nonneg one_pos w))]
  unfold heat
  have h1 : Real.exp ‖w‖ * Real.exp (-‖w‖ ^ 2 / (4 * 1)) ≤
      Real.exp 2 * Real.exp (-‖w‖ ^ 2 / (4 * 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg (‖w‖ - 4)]
  have hpi := Real.pi_pos
  calc _ = (4 * Real.pi * 1)⁻¹ * (Real.exp ‖w‖ * Real.exp (-‖w‖ ^ 2 / (4 * 1))) := by ring
    _ ≤ (4 * Real.pi * 1)⁻¹ * (Real.exp 2 * Real.exp (-‖w‖ ^ 2 / (4 * 2))) := by gcongr
    _ = _ := by field_simp

theorem one_le_gaussL : 1 ≤ gaussL := by
  have h1 : ∫ _w : Plane, (1 : ℝ) ∂gauss = 1 := by simp
  rw [← h1]
  exact integral_mono (integrable_const _) integrable_exp_norm fun w =>
    Real.one_le_exp (norm_nonneg w)

theorem pow_four_le (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1 + p + q) ^ 4 ≤ 72 * (Real.exp p * Real.exp q) := by
  have h1 := Real.pow_div_factorial_le_exp (1 + p + q) (by positivity) 4
  rw [Real.exp_add, Real.exp_add, div_le_iff₀ (by positivity)] at h1
  have h2 := Real.exp_one_lt_three
  have h3 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h3] at h1
  have h4 : 0 < Real.exp p * Real.exp q := by positivity
  nlinarith

/-- Functions of polynomial growth. -/
theorem integrable_gauss_of_le {φ : Plane → ℝ} (hφ : Continuous φ) {c : ℝ}
    (hle : ∀ w, |φ w| ≤ c * (1 + ‖w‖) ^ 4) (hc : 0 ≤ c) : Integrable φ gauss := by
  refine (integrable_exp_norm.const_mul (c * 72)).mono' hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  have h1 := pow_four_le ‖w‖ 0 (norm_nonneg w) le_rfl
  rw [add_zero, Real.exp_zero, mul_one] at h1
  rw [Real.norm_eq_abs, mul_assoc]
  exact (hle w).trans (mul_le_mul_of_nonneg_left h1 hc)

theorem abs_integral_gauss_le {φ : Plane → ℝ} {c : ℝ}
    (hle : ∀ w, |φ w| ≤ c * (1 + ‖w‖) ^ 4) (hc : 0 ≤ c) :
    |∫ w, φ w ∂gauss| ≤ c * 72 * gaussL := by
  unfold gaussL
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := φ) (integrable_exp_norm.const_mul (c * 72))
    (Filter.Eventually.of_forall fun w => ?_)
  have h1 := pow_four_le ‖w‖ 0 (norm_nonneg w) le_rfl
  rw [add_zero, Real.exp_zero, mul_one] at h1
  rw [Real.norm_eq_abs, mul_assoc]
  exact (hle w).trans (mul_le_mul_of_nonneg_left h1 hc)

theorem integrable_exp_norm_prod :
    Integrable (fun p : Plane × Plane => Real.exp ‖p.1‖ * Real.exp ‖p.2‖) (gauss.prod gauss) :=
  integrable_exp_norm.mul_prod integrable_exp_norm

theorem integrable_gauss_prod_of_le {φ : Plane × Plane → ℝ} (hφ : Continuous φ) {c : ℝ}
    (hle : ∀ p, |φ p| ≤ c * (1 + ‖p.1‖ + ‖p.2‖) ^ 4) (hc : 0 ≤ c) :
    Integrable φ (gauss.prod gauss) := by
  refine (integrable_exp_norm_prod.const_mul (c * 72)).mono' hφ.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, mul_assoc]
  exact (hle p).trans (mul_le_mul_of_nonneg_left
    (pow_four_le _ _ (norm_nonneg _) (norm_nonneg _)) hc)

theorem abs_integral_gauss_prod_le {φ : Plane × Plane → ℝ} {c : ℝ}
    (hle : ∀ p, |φ p| ≤ c * (1 + ‖p.1‖ + ‖p.2‖) ^ 4) (hc : 0 ≤ c) :
    |∫ p, φ p ∂(gauss.prod gauss)| ≤ c * 72 * gaussL ^ 2 := by
  have h1 : ∫ p : Plane × Plane, Real.exp ‖p.1‖ * Real.exp ‖p.2‖ ∂(gauss.prod gauss) =
      gaussL ^ 2 := by
    rw [integral_prod_mul (fun w : Plane => Real.exp ‖w‖) fun w : Plane => Real.exp ‖w‖, sq]
    rfl
  rw [← h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := φ) (integrable_exp_norm_prod.const_mul (c * 72))
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, mul_assoc]
  exact (hle p).trans (mul_le_mul_of_nonneg_left
    (pow_four_le _ _ (norm_nonneg _) (norm_nonneg _)) hc)

/-! ### Linear and quadratic functions -/

theorem map_neg_gauss : gauss.map (fun w => -w) = gauss := by
  refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
  have h1 : Measurable fun w : Plane => Φ (-w) := hΦ.comp measurable_neg
  rw [lintegral_map hΦ measurable_neg, lintegral_gauss h1, lintegral_gauss hΦ,
    ← lintegral_neg_eq_self]
  simp_rw [heat_neg, neg_neg]

theorem measurePreserving_neg_gauss : MeasurePreserving (fun w : Plane => -w) gauss gauss :=
  ⟨measurable_neg, map_neg_gauss⟩

theorem integral_apply_gauss (ℓ : Plane →L[ℝ] ℝ) : ∫ w, ℓ w ∂gauss = 0 := by
  have h1 := measurePreserving_neg_gauss.integral_comp
    (MeasurableEquiv.neg Plane).measurableEmbedding (fun w => ℓ w)
  simp only [map_neg] at h1
  rw [integral_neg] at h1
  linarith

/-- The law of a linear functional. -/
theorem map_apply_gauss (ℓ : Plane →L[ℝ] ℝ) :
    gauss.map ℓ = ProbabilityTheory.gaussianReal 0 (2 * ‖ℓ‖ ^ 2).toNNReal := by
  have hm : Measurable ℓ := ℓ.continuous.measurable
  have : IsProbabilityMeasure (gauss.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun τ => ?_)
  rw [ProbabilityTheory.charFun_gaussianReal, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  set v : Plane := (InnerProductSpace.toDual ℝ Plane).symm ℓ with hv
  have h1 : ∀ w : Plane, ℓ w = inner ℝ v w := fun w =>
    (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
  have h2 : ‖v‖ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ _
  have h3 := Sausage.charFun_heatLaw one_pos (τ • v)
  rw [charFun_apply] at h3
  have h4 : ∀ w : Plane, (inner ℝ w (τ • v) : ℝ) = τ * ℓ w := fun w => by
    rw [inner_smul_right, h1, real_inner_comm]
  simp_rw [h4] at h3
  push_cast at h3
  change ∫ w, Complex.exp (τ * ℓ w * Complex.I) ∂gauss = _
  refine h3.trans ?_
  have h5 : ‖τ • v‖ ^ 2 = τ ^ 2 * ‖ℓ‖ ^ 2 := by
    rw [norm_smul, h2, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← Complex.ofReal_pow, h5, Real.coe_toNNReal _ (by positivity)]
  congr 1
  push_cast
  ring

/-- **The second moment.** -/
theorem integral_apply_sq_gauss (ℓ : Plane →L[ℝ] ℝ) : ∫ w, ℓ w ^ 2 ∂gauss = 2 * ‖ℓ‖ ^ 2 := by
  have hm : Measurable ℓ := ℓ.continuous.measurable
  have h1 := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0)
    (v := (2 * ‖ℓ‖ ^ 2).toNNReal)
  have h2 : ∫ y, y ∂ProbabilityTheory.gaussianReal 0 (2 * ‖ℓ‖ ^ 2).toNNReal = 0 :=
    ProbabilityTheory.integral_id_gaussianReal
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop), h2, ← map_apply_gauss,
    integral_map hm.aemeasurable (by fun_prop), Real.coe_toNNReal _ (by positivity)] at h1
  simpa using h1

end BoseGas2D.Gas.TiltLimit
