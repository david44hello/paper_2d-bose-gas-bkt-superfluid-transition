-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltLimitGauss
public import BoseGas2D.Gas.TiltLimitTaylor

/-!
# One double step with a tilt

The kernel `∫ p_h(y - x) p_h(z - y) exp(f(x) + f(z) - 2 f(y)) dy` in the plane is the heat kernel
at the time `2h` times a factor `midMean f h x z`. The mean of this factor over `z` is
`1 + 2h |∇f(x)|² + O(h^{3/2})`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

open Unfold

/-- The mean of the tilt over the middle point of a double step from `x` to `z`. -/
def midMean (f : Plane → ℝ) (h : ℝ) (x z : Plane) : ℝ :=
  ∫ w, Real.exp (f x + f z - 2 * f ((2⁻¹ : ℝ) • (x + z) + √(h / 2) • w)) ∂gauss

/-- A double step in the plane with the tilt `f`. -/
def planeStep (f : Plane → ℝ) (h : ℝ) (x z : Plane) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heat h (y - x)) * (ENNReal.ofReal (heat h (z - y)) *
    ENNReal.ofReal (Real.exp (f x + f z - 2 * f y)))

section Basic

variable {f : Plane → ℝ} {M h : ℝ}

theorem midMean_nonneg (f : Plane → ℝ) (h : ℝ) (x z : Plane) : 0 ≤ midMean f h x z :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem midMean_comm (f : Plane → ℝ) (h : ℝ) (x z : Plane) : midMean f h x z = midMean f h z x := by
  unfold midMean
  rw [add_comm x z, add_comm (f x)]

theorem integrable_mid (hf : IsSmooth f M) (h : ℝ) (x z : Plane) : Integrable (fun w : Plane =>
    Real.exp (f x + f z - 2 * f ((2⁻¹ : ℝ) • (x + z) + √(h / 2) • w))) gauss := by
  have hc := hf.contDiff.continuous
  refine Integrable.of_bound (by fun_prop) (Real.exp (4 * M)) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_tilt_le hf _ _ _))

theorem midMean_le (hf : IsSmooth f M) (h : ℝ) (x z : Plane) : midMean f h x z ≤ Real.exp (4 * M) := by
  have h1 : ∫ _w : Plane, Real.exp (4 * M) ∂gauss = Real.exp (4 * M) := by simp
  rw [← h1]
  exact integral_mono (integrable_mid hf h x z) (integrable_const _) fun w =>
    Real.exp_le_exp.2 ((le_abs_self _).trans (abs_tilt_le hf _ _ _))

theorem measurable_midMean (hf : IsSmooth f M) (h : ℝ) :
    Measurable (Function.uncurry (midMean f h)) := by
  have hc := hf.contDiff.continuous
  have h1 : Continuous fun p : (Plane × Plane) × Plane =>
      Real.exp (f p.1.1 + f p.1.2 - 2 * f ((2⁻¹ : ℝ) • (p.1.1 + p.1.2) + √(h / 2) • p.2)) := by
    fun_prop
  exact (h1.stronglyMeasurable.integral_prod_right (ν := gauss)).measurable

theorem planeStep_eq (hf : IsSmooth f M) (hh : 0 < h) (x z : Plane) :
    planeStep f h x z = ENNReal.ofReal (heat (2 * h) (z - x) * midMean f h x z) := by
  have hc := hf.contDiff.continuous
  have h1 : ∀ y, ENNReal.ofReal (heat h (y - x)) * (ENNReal.ofReal (heat h (z - y)) *
      ENNReal.ofReal (Real.exp (f x + f z - 2 * f y))) = ENNReal.ofReal (heat (2 * h) (z - x)) *
        (ENNReal.ofReal (heat (h / 2) (y - (2⁻¹ : ℝ) • (x + z))) *
          ENNReal.ofReal (Real.exp (f x + f z - 2 * f y))) := by
    intro y
    have h2 := heat_mul_heat hh hh x z y
    have h3 : h * h / (h + h) = h / 2 := by field_simp; ring
    have h4 : (h + h)⁻¹ • (h • x + h • z) = (2⁻¹ : ℝ) • (x + z) := by
      rw [← smul_add, smul_smul]
      congr 1
      field_simp
      ring
    rw [h3, h4, ← two_mul] at h2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (heat_nonneg hh _), h2,
      ENNReal.ofReal_mul (heat_nonneg (by positivity) _), mul_assoc]
  unfold planeStep
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_heat_scale (half_pos hh) _ (by fun_prop),
    ENNReal.ofReal_mul (heat_nonneg (by positivity) _), midMean,
    ofReal_integral_eq_lintegral_ofReal (integrable_mid hf h x z)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]

theorem one_le_tiltC (hf : IsSmooth f M) : 1 ≤ tiltC M := by
  have h1 := hf.one_le
  have h2 : 1 ≤ M ^ 3 := one_le_pow₀ h1
  have h3 : 1 ≤ Real.exp (4 * M) := Real.one_le_exp (by linarith)
  unfold tiltC
  nlinarith [mul_le_mul h2 h3 zero_le_one (by linarith : (0 : ℝ) ≤ M ^ 3)]

theorem integral_norm_sq_le : ∫ w : Plane, ‖w‖ ^ 2 ∂gauss ≤ 72 * gaussL := by
  have h1 := abs_integral_gauss_le (φ := fun w => ‖w‖ ^ 2) (c := 1) (fun w => ?_) zero_le_one
  · rw [one_mul] at h1
    exact (le_abs_self _).trans h1
  · have hw := norm_nonneg w
    rw [abs_of_nonneg (by positivity), one_mul]
    calc ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by gcongr; linarith
      _ ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem integrable_norm_sq : Integrable (fun w : Plane => ‖w‖ ^ 2) gauss := by
  refine integrable_gauss_of_le (by fun_prop) (c := 1) (fun w => ?_) zero_le_one
  have hw := norm_nonneg w
  rw [abs_of_nonneg (by positivity), one_mul]
  calc ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by gcongr; linarith
    _ ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem integrable_apply (ℓ : Plane →L[ℝ] ℝ) : Integrable (fun w => ℓ w) gauss := by
  refine integrable_gauss_of_le (by fun_prop) (c := ‖ℓ‖) (fun w => ?_) (norm_nonneg _)
  have hw := norm_nonneg w
  refine (ℓ.le_opNorm w).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ‖w‖ ≤ (1 + ‖w‖) ^ 1 := by rw [pow_one]; linarith
    _ ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- **The factor of a double step is close to one.** -/
theorem abs_midMean_sub_one_le (hf : IsSmooth f M) (hh : 0 < h) (x z : Plane) :
    |midMean f h x z - 1| ≤ tiltC M * (‖z - x‖ ^ 2 + 36 * gaussL * h) := by
  set m := (2⁻¹ : ℝ) • (x + z) with hm
  set s := √(h / 2) with hs
  have hs2 : s ^ 2 = h / 2 := Real.sq_sqrt (by positivity)
  have hC := one_le_tiltC hf
  have h1 := integrable_mid hf h x z
  have h2 := (integrable_apply (fderiv ℝ f m)).const_mul (2 * s)
  have h3 : midMean f h x z - 1 = ∫ w, (Real.exp (f x + f z - 2 * f (m + s • w)) - 1 +
      2 * s * fderiv ℝ f m w) ∂gauss := by
    have h1' : Integrable (fun w : Plane =>
        Real.exp (f x + f z - 2 * f (m + s • w)) - 1) gauss := h1.sub (integrable_const 1)
    rw [integral_add h1' h2, integral_sub h1 (integrable_const 1), integral_const_mul,
      integral_apply_gauss]
    simp [midMean, hm, hs]
  have h4 : Integrable (fun w : Plane => tiltC M * (‖z - x‖ ^ 2 + s ^ 2 * ‖w‖ ^ 2)) gauss :=
    ((integrable_const _).add (integrable_norm_sq.const_mul _)).const_mul _
  rw [h3]
  refine (norm_integral_le_of_norm_le (f := fun w =>
    Real.exp (f x + f z - 2 * f (m + s • w)) - 1 + 2 * s * fderiv ℝ f m w) h4
      (Filter.Eventually.of_forall fun w => abs_exp_middle_sub_le hf x z w s)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_norm_sq.const_mul _),
    integral_const_mul, hs2]
  have h5 := integral_norm_sq_le
  have h6 : h / 2 * ∫ w : Plane, ‖w‖ ^ 2 ∂gauss ≤ h / 2 * (72 * gaussL) := by gcongr
  simp only [integral_const, probReal_univ, one_smul]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  linarith

end Basic

/-! ### The mean over the end point -/

/-- Integrals with the heat kernel in terms of the standard increment. -/
theorem integral_heat_scale {h : ℝ} (hh : 0 < h) (x : Plane) {φ : Plane → ℝ} (hφ : Measurable φ) :
    ∫ y, heat h (y - x) * φ y = ∫ w, φ (x + √h • w) ∂gauss := by
  have hm : Measurable fun w : Plane => x + √h • w := by fun_prop
  have h1 : gauss.map (fun w => x + √h • w) =
      volume.withDensity fun y => ENNReal.ofReal (heat h (y - x)) := by
    refine Measure.ext_of_lintegral _ fun Φ hΦ => ?_
    rw [lintegral_map hΦ hm, ← lintegral_heat_scale hh x hΦ,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hΦ]
    rfl
  rw [← integral_map hm.aemeasurable hφ.aestronglyMeasurable, h1,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (heat_nonneg hh _)]

section Mean

variable {f : Plane → ℝ} {M h : ℝ}

theorem integrable_double (hf : IsSmooth f M) (s : ℝ) (x : Plane) :
    Integrable (fun p : Plane × Plane => Real.exp (f x + f (x + s • (p.1 + p.2)) -
      2 * f (x + s • p.1))) (gauss.prod gauss) := by
  have hc := hf.contDiff.continuous
  refine Integrable.of_bound (by fun_prop) (Real.exp (4 * M)) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_tilt_le hf _ _ _))

theorem lintegral_planeStep (hf : IsSmooth f M) (hh : 0 < h) (x : Plane) :
    ∫⁻ z, planeStep f h x z = ENNReal.ofReal (∫ p : Plane × Plane,
      Real.exp (f x + f (x + √h • (p.1 + p.2)) - 2 * f (x + √h • p.1)) ∂(gauss.prod gauss)) := by
  have hc := hf.contDiff.continuous
  unfold planeStep
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h1 : ∀ y : Plane, ∫⁻ z, ENNReal.ofReal (heat h (y - x)) * (ENNReal.ofReal (heat h (z - y)) *
      ENNReal.ofReal (Real.exp (f x + f z - 2 * f y))) = ENNReal.ofReal (heat h (y - x)) *
        ∫⁻ w', ENNReal.ofReal (Real.exp (f x + f (y + √h • w') - 2 * f y)) ∂gauss := fun y => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_heat_scale hh y (by fun_prop)]
  have h2 : Continuous fun p : Plane × Plane => f x + f (p.1 + √h • p.2) - 2 * f p.1 := by fun_prop
  have h3 : Measurable fun y : Plane =>
      ∫⁻ w', ENNReal.ofReal (Real.exp (f x + f (y + √h • w') - 2 * f y)) ∂gauss :=
    Measurable.lintegral_prod_right' (f := fun p : Plane × Plane =>
      ENNReal.ofReal (Real.exp (f x + f (p.1 + √h • p.2) - 2 * f p.1)))
      h2.rexp.measurable.ennreal_ofReal
  simp_rw [h1]
  rw [lintegral_heat_scale hh x h3, ofReal_integral_eq_lintegral_ofReal (integrable_double hf _ x)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), lintegral_prod _ (by fun_prop)]
  simp_rw [smul_add, add_assoc]

theorem integral_midMean (hf : IsSmooth f M) (hh : 0 < h) (x : Plane) :
    ∫ z, heat (2 * h) (z - x) * midMean f h x z = ∫ p : Plane × Plane,
      Real.exp (f x + f (x + √h • (p.1 + p.2)) - 2 * f (x + √h • p.1)) ∂(gauss.prod gauss) := by
  have h1 := lintegral_planeStep hf hh x
  simp_rw [planeStep_eq hf hh] at h1
  have h2 : 0 < 2 * h := by positivity
  have hm : Measurable fun z => heat (2 * h) (z - x) * midMean f h x z :=
    Measurable.mul (by fun_prop) ((measurable_midMean hf h).comp (measurable_const.prodMk measurable_id))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z =>
    mul_nonneg (heat_nonneg h2 _) (midMean_nonneg f h x z)) hm.aestronglyMeasurable, h1,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]

theorem continuous_second (f : Plane → ℝ) (x : Plane) : Continuous fun p : Plane × Plane =>
    tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2 := by
  unfold tiltTwo tiltOne
  fun_prop

theorem integrable_second (hf : IsSmooth f M) (x : Plane) : Integrable (fun p : Plane × Plane =>
    tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2) (gauss.prod gauss) := by
  have hMp := hf.pos
  refine integrable_gauss_prod_of_le (continuous_second f x) (c := 2 * M + M ^ 2) (fun p => ?_)
    (by positivity)
  set D := fderiv ℝ f x with hD
  set N := 1 + ‖p.1‖ + ‖p.2‖ with hN
  have hw := norm_nonneg p.1
  have hw' := norm_nonneg p.2
  have hN1 : 1 ≤ N := by linarith
  have n1 : ‖p.1‖ ≤ N := by linarith
  have n2 : ‖p.1 + p.2‖ ≤ N := (norm_add_le _ _).trans (by linarith)
  have n3 : ‖p.2 - p.1‖ ≤ N := (norm_sub_le _ _).trans (by linarith)
  have h1 := abs_le.1 (abs_apply_two_le hf x (p.1 + p.2) n2)
  have h2 := abs_le.1 (abs_apply_two_le hf x p.1 n1)
  have h3 : |D (p.2 - p.1)| ≤ M * N := by
    refine (D.le_opNorm _).trans ?_
    have := hf.first x
    gcongr
  have h4 : D (p.2 - p.1) ^ 2 ≤ M ^ 2 * N ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    gcongr
  have h5 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
  have h6 : |tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2| ≤ (2 * M + M ^ 2) * N ^ 2 := by
    simp only [tiltTwo, tiltOne]
    have h7 := sq_nonneg (D (p.2 - p.1))
    have h8 : 0 ≤ M ^ 2 * N ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact h6.trans (by gcongr)

/-- The mean of the part of the second order. -/
theorem integral_second (hf : IsSmooth f M) (x : Plane) :
    ∫ p : Plane × Plane, (tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2) ∂(gauss.prod gauss) =
      2 * ‖fderiv ℝ f x‖ ^ 2 := by
  set D := fderiv ℝ f x with hD
  set D₂ := fderiv ℝ (fderiv ℝ f) x with hD₂
  set Q : Plane × Plane → ℝ := fun p => tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2 with hQ
  have hMp := hf.pos
  have hQc : Continuous Q := continuous_second f x
  have hQi : Integrable Q (gauss.prod gauss) := integrable_second hf x
  -- the terms that are odd in the second increment cancel
  have hσ : MeasurePreserving (fun p : Plane × Plane => (p.1, -p.2)) (gauss.prod gauss)
      (gauss.prod gauss) := (MeasurePreserving.id gauss).prod measurePreserving_neg_gauss
  have hodd : ∫ p, Q (p.1, -p.2) ∂(gauss.prod gauss) = ∫ p, Q p ∂(gauss.prod gauss) := by
    have h1 := integral_map (μ := gauss.prod gauss) hσ.measurable.aemeasurable
      (f := Q) hQc.aestronglyMeasurable
    rw [hσ.map_eq] at h1
    exact h1.symm
  have hQi' : Integrable (fun p : Plane × Plane => Q (p.1, -p.2)) (gauss.prod gauss) :=
    hσ.integrable_comp_of_integrable hQi
  set q : Plane → ℝ := fun w => D₂ w w with hq
  have hqi : Integrable q gauss := by
    refine integrable_gauss_of_le (by simp only [hq]; fun_prop) (c := M) (fun w => ?_) hMp.le
    have hw := norm_nonneg w
    refine (abs_apply_two_le hf x w (by linarith : ‖w‖ ≤ 1 + ‖w‖)).trans ?_
    gcongr
    · linarith
    · norm_num
  have hdi : Integrable (fun w => D w ^ 2) gauss := by
    refine integrable_gauss_of_le (by fun_prop) (c := M ^ 2) (fun w => ?_) (by positivity)
    have hw := norm_nonneg w
    have h3 : |D w| ≤ M * (1 + ‖w‖) := by
      refine (D.le_opNorm _).trans ?_
      have := hf.first x
      gcongr
      linarith
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |D w| ^ 2 ≤ (M * (1 + ‖w‖)) ^ 2 := by gcongr
      _ = M ^ 2 * (1 + ‖w‖) ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        · linarith
        · norm_num
  have hsum : ∀ p : Plane × Plane, Q p + Q (p.1, -p.2) =
      (q p.2 - q p.1) + (D p.2 ^ 2 + D p.1 ^ 2) := by
    intro p
    simp only [hQ, hq, tiltTwo, tiltOne, map_add, map_sub, map_neg,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply]
    ring
  have i1 : ∫ p : Plane × Plane, q p.2 ∂(gauss.prod gauss) = ∫ w, q w ∂gauss := by
    rw [integral_fun_snd]; simp
  have i2 : ∫ p : Plane × Plane, q p.1 ∂(gauss.prod gauss) = ∫ w, q w ∂gauss := by
    rw [integral_fun_fst]; simp
  have i3 : ∫ p : Plane × Plane, D p.2 ^ 2 ∂(gauss.prod gauss) = 2 * ‖D‖ ^ 2 := by
    rw [integral_fun_snd fun w => D w ^ 2, integral_apply_sq_gauss]; simp
  have i4 : ∫ p : Plane × Plane, D p.1 ^ 2 ∂(gauss.prod gauss) = 2 * ‖D‖ ^ 2 := by
    rw [integral_fun_fst fun w => D w ^ 2, integral_apply_sq_gauss]; simp
  have j1 : Integrable (fun p : Plane × Plane => q p.2) (gauss.prod gauss) := hqi.comp_snd gauss
  have j2 : Integrable (fun p : Plane × Plane => q p.1) (gauss.prod gauss) := hqi.comp_fst gauss
  have j3 : Integrable (fun p : Plane × Plane => D p.2 ^ 2) (gauss.prod gauss) := hdi.comp_snd gauss
  have j4 : Integrable (fun p : Plane × Plane => D p.1 ^ 2) (gauss.prod gauss) := hdi.comp_fst gauss
  have h1 : ∫ p, (Q p + Q (p.1, -p.2)) ∂(gauss.prod gauss) = 4 * ‖D‖ ^ 2 := by
    have k1 : Integrable (fun p : Plane × Plane => q p.2 - q p.1) (gauss.prod gauss) := j1.sub j2
    have k2 : Integrable (fun p : Plane × Plane => D p.2 ^ 2 + D p.1 ^ 2) (gauss.prod gauss) :=
      j3.add j4
    simp_rw [hsum]
    rw [integral_add k1 k2, integral_sub j1 j2, integral_add j3 j4, i1, i2, i3, i4]
    ring
  rw [integral_add hQi hQi', hodd] at h1
  linarith

theorem integral_first (f : Plane → ℝ) (x : Plane) :
    ∫ p : Plane × Plane, tiltOne f x p.1 p.2 ∂(gauss.prod gauss) = 0 := by
  have hi := integrable_apply (fderiv ℝ f x)
  have j1 : Integrable (fun p : Plane × Plane => fderiv ℝ f x p.2) (gauss.prod gauss) :=
    hi.comp_snd gauss
  have j2 : Integrable (fun p : Plane × Plane => fderiv ℝ f x p.1) (gauss.prod gauss) :=
    hi.comp_fst gauss
  unfold tiltOne
  simp_rw [map_sub]
  rw [integral_sub j1 j2, integral_fun_snd fun w => fderiv ℝ f x w,
    integral_fun_fst fun w => fderiv ℝ f x w, integral_apply_gauss]
  simp

/-- **The mean of the factor of a double step.** -/
theorem abs_integral_midMean_sub_le (hf : IsSmooth f M) (hh : 0 < h) (hh1 : h ≤ 1) (x : Plane) :
    |(∫ z, heat (2 * h) (z - x) * midMean f h x z) - (1 + 2 * h * ‖fderiv ℝ f x‖ ^ 2)| ≤
      tiltC M * 72 * gaussL ^ 2 * √h ^ 3 := by
  rw [integral_midMean hf hh]
  set s := √h with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg h
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  have hC := one_le_tiltC hf
  set F : Plane × Plane → ℝ := fun p =>
    Real.exp (f x + f (x + s • (p.1 + p.2)) - 2 * f (x + s • p.1)) with hF
  set Q : Plane × Plane → ℝ := fun p => tiltTwo f x p.1 p.2 + 2⁻¹ * tiltOne f x p.1 p.2 ^ 2 with hQ
  have hFi : Integrable F (gauss.prod gauss) := integrable_double hf s x
  have hle : ∀ p, |F p - 1 - s * tiltOne f x p.1 p.2 - s ^ 2 * Q p| ≤
      tiltC M * s ^ 3 * (1 + ‖p.1‖ + ‖p.2‖) ^ 4 := fun p =>
    abs_exp_tilt_sub_le hf x p.1 p.2 hs0 hs1
  have hOne : Integrable (fun p : Plane × Plane => tiltOne f x p.1 p.2) (gauss.prod gauss) := by
    have hi := integrable_apply (fderiv ℝ f x)
    refine ((hi.comp_snd gauss).sub (hi.comp_fst gauss)).congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp [tiltOne]
  have hQi : Integrable Q (gauss.prod gauss) := integrable_second hf x
  have h1 := abs_integral_gauss_prod_le hle (by positivity)
  have k1 : Integrable (fun p => F p - 1) (gauss.prod gauss) := hFi.sub (integrable_const 1)
  have k2 : Integrable (fun p : Plane × Plane => F p - 1 - s * tiltOne f x p.1 p.2)
      (gauss.prod gauss) := k1.sub (hOne.const_mul s)
  have e1 : ∫ p, (F p - 1 - s * tiltOne f x p.1 p.2 - s ^ 2 * Q p) ∂(gauss.prod gauss) =
      (∫ p, F p ∂(gauss.prod gauss)) - (1 + 2 * h * ‖fderiv ℝ f x‖ ^ 2) := by
    rw [integral_sub k2 (hQi.const_mul _), integral_sub k1 (hOne.const_mul s),
      integral_sub hFi (integrable_const 1), integral_const_mul, integral_const_mul,
      integral_first, integral_second hf, hs2]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [e1] at h1
  refine h1.trans (le_of_eq ?_)
  ring

end Mean

end BoseGas2D.Gas.TiltLimit
