-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.CurrentsReport
public import BoseGas2D.Planar.CurrentsFourier
public import BoseGas2D.Planar.Defs

/-!
# The report as an error law

Representatives in `(-1/2, 1/2]` of the report at zero signal on edges that are not erased, and of a
uniform phase on erased edges, are errors in the sense of Theorem 2.1. The second moment of the
report is at most `3 / (4 M)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory BoseGas2D.Planar.TurnExp

namespace BoseGas2D.Planar

namespace Currents

/-! ### Representatives -/

/-- The representative in `(-1/2, 1/2]`. -/
def lift (u : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-1 / 2) u : ℝ)

lemma lift_mem (u : UnitAddCircle) : lift u ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
  have h : lift u ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIoc 1 (-1 / 2 : ℝ) u).2
  rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h

lemma coe_lift (u : UnitAddCircle) : (lift u : UnitAddCircle) = u := AddCircle.coe_equivIoc

lemma measurable_lift : Measurable lift :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-1 / 2)).measurable

lemma lift_coe {s : ℝ} (hs : s ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) : lift (s : UnitAddCircle) = s := by
  refine AddCircle.equivIoc_coe_of_mem ?_
  rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

lemma lift_neg {u : UnitAddCircle} (hu : u ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    lift (-u) = -lift u := by
  have h := lift_mem u
  have h₁ : lift u ≠ 1 / 2 := fun h => hu (by rw [← coe_lift u, h])
  have h₂ : -lift u ∈ Ioc (-1 / 2 : ℝ) (1 / 2) := by
    have := lt_of_le_of_ne h.2 h₁
    have := h.1
    constructor <;> linarith
  conv_lhs => rw [← coe_lift u, ← AddCircle.coe_neg]
  exact lift_coe h₂

lemma map_lift_volume :
    (volume : Measure UnitAddCircle).map lift = volume.restrict (Ioc (-1 / 2) (1 / 2)) := by
  have h := AddCircle.measurePreserving_equivIoc (T := 1) (a := -1 / 2)
  have e : (volume : Measure UnitAddCircle).map lift =
      ((volume : Measure UnitAddCircle).map (AddCircle.equivIoc 1 (-1 / 2))).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe h.measurable]; rfl
  rw [e, h.map_eq, map_comap_subtype_coe measurableSet_Ioc,
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]

/-- The laws of representatives are errors. -/
lemma lift_law {ρ : Measure UnitAddCircle} [IsProbabilityMeasure ρ] (hρ : ρ ≪ volume)
    (hneg : ρ.map (fun u => -u) = ρ) :
    IsProbabilityMeasure (ρ.map lift) ∧ ρ.map lift ≪ volume ∧
      ρ.map lift (Icc (-1 / 2) (1 / 2))ᶜ = 0 ∧ (ρ.map lift).map (fun s => -s) = ρ.map lift := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_lift.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · refine (hρ.map measurable_lift).trans ?_
    rw [map_lift_volume]
    exact Measure.absolutelyContinuous_restrict
  · rw [Measure.map_apply measurable_lift measurableSet_Icc.compl]
    have : lift ⁻¹' (Icc (-1 / 2) (1 / 2))ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun u hu => hu (Ioc_subset_Icc_self (lift_mem u))
    rw [this, measure_empty]
  · conv_rhs => rw [← hneg, Measure.map_map measurable_lift measurable_neg]
    rw [Measure.map_map measurable_neg measurable_lift]
    refine Measure.map_congr ?_
    have h0 : ρ {((1 / 2 : ℝ) : UnitAddCircle)} = 0 := by
      refine hρ ?_
      have h := map_lift_volume
      have hs : ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) ⊆ lift ⁻¹' {(1 / 2 : ℝ)} := by
        rintro u rfl
        exact lift_coe (by constructor <;> norm_num)
      refine measure_mono_null hs ?_
      rw [← Measure.map_apply measurable_lift (measurableSet_singleton _), h]
      exact Measure.absolutelyContinuous_restrict (by simp)
    have : ∀ᵐ u ∂ρ, u ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
      rw [ae_iff]; simpa using h0
    filter_upwards [this] with u hu
    exact (lift_neg hu).symm

/-! ### The second moment -/

lemma lift_sq_le (u : UnitAddCircle) : lift u ^ 2 ≤ ‖eTurn u - 1‖ ^ 2 / 16 := by
  have hpi := Real.pi_pos
  have hm := lift_mem u
  have h1 : |lift u| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hm.1], hm.2⟩
  have h2 : |Real.pi * lift u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]; nlinarith
  have h3 := Real.mul_abs_le_abs_sin h2
  have h4 : ‖eTurn u - 1‖ = 2 * |Real.sin (Real.pi * lift u)| := by
    conv_lhs => rw [← coe_lift u, eTurn_coe, mul_comm _ Complex.I]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two, show 2 * Real.pi * lift u / 2 = Real.pi * lift u by ring]
  have h5 : 4 * |lift u| ≤ ‖eTurn u - 1‖ := by
    rw [h4]
    have : 2 / Real.pi * |Real.pi * lift u| = 2 * |lift u| := by
      rw [abs_mul, abs_of_pos hpi]; field_simp
    linarith
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, sq_abs] at h6
  linarith

lemma integral_eTurn : ∫ u : UnitAddCircle, eTurn u = 0 := by
  simpa using integral_eTurn_zsmul 1

lemma integral_eTurn_sq : ∫ u : UnitAddCircle, eTurn u ^ 2 = 0 := by
  have h := integral_eTurn_zsmul 2
  simpa [two_zsmul, eTurn_add, sq] using h

lemma re_sq_add_im_sq (u : UnitAddCircle) : (eTurn u).re ^ 2 + (eTurn u).im ^ 2 = 1 := by
  have := Complex.sq_norm_sub_sq_re (eTurn u)
  rw [norm_eTurn] at this
  linarith

lemma continuous_im_eTurn : Continuous fun s => (eTurn s).im :=
  Complex.continuous_im.comp continuous_eTurn

lemma integral_im_eTurn : ∫ u : UnitAddCircle, (eTurn u).im = 0 := by
  have h := integral_im (𝕜 := ℂ) (integrable_of_continuous (μ := (volume : Measure UnitAddCircle))
    continuous_eTurn)
  rw [integral_eTurn] at h
  simpa using h

lemma integral_re_sq : ∫ u : UnitAddCircle, (eTurn u).re ^ 2 = 1 / 2 := by
  have hi : Integrable fun u : UnitAddCircle => eTurn u ^ 2 :=
    integrable_of_continuous (continuous_eTurn.pow 2)
  have h := integral_re (𝕜 := ℂ) hi
  rw [integral_eTurn_sq] at h
  have e : ∀ u : UnitAddCircle, (eTurn u).re ^ 2 = 1 / 2 + 1 / 2 * RCLike.re (eTurn u ^ 2) := by
    intro u
    have := re_sq_add_im_sq u
    simp only [sq, RCLike.re_eq_complex_re, Complex.mul_re] at this ⊢
    linarith
  simp only [e]
  have hr : Integrable fun u : UnitAddCircle => 1 / 2 * RCLike.re (eTurn u ^ 2) := hi.re.const_mul _
  rw [integral_add (integrable_const _) hr, integral_const_mul, h]
  simp

lemma integral_re_mul_im : ∫ u : UnitAddCircle, (eTurn u).re * (eTurn u).im = 0 := by
  have hi : Integrable fun u : UnitAddCircle => eTurn u ^ 2 :=
    integrable_of_continuous (continuous_eTurn.pow 2)
  have h := integral_im (𝕜 := ℂ) hi
  rw [integral_eTurn_sq] at h
  have e : ∀ u : UnitAddCircle, (eTurn u).re * (eTurn u).im = 1 / 2 * RCLike.im (eTurn u ^ 2) := by
    intro u
    simp only [sq, RCLike.im_eq_complex_im, Complex.mul_im]
    ring
  simp only [e]
  rw [integral_const_mul, h]
  simp

/-- The mean square of a sum of independent copies with mean zero. -/
lemma integral_sum_sq {M : ℕ} {f : UnitAddCircle → ℝ} (hf : Continuous f)
    (h0 : ∫ u, f u ∂(phaseLaw 0) = 0) :
    ∫ y, (∑ j : Fin M, f (y j)) ^ 2 ∂(phasesLaw M 0) = M * ∫ u, f u ^ 2 ∂(phaseLaw 0) := by
  have hL : MemLp f 2 (phaseLaw 0) := by
    rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    exact integrable_of_continuous (hf.pow 2)
  have hev : ∀ j : Fin M, MeasurePreserving (fun y : Fin M → UnitAddCircle => y j)
      (phasesLaw M 0) (phaseLaw 0) := fun j => measurePreserving_eval _ j
  have hmean :
      ∫ y, (∑ j : Fin M, fun y : Fin M → UnitAddCircle => f (y j)) y ∂(phasesLaw M 0) = 0 := by
    simp only [Finset.sum_apply]
    have hj : ∀ j : Fin M, Integrable (fun y : Fin M → UnitAddCircle => f (y j)) (phasesLaw M 0) :=
      fun j => integrable_of_continuous (hf.comp (continuous_apply j))
    rw [integral_finsetSum _ fun j _ => hj j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← h0, ← (hev j).map_eq, integral_map (hev j).measurable.aemeasurable
      hf.aestronglyMeasurable]
  have hc : Continuous (∑ j : Fin M, fun y : Fin M → UnitAddCircle => f (y j)) := by
    have h : Continuous fun y : Fin M → UnitAddCircle => ∑ j : Fin M, f (y j) :=
      continuous_finsetSum _ fun j _ => hf.comp (continuous_apply j)
    convert h using 1
    funext y
    simp
  have h := variance_sum_pi (μ := fun _ : Fin M => phaseLaw 0) (X := fun _ => f) fun _ => hL
  rw [← phasesLaw, variance_of_integral_eq_zero hc.aemeasurable hmean] at h
  simp only [variance_of_integral_eq_zero hf.aemeasurable h0, Finset.sum_apply] at h
  rw [h]
  simp

lemma integral_norm_sum_sq (M : ℕ) :
    ∫ y, ‖∑ j : Fin M, (2 * eTurn (y j) - 1)‖ ^ 2 ∂(phasesLaw M 0) = 3 * M := by
  have hre := continuous_re_eTurn
  have him := continuous_im_eTurn
  have i₁ : Integrable fun u : UnitAddCircle => (eTurn u).re := integrable_of_continuous hre
  have i₂ : Integrable fun u : UnitAddCircle => (eTurn u).re ^ 2 :=
    integrable_of_continuous (hre.pow 2)
  have i₃ : Integrable fun u : UnitAddCircle => (eTurn u).im := integrable_of_continuous him
  have i₄ : Integrable fun u : UnitAddCircle => (eTurn u).re * (eTurn u).im :=
    integrable_of_continuous (hre.mul him)
  have i₅ : Integrable fun u : UnitAddCircle => 2 * (eTurn u).re ^ 2 + (eTurn u).re :=
    (i₂.const_mul _).add i₁
  have i₆ : Integrable fun u : UnitAddCircle => 5 + (eTurn u).re := (integrable_const _).add i₁
  have cX : Continuous fun u : UnitAddCircle => 2 * (eTurn u).re - 1 :=
    (continuous_const.mul hre).sub continuous_const
  have cY : Continuous fun u : UnitAddCircle => 2 * (eTurn u).im := continuous_const.mul him
  have hX : ∫ u, (2 * (eTurn u).re - 1) ∂(phaseLaw 0) = 0 := by
    rw [integral_phaseLaw]
    have e : ∀ u : UnitAddCircle, (1 + (eTurn u).re) * (2 * (eTurn u).re - 1) =
        2 * (eTurn u).re ^ 2 + (eTurn u).re - 1 := fun u => by ring
    simp only [e]
    rw [integral_sub i₅ (integrable_const _), integral_add (i₂.const_mul _) i₁,
      integral_const_mul, integral_re_sq, integral_re_eTurn]
    simp
  have hY : ∫ u, (2 * (eTurn u).im) ∂(phaseLaw 0) = 0 := by
    rw [integral_phaseLaw]
    have e : ∀ u : UnitAddCircle, (1 + (eTurn u).re) * (2 * (eTurn u).im) =
        2 * (eTurn u).im + 2 * ((eTurn u).re * (eTurn u).im) := fun u => by ring
    simp only [e]
    rw [integral_add (i₃.const_mul _) (i₄.const_mul _), integral_const_mul, integral_const_mul,
      integral_im_eTurn, integral_re_mul_im]
    simp
  have e : ∀ y : Fin M → UnitAddCircle, ‖∑ j : Fin M, (2 * eTurn (y j) - 1)‖ ^ 2 =
      (∑ j, (2 * (eTurn (y j)).re - 1)) ^ 2 + (∑ j, 2 * (eTurn (y j)).im) ^ 2 := fun y => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp [sq]
  have cX' : Continuous fun y : Fin M → UnitAddCircle => (∑ j, (2 * (eTurn (y j)).re - 1)) ^ 2 :=
    (continuous_finsetSum _ fun j _ => cX.comp (continuous_apply j)).pow 2
  have cY' : Continuous fun y : Fin M → UnitAddCircle => (∑ j, 2 * (eTurn (y j)).im) ^ 2 :=
    (continuous_finsetSum _ fun j _ => cY.comp (continuous_apply j)).pow 2
  have j₁ : Integrable (fun u => (2 * (eTurn u).re - 1) ^ 2) (phaseLaw 0) :=
    integrable_of_continuous (cX.pow 2)
  have j₂ : Integrable (fun u => (2 * (eTurn u).im) ^ 2) (phaseLaw 0) :=
    integrable_of_continuous (cY.pow 2)
  simp only [e]
  rw [integral_add (integrable_of_continuous cX') (integrable_of_continuous cY'),
    integral_sum_sq cX hX, integral_sum_sq cY hY, ← mul_add, ← integral_add j₁ j₂,
    integral_phaseLaw]
  have e' : ∀ u : UnitAddCircle, (1 + (eTurn u).re) *
      ((2 * (eTurn u).re - 1) ^ 2 + (2 * (eTurn u).im) ^ 2) =
        5 + (eTurn u).re - 4 * (eTurn u).re ^ 2 := fun u => by
    have h := re_sq_add_im_sq u
    have h' : (eTurn u).im ^ 2 = 1 - (eTurn u).re ^ 2 := by linarith
    rw [mul_pow, h']; ring
  simp only [e']
  rw [integral_sub i₆ (i₂.const_mul _),
    integral_add (integrable_const _) i₁, integral_const_mul, integral_re_sq, integral_re_eTurn]
  simp
  ring

/-- The second moment of the report. -/
lemma second_moment_report (M : ℕ) [NeZero M] :
    ∫ s, s ^ 2 ∂((reportLaw M).map lift) ≤ 3 / (4 * M) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hsq : AEStronglyMeasurable (fun s : ℝ => s ^ 2) ((reportLaw M).map lift) :=
    (continuous_pow 2).aestronglyMeasurable
  rw [integral_map measurable_lift.aemeasurable hsq, reportLaw,
    integral_map measurable_report.aemeasurable (measurable_lift.pow_const 2).aestronglyMeasurable]
  have hc : Continuous fun y : Fin M → UnitAddCircle => ‖∑ j : Fin M, (2 * eTurn (y j) - 1)‖ ^ 2 :=
    (continuous_finsetSum _ fun j _ => (continuous_const.mul
      (continuous_eTurn.comp (continuous_apply j))).sub continuous_const).norm.pow 2
  have hle : ∀ y : Fin M → UnitAddCircle, lift (report y) ^ 2 ≤
      1 / (4 * M ^ 2) * ‖∑ j : Fin M, (2 * eTurn (y j) - 1)‖ ^ 2 := fun y => by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_eTurn_report_sub_one_le y) 2
    refine (lift_sq_le _).trans ((div_le_div_of_nonneg_right h (by norm_num)).trans (le_of_eq ?_))
    field_simp
    ring
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_of_continuous hc).const_mul _) (Filter.Eventually.of_forall hle)).trans
    (le_of_eq ?_)
  rw [integral_const_mul, integral_norm_sum_sq]
  field_simp

/-! ### The error law -/

/-- The laws on the circle: uniform on erased edges, the report at zero signal on the others. -/
def turnLaw (M : ℕ) [NeZero M] (b : Bool) : Measure UnitAddCircle :=
  if b then volume else reportLaw M

instance (M : ℕ) [NeZero M] (b : Bool) : IsProbabilityMeasure (turnLaw M b) := by
  cases b <;> simp only [turnLaw, Bool.false_eq_true, ite_true, ite_false] <;> infer_instance

/-- The errors of the reports. -/
def reportError {n : ℕ} (M : ℕ) [NeZero M] (_ : Edge n) (b : Bool) : Measure ℝ :=
  (turnLaw M b).map lift

lemma turnLaw_lift (M : ℕ) [NeZero M] (b : Bool) :
    IsProbabilityMeasure ((turnLaw M b).map lift) ∧ (turnLaw M b).map lift ≪ volume ∧
      (turnLaw M b).map lift (Icc (-1 / 2) (1 / 2))ᶜ = 0 ∧
      ((turnLaw M b).map lift).map (fun s => -s) = (turnLaw M b).map lift := by
  refine lift_law ?_ ?_
  · cases b
    · exact reportLaw_absolutelyContinuous
    · exact Measure.AbsolutelyContinuous.rfl
  · cases b
    · exact reportLaw_neg
    · exact (Measure.measurePreserving_neg (volume : Measure UnitAddCircle)).map_eq

lemma errorLaw_report {n : ℕ} (M : ℕ) [NeZero M] {σ : ℝ} (hσ : 3 / (4 * M) ≤ σ ^ 2) :
    ErrorLaw (n := n) σ (reportError M) where
  prob _ b := (turnLaw_lift M b).1
  density _ b := (turnLaw_lift M b).2.1
  support _ b := (turnLaw_lift M b).2.2.1
  symm _ b := (turnLaw_lift M b).2.2.2
  second_moment _ := (second_moment_report M).trans hσ

end Currents

end BoseGas2D.Planar
