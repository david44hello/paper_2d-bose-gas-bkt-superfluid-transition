-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs
public import BoseGas2D.Planar.TurnExp

/-!
# The report of `M` phase observations

An edge is observed through `M` independent phases with density `1 + cos(2π(u - g))`, where `g` is
the signal. The report is the argument, in turns, of the sum of the `e(u_j)`. It turns with the
signal, its law at zero signal is symmetric and has a density, and its second moment is at most
`3 / (4 M)`. Representatives in `(-1/2, 1/2]` then give an error law in the sense of Theorem 2.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set BoseGas2D.Planar.TurnExp

namespace BoseGas2D.Planar

namespace Currents

/-! ### The argument in turns -/

/-- The argument of a complex number, in turns. -/
def turnArg (z : ℂ) : UnitAddCircle := ((z.arg / (2 * Real.pi) : ℝ) : UnitAddCircle)

lemma measurable_turnArg : Measurable turnArg :=
  AddCircle.measurable_mk'.comp (Complex.measurable_arg.div_const _)

lemma turnArg_conj (z : ℂ) : turnArg ((starRingEnd ℂ) z) = -turnArg z := by
  have hpi := Real.pi_pos
  unfold turnArg
  rw [Complex.arg_conj]
  split_ifs with h
  · rw [h, ← AddCircle.coe_neg, ← sub_eq_zero, ← AddCircle.coe_sub]
    have : Real.pi / (2 * Real.pi) - -(Real.pi / (2 * Real.pi)) = 1 := by field_simp; norm_num
    rw [this]
    exact AddCircle.coe_period 1
  · rw [neg_div, AddCircle.coe_neg]

lemma eTurn_turnArg {z : ℂ} (hz : z ≠ 0) : eTurn (turnArg z) = z / ‖z‖ := by
  have hpi := Real.pi_pos
  have h : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [turnArg, eTurn_coe, show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp,
    eq_div_iff h, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

/-! ### The report -/

variable {M : ℕ} [NeZero M]

/-- The argument in turns of `∑_j e(y_j)`, written so that it turns exactly with the signal. -/
def report (y : Fin M → UnitAddCircle) : UnitAddCircle :=
  y 0 + turnArg (∑ j, eTurn (y j - y 0))

lemma report_add (y : Fin M → UnitAddCircle) (a : UnitAddCircle) :
    report (fun j => y j + a) = report y + a := by
  simp only [report, add_sub_add_right_eq_sub]
  abel

lemma report_neg (y : Fin M → UnitAddCircle) : report (fun j => -y j) = -report y := by
  have h : ∑ j, eTurn (-y j - -y 0) = (starRingEnd ℂ) (∑ j, eTurn (y j - y 0)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← eTurn_neg]
    congr 1
    abel
  simp only [report]
  rw [h, turnArg_conj, neg_add]

lemma measurable_report : Measurable (report : (Fin M → UnitAddCircle) → UnitAddCircle) := by
  have h : Continuous fun y : Fin M → UnitAddCircle => ∑ j, eTurn (y j - y 0) :=
    continuous_finsetSum _ fun j _ =>
      continuous_eTurn.comp ((continuous_apply j).sub (continuous_apply 0))
  exact (measurable_pi_apply 0).add (measurable_turnArg.comp h.measurable)

/-- The direction of a complex number near one is near one. -/
lemma norm_div_norm_sub_one_le {z : ℂ} (hz : z ≠ 0) : ‖z / ‖z‖ - 1‖ ≤ 2 * ‖z - 1‖ := by
  have h0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h1 : ‖z / ‖z‖ - z‖ ≤ ‖z - 1‖ := by
    have e : z / ‖z‖ - z = (z / ‖z‖) * ((1 - ‖z‖ : ℝ) : ℂ) := by
      push_cast; field_simp
    have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by simpa using hz)]
    rw [e, norm_mul, h2, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    simpa using abs_norm_sub_norm_le z 1
  calc ‖z / ‖z‖ - 1‖ = ‖(z / ‖z‖ - z) + (z - 1)‖ := by congr 1; ring
    _ ≤ ‖z - 1‖ + ‖z - 1‖ := (norm_add_le _ _).trans (by linarith)
    _ = 2 * ‖z - 1‖ := by ring

lemma norm_eTurn_report_sub_one_le (y : Fin M → UnitAddCircle) :
    ‖eTurn (report y) - 1‖ ≤ 2 / M * ‖∑ j, (2 * eTurn (y j) - 1)‖ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set z : ℂ := 2 / M * ∑ j, eTurn (y j) with hz
  have e : ∑ j, (2 * eTurn (y j) - 1) = M * (z - 1) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have e' : 2 / (M : ℝ) * ‖∑ j, (2 * eTurn (y j) - 1)‖ = 2 * ‖z - 1‖ := by
    rw [e, norm_mul, Complex.norm_natCast]
    field_simp
  rw [e']
  by_cases h0 : z = 0
  · rw [h0, zero_sub, norm_neg, norm_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_eTurn, norm_one]; norm_num
  · have hs : ∑ j, eTurn (y j - y 0) = (starRingEnd ℂ) (eTurn (y 0)) * ∑ j, eTurn (y j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [eTurn_sub, mul_comm]
    have hS : ∑ j, eTurn (y j) ≠ 0 := fun h => h0 (by rw [hz, h, mul_zero])
    have hn : ‖(starRingEnd ℂ) (eTurn (y 0))‖ = 1 := by rw [RCLike.norm_conj, norm_eTurn]
    have hu : eTurn (y 0) * (starRingEnd ℂ) (eTurn (y 0)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eTurn]; simp
    have hT : ∑ j, eTurn (y j - y 0) ≠ 0 := by
      rw [hs]
      refine mul_ne_zero (fun h => ?_) hS
      rw [h, mul_zero] at hu
      exact zero_ne_one hu
    have key : eTurn (report y) = z / ‖z‖ := by
      have hSn : ((‖∑ j, eTurn (y j)‖ : ℝ) : ℂ) ≠ 0 := by simpa using hS
      rw [report, eTurn_add, eTurn_turnArg hT, hs, norm_mul, hn, one_mul, hz, norm_mul,
        norm_div, Complex.norm_natCast, Complex.norm_ofNat, mul_div_assoc', ← mul_assoc, hu,
        one_mul]
      push_cast
      field_simp
    rw [key]
    exact norm_div_norm_sub_one_le h0

/-! ### The law of one observation -/

/-- The law of one phase with density `1 + cos(2π(u - a))`. -/
def phaseLaw (a : UnitAddCircle) : Measure UnitAddCircle :=
  volume.withDensity fun u => ENNReal.ofReal (1 + (eTurn (u - a)).re)

lemma density_nonneg (u : UnitAddCircle) : 0 ≤ 1 + (eTurn u).re := by
  have := (abs_le.1 (abs_re_eTurn_le u)).1
  linarith

lemma continuous_density (a : UnitAddCircle) :
    Continuous fun u : UnitAddCircle => 1 + (eTurn (u - a)).re :=
  continuous_const.add (continuous_re_eTurn.comp (continuous_id.sub continuous_const))

lemma integral_density (a : UnitAddCircle) : ∫ u : UnitAddCircle, (1 + (eTurn (u - a)).re) = 1 := by
  rw [integral_sub_right_eq_self (fun u : UnitAddCircle => 1 + (eTurn u).re) a,
    integral_add (integrable_const _) (integrable_of_continuous continuous_re_eTurn),
    integral_re_eTurn]
  simp

instance (a : UnitAddCircle) : IsProbabilityMeasure (phaseLaw a) := by
  refine ⟨?_⟩
  rw [phaseLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous (continuous_density a))
      (Filter.Eventually.of_forall fun u => density_nonneg _), integral_density, ENNReal.ofReal_one]

/-- A measure preserving map also preserves the laws with corresponding densities. -/
lemma measurePreserving_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {f : Y → ENNReal} (hf : Measurable f) :
    MeasurePreserving p (μ.withDensity fun x => f (p x)) (ν.withDensity f) := by
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, hp.setLIntegral_comp_preimage hs hf]

lemma measurePreserving_add (a b : UnitAddCircle) :
    MeasurePreserving (fun u => u + b) (phaseLaw a) (phaseLaw (a + b)) := by
  have h := measurePreserving_withDensity
    (measurePreserving_add_right (volume : Measure UnitAddCircle) b)
    (continuous_density (a + b)).measurable.ennreal_ofReal
  simp only [add_sub_add_right_eq_sub] at h
  exact h

lemma measurePreserving_neg :
    MeasurePreserving (fun u => -u) (phaseLaw 0) (phaseLaw 0) := by
  have h := measurePreserving_withDensity
    (Measure.measurePreserving_neg (volume : Measure UnitAddCircle))
    (continuous_density 0).measurable.ennreal_ofReal
  simpa only [phaseLaw, sub_zero, re_eTurn_neg] using h

lemma phaseLaw_absolutelyContinuous (a : UnitAddCircle) : phaseLaw a ≪ volume :=
  withDensity_absolutelyContinuous _ _

lemma integral_phaseLaw (f : UnitAddCircle → ℝ) :
    ∫ u, f u ∂(phaseLaw 0) = ∫ u, (1 + (eTurn u).re) * f u := by
  rw [phaseLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_density 0).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul, sub_zero]

/-! ### The law of the report -/

/-- The law of the `M` phases on one edge at the signal `a`. -/
def phasesLaw (M : ℕ) (a : UnitAddCircle) : Measure (Fin M → UnitAddCircle) :=
  Measure.pi fun _ => phaseLaw a

instance (M : ℕ) (a : UnitAddCircle) : IsProbabilityMeasure (phasesLaw M a) := by
  unfold phasesLaw; infer_instance

/-- The law of the report at zero signal. -/
def reportLaw (M : ℕ) [NeZero M] : Measure UnitAddCircle := (phasesLaw M 0).map report

instance : IsProbabilityMeasure (reportLaw M) :=
  (Measure.isProbabilityMeasure_map_iff measurable_report.aemeasurable).2 inferInstance

lemma measurePreserving_report :
    MeasurePreserving report (phasesLaw M 0) (reportLaw M) := ⟨measurable_report, rfl⟩

lemma map_report (a : UnitAddCircle) :
    (phasesLaw M a).map report = (reportLaw M).map fun u => u + a := by
  have h : MeasurePreserving (fun (y : Fin M → UnitAddCircle) j => y j + a) (phasesLaw M 0)
      (phasesLaw M a) :=
    measurePreserving_pi _ _ fun _ => by
      have h := measurePreserving_add 0 a
      rwa [zero_add] at h
  rw [← h.map_eq, reportLaw, Measure.map_map measurable_report h.measurable,
    Measure.map_map (measurable_add_const a) measurable_report]
  congr 1
  funext y
  exact report_add y a

lemma reportLaw_neg : (reportLaw M).map (fun u => -u) = reportLaw M := by
  have h : MeasurePreserving (fun (y : Fin M → UnitAddCircle) j => -y j) (phasesLaw M 0)
      (phasesLaw M 0) := measurePreserving_pi _ _ fun _ => measurePreserving_neg
  conv_rhs => rw [reportLaw, ← h.map_eq, Measure.map_map measurable_report h.measurable]
  rw [reportLaw, Measure.map_map measurable_neg measurable_report]
  congr 1
  funext y
  exact (report_neg y).symm

/-- Under uniform observations the report is uniform. -/
lemma map_report_volume :
    (volume : Measure (Fin M → UnitAddCircle)).map report = (volume : Measure UnitAddCircle) := by
  have : IsProbabilityMeasure ((volume : Measure (Fin M → UnitAddCircle)).map report) :=
    (Measure.isProbabilityMeasure_map_iff measurable_report.aemeasurable).2 inferInstance
  have hinv : ((volume : Measure (Fin M → UnitAddCircle)).map report).IsAddLeftInvariant := by
    refine ⟨fun a => ?_⟩
    have h : MeasurePreserving (fun (y : Fin M → UnitAddCircle) j => y j + a) volume volume :=
      measurePreserving_pi _ _ fun _ => measurePreserving_add_right _ a
    conv_rhs => rw [← h.map_eq, Measure.map_map measurable_report h.measurable]
    rw [Measure.map_map (measurable_const_add a) measurable_report]
    congr 1
    funext y
    exact (add_comm _ _).trans (report_add y a).symm
  have hh : ((volume : Measure (Fin M → UnitAddCircle)).map report).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ univ isCompact_univ (by simp)
      (by simp) (by simp)
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Products of laws with densities. -/
lemma pi_withDensity_ofReal {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ℝ}
    (h0 : ∀ i x, 0 ≤ f i x) (hi : ∀ i, Integrable (f i) (μ i)) :
    (Measure.pi fun i => (μ i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  have hp : Integrable (fun x : ∀ i, X i => ∏ i, f i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep hi
  have : ∀ i, SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (f i x)) := fun i => by
    have := isFiniteMeasure_withDensity_ofReal (hi i).2
    infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hp.integrableOn
      (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun _ _ => h0 _ _),
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg fun e _ => integral_nonneg fun u => h0 _ _]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [withDensity_apply _ (hs e), ofReal_integral_eq_lintegral_ofReal (hi e).integrableOn
    (Filter.Eventually.of_forall fun u => h0 _ _)]

lemma phasesLaw_eq (M : ℕ) (a : UnitAddCircle) :
    phasesLaw M a = (volume : Measure (Fin M → UnitAddCircle)).withDensity
      fun y => ENNReal.ofReal (∏ j, (1 + (eTurn (y j - a)).re)) :=
  pi_withDensity_ofReal (fun _ : Fin M => (volume : Measure UnitAddCircle))
    (f := fun _ u => 1 + (eTurn (u - a)).re) (fun _ _ => density_nonneg _)
    fun _ => integrable_of_continuous (continuous_density a)

lemma reportLaw_absolutelyContinuous : reportLaw M ≪ volume := by
  rw [← map_report_volume (M := M), reportLaw, phasesLaw_eq]
  exact (withDensity_absolutelyContinuous _ _).map measurable_report

end Currents

end BoseGas2D.Planar
