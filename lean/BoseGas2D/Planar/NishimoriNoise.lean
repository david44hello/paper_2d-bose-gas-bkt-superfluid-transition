-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinProjection
public import BoseGas2D.Planar.VonMises
public import BoseGas2D.Planar.Synchronization

/-!
# The noise of the planar XY model as an error law

The shifts with density `w` are independent errors in the sense of Theorem 2.1, on representatives
in `[-1/2, 1/2]`. Hence the means of tests over the disorder are the expectations of Theorem 2.1 for
the mask without erasures.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Planar

namespace Nishimori

variable {w : UnitAddCircle → ℝ}

/-- The law of one shift on the circle. -/
def circleLaw (w : UnitAddCircle → ℝ) : Measure UnitAddCircle :=
  volume.withDensity fun u => ENNReal.ofReal (w u)

/-- The law of one shift on representatives in `[-1/2, 1/2]`. -/
def lineLaw (w : UnitAddCircle → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))).withDensity
    fun s => ENNReal.ofReal (w (s : UnitAddCircle))

lemma integrable_noise (hw : IsNoise w) : Integrable w :=
  Projection.integrable_of_continuous (Projection.continuous_noise hw) volume

lemma measurable_density (hw : IsNoise w) : Measurable fun u => ENNReal.ofReal (w u) :=
  (Projection.continuous_noise hw).measurable.ennreal_ofReal

lemma isProbabilityMeasure_circleLaw (hw : IsNoise w) : IsProbabilityMeasure (circleLaw w) := by
  refine ⟨?_⟩
  rw [circleLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_noise hw)
      (Filter.Eventually.of_forall fun u => (hw.pos u).le), hw.integral_eq_one, ENNReal.ofReal_one]

/-- A measure preserving map also preserves the laws with corresponding densities. -/
lemma measurePreserving_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {f : Y → ENNReal} (hf : Measurable f) :
    MeasurePreserving p (μ.withDensity fun x => f (p x)) (ν.withDensity f) := by
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, withDensity_apply _ (hp.measurable hs),
    withDensity_apply _ hs, hp.setLIntegral_comp_preimage hs hf]

lemma measurePreserving_mk_Icc :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)))
      volume := by
  have h := UnitAddCircle.measurePreserving_mk (-1 / 2)
  rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, restrict_Ioc_eq_restrict_Icc] at h

lemma measurable_lineDensity (hw : IsNoise w) :
    Measurable fun s : ℝ => ENNReal.ofReal (w (s : UnitAddCircle)) :=
  hw.smooth.continuous.measurable.ennreal_ofReal

lemma measurePreserving_lineLaw (hw : IsNoise w) :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (lineLaw w) (circleLaw w) := by
  unfold lineLaw circleLaw
  exact measurePreserving_withDensity (f := fun u => ENNReal.ofReal (w u))
    measurePreserving_mk_Icc (measurable_density hw)

lemma isProbabilityMeasure_lineLaw (hw : IsNoise w) : IsProbabilityMeasure (lineLaw w) := by
  have h := measurePreserving_lineLaw hw
  have := isProbabilityMeasure_circleLaw hw
  refine ⟨?_⟩
  rw [← preimage_univ (f := ((↑) : ℝ → UnitAddCircle)), h.measure_preimage nullMeasurableSet_univ,
    measure_univ]

lemma map_neg_lineLaw (hw : IsNoise w) (heven : ∀ u, w (-u) = w u) :
    (lineLaw w).map (fun s => -s) = lineLaw w := by
  have hn : MeasurePreserving (fun s : ℝ => -s) (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)))
      (volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2))) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))
    have e : Neg.neg ⁻¹' Icc (-1 / 2 : ℝ) (1 / 2) = Icc (-1 / 2) (1 / 2) := by
      ext s
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rwa [e] at h
  have h := measurePreserving_withDensity hn
    (f := fun s => ENNReal.ofReal (w (s : UnitAddCircle)))
    (measurable_lineDensity hw)
  simp only [AddCircle.coe_neg, heven] at h
  exact h.map_eq

lemma integral_lineLaw_sq (hw : IsNoise w) :
    ∫ s, s ^ 2 ∂(lineLaw w) =
      ∫ s in Ioc (-1 / 2 : ℝ) (1 / 2), s ^ 2 * w (s : UnitAddCircle) := by
  rw [lineLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_lineDensity hw)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), restrict_Ioc_eq_restrict_Icc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [ENNReal.toReal_ofReal (hw.pos _).le, smul_eq_mul]
  ring

/-- The shifts are errors in the sense of Theorem 2.1. -/
lemma errorLaw_lineLaw {n : ℕ} (hw : IsNoise w) (heven : ∀ u, w (-u) = w u) {σ : ℝ}
    (hσ : ∫ s in Ioc (-1 / 2 : ℝ) (1 / 2), s ^ 2 * w (s : UnitAddCircle) ≤ σ ^ 2) :
    ErrorLaw (n := n) σ fun _ _ => lineLaw w where
  prob _ _ := isProbabilityMeasure_lineLaw hw
  density _ _ := (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
  support _ _ := (withDensity_absolutelyContinuous _ _) (by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty])
  symm _ _ := map_neg_lineLaw hw heven
  second_moment _ := (integral_lineLaw_sq hw).trans_le hσ

/-! ### Products -/

section Product

variable {E : Type*} [Fintype E]

lemma pi_circleLaw (hw : IsNoise w) :
    (Measure.pi fun _ : E => circleLaw w) =
      (volume : Measure (E → UnitAddCircle)).withDensity
        fun ω => ENNReal.ofReal (∏ e, w (ω e)) := by
  have := isProbabilityMeasure_circleLaw hw
  have hi : Integrable fun ω : E → UnitAddCircle => ∏ e, w (ω e) :=
    Projection.integrable_of_continuous (Projection.continuous_weight_noise hw) volume
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun _ _ => (hw.pos _).le),
    volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun _ : E => w),
    ENNReal.ofReal_prod_of_nonneg fun e _ => integral_nonneg fun u => (hw.pos u).le]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [circleLaw, withDensity_apply _ (hs e),
    ofReal_integral_eq_lintegral_ofReal (integrable_noise hw).integrableOn
      (Filter.Eventually.of_forall fun u => (hw.pos u).le)]

/-- The disorder average as an integral over a product law. -/
lemma integral_mul_weight (hw : IsNoise w) (F : (E → UnitAddCircle) → ℂ) :
    ∫ ω, F ω * ((∏ e, w (ω e) : ℝ) : ℂ) = ∫ ω, F ω ∂(Measure.pi fun _ : E => circleLaw w) := by
  have hm : Measurable fun ω : E → UnitAddCircle => ENNReal.ofReal (∏ e, w (ω e)) :=
    (Projection.continuous_weight_noise hw).measurable.ennreal_ofReal
  rw [pi_circleLaw hw, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => (hw.pos _).le), Complex.real_smul,
    mul_comm]

/-- The shifts along an injective family of edges are again independent with the same law. -/
lemma measurePreserving_edges {E' : Type*} [Fintype E'] (hw : IsNoise w) {i : E' → E}
    (hi : Function.Injective i) :
    MeasurePreserving (fun (ω : E → UnitAddCircle) (e : E') => ω (i e))
      (Measure.pi fun _ : E => circleLaw w) (Measure.pi fun _ : E' => circleLaw w) := by
  classical
  have := isProbabilityMeasure_circleLaw hw
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have e : (fun (ω : E → UnitAddCircle) (e : E') => ω (i e)) ⁻¹' univ.pi s =
      univ.pi (Function.extend i s fun _ => univ) := by
    ext ω
    simp only [mem_preimage, mem_univ_pi]
    refine ⟨fun h e => ?_, fun h e => by simpa [hi.extend_apply] using h (i e)⟩
    by_cases he : ∃ e', i e' = e
    · obtain ⟨e', rfl⟩ := he
      simpa [hi.extend_apply] using h e'
    · simp [Function.extend_apply' _ _ _ he]
  rw [e, Measure.pi_pi]
  refine (Fintype.prod_of_injective i hi _ _ (fun e he => ?_) fun e' => ?_).symm
  · rw [Function.extend_apply' _ _ _ he, measure_univ]
  · rw [hi.extend_apply]

end Product

/-! ### The expectation without erasures -/

/-- The mask without erasures. -/
def noErasure (n : ℕ) : Measure (Mask n) := Measure.dirac fun _ => false

instance (n : ℕ) : IsProbabilityMeasure (noErasure n) := by unfold noErasure; infer_instance

lemma erasureBound_noErasure (n : ℕ) [NeZero n] : ErasureBound 0 (noErasure n) := by
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  · have h : {m : Mask n | ∀ e ∈ S, m e = true} ⊆ {m | m e = true} := fun m hm => hm e he
    have h0 : (noErasure n) {m : Mask n | m e = true} = 0 := by
      have hs : MeasurableSet {m : Mask n | m e = true} :=
        measurableSet_eq_fun (measurable_pi_apply e) measurable_const
      rw [noErasure, Measure.dirac_apply' _ hs]
      simp
    rw [measureReal_def, measure_mono_null h h0]
    simp [zero_pow (Finset.card_ne_zero_of_mem he)]

/-- The expectation of Theorem 2.1 for the mask without erasures is the disorder average. -/
lemma expectation_eq {n : ℕ} [NeZero n] (hw : IsNoise w) (θ : Vertex n → UnitAddCircle) (t : ℝ)
    {W : (Edge n → UnitAddCircle) → Mask n → ℂ} (hW : ∀ m, Measurable fun Y => W Y m) :
    expectation (noErasure n) (fun _ _ => lineLaw w) θ t W =
      ∫ ω : Edge n → UnitAddCircle, W (signal torusSrc target (twist n) t θ ω) (fun _ => false) ∂
        (Measure.pi fun _ : Edge n => circleLaw w) := by
  have := isProbabilityMeasure_circleLaw hw
  have hp : MeasurePreserving (fun (ξ : Edge n → ℝ) (e : Edge n) => (ξ e : UnitAddCircle))
      (Measure.pi fun _ : Edge n => lineLaw w) (Measure.pi fun _ : Edge n => circleLaw w) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_lineLaw hw
  have hm : Measurable fun ω : Edge n → UnitAddCircle =>
      W (signal torusSrc target (twist n) t θ ω) fun _ => false :=
    (hW _).comp (measurable_pi_iff.2 fun e => by unfold signal; fun_prop)
  rw [expectation, noErasure, integral_dirac, ← hp.map_eq,
    integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  rfl

/-! ### The densities `w_β` -/

lemma eTurn_neg_re (u : UnitAddCircle) : (eTurn (-u)).re = (eTurn u).re := by
  simp [eTurn, AddCircle.toCircle_neg]

lemma vonMises_neg (β : ℝ) (u : UnitAddCircle) : vonMises β (-u) = vonMises β u := by
  simp only [vonMises, eTurn_neg_re]

end Nishimori

end BoseGas2D.Planar
