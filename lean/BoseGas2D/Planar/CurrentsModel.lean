-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.CurrentsNoise

/-!
# From tests of the reports to tests of the observations

At a fixed mask a test of the reported phases, integrated over the uniform phases of the erased
edges, is a bounded test of the underlying observations with the same mean.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set BoseGas2D.Planar.TurnExp

namespace BoseGas2D.Planar

namespace Currents

variable {E : Type*} [Fintype E] {M : ℕ} [NeZero M]

/-- The report of an edge: an independent phase on an erased edge. -/
def reportOf (b : Bool) (q : (Fin M → UnitAddCircle) × UnitAddCircle) : UnitAddCircle :=
  if b then q.2 else report q.1

lemma measurable_reportOf (b : Bool) :
    Measurable (reportOf b : (Fin M → UnitAddCircle) × UnitAddCircle → UnitAddCircle) := by
  cases b
  · exact measurable_report.comp measurable_fst
  · exact measurable_snd

/-- The signal of an edge reaches the observations only if the edge is not erased. -/
def seen (b : Bool) (g : UnitAddCircle) : UnitAddCircle := if b then 0 else g

/-- The law of a report with a signal. -/
lemma map_reportOf (b : Bool) (g : UnitAddCircle) :
    ((phasesLaw M (seen b g)).prod (volume : Measure UnitAddCircle)).map (reportOf b) =
      (turnLaw M b).map fun u => g + u := by
  cases b
  · have h : (reportOf false : (Fin M → UnitAddCircle) × UnitAddCircle → UnitAddCircle) =
        report ∘ Prod.fst := by funext q; simp [reportOf]
    rw [h, ← Measure.map_map measurable_report measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
    simp only [seen, turnLaw, Bool.false_eq_true, ite_false, map_report, add_comm]
  · have h : (reportOf true : (Fin M → UnitAddCircle) × UnitAddCircle → UnitAddCircle) =
        Prod.snd := by funext q; simp [reportOf]
    rw [h, Measure.map_snd_prod, measure_univ, one_smul]
    simp only [turnLaw, ite_true]
    exact (measurePreserving_add_left volume g).map_eq.symm

omit [NeZero M] in
/-- The law of all observations as a density. -/
lemma pi_phasesLaw (a : E → UnitAddCircle) :
    (Measure.pi fun e => phasesLaw M (a e)) =
      (volume : Measure (E → Fin M → UnitAddCircle)).withDensity
        fun y => ENNReal.ofReal (∏ e, ∏ j, (1 + (eTurn (y e j - a e)).re)) := by
  simp only [phasesLaw_eq]
  exact pi_withDensity_ofReal (fun _ : E => (volume : Measure (Fin M → UnitAddCircle)))
    (f := fun e y => ∏ j, (1 + (eTurn (y j - a e)).re))
    (fun e y => Finset.prod_nonneg fun _ _ => density_nonneg _)
    fun e => integrable_of_continuous (continuous_finsetProd _ fun j _ =>
      (continuous_density (a e)).comp (continuous_apply j))

omit [NeZero M] in
lemma continuous_total (a : E → UnitAddCircle) : Continuous fun y : E → Fin M → UnitAddCircle =>
    ∏ e, ∏ j, (1 + (eTurn (y e j - a e)).re) :=
  continuous_finsetProd _ fun e _ => continuous_finsetProd _ fun j _ =>
    (continuous_density (a e)).comp ((continuous_apply j).comp (continuous_apply e))

omit [NeZero M] in
lemma integral_pi_phasesLaw (a : E → UnitAddCircle) (T : (E → Fin M → UnitAddCircle) → ℂ) :
    ∫ y, T y ∂(Measure.pi fun e => phasesLaw M (a e)) =
      ∫ y, T y * ((∏ e, ∏ j, (1 + (eTurn (y e j - a e)).re) : ℝ) : ℂ) := by
  rw [pi_phasesLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_total a).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
    density_nonneg _), Complex.real_smul, mul_comm]

/-- All reports, from the observations and the extra phases. -/
def reports (m : E → Bool) (q : (E → Fin M → UnitAddCircle) × (E → UnitAddCircle)) :
    E → UnitAddCircle := fun e => reportOf (m e) (q.1 e, q.2 e)

omit [Fintype E] in
lemma measurable_reports (m : E → Bool) :
    Measurable (reports m : (E → Fin M → UnitAddCircle) × (E → UnitAddCircle) → _) :=
  measurable_pi_iff.2 fun e => (measurable_reportOf (m e)).comp
    (((measurable_pi_apply e).comp measurable_fst).prodMk
      ((measurable_pi_apply e).comp measurable_snd))

/-- The reports have the law of the signal plus independent errors. -/
lemma map_reports (m : E → Bool) (g : E → UnitAddCircle) :
    ((Measure.pi fun e => phasesLaw M (seen (m e) (g e))).prod
        (volume : Measure (E → UnitAddCircle))).map (reports m) =
      Measure.pi fun e => (turnLaw M (m e)).map fun u => g e + u := by
  have h₁ := measurePreserving_arrowProdEquivProdArrow (Fin M → UnitAddCircle) UnitAddCircle E
    (fun e => phasesLaw M (seen (m e) (g e))) fun _ => volume
  have h₂ : MeasurePreserving
      (fun (q : E → (Fin M → UnitAddCircle) × UnitAddCircle) e => reportOf (m e) (q e))
      (Measure.pi fun e => (phasesLaw M (seen (m e) (g e))).prod volume)
      (Measure.pi fun e => (turnLaw M (m e)).map fun u => g e + u) := by
    have : ∀ e, IsProbabilityMeasure ((turnLaw M (m e)).map fun u => g e + u) := fun e =>
      (Measure.isProbabilityMeasure_map_iff (measurable_const_add _).aemeasurable).2 inferInstance
    exact measurePreserving_pi _ _ fun e => ⟨measurable_reportOf _, map_reportOf _ _⟩
  have h₃ := h₁.map_eq
  rw [← volume_pi] at h₃
  rw [← h₃, Measure.map_map (measurable_reports m) h₁.measurable, ← h₂.map_eq]
  rfl

/-- A bounded test of the reports gives a bounded test of the observations. -/
theorem exists_test (m : E → Bool) {W : (E → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) :
    ∃ T : (E → Fin M → UnitAddCircle) → ℂ, Measurable T ∧ (∀ y, ‖T y‖ ≤ 1) ∧
      ∀ g : E → UnitAddCircle,
        ∫ ξ : E → ℝ, W (fun e => g e + (ξ e : UnitAddCircle))
            ∂(Measure.pi fun e => (turnLaw M (m e)).map lift) =
          ∫ y, T y * ((∏ e, ∏ j, (1 + (eTurn (y e j - seen (m e) (g e))).re) : ℝ) : ℂ) := by
  have hF : Measurable fun q : (E → Fin M → UnitAddCircle) × (E → UnitAddCircle) =>
      W (reports m q) := hW.comp (measurable_reports m)
  refine ⟨fun y => ∫ u, W (reports m (y, u)), hF.stronglyMeasurable.integral_prod_right.measurable,
    fun y => ?_, fun g => ?_⟩
  · refine (norm_integral_le_of_norm_le_const (C := 1)
      (Filter.Eventually.of_forall fun u => hW1 _)).trans (by simp)
  · rw [← integral_pi_phasesLaw]
    have hint : Integrable (fun q : (E → Fin M → UnitAddCircle) × (E → UnitAddCircle) =>
        W (reports m q)) ((Measure.pi fun e => phasesLaw M (seen (m e) (g e))).prod volume) :=
      Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun _ => hW1 _)
    rw [← integral_prod _ hint,
      ← integral_map (measurable_reports m).aemeasurable hW.aestronglyMeasurable, map_reports]
    -- the errors and their representatives
    have hl : ∀ e, IsProbabilityMeasure ((turnLaw M (m e)).map lift) := fun e =>
      (turnLaw_lift M (m e)).1
    have hp : ∀ e, IsProbabilityMeasure ((turnLaw M (m e)).map fun u => g e + u) := fun e =>
      (Measure.isProbabilityMeasure_map_iff (measurable_const_add _).aemeasurable).2 inferInstance
    have hk : MeasurePreserving (fun (ξ : E → ℝ) e => g e + (ξ e : UnitAddCircle))
        (Measure.pi fun e => (turnLaw M (m e)).map lift)
        (Measure.pi fun e => (turnLaw M (m e)).map fun u => g e + u) := by
      have hs : ∀ e, Measurable fun s : ℝ => g e + (s : UnitAddCircle) := fun e =>
        (measurable_const_add _).comp AddCircle.measurable_mk'
      refine measurePreserving_pi _ _ (f := fun e (s : ℝ) => g e + (s : UnitAddCircle))
        fun e => ⟨hs e, ?_⟩
      rw [Measure.map_map (hs e) measurable_lift]
      congr 1
      funext u
      simp only [Function.comp, coe_lift]
    rw [← hk.map_eq, integral_map hk.measurable.aemeasurable hW.aestronglyMeasurable]

end Currents

end BoseGas2D.Planar
