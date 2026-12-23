-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Affinity

/-!
# Voting by a posterior probability

A version of `P(N | D)` as an even function of the data, and the three bounds for the rule
"vote if `P(N | D) < η`": how often it votes, how often it votes on `N`, and how often it fails to
vote on an event `P`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- `p` is a version of the conditional probability of `N` given the data `D`. -/
structure IsPosterior (μ : Measure Ω) (D : Ω → X) (N : Set Ω) (p : X → ℝ) : Prop where
  meas : Measurable p
  nonneg : ∀ x, 0 ≤ p x
  le_one : ∀ x, p x ≤ 1
  integral_eq : ∀ g : X → ℝ, Measurable g → (∃ C, ∀ x, |g x| ≤ C) →
    ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ = ∫ ω, p (D ω) * g (D ω) ∂μ

lemma IsPosterior.integrable {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → X} (hD : Measurable D)
    {N : Set Ω} {p : X → ℝ} (hp : IsPosterior μ D N p) : Integrable (fun ω => p (D ω)) μ :=
  Integrable.of_bound (hp.meas.comp hD).aestronglyMeasurable 1 (Filter.Eventually.of_forall
    fun ω => by rw [Real.norm_of_nonneg (hp.nonneg _)]; exact hp.le_one _)

/-- If reversal of signs preserves the law and the event, there is an even version. -/
theorem exists_posterior {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → X} (hD : Measurable D)
    {N : Set Ω} (hN : MeasurableSet N) {τ : Ω → Ω} {ρ : X → X} (hτ : MeasurePreserving τ μ μ)
    (hρ : Measurable ρ) (hDτ : ∀ ω, D (τ ω) = ρ (D ω)) (hNτ : ∀ ω, τ ω ∈ N ↔ ω ∈ N)
    (hρρ : ∀ x, ρ (ρ x) = x) :
    ∃ p : X → ℝ, IsPosterior μ D N p ∧ ∀ x, p (ρ x) = p x := by
  have : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  set l : Measure X := μ.map D with hl
  set lN : Measure X := (μ.restrict N).map D with hlN
  have hac : lN ≪ l := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).map hD
  set q₀ : X → ℝ := fun x => (lN.rnDeriv l x).toReal with hq₀
  have hq₀m : Measurable q₀ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hle : lN ≤ l := Measure.map_mono Measure.restrict_le_self hD
  have hq₀1 : ∀ᵐ x ∂l, q₀ x ≤ 1 := (Measure.rnDeriv_le_one_of_le hle).mono fun x hx => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx
  set q : X → ℝ := fun x => min (q₀ x) 1 with hq
  have hqm : Measurable q := hq₀m.min measurable_const
  have hqq : ∀ᵐ x ∂l, q x = q₀ x := hq₀1.mono fun x hx => min_eq_left hx
  have hq0 : ∀ x, 0 ≤ q x := fun x => le_min ENNReal.toReal_nonneg zero_le_one
  have hq1 : ∀ x, q x ≤ 1 := fun x => min_le_right _ _
  have hqD : Integrable (fun ω => q (D ω)) μ := Integrable.of_bound
    (hqm.comp hD).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hq0 _)]; exact hq1 _)
  have hqe : ∀ g : X → ℝ, Measurable g →
      ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ = ∫ ω, q (D ω) * g (D ω) ∂μ := by
    intro g hg
    rw [integral_indicator hN, ← integral_map (φ := D) (f := fun x => q x * g x) hD.aemeasurable
      (hqm.mul hg).aestronglyMeasurable,
      integral_congr_ae (hqq.mono fun x hx => show q x * g x = q₀ x * g x by rw [hx]),
      integral_toReal_rnDeriv_mul hac, hlN,
      integral_map hD.aemeasurable hg.aestronglyMeasurable]
  have hqDτ : Integrable (fun ω => q (ρ (D ω))) μ := by
    have := hτ.integrable_comp_of_integrable hqD
    simpa only [Function.comp_def, hDτ] using this
  have sym : ∀ F : Ω → ℝ, Measurable F → ∫ ω, F (τ ω) ∂μ = ∫ ω, F ω ∂μ := by
    intro F hF
    rw [← integral_map (φ := τ) hτ.measurable.aemeasurable hF.aestronglyMeasurable, hτ.map_eq]
  have hqe' : ∀ g : X → ℝ, Measurable g →
      ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ = ∫ ω, q (ρ (D ω)) * g (D ω) ∂μ := by
    intro g hg
    have h₁ : ∫ ω, q (ρ (D ω)) * g (D ω) ∂μ = ∫ ω, q (D ω) * g (ρ (D ω)) ∂μ := by
      rw [← sym (fun ω => q (D ω) * g (ρ (D ω)))
        ((hqm.comp hD).mul (hg.comp (hρ.comp hD)))]
      simp only [hDτ, hρρ]
    have h₂ : ∫ ω, N.indicator (fun ω => g (ρ (D ω))) ω ∂μ =
        ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ := by
      rw [← sym (N.indicator fun ω => g (ρ (D ω))) ((hg.comp (hρ.comp hD)).indicator hN)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases a : ω ∈ N
      · simp [a, (hNτ ω).2 a, hDτ, hρρ]
      · have a' : τ ω ∉ N := fun c => a ((hNτ ω).1 c)
        simp [a, a']
    rw [h₁, ← hqe (fun x => g (ρ x)) (hg.comp hρ), h₂]
  refine ⟨fun x => (q x + q (ρ x)) / 2, ⟨(hqm.add (hqm.comp hρ)).div_const 2, fun x => ?_,
    fun x => ?_, ?_⟩, fun x => by simp only [hρρ]; ring⟩
  · have h₁ := hq0 x
    have h₂ := hq0 (ρ x)
    positivity
  · have h₁ := hq1 x
    have h₂ := hq1 (ρ x)
    linarith
  · rintro g hg ⟨C, hC⟩
    have i₁ : Integrable (fun ω => q (D ω) * g (D ω)) μ :=
      hqD.mul_bdd (c := C) (hg.comp hD).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => hC _)
    have i₂ : Integrable (fun ω => q (ρ (D ω)) * g (D ω)) μ :=
      hqDτ.mul_bdd (c := C) (hg.comp hD).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => hC _)
    have e : ∀ ω, (q (D ω) + q (ρ (D ω))) / 2 * g (D ω) =
        (q (D ω) * g (D ω) + q (ρ (D ω)) * g (D ω)) / 2 := fun ω => by ring
    simp only [e]
    rw [integral_div, integral_add i₁ i₂, ← hqe g hg, ← hqe' g hg]
    ring

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → X} {N P : Set Ω} {p : X → ℝ} {η : ℝ}

/-- The event of a vote. -/
def voteSet (D : Ω → X) (p : X → ℝ) (η : ℝ) : Set Ω := {ω | p (D ω) < η}

lemma measurableSet_voteSet (hD : Measurable D) (hp : IsPosterior μ D N p) :
    MeasurableSet (voteSet D p η) :=
  measurableSet_lt (hp.meas.comp hD) measurable_const

/-- On a vote, `N` has probability at most `η`. -/
lemma measure_vote_inter_le (hD : Measurable D) (hN : MeasurableSet N) (hp : IsPosterior μ D N p) :
    μ.real (voteSet D p η ∩ N) ≤ η * μ.real (voteSet D p η) := by
  classical
  have hV := measurableSet_voteSet (η := η) hD hp
  have hO : MeasurableSet {x | p x < η} := measurableSet_lt hp.meas measurable_const
  have h := hp.integral_eq ({x | p x < η}.indicator fun _ => 1) (measurable_const.indicator hO)
    ⟨1, fun x => by by_cases hx : p x < η <;> simp [hx]⟩
  have e₁ : ∫ ω, N.indicator (fun ω => {x | p x < η}.indicator (fun _ => (1 : ℝ)) (D ω)) ω ∂μ =
      μ.real (voteSet D p η ∩ N) := by
    rw [← integral_indicator_one (hV.inter hN)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases a : ω ∈ N <;> by_cases b : p (D ω) < η <;> simp [voteSet, a, b]
  have e₂ : η * μ.real (voteSet D p η) = ∫ ω, (voteSet D p η).indicator (fun _ => η) ω ∂μ := by
    rw [integral_indicator_const _ hV]; simp [mul_comm]
  rw [← e₁, h, e₂]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
    ((integrable_const _).indicator hV) (Filter.Eventually.of_forall fun ω => ?_)
  · exact mul_nonneg (hp.nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  · by_cases b : p (D ω) < η
    · simp [voteSet, b, b.le]
    · simp [voteSet, b]

/-- How often a vote is cast. -/
lemma one_sub_mul_measure_vote_le (hD : Measurable D) (hN : MeasurableSet N)
    (hp : IsPosterior μ D N p) : (1 - η) * μ.real (voteSet D p η) ≤ μ.real Nᶜ := by
  have h₁ := measure_vote_inter_le (η := η) hD hN hp
  have h₂ : μ.real (voteSet D p η) = μ.real (voteSet D p η ∩ N) + μ.real (voteSet D p η \ N) :=
    (measureReal_inter_add_sdiff hN).symm
  have h₃ : μ.real (voteSet D p η \ N) ≤ μ.real Nᶜ := measureReal_mono fun ω hω => hω.2
  linarith

/-- The cost of the votes cast on `N`. -/
theorem rootCost_vote_inter_le (hD : Measurable D) (hN : MeasurableSet N) (hη : 0 < η)
    (hp : IsPosterior μ D N p) :
    rootCost μ D (voteSet D p η ∩ N) ≤ √η * μ.real (voteSet D p η) := by
  classical
  have hV := measurableSet_voteSet (η := η) hD hp
  have hO : MeasurableSet {x | p x < η} := measurableSet_lt hp.meas measurable_const
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hw := (IsWeight.const (X := X) hs).ite hO (IsWeight.const (X := X) hε)
  refine (affinity_le hw).trans ?_
  have e₁ : ∫ ω, (voteSet D p η ∩ N).indicator
      (fun ω => (if D ω ∈ {x | p x < η} then √η else ε)⁻¹) ω ∂μ =
      (√η)⁻¹ * μ.real (voteSet D p η ∩ N) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (hV.inter hN)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases a : ω ∈ N <;> by_cases b : p (D ω) < η <;> simp [voteSet, a, b]
  have e₂ : ∫ ω, univ.indicator (fun ω => if D ω ∈ {x | p x < η} then √η else ε) ω ∂μ ≤
      √η * μ.real (voteSet D p η) + ε := by
    have h₁ : √η * μ.real (voteSet D p η) + ε =
        ∫ ω, ((voteSet D p η).indicator (fun _ => √η) ω + ε) ∂μ := by
      rw [integral_add ((integrable_const _).indicator hV) (integrable_const _),
        integral_indicator_const _ hV]
      simp [mul_comm]
    rw [h₁]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
      (((integrable_const _).indicator hV).add (integrable_const _))
      (Filter.Eventually.of_forall fun ω => ?_)
    · simpa using (hw.pos (D ω)).le
    · by_cases b : p (D ω) < η <;> simp [voteSet, b, hε.le]
  have h := measure_vote_inter_le (η := η) hD hN hp
  have h' : (√η)⁻¹ * μ.real (voteSet D p η ∩ N) ≤ √η * μ.real (voteSet D p η) := by
    rw [inv_mul_le_iff₀ hs, ← mul_assoc, Real.mul_self_sqrt hη.le]
    exact h
  unfold pairCost
  rw [e₁]
  linarith

/-- The cost of the votes missed on `P`. -/
theorem rootCost_missed_le (hD : Measurable D) (hP : MeasurableSet P) (hN : MeasurableSet N)
    (hη : 0 < η) (hp : IsPosterior μ D N p) :
    rootCost μ D (P \ voteSet D p η) ≤ (√η)⁻¹ * affinity μ D P N := by
  classical
  have hV := measurableSet_voteSet (η := η) hD hp
  have hO : MeasurableSet {x | p x < η} := measurableSet_lt hp.meas measurable_const
  have hs : 0 < √η := Real.sqrt_pos.2 hη
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := P) (N := N)
    (show 0 < √η * (ε / 2) by positivity)
  have hw := (IsWeight.const (X := X) hε).ite hO (hg.smul hs)
  refine (affinity_le hw).trans ?_
  have e₁ : ∫ ω, (P \ voteSet D p η).indicator
      (fun ω => (if D ω ∈ {x | p x < η} then ε else √η * g (D ω))⁻¹) ω ∂μ ≤
      (√η)⁻¹ * ∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => indicator_nonneg
      (fun ω _ => (inv_pos.2 (hw.pos (D ω))).le) _)
      (((hg.inv.integrable hD).indicator hP).const_mul _) (Filter.Eventually.of_forall fun ω => ?_)
    have q := inv_pos.2 (hg.pos (D ω))
    by_cases a : ω ∈ P <;> by_cases b : p (D ω) < η <;> simp [voteSet, a, b, mul_comm]
    positivity
  have e₂ : ∫ ω, univ.indicator (fun ω => if D ω ∈ {x | p x < η} then ε else √η * g (D ω)) ω ∂μ ≤
      (√η)⁻¹ * (∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ) + ε := by
    obtain ⟨δ, hδ, hb⟩ := hg.bdd
    have hgb : ∃ C, ∀ x, |g x| ≤ C := ⟨δ⁻¹, fun x => by
      rw [abs_of_pos (hg.pos x)]; exact (hb x).2⟩
    rw [hp.integral_eq g hg.meas hgb]
    have i₁ : Integrable (fun ω => p (D ω) * g (D ω)) μ :=
      (hp.integrable hD).mul_bdd (c := hgb.choose) (hg.meas.comp hD).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hgb.choose_spec _)
    have h₁ : (√η)⁻¹ * (∫ ω, p (D ω) * g (D ω) ∂μ) + ε =
        ∫ ω, ((√η)⁻¹ * (p (D ω) * g (D ω)) + ε) ∂μ := by
      rw [integral_add (i₁.const_mul _) (integrable_const _), integral_const_mul]
      simp
    rw [h₁]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
      ((i₁.const_mul _).add (integrable_const _)) (Filter.Eventually.of_forall fun ω => ?_)
    · simpa using (hw.pos (D ω)).le
    · have q := hg.pos (D ω)
      have q' := hp.nonneg (D ω)
      by_cases b : p (D ω) < η
      · simp only [indicator_univ, mem_setOf_eq, b, ite_true]
        have : 0 ≤ (√η)⁻¹ * (p (D ω) * g (D ω)) := by positivity
        linarith
      · simp only [indicator_univ, mem_setOf_eq, b, ite_false]
        have h₂ : √η * g (D ω) ≤ (√η)⁻¹ * (p (D ω) * g (D ω)) := by
          rw [le_inv_mul_iff₀ hs, ← mul_assoc, Real.mul_self_sqrt hη.le]
          exact mul_le_mul_of_nonneg_right (not_lt.1 b) q.le
        linarith
  unfold pairCost at h ⊢
  have h₃ : (√η)⁻¹ * (((∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ) +
      ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ) / 2) ≤ (√η)⁻¹ * affinity μ D P N + ε / 2 := by
    calc _ ≤ (√η)⁻¹ * (affinity μ D P N + √η * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h (inv_pos.2 hs).le
      _ = _ := by field_simp
  linarith

end BoseGas2D.Planar
