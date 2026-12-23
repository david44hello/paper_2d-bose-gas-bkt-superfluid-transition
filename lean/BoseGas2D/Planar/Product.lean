-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Affinity

/-!
# Functions of few coordinates under a product law

Functions of disjoint sets of coordinates are independent, and the law of a function of some
coordinates only involves the laws of these coordinates.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {ι : Type*} [Fintype ι] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Functions of disjoint sets of coordinates are independent. -/
lemma indepFun_of_dependsOn {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {S T : Set ι}
    (hST : Disjoint S T) {f : (ι → ℝ) → α} {g : (ι → ℝ) → β} (hf : Measurable f) (hg : Measurable g)
    (hfS : DependsOn f S) (hgT : DependsOn g T) : IndepFun f g (Measure.pi ν) := by
  classical
  have h := (iIndepFun_pi (μ := ν) (X := fun _ s => s) fun _ => aemeasurable_id).indepFun_finset
    S.toFinset T.toFinset (by simpa using hST) fun i => measurable_pi_apply i
  let ext (U : Set ι) (y : U.toFinset → ℝ) (i : ι) : ℝ := if h : i ∈ U.toFinset then y ⟨i, h⟩ else 0
  have hext : ∀ U : Set ι, Measurable (ext U) := fun U => measurable_pi_iff.2 fun i => by
    by_cases h : i ∈ U.toFinset
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have e₁ : f = (f ∘ ext S) ∘ fun (ω : ι → ℝ) (i : S.toFinset) => ω i := by
    funext ω
    refine hfS fun i hi => ?_
    simp [ext, hi]
  have e₂ : g = (g ∘ ext T) ∘ fun (ω : ι → ℝ) (i : T.toFinset) => ω i := by
    funext ω
    refine hgT fun i hi => ?_
    simp [ext, hi]
  rw [e₁, e₂]
  exact h.comp (hf.comp (hext S)) (hg.comp (hext T))

/-- The integral of a function of the coordinates in `S` only involves the laws of these. -/
lemma integral_congr_law {ν ν' : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ν' i)] {S : Set ι} (h : ∀ i ∈ S, ν i = ν' i)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℝ) → E} (hf : StronglyMeasurable f) (hfS : DependsOn f S) :
    ∫ ω, f ω ∂(Measure.pi ν) = ∫ ω, f ω ∂(Measure.pi ν') := by
  classical
  let cut (i : ι) (s : ℝ) : ℝ := if i ∈ S then s else 0
  have hcut : ∀ i, Measurable (cut i) := fun i => by
    by_cases h : i ∈ S
    · simp only [cut, if_pos h]; exact measurable_id
    · simp only [cut, if_neg h]; exact measurable_const
  have key : ∀ (κ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)],
      ∫ ω, f ω ∂(Measure.pi κ) = ∫ ω, f ω ∂(Measure.pi fun i => (κ i).map (cut i)) := by
    intro κ _
    have : ∀ i, IsProbabilityMeasure ((κ i).map (cut i)) := fun i =>
      (Measure.isProbabilityMeasure_map_iff (hcut i).aemeasurable).2 inferInstance
    have hm : Measurable fun (ω : ι → ℝ) (i : ι) => cut i (ω i) :=
      measurable_pi_iff.2 fun i => (hcut i).comp (measurable_pi_apply i)
    rw [← Measure.pi_map_pi fun i => (hcut i).aemeasurable,
      integral_map hm.aemeasurable hf.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => hfS fun i hi => ?_)
    simp [cut, hi]
  rw [key ν, key ν']
  congr 2
  funext i
  by_cases hi : i ∈ S
  · rw [h i hi]
  · have : cut i = fun _ => 0 := by funext s; simp [cut, hi]
    rw [this, Measure.map_const, Measure.map_const]
    simp

/-- A symmetric product law is invariant under reversal of all signs. -/
lemma measurePreserving_neg_pi {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (h : ∀ i, (ν i).map (fun s => -s) = ν i) :
    MeasurePreserving (fun ω : ι → ℝ => -ω) (Measure.pi ν) (Measure.pi ν) :=
  measurePreserving_pi ν ν (f := fun _ s => -s) fun i => ⟨measurable_neg, h i⟩

/-- An event in some coordinates is independent of an event and data in the others. -/
lemma freeOf_of_dependsOn {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {S T : Set ι}
    (hST : Disjoint S T) {B M : Set (ι → ℝ)} {D : (ι → ℝ) → α} (hB : MeasurableSet B)
    (hM : MeasurableSet M) (hD : Measurable D) (hBS : DependsOn (· ∈ B) S)
    (hMT : DependsOn (· ∈ M) T) (hDT : DependsOn D T) : FreeOf (Measure.pi ν) B M D := by
  classical
  have ind : ∀ F : (ι → ℝ) → ℝ, Measurable F → DependsOn F T →
      ∫ ω, B.indicator F ω ∂(Measure.pi ν) =
        (Measure.pi ν).real B * ∫ ω, F ω ∂(Measure.pi ν) := by
    intro F hF hFT
    have hBm : Measurable (B.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hB
    have hBd : DependsOn (B.indicator (fun _ => (1 : ℝ))) S := fun ω ω' h => by
      have h' : ω ∈ B ↔ ω' ∈ B := iff_of_eq (hBS h)
      by_cases a : ω ∈ B
      · simp [a, h'.1 a]
      · have a' : ω' ∉ B := fun c => a (h'.2 c)
        simp [a, a']
    have h := (indepFun_of_dependsOn (ν := ν) hST hBm hF hBd hFT).integral_mul_eq_mul_integral
      hBm.aestronglyMeasurable hF.aestronglyMeasurable
    have e₁ : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂(Measure.pi ν) = (Measure.pi ν).real B := by
      rw [integral_indicator_const _ hB]; simp
    rw [← e₁, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ B <;> simp [hω]
  intro f hf
  refine ⟨?_, ind _ (hf.comp hD) fun ω ω' h => by simp only [Function.comp, hDT h]⟩
  have hFT : DependsOn (M.indicator fun ω => f (D ω)) T := fun ω ω' h => by
    have h₁ : ω ∈ M ↔ ω' ∈ M := iff_of_eq (hMT h)
    have h₂ := hDT h
    by_cases a : ω ∈ M
    · simp [a, h₁.1 a, h₂]
    · have a' : ω' ∉ M := fun c => a (h₁.2 c)
      simp [a, a']
  rw [← ind (M.indicator fun ω => f (D ω)) ((hf.comp hD).indicator hM) hFT]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  by_cases a : ω ∈ M <;> by_cases b : ω ∈ B <;> simp [a, b]

end BoseGas2D.Planar
