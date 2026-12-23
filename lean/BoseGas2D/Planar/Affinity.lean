-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The square-root affinity of two events, given some data

For events `P`, `N` and data `D` the paper uses `E √(P(P | D) P(N | D))`, and with `N` the whole space
`a(U) = E √P(U | D)`. Both are the infimum, over positive functions `g` of the data, of
`E (1_P / g(D) + 1_N g(D)) / 2`, because `√(ab) = inf_g (a/g + b g)/2`. We take this infimum as the
definition. Then more data, unions of events, and independent factors are handled by a choice of `g`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Measurable functions with values between two positive constants. -/
structure IsWeight (g : X → ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ g x ∧ g x ≤ δ⁻¹

/-- `E (1_P / g(D) + 1_N g(D)) / 2`. -/
def pairCost (μ : Measure Ω) (D : Ω → X) (P N : Set Ω) (g : X → ℝ) : ℝ :=
  ((∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ) + ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ) / 2

/-- The affinity `E √(P(P | D) P(N | D))`, written as an infimum. -/
def affinity (μ : Measure Ω) (D : Ω → X) (P N : Set Ω) : ℝ :=
  sInf {c | ∃ g : X → ℝ, IsWeight g ∧ c = pairCost μ D P N g}

/-- The quantity `a(U) = E √P(U | D)`. -/
def rootCost (μ : Measure Ω) (D : Ω → X) (U : Set Ω) : ℝ := affinity μ D U univ

namespace IsWeight

variable {g g₁ g₂ : X → ℝ}

lemma pos (hg : IsWeight g) (x : X) : 0 < g x := by
  obtain ⟨δ, hδ, h⟩ := hg.bdd
  exact hδ.trans_le (h x).1

lemma const {c : ℝ} (hc : 0 < c) : IsWeight (fun _ : X => c) := by
  refine ⟨measurable_const, min c c⁻¹, by positivity, fun _ => ⟨min_le_left _ _, ?_⟩⟩
  rw [le_inv_comm₀ hc (by positivity)]
  exact min_le_right _ _

lemma of_bounds {a b : ℝ} (ha : 0 < a) (hm : Measurable g) (h : ∀ x, a ≤ g x ∧ g x ≤ b) :
    IsWeight g := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨hm, 1, one_pos, fun x => (hX.false x).elim⟩
  have hb : 0 < b := ha.trans_le ((h x₀).1.trans (h x₀).2)
  refine ⟨hm, min a b⁻¹, by positivity, fun x => ⟨(min_le_left _ _).trans (h x).1, (h x).2.trans ?_⟩⟩
  rw [le_inv_comm₀ hb (by positivity)]
  exact min_le_right _ _

lemma add (h₁ : IsWeight g₁) (h₂ : IsWeight g₂) : IsWeight fun x => g₁ x + g₂ x := by
  obtain ⟨δ₁, p₁, b₁⟩ := h₁.bdd
  obtain ⟨δ₂, p₂, b₂⟩ := h₂.bdd
  exact of_bounds (a := δ₁ + δ₂) (b := δ₁⁻¹ + δ₂⁻¹) (by positivity) (h₁.meas.add h₂.meas)
    fun x => ⟨add_le_add (b₁ x).1 (b₂ x).1, add_le_add (b₁ x).2 (b₂ x).2⟩

lemma mul (h₁ : IsWeight g₁) (h₂ : IsWeight g₂) : IsWeight fun x => g₁ x * g₂ x := by
  obtain ⟨δ₁, p₁, b₁⟩ := h₁.bdd
  obtain ⟨δ₂, p₂, b₂⟩ := h₂.bdd
  exact of_bounds (a := δ₁ * δ₂) (b := δ₁⁻¹ * δ₂⁻¹) (by positivity) (h₁.meas.mul h₂.meas)
    fun x => ⟨mul_le_mul (b₁ x).1 (b₂ x).1 p₂.le (h₁.pos x).le,
      mul_le_mul (b₁ x).2 (b₂ x).2 (h₂.pos x).le (by positivity)⟩

lemma smul {c : ℝ} (hc : 0 < c) (h : IsWeight g) : IsWeight fun x => c * g x :=
  (const hc).mul h

lemma inv (h : IsWeight g) : IsWeight fun x => (g x)⁻¹ := by
  obtain ⟨δ, p, b⟩ := h.bdd
  exact ⟨h.meas.inv, δ, p, fun x =>
    ⟨(le_inv_comm₀ p (h.pos x)).2 (b x).2, (inv_le_inv₀ (h.pos x) p).2 (b x).1⟩⟩

lemma comp {φ : Y → X} (h : IsWeight g) (hφ : Measurable φ) : IsWeight fun y => g (φ y) := by
  obtain ⟨δ, p, b⟩ := h.bdd
  exact ⟨h.meas.comp hφ, δ, p, fun y => b _⟩

open Classical in
lemma ite {S : Set X} (hS : MeasurableSet S) (h₁ : IsWeight g₁) (h₂ : IsWeight g₂) :
    IsWeight fun x => if x ∈ S then g₁ x else g₂ x := by
  obtain ⟨δ₁, p₁, b₁⟩ := h₁.bdd
  obtain ⟨δ₂, p₂, b₂⟩ := h₂.bdd
  refine of_bounds (a := min δ₁ δ₂) (b := max δ₁⁻¹ δ₂⁻¹) (by positivity)
    (Measurable.ite hS h₁.meas h₂.meas) fun x => ?_
  by_cases hx : x ∈ S
  · simp only [hx, if_true]
    exact ⟨(min_le_left _ _).trans (b₁ x).1, (b₁ x).2.trans (le_max_left _ _)⟩
  · simp only [hx, if_false]
    exact ⟨(min_le_right _ _).trans (b₂ x).1, (b₂ x).2.trans (le_max_right _ _)⟩

lemma integrable {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → X} (h : IsWeight g)
    (hD : Measurable D) : Integrable (fun ω => g (D ω)) μ := by
  obtain ⟨δ, p, b⟩ := h.bdd
  refine Integrable.of_bound (h.meas.comp hD).aestronglyMeasurable δ⁻¹ (Filter.Eventually.of_forall
    fun ω => ?_)
  rw [Real.norm_of_nonneg (h.pos _).le]
  exact (b _).2

end IsWeight

section

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Ω → X} {P P' N N' : Set Ω} {g : X → ℝ}

omit [IsProbabilityMeasure μ] in
lemma integral_indicator_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (S : Set Ω) :
    0 ≤ ∫ ω, S.indicator f ω ∂μ :=
  integral_nonneg fun _ => indicator_nonneg (fun ω _ => hf ω) _

lemma pairCost_nonneg (hg : IsWeight g) : 0 ≤ pairCost μ D P N g := by
  have h₁ : 0 ≤ ∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (inv_pos.2 (hg.pos _)).le) P
  have h₂ : 0 ≤ ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (hg.pos _).le) N
  unfold pairCost
  linarith

lemma affinity_nonneg : 0 ≤ affinity μ D P N :=
  Real.sInf_nonneg (by rintro c ⟨g, hg, rfl⟩; exact pairCost_nonneg hg)

lemma affinity_le (hg : IsWeight g) : affinity μ D P N ≤ pairCost μ D P N g :=
  csInf_le ⟨0, by rintro c ⟨g, hg, rfl⟩; exact pairCost_nonneg hg⟩ ⟨g, hg, rfl⟩

omit [IsProbabilityMeasure μ] in
lemma exists_weight {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, IsWeight g ∧ pairCost μ D P N g ≤ affinity μ D P N + ε := by
  obtain ⟨c, ⟨g, hg, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
    (s := {c | ∃ g : X → ℝ, IsWeight g ∧ c = pairCost μ D P N g})
    ⟨_, fun _ => 1, IsWeight.const one_pos, rfl⟩ (lt_add_of_pos_right (affinity μ D P N) hε)
  exact ⟨g, hg, hc.le⟩

lemma rootCost_nonneg : 0 ≤ rootCost μ D P := affinity_nonneg

/-- The affinity is symmetric in the two events. -/
lemma affinity_comm : affinity μ D P N = affinity μ D N P := by
  have key : ∀ P N : Set Ω, affinity μ D P N ≤ affinity μ D N P := by
    intro P N
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := N) (N := P) hε
    refine (affinity_le hg.inv).trans (le_trans (le_of_eq ?_) h)
    simp only [pairCost, inv_inv]
    ring
  exact le_antisymm (key _ _) (key _ _)

/-- Larger events have a larger affinity. Null sets do not matter. -/
lemma affinity_mono_ae (hD : Measurable D) (hP' : MeasurableSet P') (hN' : MeasurableSet N')
    (h₁ : ∀ᵐ ω ∂μ, ω ∈ P → ω ∈ P') (h₂ : ∀ᵐ ω ∂μ, ω ∈ N → ω ∈ N') :
    affinity μ D P N ≤ affinity μ D P' N' := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := P') (N := N') hε
  refine (affinity_le hg).trans (le_trans ?_ h)
  have key : ∀ (f : Ω → ℝ), (∀ ω, 0 < f ω) → Integrable f μ → ∀ (A A' : Set Ω), MeasurableSet A' →
      (∀ᵐ ω ∂μ, ω ∈ A → ω ∈ A') → ∫ ω, A.indicator f ω ∂μ ≤ ∫ ω, A'.indicator f ω ∂μ := by
    intro f hf hfi A A' hA' hAA
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun ω => indicator_nonneg (fun ω _ => (hf ω).le) _)
      (hfi.indicator hA') (hAA.mono fun ω hω => ?_)
    by_cases a : ω ∈ A
    · simp [a, hω a]
    · simpa [a] using indicator_nonneg (fun ω _ => (hf ω).le) ω
  have a₁ := key (fun ω => (g (D ω))⁻¹) (fun ω => inv_pos.2 (hg.pos _)) (hg.inv.integrable hD)
    P P' hP' h₁
  have a₂ := key (fun ω => g (D ω)) (fun ω => hg.pos _) (hg.integrable hD) N N' hN' h₂
  unfold pairCost
  linarith

/-- Larger events have a larger affinity. -/
lemma affinity_mono (hD : Measurable D) (hP' : MeasurableSet P') (hN' : MeasurableSet N')
    (h₁ : P ⊆ P') (h₂ : N ⊆ N') : affinity μ D P N ≤ affinity μ D P' N' :=
  affinity_mono_ae hD hP' hN' (Filter.Eventually.of_forall h₁) (Filter.Eventually.of_forall h₂)

/-- The probability of an event is at most its root cost. -/
lemma measure_le_rootCost (hD : Measurable D) (hP : MeasurableSet P) :
    μ.real P ≤ rootCost μ D P := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := P) (N := univ) hε
  refine le_trans ?_ h
  have i₁ := (hg.inv.integrable (μ := μ) hD).indicator hP
  have i₂ := (hg.integrable (μ := μ) hD).indicator MeasurableSet.univ
  unfold pairCost
  rw [← integral_add i₁ i₂, ← integral_div, ← integral_indicator_one hP]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ω => indicator_nonneg (fun _ _ => zero_le_one) _)
    ((i₁.add i₂).div_const 2) (Filter.Eventually.of_forall fun ω => ?_)
  have p := hg.pos (D ω)
  by_cases a : ω ∈ P
  · have q : 2 ≤ (g (D ω))⁻¹ + g (D ω) := by
      have : (g (D ω))⁻¹ * g (D ω) = 1 := inv_mul_cancel₀ p.ne'
      nlinarith [sq_nonneg ((g (D ω))⁻¹ - g (D ω)), inv_pos.2 p,
        sq_nonneg ((g (D ω))⁻¹ + g (D ω) - 2)]
    simp only [a, indicator_of_mem, Pi.one_apply, indicator_univ]
    linarith
  · simp only [a, not_false_eq_true, indicator_of_notMem, indicator_univ, zero_add]
    positivity

/-- More data can only lower the affinity (conditional Jensen). -/
lemma affinity_anti {D' : Ω → Y} {φ : Y → X} (hφ : Measurable φ) (hDD : ∀ ω, D ω = φ (D' ω)) :
    affinity μ D' P N ≤ affinity μ D P N := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := P) (N := N) hε
  refine (affinity_le (hg.comp hφ)).trans (le_trans (le_of_eq ?_) h)
  simp only [pairCost, hDD]

/-- Subadditivity in the first event. -/
lemma affinity_union_le (hD : Measurable D) (hP : MeasurableSet P) (hP' : MeasurableSet P')
    (hN : MeasurableSet N) :
    affinity μ D (P ∪ P') N ≤ affinity μ D P N + affinity μ D P' N := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g₁, hg₁, h₁⟩ := exists_weight (μ := μ) (D := D) (P := P) (N := N) (half_pos hε)
  obtain ⟨g₂, hg₂, h₂⟩ := exists_weight (μ := μ) (D := D) (P := P') (N := N) (half_pos hε)
  refine (affinity_le (hg₁.add hg₂)).trans ?_
  have i₁ := (hg₁.inv.integrable (μ := μ) hD).indicator hP
  have i₂ := (hg₂.inv.integrable (μ := μ) hD).indicator hP'
  have j₁ := (hg₁.integrable (μ := μ) hD).indicator hN
  have j₂ := (hg₂.integrable (μ := μ) hD).indicator hN
  have e₁ : ∫ ω, (P ∪ P').indicator (fun ω => (g₁ (D ω) + g₂ (D ω))⁻¹) ω ∂μ ≤
      (∫ ω, P.indicator (fun ω => (g₁ (D ω))⁻¹) ω ∂μ) +
        ∫ ω, P'.indicator (fun ω => (g₂ (D ω))⁻¹) ω ∂μ := by
    rw [← integral_add i₁ i₂]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => indicator_nonneg
      (fun ω _ => (inv_pos.2 ((hg₁.add hg₂).pos _)).le) _) (i₁.add i₂)
      (Filter.Eventually.of_forall fun ω => ?_)
    have p₁ := hg₁.pos (D ω)
    have p₂ := hg₂.pos (D ω)
    have q₁ : (g₁ (D ω) + g₂ (D ω))⁻¹ ≤ (g₁ (D ω))⁻¹ := inv_anti₀ p₁ (by linarith)
    have q₂ : (g₁ (D ω) + g₂ (D ω))⁻¹ ≤ (g₂ (D ω))⁻¹ := inv_anti₀ p₂ (by linarith)
    have r₁ := inv_pos.2 p₁
    have r₂ := inv_pos.2 p₂
    by_cases a : ω ∈ P <;> by_cases b : ω ∈ P' <;> simp [a, b] <;> linarith
  have e₂ : ∫ ω, N.indicator (fun ω => g₁ (D ω) + g₂ (D ω)) ω ∂μ =
      (∫ ω, N.indicator (fun ω => g₁ (D ω)) ω ∂μ) + ∫ ω, N.indicator (fun ω => g₂ (D ω)) ω ∂μ := by
    rw [← integral_add j₁ j₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases a : ω ∈ N <;> simp [a]
  unfold pairCost at h₁ h₂ ⊢
  linarith

lemma affinity_union_right_le (hD : Measurable D) (hP : MeasurableSet P) (hN : MeasurableSet N)
    (hN' : MeasurableSet N') :
    affinity μ D P (N ∪ N') ≤ affinity μ D P N + affinity μ D P N' := by
  rw [affinity_comm, affinity_comm (P := P) (N := N), affinity_comm (P := P) (N := N')]
  exact affinity_union_le hD hN hN' hP

lemma affinity_empty : affinity μ D ∅ N ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (affinity_le (IsWeight.const hε)).trans ?_
  have h : ∫ ω, N.indicator (fun _ => ε) ω ∂μ ≤ ε := by
    calc ∫ ω, N.indicator (fun _ => ε) ω ∂μ ≤ ∫ _, ε ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => indicator_nonneg
            (fun ω _ => hε.le) _) (integrable_const _) (Filter.Eventually.of_forall fun ω => ?_)
          exact indicator_le_self' (fun _ _ => hε.le) ω
      _ = ε := by simp
  unfold pairCost
  simp only [indicator_empty, integral_zero]
  linarith

/-- Subadditivity over a finite family. -/
lemma affinity_biUnion_le {ι : Type*} (hD : Measurable D) (hN : MeasurableSet N) (s : Finset ι)
    (Q : ι → Set Ω) (hQ : ∀ i ∈ s, MeasurableSet (Q i)) :
    affinity μ D (⋃ i ∈ s, Q i) N ≤ ∑ i ∈ s, affinity μ D (Q i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affinity_empty
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine (affinity_union_le hD (hQ a (Finset.mem_insert_self _ _))
      (Finset.measurableSet_biUnion _ fun i hi => hQ i (Finset.mem_insert_of_mem hi)) hN).trans ?_
    exact add_le_add le_rfl (ih fun i hi => hQ i (Finset.mem_insert_of_mem hi))

/-- An event that is a function of the data may be moved from one side to the other. -/
lemma affinity_inter_data_le (hD : Measurable D) {O : Set X} (hO : MeasurableSet O)
    (hP : MeasurableSet P) (hN : MeasurableSet N) :
    affinity μ D (P ∩ D ⁻¹' O) N ≤ affinity μ D P (N ∩ D ⁻¹' O) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := P) (N := N ∩ D ⁻¹' O) (half_pos hε)
  have hw := hg.ite hO (IsWeight.const (X := X) hε)
  refine (affinity_le hw).trans ?_
  have e₁ : ∫ ω, (P ∩ D ⁻¹' O).indicator (fun ω => (if D ω ∈ O then g (D ω) else ε)⁻¹) ω ∂μ ≤
      ∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => indicator_nonneg
      (fun ω _ => (inv_pos.2 (hw.pos (D ω))).le) _) ((hg.inv.integrable hD).indicator hP)
      (Filter.Eventually.of_forall fun ω => ?_)
    have p := inv_pos.2 (hg.pos (D ω))
    by_cases a : ω ∈ P <;> by_cases b : D ω ∈ O <;> simp [a, b]
    exact p.le |> fun h => by simpa using h
  have e₂ : ∫ ω, N.indicator (fun ω => if D ω ∈ O then g (D ω) else ε) ω ∂μ ≤
      (∫ ω, (N ∩ D ⁻¹' O).indicator (fun ω => g (D ω)) ω ∂μ) + ε := by
    have i₁ := (hg.integrable (μ := μ) hD).indicator (hN.inter (hD hO))
    calc _ ≤ ∫ ω, ((N ∩ D ⁻¹' O).indicator (fun ω => g (D ω)) ω + ε) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => indicator_nonneg
            (fun ω _ => (hw.pos (D ω)).le) _) (i₁.add (integrable_const _))
            (Filter.Eventually.of_forall fun ω => ?_)
          have p := hg.pos (D ω)
          by_cases a : ω ∈ N <;> by_cases b : D ω ∈ O <;> simp [a, b, hε.le]
      _ = _ := by rw [integral_add i₁ (integrable_const _)]; simp
  unfold pairCost at h ⊢
  linarith

end

section Factor

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The scaling behind all product bounds. -/
lemma exists_scale {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ (s⁻¹ * a + s * c) / 2 ≤ √(a * c) + ε := by
  rcases ha.eq_or_lt with rfl | ha
  · refine ⟨ε / c, by positivity, ?_⟩
    have : ε / c * c = ε := by field_simp
    simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_add, this]
    linarith
  · refine ⟨√(a / c), by positivity, ?_⟩
    have h₁ : (√(a / c))⁻¹ * a = √(a * c) := by
      rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le, inv_div]
      field_simp
      rw [Real.sq_sqrt ha.le]
    have h₂ : √(a / c) * c = √(a * c) := by
      rw [Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
      field_simp
      rw [Real.sq_sqrt hc.le]
    rw [h₁, h₂]
    linarith

/-- Any weight bounds the affinity by the geometric mean of its two integrals. -/
lemma affinity_le_sqrt {D : Ω → X} {P N : Set Ω} {g : X → ℝ} (hg : IsWeight g) {a c : ℝ}
    (ha : ∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ ≤ a)
    (hc : ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ ≤ c) (ha₀ : 0 ≤ a) (hc₀ : 0 ≤ c) :
    affinity μ D P N ≤ √(a * c) := by
  -- first with `c + ε` in place of `c`, then let `ε` tend to zero
  have key : ∀ ε : ℝ, 0 < ε → affinity μ D P N ≤ √(a * (c + ε)) + ε := by
    intro ε hε
    obtain ⟨s, hs, h⟩ := exists_scale ha₀ (add_pos_of_nonneg_of_pos hc₀ hε) hε
    refine (affinity_le (hg.smul hs)).trans (le_trans ?_ h)
    have e₁ : ∫ ω, P.indicator (fun ω => (s * g (D ω))⁻¹) ω ∂μ =
        s⁻¹ * ∫ ω, P.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases a : ω ∈ P <;> simp [a, mul_comm]
    have e₂ : ∫ ω, N.indicator (fun ω => s * g (D ω)) ω ∂μ =
        s * ∫ ω, N.indicator (fun ω => g (D ω)) ω ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases a : ω ∈ N <;> simp [a]
    unfold pairCost
    rw [e₁, e₂]
    have := inv_pos.2 hs
    gcongr
    linarith
  have lim : Filter.Tendsto (fun ε : ℝ => √(a * (c + ε)) + ε) (nhdsWithin 0 (Ioi 0))
      (nhds (√(a * c))) := by
    have : ContinuousAt (fun ε : ℝ => √(a * (c + ε)) + ε) 0 := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto lim (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => key ε hε)

/-- Independence of the event `B` from the pair (event `M`, data `D`), in the form used below. -/
def FreeOf (μ : Measure Ω) (B M : Set Ω) (D : Ω → X) : Prop :=
  ∀ f : X → ℝ, Measurable f →
    (∫ ω, (M ∩ B).indicator (fun ω => f (D ω)) ω ∂μ =
        μ.real B * ∫ ω, M.indicator (fun ω => f (D ω)) ω ∂μ) ∧
      ∫ ω, B.indicator (fun ω => f (D ω)) ω ∂μ = μ.real B * ∫ ω, f (D ω) ∂μ

variable {D : Ω → X} {D' : Ω → Y} {φ : Y → X} {M B : Set Ω}

private lemma sqrt_two_mul {t : ℝ} (ht : 0 ≤ t) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    √(t * u * v) ≤ √t * ((u + v) / 2) := by
  rw [mul_assoc, Real.sqrt_mul ht]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (u - v)]

/-- First inequality behind (3.2): `E √P(M ∩ B | F) ≤ √P(B) · E √P(M | D)` when the data `D` are part
of `F` and `B` is independent of `(M, D)`. -/
theorem rootCost_inter_le (hφ : Measurable φ) (hDD : ∀ ω, D ω = φ (D' ω))
    (hB : FreeOf μ B M D) :
    rootCost μ D' (M ∩ B) ≤ √(μ.real B) * rootCost μ D M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := M) (N := univ) hε
  have ha : 0 ≤ ∫ ω, M.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (inv_pos.2 (hg.pos _)).le) M
  have hc : 0 ≤ ∫ ω, univ.indicator (fun ω => g (D ω)) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (hg.pos _).le) univ
  have h₁ : affinity μ D' (M ∩ B) univ ≤ √(μ.real B *
      (∫ ω, M.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ) * ∫ ω, univ.indicator (fun ω => g (D ω)) ω ∂μ) := by
    refine (affinity_anti hφ hDD).trans (affinity_le_sqrt hg ?_ le_rfl (by positivity) hc)
    exact ((hB _ hg.inv.meas).1).le
  have hs : √(μ.real B) ≤ 1 := Real.sqrt_le_one.2 measureReal_le_one
  calc rootCost μ D' (M ∩ B) ≤ _ := h₁
    _ ≤ √(μ.real B) * pairCost μ D M univ g := sqrt_two_mul measureReal_nonneg ha hc
    _ ≤ √(μ.real B) * (rootCost μ D M + ε) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ √(μ.real B) * rootCost μ D M + ε := by nlinarith [Real.sqrt_nonneg (μ.real B)]

/-- Second inequality behind (3.2): `E √(P(M | F) P(B | F)) ≤ √P(B) · E √P(M | D)`. -/
theorem affinity_free_le (hφ : Measurable φ) (hDD : ∀ ω, D ω = φ (D' ω))
    (hB : FreeOf μ B M D) :
    affinity μ D' M B ≤ √(μ.real B) * rootCost μ D M := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, hg, h⟩ := exists_weight (μ := μ) (D := D) (P := M) (N := univ) hε
  have ha : 0 ≤ ∫ ω, M.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (inv_pos.2 (hg.pos _)).le) M
  have hc : 0 ≤ ∫ ω, univ.indicator (fun ω => g (D ω)) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (hg.pos _).le) univ
  have h₁ : affinity μ D' M B ≤ √((∫ ω, M.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ) *
      (μ.real B * ∫ ω, univ.indicator (fun ω => g (D ω)) ω ∂μ)) := by
    refine (affinity_anti hφ hDD).trans (affinity_le_sqrt hg le_rfl ?_ ha (by positivity))
    rw [(hB _ hg.meas).2]
    simp
  have hs : √(μ.real B) ≤ 1 := Real.sqrt_le_one.2 measureReal_le_one
  calc affinity μ D' M B ≤ _ := h₁
    _ = √(μ.real B * (∫ ω, M.indicator (fun ω => (g (D ω))⁻¹) ω ∂μ) *
          ∫ ω, univ.indicator (fun ω => g (D ω)) ω ∂μ) := by ring_nf
    _ ≤ √(μ.real B) * pairCost μ D M univ g := sqrt_two_mul measureReal_nonneg ha hc
    _ ≤ √(μ.real B) * (rootCost μ D M + ε) := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ ≤ √(μ.real B) * rootCost μ D M + ε := by nlinarith [Real.sqrt_nonneg (μ.real B)]

/-- Two independent pairs (event, data): the costs multiply. -/
theorem rootCost_inter_mul_le {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {D₁ : Ω → X₁} {D₂ : Ω → X₂} {φ₁ : Y → X₁} {φ₂ : Y → X₂} {M₁ M₂ : Set Ω}
    (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) (h₁ : ∀ ω, D₁ ω = φ₁ (D' ω))
    (h₂ : ∀ ω, D₂ ω = φ₂ (D' ω))
    (ind : ∀ (f₁ : X₁ → ℝ) (f₂ : X₂ → ℝ), Measurable f₁ → Measurable f₂ →
      (∫ ω, M₁.indicator (fun ω => f₁ (D₁ ω)) ω * M₂.indicator (fun ω => f₂ (D₂ ω)) ω ∂μ =
        (∫ ω, M₁.indicator (fun ω => f₁ (D₁ ω)) ω ∂μ) *
          ∫ ω, M₂.indicator (fun ω => f₂ (D₂ ω)) ω ∂μ) ∧
      ∫ ω, f₁ (D₁ ω) * f₂ (D₂ ω) ∂μ = (∫ ω, f₁ (D₁ ω) ∂μ) * ∫ ω, f₂ (D₂ ω) ∂μ) :
    rootCost μ D' (M₁ ∩ M₂) ≤ rootCost μ D₁ M₁ * rootCost μ D₂ M₂ := by
  have n₁ : 0 ≤ rootCost μ D₁ M₁ := rootCost_nonneg
  have n₂ : 0 ≤ rootCost μ D₂ M₂ := rootCost_nonneg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set s := rootCost μ D₁ M₁ + rootCost μ D₂ M₂ + 1 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨δ, hδ, hδ1, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * s ≤ ε :=
    ⟨min 1 (ε / s), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0.le).trans (by field_simp; exact le_rfl)⟩
  obtain ⟨g₁, hg₁, k₁⟩ := exists_weight (μ := μ) (D := D₁) (P := M₁) (N := univ) hδ
  obtain ⟨g₂, hg₂, k₂⟩ := exists_weight (μ := μ) (D := D₂) (P := M₂) (N := univ) hδ
  have hw := (hg₁.comp hφ₁).mul (hg₂.comp hφ₂)
  have a₁ : 0 ≤ ∫ ω, M₁.indicator (fun ω => (g₁ (D₁ ω))⁻¹) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (inv_pos.2 (hg₁.pos _)).le) M₁
  have a₂ : 0 ≤ ∫ ω, M₂.indicator (fun ω => (g₂ (D₂ ω))⁻¹) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (inv_pos.2 (hg₂.pos _)).le) M₂
  have c₁ : 0 ≤ ∫ ω, univ.indicator (fun ω => g₁ (D₁ ω)) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (hg₁.pos _).le) univ
  have c₂ : 0 ≤ ∫ ω, univ.indicator (fun ω => g₂ (D₂ ω)) ω ∂μ :=
    integral_indicator_nonneg (fun ω => (hg₂.pos _).le) univ
  have e₁ : ∫ ω, (M₁ ∩ M₂).indicator (fun ω => (g₁ (φ₁ (D' ω)) * g₂ (φ₂ (D' ω)))⁻¹) ω ∂μ ≤
      (∫ ω, M₁.indicator (fun ω => (g₁ (D₁ ω))⁻¹) ω ∂μ) *
        ∫ ω, M₂.indicator (fun ω => (g₂ (D₂ ω))⁻¹) ω ∂μ := by
    rw [← (ind _ _ hg₁.inv.meas hg₂.inv.meas).1]
    refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_))
    by_cases a : ω ∈ M₁ <;> by_cases b : ω ∈ M₂ <;> simp [a, b, h₁, h₂, mul_comm]
  have e₂ : ∫ ω, univ.indicator (fun ω => g₁ (φ₁ (D' ω)) * g₂ (φ₂ (D' ω))) ω ∂μ ≤
      (∫ ω, univ.indicator (fun ω => g₁ (D₁ ω)) ω ∂μ) *
        ∫ ω, univ.indicator (fun ω => g₂ (D₂ ω)) ω ∂μ := by
    simp only [indicator_univ, ← h₁, ← h₂]
    exact (ind _ _ hg₁.meas hg₂.meas).2.le
  have h := affinity_le_sqrt hw e₁ e₂ (by positivity) (by positivity)
  have p₁ := pairCost_nonneg (μ := μ) (D := D₁) (P := M₁) (N := univ) hg₁
  have p₂ := pairCost_nonneg (μ := μ) (D := D₂) (P := M₂) (N := univ) hg₂
  calc rootCost μ D' (M₁ ∩ M₂) ≤ _ := h
    _ ≤ pairCost μ D₁ M₁ univ g₁ * pairCost μ D₂ M₂ univ g₂ := by
        rw [Real.sqrt_le_left (by positivity)]
        unfold pairCost
        generalize (∫ ω, M₁.indicator (fun ω => (g₁ (D₁ ω))⁻¹) ω ∂μ) = x₁ at *
        generalize (∫ ω, M₂.indicator (fun ω => (g₂ (D₂ ω))⁻¹) ω ∂μ) = x₂ at *
        generalize (∫ ω, univ.indicator (fun ω => g₁ (D₁ ω)) ω ∂μ) = y₁ at *
        generalize (∫ ω, univ.indicator (fun ω => g₂ (D₂ ω)) ω ∂μ) = y₂ at *
        have t₁ : x₁ * y₁ ≤ ((x₁ + y₁) / 2) ^ 2 := by nlinarith [sq_nonneg (x₁ - y₁)]
        have t₂ : x₂ * y₂ ≤ ((x₂ + y₂) / 2) ^ 2 := by nlinarith [sq_nonneg (x₂ - y₂)]
        calc x₁ * x₂ * (y₁ * y₂) = (x₁ * y₁) * (x₂ * y₂) := by ring
          _ ≤ ((x₁ + y₁) / 2) ^ 2 * ((x₂ + y₂) / 2) ^ 2 :=
              mul_le_mul t₁ t₂ (by positivity) (by positivity)
          _ = _ := by ring
    _ ≤ (rootCost μ D₁ M₁ + δ) * (rootCost μ D₂ M₂ + δ) :=
        mul_le_mul k₁ k₂ p₂ (by positivity)
    _ ≤ rootCost μ D₁ M₁ * rootCost μ D₂ M₂ + ε := by nlinarith

end Factor

end BoseGas2D.Planar
