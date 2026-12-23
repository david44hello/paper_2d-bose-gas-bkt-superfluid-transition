-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveArms

/-!
# The greatest good set of marked legs

A set `G` of marked legs is good if every leg in it is not crowded, confined and passes the tests
against the legs outside `G`, and if the middle points in `G` are separated. The union of good sets is
good. The event that `G` is the greatest good set is an event for the legs outside `G`, together with
tests of the single legs in `G` and the separation of their middle points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The condition on the anchors of the leg `i`. -/
def AnchorOK (L s r₀ : ℝ) (K : ℕ) (A b : ι → Plane) (σ : Finset ι) (i : ι) : Prop :=
  IsCapped L s K A b σ i ∧
    ∀ i', i' ≠ i → r₀ < torusNorm L (A i - A i') ∧ r₀ < torusNorm L (b i - b i')

/-- The middle points of the legs in `G` are separated. -/
def Sep (L r₀ : ℝ) (y : ι → Plane) (G : Finset ι) : Prop :=
  ∀ i ∈ G, ∀ i' ∈ G, i ≠ i' → r₀ < torusNorm L (y i - y i')

/-- The conditions on the single leg `i` against the obstacles `O`. -/
structure Legal (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (σ O : Finset ι) (i : ι) : Prop where
  anchor : AnchorOK L s r₀ K (fun i => P i 0) b σ i
  conf : Confined (10 * s) (P i) ∧ Confined (10 * s) (Q i)
  tests : PassesTests v L h m s r₀ P Q b O i (Q i 0)

/-- Good sets of marked legs. -/
structure IsGood (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (σ G : Finset ι) : Prop where
  sub : G ⊆ σ
  legal : ∀ i ∈ G, Legal v L h m s r₀ K P Q b σ Gᶜ i
  sep : Sep L r₀ (fun i => Q i 0) G

/-- No set of further legs can be added to `G`. -/
def IsClosed (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (σ G : Finset ι) : Prop :=
  ∀ E : Finset ι, ¬(E ⊆ σ \ G ∧ E.Nonempty ∧ (∀ i ∈ E, Legal v L h m s r₀ K P Q b σ (G ∪ E)ᶜ i) ∧
    Sep L r₀ (fun i => Q i 0) E)

open Classical in
/-- The greatest good set. -/
def survivors (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (σ : Finset ι) : Finset ι :=
  (Finset.univ.filter fun G => IsGood v L h m s r₀ K P Q b σ G).sup id

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m : ℕ} {s r₀ : ℝ} {K : ℕ} {P Q P' Q' : ι → Fin (j + 1) → Plane}
  {A b y : ι → Plane} {σ G G' : Finset ι}

theorem sep_symm (L r₀ : ℝ) (x y : Plane) (h : r₀ < torusNorm L (x - y)) : r₀ < torusNorm L (y - x) := by
  rwa [← torusNorm_neg, neg_sub]

theorem Legal.mono (hh : 0 ≤ h) {O O' : Finset ι} (hO : O ⊆ O') {i : ι}
    (H : Legal v L h m s r₀ K P Q b σ O' i) : Legal v L h m s r₀ K P Q b σ O i :=
  ⟨H.anchor, H.conf, passesTests_mono hh hO H.tests⟩

theorem isGood_empty : IsGood v L h m s r₀ K P Q b σ ∅ :=
  ⟨Finset.empty_subset _, by simp, by simp [Sep]⟩

theorem IsGood.sep_of_notMem (H : IsGood v L h m s r₀ K P Q b σ G) {i i' : ι} (hi : i ∈ G) (hi' : i' ∉ G) :
    r₀ < torusNorm L (Q i 0 - Q i' 0) :=
  (H.legal i hi).tests.separated i' (Finset.mem_compl.2 hi')

theorem IsGood.union (hh : 0 ≤ h) (H : IsGood v L h m s r₀ K P Q b σ G)
    (H' : IsGood v L h m s r₀ K P Q b σ G') : IsGood v L h m s r₀ K P Q b σ (G ∪ G') where
  sub := Finset.union_subset H.sub H'.sub
  legal i hi := by
    rcases Finset.mem_union.1 hi with hi | hi
    · exact (H.legal i hi).mono hh (Finset.compl_subset_compl.2 Finset.subset_union_left)
    · exact (H'.legal i hi).mono hh (Finset.compl_subset_compl.2 Finset.subset_union_right)
  sep i hi i' hi' hne := by
    rcases Finset.mem_union.1 hi with h1 | h1
    · by_cases h2 : i' ∈ G
      · exact H.sep i h1 i' h2 hne
      · exact H.sep_of_notMem h1 h2
    · by_cases h2 : i' ∈ G'
      · exact H'.sep i h1 i' h2 hne
      · exact H'.sep_of_notMem h1 h2

theorem isGood_survivors (hh : 0 ≤ h) :
    IsGood v L h m s r₀ K P Q b σ (survivors v L h m s r₀ K P Q b σ) := by
  classical
  unfold survivors
  refine Finset.sup_induction (p := IsGood v L h m s r₀ K P Q b σ) isGood_empty
    (fun G hG G' hG' => hG.union hh hG') fun G hG => ?_
  exact (Finset.mem_filter.1 hG).2

theorem IsGood.subset_survivors (H : IsGood v L h m s r₀ K P Q b σ G) :
    G ⊆ survivors v L h m s r₀ K P Q b σ := by
  classical
  unfold survivors
  exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, H⟩)

/-- Good sets that contain the good set `G`. -/
theorem isGood_union_iff (hh : 0 ≤ h) (H : IsGood v L h m s r₀ K P Q b σ G) {E : Finset ι}
    (hE : E ⊆ σ \ G) : IsGood v L h m s r₀ K P Q b σ (G ∪ E) ↔
      (∀ i ∈ E, Legal v L h m s r₀ K P Q b σ (G ∪ E)ᶜ i) ∧ Sep L r₀ (fun i => Q i 0) E := by
  refine ⟨fun H' => ⟨fun i hi => H'.legal i (Finset.mem_union_right _ hi), fun i hi i' hi' =>
    H'.sep i (Finset.mem_union_right _ hi) i' (Finset.mem_union_right _ hi')⟩, fun H' => ⟨?_, ?_, ?_⟩⟩
  · exact Finset.union_subset H.sub (hE.trans Finset.sdiff_subset)
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · exact (H.legal i hi).mono hh (Finset.compl_subset_compl.2 Finset.subset_union_left)
    · exact H'.1 i hi
  · intro i hi i' hi' hne
    have hd : ∀ i ∈ E, i ∉ G := fun i hi => (Finset.mem_sdiff.1 (hE hi)).2
    rcases Finset.mem_union.1 hi with h1 | h1 <;> rcases Finset.mem_union.1 hi' with h2 | h2
    · exact H.sep i h1 i' h2 hne
    · exact H.sep_of_notMem h1 (hd i' h2)
    · exact sep_symm _ _ _ _ (H.sep_of_notMem h2 (hd i h1))
    · exact H'.2 i h1 i' h2 hne

/-- **The greatest good set.** -/
theorem survivors_eq_iff (hh : 0 ≤ h) : survivors v L h m s r₀ K P Q b σ = G ↔
    IsGood v L h m s r₀ K P Q b σ G ∧ IsClosed v L h m s r₀ K P Q b σ G := by
  constructor
  · rintro rfl
    refine ⟨isGood_survivors hh, fun E hE => ?_⟩
    have h1 := (isGood_union_iff hh (isGood_survivors hh) hE.1).2 hE.2.2
    obtain ⟨i, hi⟩ := hE.2.1
    exact (Finset.mem_sdiff.1 (hE.1 hi)).2 (h1.subset_survivors (Finset.mem_union_right _ hi))
  · rintro ⟨H, H'⟩
    refine (Finset.Subset.antisymm H.subset_survivors fun i hi => ?_).symm
    by_contra hiG
    set S := survivors v L h m s r₀ K P Q b σ with hS
    have hE : S \ G ⊆ σ \ G := Finset.sdiff_subset_sdiff (isGood_survivors hh).sub le_rfl
    have h1 : G ∪ S \ G = S := Finset.union_sdiff_of_subset H.subset_survivors
    refine H' (S \ G) ⟨hE, ⟨i, Finset.mem_sdiff.2 ⟨hi, hiG⟩⟩, (isGood_union_iff hh H hE).1 ?_⟩
    rw [h1]
    exact isGood_survivors hh

theorem legal_congr {O : Finset ι} (hP : ∀ i ∈ O, P i = P' i) (hQ : ∀ i ∈ O, Q i = Q' i)
    (h0 : ∀ i, P i 0 = P' i 0) {i : ι} (hi : P i = P' i) (hi' : Q i = Q' i) :
    Legal v L h m s r₀ K P Q b σ O i ↔ Legal v L h m s r₀ K P' Q' b σ O i := by
  have h1 : (fun i => P i 0) = fun i => P' i 0 := funext h0
  have h2 := passesTests_congr (v := v) (L := L) (h := h) (m := m) (s := s) (r₀ := r₀) (b := b) hP hQ
    (h0 i) (Q i 0)
  constructor <;> rintro ⟨H1, H2, H3⟩
  · refine ⟨h1 ▸ H1, hi ▸ hi' ▸ H2, ?_⟩
    rw [← hi']; exact h2.1 H3
  · refine ⟨h1 ▸ H1, ?_, h2.2 ?_⟩
    · rw [hi, hi']; exact H2
    · rw [hi']; exact H3

/-- The condition `IsClosed` is a condition on the legs outside `G`. -/
theorem isClosed_congr (hP : ∀ i ∉ G, P i = P' i) (hQ : ∀ i ∉ G, Q i = Q' i)
    (h0 : ∀ i, P i 0 = P' i 0) :
    IsClosed v L h m s r₀ K P Q b σ G ↔ IsClosed v L h m s r₀ K P' Q' b σ G := by
  unfold IsClosed
  refine forall_congr' fun E => not_congr (and_congr_right fun hE => and_congr_right fun _ =>
    and_congr ?_ ?_)
  · have hO : ∀ i ∈ (G ∪ E)ᶜ, i ∉ G := fun i hi hG =>
      Finset.mem_compl.1 hi (Finset.mem_union_left _ hG)
    exact forall₂_congr fun i hi => legal_congr (fun i hi => hP i (hO i hi)) (fun i hi => hQ i (hO i hi))
      h0 (hP i (Finset.mem_sdiff.1 (hE hi)).2) (hQ i (Finset.mem_sdiff.1 (hE hi)).2)
  · unfold Sep
    exact forall₂_congr fun i hi => forall₂_congr fun i' hi' => by
      dsimp only
      rw [hQ i (Finset.mem_sdiff.1 (hE hi)).2, hQ i' (Finset.mem_sdiff.1 (hE hi')).2]

/-- Strongly good marked legs that are not crowded survive. -/
theorem strongMarked_subset_survivors {N : ℕ} {ν : ℝ} (hh : 0 ≤ h) (x : Planar.Vertex N) :
    strongMarked v N s h r₀ ν m K P Q b σ x ⊆ survivors v (N * s) h m s r₀ K P Q b σ := by
  classical
  have hmem : ∀ i ∈ strongMarked v N s h r₀ ν m K P Q b σ x, i ∈ σ ∧
      IsStrong v (N * s) h m s r₀ ν P Q b i ∧ IsCapped (N * s) s K (fun i => P i 0) b σ i := by
    intro i hi
    unfold strongMarked at hi
    have h1 := Finset.mem_filter.1 hi
    exact ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
  refine IsGood.subset_survivors ⟨fun i hi => (hmem i hi).1, fun i hi => ?_, fun i hi i' hi' hne => ?_⟩
  · obtain ⟨_, h2, h3⟩ := hmem i hi
    refine ⟨⟨h3, h2.separated⟩, h2.confined, passesTests_mono hh (fun i' hi' => ?_) h2.passes⟩
    refine Finset.mem_erase.2 ⟨fun h4 => ?_, Finset.mem_univ _⟩
    subst h4
    exact Finset.mem_compl.1 hi' hi
  · exact (hmem i hi).2.1.passes.separated i' (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)

end BoseGas2D.Gas.Survive
