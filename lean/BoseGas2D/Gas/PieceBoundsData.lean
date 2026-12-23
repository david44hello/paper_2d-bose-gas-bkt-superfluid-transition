-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PieceBoundsSplit

/-!
# The data of the choice lemma at given spectators

At each vertex that is not flagged the supply of free points is divided into two halves, one for the
edge to the east and one for the edge to the north.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex)

variable {ι τ : Type} {m N : ℕ} {P : Piece ι N} {e : Fin (m + 1) ⊕ τ ≃ ι} {K M₁ : ℕ}
  {s r₀ ν lam : ℝ} {a : ι → Fin 2 → ℤ}

/-- The two halves of the supply at a vertex. -/
theorem IsSplit.exists_halves (hsp : IsSplit P e) (hP : IsPiece K M₁ s r₀ ν lam a P)
    {η : τ → Plane} (hη : specWeight P e η ≠ 0) (v : Vertex N) :
    ∃ Q : Dir → Finset (Fin (m + 1)), (∀ d d', d ≠ d' → Disjoint (Q d) (Q d')) ∧
      (v ∈ specFlag P e η → ∀ d, Q d = ∅) ∧ (v ∉ specFlag P e η → ∀ d, (Q d).card = M₁) ∧
        ∀ d, ∀ j ∈ Q d, (fun l => (a (e (.inl j)) l : ZMod N)) = vertexBox v ∧
          ∀ c : Bool, ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
            volume {x | x ∈ planeBox s (a (e (.inl j)) + cellStep d c) ∧
              ENNReal.ofReal (lam / s ^ 2) ≤ specLaw P e η j x} := by
  classical
  by_cases hv : v ∈ specFlag P e η
  · exact ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _, fun _ _ => rfl,
      fun h => absurd hv h, fun d j hj => absurd hj (Finset.notMem_empty j)⟩
  · obtain ⟨I, hI, hcard, h⟩ := hP.supply _ hη v hv
    set I' : Finset (Fin (m + 1)) := Finset.univ.filter fun j => e (.inl j) ∈ I with hI'
    have hc' : I'.card = 2 * M₁ := by
      rw [← hcard]
      refine Finset.card_bij (fun j _ => e (.inl j)) (fun j hj => (Finset.mem_filter.1 hj).2)
        (fun j _ j' _ h => by simpa using h) fun i hi => ?_
      obtain ⟨j, rfl⟩ := (hsp.mem_iff i).1 (hI hi)
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq (show M₁ ≤ I'.card by omega)
    have hQ' : (I' \ Q).card = M₁ := by
      rw [Finset.card_sdiff_of_subset hQ]
      omega
    refine ⟨fun d => match d with | .east => Q | .north => I' \ Q, ?_, fun h => absurd h hv,
      fun _ d => ?_, fun d j hj => ?_⟩
    · intro d d' hd
      cases d <;> cases d' <;> first | exact absurd rfl hd | skip
      · exact Finset.disjoint_sdiff
      · exact Finset.sdiff_disjoint
    · cases d
      · exact hQc
      · exact hQ'
    · have hj' : j ∈ I' := by
        cases d
        · exact hQ hj
        · exact (Finset.mem_sdiff.1 hj).1
      have h1 := h _ (Finset.mem_filter.1 hj').2
      exact ⟨h1.1, fun c => h1.2 d c⟩

theorem vertexBox_injective : Function.Injective (vertexBox : Vertex N → Fin 2 → ZMod N) := by
  intro v v' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  exact Prod.ext (by simpa [vertexBox] using h0) (by simpa [vertexBox] using h1)

/-- The data of the choice lemma. -/
theorem IsSplit.exists_isChoiceData (hsp : IsSplit P e) [Finite ι]
    (hP : IsPiece K M₁ s r₀ ν lam a P) (hM₁ : 1 ≤ M₁) {η : τ → Plane}
    (hη : specWeight P e η ≠ 0) :
    ∃ J : Edge N → Finset (Fin (m + 1)),
      IsChoiceData N K M₁ s r₀ ν lam (specLaw P e η) (fun j => a (e (.inl j))) J ∧
        ∀ d : Edge N, d.1 ∉ specFlag P e η → J d ≠ ∅ := by
  choose Q hQd hQf hQc hQ using hsp.exists_halves hP hη
  refine ⟨fun d => Q d.1 d.2, ⟨fun j => ?_, fun j => ?_, fun d d' hd => ?_, fun d => ?_,
    fun d j hj => (hQ d.1 d.2 j hj).1, fun d j hj => (hQ d.1 d.2 j hj).2, fun x => ?_⟩,
      fun d hd h => ?_⟩
  · exact (measurable_specLaw hP e j).comp (measurable_const.prodMk measurable_id)
  · exact hP.finite _ hη _ (hsp.1 j)
  · by_cases h1 : d.1 = d'.1
    · have h2 : d.2 ≠ d'.2 := fun h2 => hd (Prod.ext h1 h2)
      simpa only [h1] using hQd d'.1 _ _ h2
    · refine Finset.disjoint_left.2 fun j hj hj' => h1 (vertexBox_injective ?_)
      exact (hQ _ _ j hj).1.symm.trans (hQ _ _ j hj').1
  · by_cases hd : d.1 ∈ specFlag P e η
    · exact .inl (hQf _ hd _)
    · exact .inr (hQc _ hd _)
  · refine le_trans ?_ (hP.local_finite _ hη x)
    refine Set.ncard_le_ncard_of_injOn (fun j => e (.inl j)) (fun j hj => ⟨hsp.1 j, hj⟩)
      (fun j _ j' _ h => by simpa using h) (Set.toFinite _)
  · have h1 := hQc _ hd d.2
    rw [show Q d.1 d.2 = ∅ from h, Finset.card_empty] at h1
    omega

/-- At given spectators there is an admitted law of the masks. -/
theorem IsSplit.exists_flagLaw (hsp : IsSplit P e) [Finite ι] (hP : IsPiece K M₁ s r₀ ν lam a P)
    (hM₁ : 1 ≤ M₁) {p : ℝ} {A : (Fin (m + 1) → Plane → ℝ≥0∞) → Measure (Mask N) → Prop}
    (hA : ∀ (h : Fin (m + 1) → Plane → ℝ≥0∞) (a' : Fin (m + 1) → Fin 2 → ℤ)
      (J : Edge N → Finset (Fin (m + 1))), IsChoiceData N K M₁ s r₀ ν lam h a' J →
        ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ (∀ S : Finset (Edge N),
          (∀ d ∈ S, J d ≠ ∅) → μ.real {k | ∀ d ∈ S, k d = true} ≤ p ^ S.card) ∧ A h μ)
    {η : τ → Plane} (hη : specWeight P e η ≠ 0) :
    ∃ μ : Measure (Mask N), IsFlagLaw p (specFlag P e η) μ ∧ A (specLaw P e η) μ := by
  obtain ⟨J, hJ, hJ'⟩ := hsp.exists_isChoiceData hP hM₁ hη
  obtain ⟨μ, h1, h2, h3⟩ := hA _ _ J hJ
  exact ⟨μ, ⟨h1, fun S hS => h2 S fun d hd => hJ' d (hS d hd)⟩, h3⟩

end BoseGas2D.Gas.PieceBounds
