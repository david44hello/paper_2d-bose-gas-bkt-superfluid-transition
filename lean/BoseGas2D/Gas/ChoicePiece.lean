-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceExpand

/-!
# Points placed by coins

The coins of the edges that are not erased place `M` points for every edge. The integral of the density is
expanded over the sets of exceptional cells, and all edges at these cells are erased.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

variable {ι : Type} [DecidableEq ι] [Fintype ι] {N M : ℕ} {m₀ : Mask N}

/-- The cells chosen by the coins. -/
def place (κ : Kept m₀ M ↪ ι) (a : ι → Fin 2 → ℤ) (c : Coins N M) (k : Kept m₀ M) : Fin 2 → ℤ :=
  a (κ k) + cellStep k.1.1.2 (c k.1.1 k.1.2)

/-- The mask that erases all edges with an end in `X`. -/
def maskOf (m₀ : Mask N) (X : Finset (Vertex N)) : Mask N := fun e =>
  m₀ e || (decide (e.1 ∈ X) || decide (target e ∈ X))

omit [DecidableEq ι] [Fintype ι] in
theorem maskOf_eq_true {X : Finset (Vertex N)} {e : Edge N} :
    maskOf m₀ X e = true ↔ m₀ e = true ∨ touches X e := by
  simp [maskOf, touches]

/-- The assumptions on a piece. -/
structure IsPiece (K : ℕ) (s r₀ τ η : ℝ) (P : Vertex N → Set Plane) (h f : ι → Plane → ℝ≥0∞)
    (a : ι → Fin 2 → ℤ) (κ : Kept m₀ M ↪ ι) : Prop where
  four_le : 4 ≤ N
  one_le : 1 ≤ M
  side : 0 < s
  range : 0 < r₀
  range_le : r₀ ≤ s
  loss : 0 ≤ τ
  shape : IsShape s r₀ τ P
  sparse : IsSparse N K s h
  total : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2
  measurable : ∀ i, Measurable (f i)
  anchor : ∀ k : Kept m₀ M, boxClass N (a (κ k)) = k.1.1.1
  support : ∀ c i x, placed s P κ f (place κ a c) i x ≠ 0 → h i x ≠ 0

/-- The density with the choices `c`. -/
def coinDensity (s r₀ : ℝ) (P : Vertex N → Set Plane) (f : ι → Plane → ℝ≥0∞) (a : ι → Fin 2 → ℤ)
    (κ : Kept m₀ M ↪ ι) (c : Coins N M) : (ι → Plane) → ℝ≥0∞ :=
  exclusionDensity (N * s) r₀ (placed s P κ f (place κ a c))

/-- The mass of the density with the choices `c`. -/
def coinMass (s r₀ : ℝ) (P : Vertex N → Set Plane) (f : ι → Plane → ℝ≥0∞) (a : ι → Fin 2 → ℤ)
    (κ : Kept m₀ M ↪ ι) (c : Coins N M) : ℝ≥0∞ := ∫⁻ y, coinDensity s r₀ P f a κ c y

namespace IsPiece

variable [NeZero N] {K : ℕ} {s r₀ τ η : ℝ} {P : Vertex N → Set Plane} {h f : ι → Plane → ℝ≥0∞}
  {a : ι → Fin 2 → ℤ} {κ : Kept m₀ M ↪ ι} (H : IsPiece K s r₀ τ η P h f a κ)

include H

omit [NeZero N] in
theorem boxClass_place (c : Coins N M) (k : Kept m₀ M) : boxClass N (place κ a c k) = cellOf c k :=
  boxClass_add_cellStep (H.anchor k) _

omit [NeZero N] in
theorem measurable_coinDensity (c : Coins N M) : Measurable (coinDensity s r₀ P f a κ c) :=
  measurable_exclusionDensity _ _ (measurable_placed H.shape.measurable H.measurable _)

/-- At most `4M` points are placed in a cell. -/
theorem card_members_le (c : Coins N M) (v : Vertex N) :
    (members κ (place κ a c) v).card ≤ 4 * M := by
  rw [members, Finset.card_map]
  let E : Finset (Edge N) := {(v, .east), (v, .north), ((v.1 - 1, v.2), .east), ((v.1, v.2 - 1), .north)}
  have h1 : ((Finset.univ.filter fun k : Kept m₀ M => boxClass N (place κ a c k) = v).map
      (Function.Embedding.subtype _)) ⊆ E ×ˢ (Finset.univ : Finset (Fin M)) := by
    intro k hk
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    rw [H.boxClass_place] at hk
    obtain ⟨⟨⟨⟨x, y⟩, d⟩, j⟩, hm⟩ := k
    simp only [cellOf, endOf] at hk
    simp only [Finset.mem_product, Finset.mem_univ, and_true, E]
    split_ifs at hk <;> subst hk <;> cases d <;> simp [target]
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
  refine h2.trans (Nat.mul_le_mul_right M ?_)
  exact Finset.card_le_four

/-- The lower bound for the weights of the cells. -/
theorem weight_bounds (c : Coins N M) (y : ι → Plane) (hy : outside (N * s) r₀ κ f y ≠ 0)
    (v : Vertex N) : ENNReal.ofReal (1 - η) ^ (4 * M) ≤ cellWeight s r₀ P κ f (place κ a c) v y ∧
      cellWeight s r₀ P κ f (place κ a c) v y ≤ 1 :=
  cellWeight_bounds H.side H.range H.range_le H.loss H.shape H.sparse H.total H.measurable _
    (H.support c) (H.card_members_le c) y hy v

/-- The expansion of the mass over the exceptional cells. -/
theorem sum_exceptional (c : Coins N M) :
    ∑ X, exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X =
      coinMass s r₀ P f a κ c :=
  Choice.sum_exceptional H.side H.range H.shape.measurable H.shape.subset H.measurable
    fun y hy v => H.weight_bounds c y hy v

theorem isLocal_exceptional (X : Finset (Vertex N)) : IsLocal (maskOf m₀ X) fun c : Coins N M =>
    exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X := fun c c' h => by
  refine exceptional_congr fun k hk => ?_
  have h1 : ∀ c : Coins N M, boxClass N (place κ a c k) ∈ X → maskOf m₀ X k.1.1 = true := fun c hc => by
    rw [H.boxClass_place, cellOf, endOf] at hc
    refine maskOf_eq_true.2 (.inr ?_)
    split_ifs at hc
    exacts [.inr hc, .inl hc]
  unfold place
  rw [h k.1.1 (hk.elim (h1 c) (h1 c'))]

theorem sum_erased_le {θ : ℝ≥0∞} (hθ : θ ≤ 1) (hb : 1 - ENNReal.ofReal (1 - η) ^ (4 * M) ≤ θ ^ 4)
    (S : Finset (Edge N)) (hS : ∀ e ∈ S, m₀ e = false) (c : Coins N M) :
    ∑ X, (if ∀ e ∈ S, maskOf m₀ X e = true then
      exceptional s r₀ P κ f (ENNReal.ofReal (1 - η) ^ (4 * M)) (place κ a c) X else 0) ≤
        (2 * θ) ^ S.card * coinMass s r₀ P f a κ c := by
  classical
  rw [← Finset.sum_filter]
  refine le_trans (le_of_eq ?_) (sum_touching_le hθ hb S fun T =>
    sum_exceptional_superset H.side H.range H.shape.measurable H.shape.subset H.measurable
      (fun y hy v => H.weight_bounds c y hy v) T)
  refine Finset.sum_congr (Finset.filter_congr fun X _ => ?_) fun _ _ => rfl
  refine forall₂_congr fun e he => ?_
  rw [maskOf_eq_true, hS e he]
  simp

end IsPiece

end BoseGas2D.Gas.Choice
