-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Choice
public import BoseGas2D.Gas.Cut
public import BoseGas2D.Gas.FlagMix

/-!
# Densities with free points and spectators

A piece is a density of `n` points in the plane. Some of the points are free: for given positions of
the other points, the spectators, their density is a product with an exclusion. The spectators also
determine a set of flagged vertices of the grid of cells. At each other vertex there are enough free
points that can choose between this cell and the two next cells.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open Planar (Edge Dir Mask Vertex)

/-- The data of a piece. The functions `weight`, `law` and `flag` use the positions of the
spectators only, see `IsPiece.outside`. -/
structure Piece (ι : Type) (N : ℕ) where
  /-- the free points -/
  free : Finset ι
  /-- the weight of the spectators -/
  weight : (ι → Plane) → ℝ≥0∞
  /-- the densities of the free points at given spectators -/
  law : (ι → Plane) → ι → Plane → ℝ≥0∞
  /-- the flagged vertices -/
  flag : (ι → Plane) → Finset (Vertex N)

variable {ι : Type} [Fintype ι] {N : ℕ}

namespace Piece

open Classical in
/-- The density of all points. -/
def density (P : Piece ι N) (L r₀ : ℝ) (y : ι → Plane) : ℝ≥0∞ :=
  if ∀ i ∈ P.free, ∀ i' ∈ P.free, i ≠ i' → r₀ < torusNorm L (y i - y i') then
    P.weight y * ∏ i ∈ P.free, P.law y i (y i) else 0

/-- The mass of the part with the set `F` of flagged vertices. -/
def mass (P : Piece ι N) (L r₀ : ℝ) (F : Finset (Vertex N)) : ℝ≥0∞ :=
  ∫⁻ y in {y | P.flag y = F}, P.density L r₀ y

end Piece

/-- The conditions on a piece. The point `i` has the anchor `a i ∈ ℤ²`. For every vertex `v` that is
not flagged there are `2 M₁` free points with an anchor in the class of `v` and with a density of at
least `lam/s²` on the part `1 - ν` of the square of the anchor and of the two next squares. -/
structure IsPiece (K M₁ : ℕ) (s r₀ ν lam : ℝ) (a : ι → Fin 2 → ℤ) (P : Piece ι N) : Prop where
  measurable_weight : Measurable P.weight
  measurable_law : ∀ i, Measurable fun x : (ι → Plane) × Plane => P.law x.1 i x.2
  measurable_flag : ∀ F, MeasurableSet {y | P.flag y = F}
  outside : ∀ y y', (∀ i ∉ P.free, y i = y' i) →
    P.weight y = P.weight y' ∧ P.law y = P.law y' ∧ P.flag y = P.flag y'
  finite : ∀ y, P.weight y ≠ 0 → ∀ i ∈ P.free, ∫⁻ x, P.law y i x ≤ 1
  supply : ∀ y, P.weight y ≠ 0 → ∀ v ∉ P.flag y, ∃ I ⊆ P.free, I.card = 2 * M₁ ∧ ∀ i ∈ I,
    (fun l => (a i l : ZMod N)) = vertexBox v ∧ ∀ (d : Dir) (c : Bool),
      ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
        volume {x | x ∈ planeBox s (a i + cellStep d c) ∧ ENNReal.ofReal (lam / s ^ 2) ≤ P.law y i x}
  local_finite : ∀ y, P.weight y ≠ 0 → ∀ x : Plane,
    {i | i ∈ P.free ∧ ∃ x', P.law y i x' ≠ 0 ∧ torusNorm (N * s) (x' - x) ≤ 4 * s}.ncard ≤ K

end BoseGas2D.Gas
