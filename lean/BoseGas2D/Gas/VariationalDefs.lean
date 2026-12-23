-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# Partition functions and energies of functions

The partition function of a Schrödinger operator on the torus is compared with sums
`∑ exp(-t q(f))` over families of functions, where `q(f)` is the energy of `f`. A group `G` of
permutations of the particles restricts the functions to a symmetry class.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The configurations with all points in the cell. -/
def cells (ι : Type*) (L : ℝ) : Set (ι → Plane) := {X | ∀ i, X i ∈ cell L}

/-- Functions of the positions on the torus. -/
def IsPeriodic (L : ℝ) (f : (ι → Plane) → ℝ) : Prop :=
  ∀ (X : ι → Plane) (u : ι → Fin 2 → ℤ), f (fun i => X i + period L (u i)) = f X

/-- Functions that do not change under the permutations of `G`. -/
def IsInvariant (G : Subgroup (Equiv.Perm ι)) (f : (ι → Plane) → ℝ) : Prop :=
  ∀ π ∈ G, ∀ X, f (X ∘ π) = f X

/-- Finite sums of products of analytic periodic functions of one position. -/
def IsProductSum (L : ℝ) (f : (ι → Plane) → ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → ι → Plane → ℝ), (∀ l i, ContDiff ℝ ⊤ (g l i)) ∧
    (∀ l i (x : Plane) (u : Fin 2 → ℤ), g l i (x + period L u) = g l i x) ∧
    f = fun X => ∑ l, ∏ i, g l i (X i)

/-- The trace of `exp(-t(-Δ + U))` on the functions on the torus with the symmetry `G`. -/
def symTrace (L : ℝ) (G : Subgroup (Equiv.Perm ι)) [Fintype G] (U : (ι → Plane) → ℝ) (t : ℝ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ π : G, ∫ X in cells ι L, ∑' u : ι → Fin 2 → ℤ,
    boundedKernel U t X fun i => X ((π : Equiv.Perm ι) i) + period L (u i)

/-- The square `∑_{i,k} |∂_{i,k} f|²` of the gradient. -/
def gradSq (f : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  ∑ i, ∑ k : Fin 2, (fderiv ℝ f X (Pi.single i (EuclideanSpace.single k 1))) ^ 2

/-- The energy `∫ (|∇f|² + U f²)` over the torus. -/
def formEnergy (L : ℝ) (U f : (ι → Plane) → ℝ) : ℝ :=
  ∫ X in cells ι L, (gradSq f X + U X * f X ^ 2)

end BoseGas2D.Gas
