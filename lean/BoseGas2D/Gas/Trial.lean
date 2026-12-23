-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Variational

/-!
# Trial functions in a region

The partition function of `n` particles in a region `D` of the torus, with Dirichlet conditions, is
taken as the supremum of the sums `∑ exp(-t q(f))` over families of functions that vanish outside the
region. The functions are finite sums of products of functions of one position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite sums of products of continuously differentiable periodic functions of one position. The
function of the position of the particle `i` vanishes outside the region `D i`. -/
def IsTrial (L : ℝ) (D : ι → Set Plane) (f : (ι → Plane) → ℝ) : Prop :=
  ∃ (r : ℕ) (g : Fin r → ι → Plane → ℝ), (∀ l i, ContDiff ℝ 1 (g l i)) ∧
    (∀ l i (x : Plane) (u : Fin 2 → ℤ), g l i (x + period L u) = g l i x) ∧
    (∀ l i, ∀ x ∉ D i, g l i x = 0) ∧ f = fun X => ∑ l, ∏ i, g l i (X i)

/-- The Bessel bound one for a finite family in `L²` of the torus. -/
def IsBessel (L : ℝ) {α : Type*} [Fintype α] (ξ : α → (ι → Plane) → ℝ) : Prop :=
  ∀ c : α → ℝ, ∫ X in cells ι L, (∑ a, c a * ξ a X) ^ 2 ≤ ∑ a, c a ^ 2

/-- The term `‖f‖² exp(-t q(f)/‖f‖²)` of a Peierls sum. -/
def peierlsTerm (L : ℝ) (U : (ι → Plane) → ℝ) (t : ℝ) (f : (ι → Plane) → ℝ) : ℝ :=
  (∫ X in cells ι L, f X ^ 2) *
    Real.exp (-t * (formEnergy L U f / ∫ X in cells ι L, f X ^ 2))

/-- The partition function of particles in the regions `D i` with the symmetry `G`. -/
def regionTrace (L : ℝ) (G : Subgroup (Equiv.Perm ι)) (D : ι → Set Plane) (U : (ι → Plane) → ℝ)
    (t : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (ξ : Fin r → (ι → Plane) → ℝ) (_ : ∀ a, IsTrial L D (ξ a) ∧ IsInvariant G (ξ a))
    (_ : IsBessel L ξ), ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a))

open Classical in
/-- The partition function of `n` bosons on the torus with the potential energy `U`. -/
def boseTrace (L : ℝ) (n : ℕ) (U : (Fin n → Plane) → ℝ) (t : ℝ) : ℝ :=
  symTrace L (⊤ : Subgroup (Equiv.Perm (Fin n))) U t

/-- The partition function of `n` bosons in the region `D` with the potential energy `U`. -/
def boseRegion (L : ℝ) (n : ℕ) (D : Set Plane) (U : (Fin n → Plane) → ℝ) (t : ℝ) : ℝ≥0∞ :=
  regionTrace L (⊤ : Subgroup (Equiv.Perm (Fin n))) (fun _ => D) U t

/-- Potential energies that are admitted: bounded, measurable, periodic and symmetric. -/
structure IsPotential (L : ℝ) {n : ℕ} (U : (Fin n → Plane) → ℝ) : Prop where
  measurable : Measurable U
  bounded : ∃ B, ∀ X, |U X| ≤ B
  periodic : IsPeriodic L U
  symm : ∀ (π : Equiv.Perm (Fin n)) (X : Fin n → Plane), U (X ∘ π) = U X

/-! ### Boxes -/

/-- The box of a point in the grid of `k × k` boxes of side `L/k` on the torus. -/
def boxOf (L : ℝ) (k : ℕ) (x : Plane) : Fin 2 → ZMod k := fun i => (⌊x i * k / L⌋ : ℤ)

/-- The number of particles in a set of boxes. -/
def boxCount (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B).card

/-- The boxes at distance at most `r` from a set of boxes. -/
def boxNear {k : ℕ} [NeZero k] (r : ℕ) (B : Finset (Fin 2 → ZMod k)) : Finset (Fin 2 → ZMod k) :=
  Finset.univ.filter fun c => ∃ c' ∈ B, ∀ i, (c i - c' i).valMinAbs.natAbs ≤ r

end BoseGas2D.Gas
