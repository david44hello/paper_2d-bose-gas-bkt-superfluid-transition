-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
public import BoseGas2D.Planar.Currents

/-!
# Independent binary choices from densities with an exclusion

Points `y_i` have the density `∏_i h_i(y_i)` times an exclusion of pairs at distance at most `r₀`. The
torus is divided into `N × N` cells of side `s`. If a group of points belongs to the edge `(v,w)` of
the grid of cells and each `h_i` of the group is bounded below on most of the cells `v` and `w`, then
the measure contains `M` independent fair choices between `v` and `w` for all edges outside a sparse
random mask. The positions, without the information which point is which, tell nothing about the
choices beyond the number of points in each cell.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

open Planar (Edge Dir Mask Vertex condVariance currentAffinity)

/-- The square `[s a, s (a+1))` of the plane, `a ∈ ℤ²`. -/
def planeBox (s : ℝ) (a : Fin 2 → ℤ) : Set Plane := {y | ∀ i, y i ∈ Ico (s * a i) (s * (a i + 1))}

/-- The step to the next cell in the direction `d`, or no step. -/
def cellStep (d : Dir) (c : Bool) : Fin 2 → ℤ :=
  if c then (match d with | .east => ![1, 0] | .north => ![0, 1]) else 0

/-- The index of the cell of a vertex of the grid. -/
def vertexBox {N : ℕ} (v : Vertex N) : Fin 2 → ZMod N := ![v.1, v.2]

variable {ι : Type} [Fintype ι]

open Classical in
/-- The density `∏ h_i(y_i)` with the exclusion of points at distance at most `r₀` on the torus. -/
def exclusionDensity (L r₀ : ℝ) (h : ι → Plane → ℝ≥0∞) (y : ι → Plane) : ℝ≥0∞ :=
  if ∀ i i', i ≠ i' → r₀ < torusNorm L (y i - y i') then ∏ i, h i (y i) else 0

/-- The density of the points on the torus, without their labels. -/
def foldedDensity [DecidableEq ι] (L r₀ : ℝ) (h : ι → Plane → ℝ≥0∞) (Y : ι → Plane) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm ι, ∑' u : ι → Fin 2 → ℤ,
    exclusionDensity L r₀ h fun i => Y (σ i) + period L (u i)

/-- The hypotheses of the choice lemma. Every index `i` in the group `J e` of the edge `e = (v, d)` has
an anchor `a i ∈ ℤ²` in the class of `v`. Its density is at least `lam/s²` on the part `1 - ν` of the
square of the anchor and of the next square in the direction `d`. At most `K` densities can reach a
neighbourhood of a point. -/
structure IsChoiceData (N K M₁ : ℕ) (s r₀ ν lam : ℝ) (h : ι → Plane → ℝ≥0∞) (a : ι → Fin 2 → ℤ)
    (J : Edge N → Finset ι) : Prop where
  measurable : ∀ i, Measurable (h i)
  finite : ∀ i, ∫⁻ y, h i y ≤ 1
  disjoint : ∀ e e', e ≠ e' → Disjoint (J e) (J e')
  size : ∀ e, J e = ∅ ∨ (J e).card = M₁
  anchor : ∀ e, ∀ i ∈ J e, (fun l => (a i l : ZMod N)) = vertexBox e.1
  lower : ∀ e, ∀ i ∈ J e, ∀ c : Bool, ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
    volume {y | y ∈ planeBox s (a i + cellStep e.2 c) ∧ ENNReal.ofReal (lam / s ^ 2) ≤ h i y}
  local_finite : ∀ x : Plane, {i | ∃ y, h i y ≠ 0 ∧ torusNorm (N * s) (y - x) ≤ 4 * s}.ncard ≤ K

end BoseGas2D.Gas
