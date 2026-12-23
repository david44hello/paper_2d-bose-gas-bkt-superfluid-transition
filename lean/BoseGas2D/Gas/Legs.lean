-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
public import BoseGas2D.Gas.LoopDefs

/-!
# Paths on a time grid

One period of imaginary time is divided into `j + 1` steps of length `h`. A leg is the list
`w 0, …, w j` of the positions of a particle at the beginnings of the steps. The first position of the
next leg follows after `w j`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The heat kernel of the torus of side `L` as a periodic function on the plane. -/
def periodicHeat (L t : ℝ) (z : Plane) : ℝ := ∑' u : Fin 2 → ℤ, heat t (z + period L u)

/-- The position after `w k`, which is the start of the next leg `w'` after the last step. -/
def nextPoint {j : ℕ} (w w' : Fin (j + 1) → Plane) (k : Fin (j + 1)) : Plane :=
  if h : (k : ℕ) < j then w ⟨k + 1, by omega⟩ else w' 0

/-- The weight of the leg `w` followed by `w'`, with the step density `q`. -/
def legKernel (q : Plane → ℝ) {j : ℕ} (w w' : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  ∏ k, ENNReal.ofReal (q (nextPoint w w' k - w k))

/-- The interaction energy of two legs, summed over the time grid. -/
def legEnergy (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {j : ℕ} (w w' : Fin (j + 1) → Plane) : ℝ :=
  h * ∑ k, (min (v (torusNorm L (w k - w' k))) m).toReal

/-- Legs on the torus: all positions lie in the cell. -/
def cellLegs (L : ℝ) (j : ℕ) : Measure (Fin (j + 1) → Plane) :=
  Measure.pi fun _ => volume.restrict (cell L)

/-- Legs in the plane that start in the cell. -/
def planeLegs (L : ℝ) (j : ℕ) : Measure (Fin (j + 1) → Plane) :=
  Measure.pi fun k => if k = 0 then volume.restrict (cell L) else volume

/-- Legs in the plane that start at the point `x`. -/
def startLegs (x : Plane) (j : ℕ) : Measure (Fin (j + 1) → Plane) :=
  Measure.pi fun k => if k = 0 then Measure.dirac x else volume

/-- The weight of a leg in the plane whose end is the lift by `L u` of the start of the next leg. -/
def liftKernel (L h : ℝ) {j : ℕ} (u : Fin 2 → ℤ) (w w' : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  legKernel (heat h) w fun k => w' k + period L u

/-- The weight of a last leg that ends at a lift of the point `y`. -/
def endWeight (L h : ℝ) (y : Plane) {j : ℕ} (w : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  ∑' u, liftKernel L h u w fun _ => y

end BoseGas2D.Gas
