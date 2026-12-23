-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial

/-!
# The low-temperature regime: common notation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The energy scale `u = ρ / log(1/ρ)`. -/
def energyScale (ρ : ℝ) : ℝ := ρ / Real.log (1 / ρ)

/-- The low temperatures `0 < T ≤ ρ / (ℓ log ℓ)` with `ℓ = log(1/ρ)`. -/
def IsLow (ρ T : ℝ) : Prop :=
  0 < T ∧ T ≤ ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ)))

/-- The partition function `Z_n[W]` of `n` particles with the interaction truncated at height `m` and
the additional potential `-W`. -/
def fieldTrace (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) (W : (Fin n → Plane) → ℝ) : ℝ :=
  boseTrace L n (fun X => energy v L m X - W X) (1 / T)

/-- The number of particles that share their box with another particle. -/
def crowded (L : ℝ) (k : ℕ) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i)).card

/-- The points in the central two thirds of their box, in each direction. -/
def boxCore (L : ℝ) (k : ℕ) : Set Plane :=
  {x | ∀ i, Int.fract (x i * k / L) ∈ Icc (1 / 6 : ℝ) (5 / 6)}

open Classical in
/-- The number of particles in the central parts of a set of boxes. -/
def coreCount (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧ X i ∈ boxCore L k).card

open Classical in
/-- The number of particles in a set of boxes that have another particle within the distance `r`. -/
def nearCount (L r : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) : ℕ :=
  (Finset.univ.filter fun i => boxOf L k (X i) ∈ B ∧
    ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r).card

end BoseGas2D.Gas
