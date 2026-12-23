-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw

/-!
# A gas with a waiting state

A particle is either at a point of the torus or in one additional state, where it waits without any
interaction. From the points of one box it can go to this state, and from the state to the points of
another box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- The points of the torus and the waiting state. -/
abbrev WaitSite : Type := Plane ⊕ Unit

/-- The area on the cell and the unit mass on the waiting state. -/
def waitMeasure (L : ℝ) : Measure WaitSite :=
  ((volume : Measure Plane).restrict (cell L)).map Sum.inl + Measure.dirac (Sum.inr ())

/-- One time step of length `h`. From `x` to the waiting state with the amplitude `G₁ x`, from there to
`y'` with the amplitude `G₂ y'` and then a free step. Each step that ends in the state has the factor `θ`. -/
def waitStep (L h θ : ℝ) (G₁ G₂ : Plane → ℝ≥0∞) : WaitSite → WaitSite → ℝ≥0∞
  | .inl x, .inl y => ENNReal.ofReal (periodicHeat L h (y - x))
  | .inl x, .inr _ => G₁ x * ENNReal.ofReal θ
  | .inr _, .inl y => ∫⁻ y' in cell L, G₂ y' * ENNReal.ofReal (periodicHeat L h (y - y'))
  | .inr _, .inr _ => ENNReal.ofReal θ

/-- The pair energy of two sites. -/
def sitePair (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) : WaitSite → WaitSite → ℝ
  | .inl x, .inl y => (min (v (torusNorm L (x - y))) m).toReal
  | _, _ => 0

/-- The potential energy of the particles that do not wait. -/
def siteEnergy (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (Z : Fin n → WaitSite) : ℝ :=
  pairSum (sitePair v L m) Z

/-- The site at the time after `k` on the leg `z` followed by `z'`. -/
def nextSite {j : ℕ} (z z' : Fin (j + 1) → WaitSite) (k : Fin (j + 1)) : WaitSite :=
  if h : (k : ℕ) < j then z ⟨k + 1, by omega⟩ else z' 0

/-- The partition function of `n` bosons with a waiting state on the time grid with `j + 1` steps. -/
def waitTrace (v : ℝ → ℝ≥0∞) (L h θ : ℝ) (G₁ G₂ : Plane → ℝ≥0∞) (m n j : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ Z : Fin n → Fin (j + 1) → WaitSite,
    (∑ π : Equiv.Perm (Fin n), links (fun z z' => ∏ k, waitStep L h θ G₁ G₂ (z k) (nextSite z z' k)) π Z) *
      ENNReal.ofReal (Real.exp (-h * ∑ k, siteEnergy v L m fun i => Z i k))
        ∂(Measure.pi fun _ => Measure.pi fun _ => waitMeasure L)

open Classical in
/-- The amplitude `a` on the box `c`. -/
def boxAmplitude (L : ℝ) (k : ℕ) (c : Fin 2 → ZMod k) (a : ℝ) (x : Plane) : ℝ≥0∞ :=
  if boxOf L k x = c then ENNReal.ofReal a else 0

end BoseGas2D.Gas
