-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceDefs
public import BoseGas2D.Gas.GridLaw

/-!
# Arms

An arm is the path of a particle during a part `δ = (j + 1) h` of the period, given by its positions at
the times `0, h, …, j h`. Its end, the position at the time `δ`, is a separate point. This file fixes the
tests for arms: confinement, contact with another arm, regular paths, and the tests of the middle
point between a first and a second arm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The integral of `f` over the free arms from `a` to `z`. For `f = 1` this is `heat ((j+1) h) (z - a)`. -/
def armIntegral (h : ℝ) {j : ℕ} (a z : Plane) (f : (Fin (j + 1) → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, legKernel (heat h) w (fun _ => z) * f w ∂startLegs a j

/-- The integral of `f` over the free walks of `r` steps of length `h` that start at `a`. -/
def walkIntegral (h : ℝ) {r : ℕ} (a : Plane) (f : (Fin (r + 1) → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * f w ∂startLegs a r

/-- A set `S` of paths of `r` steps with small probability: the walks in `S` have, as a density of their
end point, at most `exp(-g)` times the heat kernel at twice the time. -/
structure IsRareTest (L h g : ℝ) {r : ℕ} (S : Set (Fin (r + 1) → Plane)) : Prop where
  measurable : MeasurableSet S
  periodic : ∀ w (u : Fin 2 → ℤ), (fun k => w k + period L u) ∈ S ↔ w ∈ S
  rare : ∀ (a : Plane) (φ : Plane → ℝ≥0∞), Measurable φ →
    walkIntegral h a (fun w : Fin (r + 1) → Plane => S.indicator (fun w => φ (w (Fin.last r))) w) ≤
      ∫⁻ z, ENNReal.ofReal (Real.exp (-g) * heat (2 * (r * h)) (z - a)) * φ z

/-- The arm `w` together with its end `z`. -/
def withEnd {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) : Fin (j + 2) → Plane :=
  Fin.snoc (α := fun _ => Plane) w z

/-- The path stays in the ball of radius `R` about its start. -/
def Confined (R : ℝ) {j : ℕ} (w : Fin (j + 1) → Plane) : Prop := ∀ k, ‖w k - w 0‖ ≤ R

/-- Two arms come within the distance `R` on the torus. -/
def Contact (L R : ℝ) {j : ℕ} (w w' : Fin (j + 1) → Plane) : Prop := ∃ k, torusNorm L (w k - w' k) ≤ R

/-- The path has two positions at a distance larger than `d`. -/
def IsLong (d : ℝ) {j : ℕ} (l : Fin (j + 1) → Plane) : Prop := ∃ k k', d < ‖l k - l k'‖

/-- The path visits the `A`-neighbourhood of the box `c`. -/
def Visits (L : ℝ) {k : ℕ} [NeZero k] (A : ℕ) (c : Fin 2 → ZMod k) {j : ℕ} (l : Fin (j + 1) → Plane) :
    Prop := ∃ i, boxOf L k (l i) ∈ boxNear A {c}

/-- The distance `r₀ = ρ^{-1/2} / ℓ²` to be kept between points at the same time. -/
def guardRadius (ρ : ℝ) : ℝ := 1 / (√ρ * Real.log (1 / ρ) ^ 2)

open Classical in
/-- The scales `2^i` between `ρ^{-1/4}` and `ρ^{-1/2}` on which the path moves by at most
`C₀ 2^{i/2}` during the time `4 · 2^i` after (`dir = true`) or before (`dir = false`) the time `k h`. -/
def goodScales (ρ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) (dir : Bool) (k : Fin (r + 1)) : Finset ℕ :=
  (Finset.range ⌈1 / ρ⌉₊).filter fun i => ρ ^ (-(1 / 4) : ℝ) ≤ 2 ^ i ∧ (2 : ℝ) ^ i ≤ ρ ^ (-(1 / 2) : ℝ) ∧
    ∀ k' : Fin (r + 1), (if dir then k ≤ k' else k' ≤ k) → |(k' : ℝ) - k| * h ≤ 4 * 2 ^ i →
      ‖l k' - l k‖ ≤ C₀ * √(2 ^ i)

/-- Regular paths: they move by at most `r₀/10` during short times up to `ρ^{-1+ε}`, and from each
time in the first half on (before each time in the second half) a fraction of all scales is good. -/
structure IsRegularArm (ρ ε c₀ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) : Prop where
  small_windows : ∀ k k' : Fin (r + 1), |(k' : ℝ) - k| * h ≤ ρ ^ (-1 + ε) →
    ‖l k' - l k‖ ≤ guardRadius ρ / 10
  forward : ∀ k : Fin (r + 1), 2 * (k : ℕ) ≤ r →
    c₀ * Real.log (1 / ρ) ≤ (goodScales ρ C₀ h l true k).card
  backward : ∀ k : Fin (r + 1), r ≤ 2 * (k : ℕ) →
    c₀ * Real.log (1 / ρ) ≤ (goodScales ρ C₀ h l false k).card

section Tests

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

open Classical in
/-- The kernel of an arm from `a` to `z` that stays within `10 s` of `a`, with the interaction with the
arms `c i`, `i ∈ O`. -/
def armKernel (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset ι) (c : ι → Fin (j + 1) → Plane)
    (a z : Plane) : ℝ≥0∞ :=
  armIntegral h a z fun w => if Confined (10 * s) w then
    ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m w (c i))) else 0

/-- The tests of a middle point `z` for the leg `i` against the legs in `O`. The first arms are `P`, the
second arms `Q`, they start at the middle points `Q i 0` and end at `b i`. -/
structure PassesTests (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (O : Finset ι) (i : ι) (z : Plane) : Prop where
  near_start : ‖z - P i 0‖ ≤ 6 * s
  near_end : ‖b i - z‖ ≤ 6 * s
  separated : ∀ i' ∈ O, r₀ < torusNorm L (z - Q i' 0)
  first : ENNReal.ofReal (heat ((j + 1) * h) (z - P i 0) / 2) ≤ armKernel v L h m s O P (P i 0) z
  second : ENNReal.ofReal (heat ((j + 1) * h) (b i - z) / 2) ≤ armKernel v L h m s O Q z (b i)

/-- The square `[s a, s (a + 1))` of a point, as an element `a` of `ℤ²`. -/
def squareOf (s : ℝ) (x : Plane) : Fin 2 → ℤ := fun l => ⌊x l / s⌋

/-- A strongly good leg: it passes all tests against all other legs, and so do most of the other
possible middle points in the square of its anchor and in the two next squares. -/
structure IsStrong (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ ν : ℝ) (P Q : ι → Fin (j + 1) → Plane)
    (b : ι → Plane) (i : ι) : Prop where
  confined : Confined (10 * s) (P i) ∧ Confined (10 * s) (Q i)
  separated : ∀ i', i' ≠ i → r₀ < torusNorm L (P i 0 - P i' 0) ∧ r₀ < torusNorm L (b i - b i')
  passes : PassesTests v L h m s r₀ P Q b (Finset.univ.erase i) i (Q i 0)
  supply : ∀ (d : Planar.Dir) (e : Bool), ENNReal.ofReal ((1 - ν) * s ^ 2) ≤
    volume {z | z ∈ planeBox s (squareOf s (P i 0) + cellStep d e) ∧
      PassesTests v L h m s r₀ P Q b (Finset.univ.erase i) i z}

end Tests

/-! ### The arms of the legs near a cut -/

/-- The first arm: the positions `0, …, r - 1` of a leg, `r = j' + 1`. -/
def firstArm {j j' : ℕ} (hj : 2 * (j' + 1) ≤ j) (w : Fin (j + 1) → Plane) : Fin (j' + 1) → Plane :=
  fun k => w ⟨k, by omega⟩

/-- The second arm: the positions `r, …, 2 r - 1`. -/
def secondArm {j j' : ℕ} (hj : 2 * (j' + 1) ≤ j) (w : Fin (j + 1) → Plane) : Fin (j' + 1) → Plane :=
  fun k => w ⟨j' + 1 + k, by omega⟩

/-- The position `2 r`. -/
def secondAnchor {j j' : ℕ} (hj : 2 * (j' + 1) ≤ j) (w : Fin (j + 1) → Plane) : Plane :=
  w ⟨2 * (j' + 1), by omega⟩

/-- The side `s = L/k` of the boxes and the length `δ` of the arms in units of `s² ≈ K/u`. -/
structure IsScale (ρ L K B : ℝ) (k : ℕ) (δ : ℝ) : Prop where
  pos : 0 < k
  side_lower : K ≤ (L / k) ^ 2 * energyScale ρ
  side_upper : (L / k) ^ 2 * energyScale ρ ≤ 4 * K
  time_lower : (L / k) ^ 2 / B ≤ δ
  time_upper : δ ≤ 2 * (L / k) ^ 2 / B

end BoseGas2D.Gas
