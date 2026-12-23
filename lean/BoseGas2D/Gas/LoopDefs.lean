-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A gas of loops on a general space

A particle carries a point `w` of a measure space `(S, ν)`, its path during one period of imaginary
time. The number `M w w'` is the weight for the path `w` to be followed by the path `w'`. A
permutation links the paths to loops. Two paths repel each other by an energy `E w w' ≥ 0`.
All weights are nonnegative and take values in `[0,∞]`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas

variable {S : Type*} {ι : Type*} [Fintype ι]

/-- The weight `∏_i M(w_i, w_{π i})` of the links. -/
def links (M : S → S → ℝ≥0∞) (π : Equiv.Perm ι) (w : ι → S) : ℝ≥0∞ := ∏ i, M (w i) (w (π i))

/-- The sum of `E` over all pairs. -/
def pairSum [DecidableEq ι] (E : S → S → ℝ) (w : ι → S) : ℝ :=
  2⁻¹ * ∑ i, ∑ j, if i = j then 0 else E (w i) (w j)

variable [MeasurableSpace S] (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)

/-- The interacting partition function of `n` particles. -/
def part (n : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin n), links M π w) *
    ENNReal.ofReal (Real.exp (-pairSum E w)) ∂Measure.pi fun _ => ν

/-- The same integral with the additional factor `∑_i A(w_i)`. -/
def partMean (A : S → ℝ) (n : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin n), links M π w) *
    ENNReal.ofReal (Real.exp (-pairSum E w)) * ENNReal.ofReal (∑ i, A (w i)) ∂Measure.pi fun _ => ν

/-- The free partition function of `n` particles with a factor `f(w_i)` for every particle. -/
def freePart (f : S → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → S, (∑ π : Equiv.Perm (Fin n), links M π w) *
    ∏ i, f (w i) ∂Measure.pi fun _ => ν

/-- The weight of a loop of `k` paths with a factor `f` for every path. -/
def loopTrace (f : S → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : Fin k → S, links M (finRotate k) w * ∏ i, f (w i) ∂Measure.pi fun _ => ν

/-- An open chain of `k + 1` paths. The first has the law `μ₁`, the last carries the factor `ψ`. -/
def openChain (μ₁ : Measure S) (ψ : S → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ w : Fin k → S, (∏ i : Fin k, M ((Fin.cons x w : Fin (k + 1) → S) i.castSucc)
    ((Fin.cons x w : Fin (k + 1) → S) i.succ)) * ψ ((Fin.cons x w : Fin (k + 1) → S) (Fin.last k))
      ∂(Measure.pi fun _ => ν) ∂μ₁

/-- The second moment of the winding `∑_i a(u_i)` in a loop of `k` paths, when `M = ∑_u M_u`. -/
def loopSecond {W : Type*} (Mu : W → S → S → ℝ≥0∞) (a : W → ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ w : Fin k → S, ∑' u : Fin k → W, (∏ i, Mu (u i) (w i) (w (finRotate k i))) *
    ENNReal.ofReal ((∑ i, a (u i)) ^ 2) ∂Measure.pi fun _ => ν

end BoseGas2D.Gas
