-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs

/-!
# The planar XY model on the Nishimori line: notation for the proofs
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

/-- Positive smooth probability densities on the circle. -/
structure IsNoise (w : UnitAddCircle → ℝ) : Prop where
  pos : ∀ u, 0 < w u
  smooth : ContDiff ℝ 2 fun s : ℝ => w (s : UnitAddCircle)
  integral_eq_one : ∫ u, w u = 1

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) (w : UnitAddCircle → ℝ)

/-- The mean square `∫ |C_ab(ω)|² Z(ω) dω`: the squared norm of the conditional mean of
`e(θ_b - θ_a)` given `Y = ∇θ + ω`. -/
def corr (a b : V) : ℝ :=
  ∫ ω : E → UnitAddCircle, ‖gibbsCorr src tgt w a b ω‖ ^ 2 * partition src tgt w ω

/-- The derivative of `Z_t(ω)` at `t = 0`. -/
def slope (h : E → ℝ) (ω : E → UnitAddCircle) : ℝ :=
  deriv (fun τ : ℝ => partition src tgt w (shiftBy h τ ω)) 0

/-- The observation `∇θ + τ h + ω`. -/
def signal (h : E → ℝ) (τ : ℝ) (θ : V → UnitAddCircle) (ω : E → UnitAddCircle) :
    E → UnitAddCircle :=
  fun e => θ (tgt e) - θ (src e) + ((τ * h e : ℝ) : UnitAddCircle) + ω e

end Graph

open Classical in
/-- The mean square correlation in `Λ` with free boundary, zero if a site is missing. -/
def boxCorr (Λ : Finset Site) (w : UnitAddCircle → ℝ) (a b : Site) : ℝ :=
  if h : a ∈ Λ ∧ b ∈ Λ then corr (boxSrc Λ) (boxTgt Λ) w ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

end BoseGas2D.Planar
