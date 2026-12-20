-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Defs.Sync

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Input package linking planar phase observations to integer current laws (Proposition 6.1),
parameterized explicitly by any deletion-dominated `MaskLaw (TorusEdge n) p`. -/
structure MeasurementModel where
  /-- Expected overlap affinity `E ∑_d √(p_d p_{d + s_{ab}})` for retained `Bin(M, 1/2)`
  edge counts under the mask law `μ`. -/
  affinity : ∀ (n : ℕ) [NeZero n], ℕ → ∀ (p : ℝ),
    MaskLaw (TorusEdge n) p → TorusVert n → TorusVert n → ℝ
  /-- Expected conditional horizontal-transport variance `E Var(H | D, M)` under `μ`. -/
  condVar : ∀ (n : ℕ) [NeZero n], ℕ → ∀ (p : ℝ), MaskLaw (TorusEdge n) p → ℝ
  hcondVar_nonneg : ∀ (n : ℕ) [NeZero n] (M : ℕ) (p : ℝ) (μ : MaskLaw (TorusEdge n) p),
    0 ≤ condVar n M p μ
  /-- Reported-angle noise standard deviation `σ(M)` vanishes as `M → ∞` (LLN & bounded convergence). -/
  noiseStd : ℕ → ℝ
  hnoiseStd_nonneg : ∀ M, 0 ≤ noiseStd M
  hnoiseStd_vanish : ∀ σ₀ > 0, ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M ≥ M₀, noiseStd M ≤ σ₀
  /-- Underlying synchronization model for the reported edge phases. -/
  sync : SyncModel
  /-- Fourier-character Cauchy–Schwarz bound from Section 6:
  any modulus-`≤ 1` open test `U_{ab}` has correlation bounded by `affinity`. -/
  hopen_le_affinity : ∀ (n : ℕ) [NeZero n] (M : ℕ) (p : ℝ) (μ : MaskLaw (TorusEdge n) p)
    (a b : TorusVert n) (U : SyncTest n) (u : ℝ),
    (∀ θ : TorusVert n → ℝ, sync.expect n p μ (noiseStd M) θ 0 U = (u : ℂ) * eTurn (θ b - θ a)) →
    |u| ≤ affinity n M p μ a b
  /-- Fisher-information / derivative bound from Section 6:
  `∫_0^{1/2} |∂_t P_t| dt ≤ 2π √(E Var(H | D, M))`, dominating `|E W(1/2) - E W(0)| = 2|w|`. -/
  hwinding_le_var : ∀ (n : ℕ) [NeZero n] (M : ℕ) (p : ℝ) (μ : MaskLaw (TorusEdge n) p)
    (W : SyncTest n) (w : ℝ),
    (∀ θ t, sync.expect n p μ (noiseStd M) θ t W = (w : ℂ) * eTurn t) →
    2 * |w| ≤ 2 * Real.pi * Real.sqrt (condVar n M p μ)

end BoseGas2D
