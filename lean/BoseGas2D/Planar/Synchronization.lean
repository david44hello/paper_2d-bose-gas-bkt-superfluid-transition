-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs
import BoseGas2D.Planar.Open

/-!
# Two-dimensional synchronization

Theorem 2.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

/-- **Theorem 2.1 (two-dimensional synchronization).** For every `α > 0` there are positive `p₀`, `σ₀`, `c`,
`C` and a size `n₀` such that for all `n ≥ n₀`, `p ≤ p₀` and `0 ≤ σ ≤ σ₀` the following holds on the torus
`(ℤ/nℤ)²`. Let `μ` be a law of masks that erases each set `S` of edges with probability at most `p^|S|`
(`ErasureBound`). Given the mask, let the errors on the edges be independent, symmetric, with densities,
carried by `[-1/2, 1/2]`, and with second moment at most `σ²` on the edges that are not erased (`ErrorLaw`).
The law of each error depends only on its edge and on whether this edge is erased. Then

* there is a test of modulus at most one, invariant under gradients, that recovers the twist `t`: its mean
  is `w e(t)` with a real `w ≥ 1/2` (`HasWindingTest`),
* for all vertices `a`, `b` there is a test of modulus at most one, depending only on the observations and the
  mask in the ball of radius `C (1 + dist(a,b))` about `a`, that recovers the phase difference: without twist
  its mean is `u e(θ_b - θ_a)` with a real `u ≥ c (1 + dist(a,b))^(-α)` (`HasOpenTest`). An edge is in the
  ball if its starting point is. -/
theorem planar_synchronization (α : ℝ) (hα : 0 < α) :
    ∃ p₀ σ₀ c C : ℝ, 0 < p₀ ∧ 0 < σ₀ ∧ 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ p σ : ℝ, p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ →
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
      ∀ ν : Edge n → Bool → Measure ℝ, ErrorLaw σ ν →
        HasWindingTest μ ν ∧ ∀ a b : Vertex n, HasOpenTest μ ν α c C a b := by
  obtain ⟨τ₁, hτ₁, hwind⟩ := winding_test
  obtain ⟨τ₂, c, C, hτ₂, hc, hC, hopen⟩ := open_test α hα
  set τ : ℝ := min τ₁ τ₂ with hτ
  have hτ0 : 0 < τ := lt_min hτ₁ hτ₂
  refine ⟨τ / 2, √(τ / 2), c, C, by positivity, by positivity, hc, hC, 2, ?_⟩
  intro n _ hn p σ hp hσ0 hσ μ _ hμ ν hν
  have hne : Nonempty (Edge n) := ⟨(0, .east)⟩
  have hp0 : 0 ≤ p := DominatedBy.nonneg (μ := μ) hμ
  have hsq : σ ^ 2 ≤ τ / 2 := by
    calc σ ^ 2 ≤ √(τ / 2) ^ 2 := pow_le_pow_left₀ hσ0 hσ 2
      _ = τ / 2 := Real.sq_sqrt (by positivity)
  have hsum : σ ^ 2 + p ≤ τ := by linarith
  exact ⟨hwind n hn σ p hp0 (hsum.trans (min_le_left _ _)) μ hμ ν hν,
    fun a b => hopen n hn σ p hp0 (hsum.trans (min_le_right _ _)) μ hμ ν hν a b⟩

end BoseGas2D.Planar
