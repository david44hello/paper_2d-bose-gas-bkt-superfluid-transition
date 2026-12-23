-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceDefs
import BoseGas2D.Gas.ChoiceLaw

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

/-- **The choice lemma.** -/
theorem exists_choice_mask (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ lam : ℝ, 0 < lam → ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (N n : ℕ) [NeZero N] (s r₀ : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞)
        (a : Fin (n + 1) → Fin 2 → ℤ) (J : Edge N → Finset (Fin (n + 1))), 4 ≤ N → 0 < s → 0 < r₀ →
        r₀ ≤ ε * s → IsChoiceData N K M₁ s r₀ ν lam h a J →
          ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧
            (∀ S : Finset (Edge N), (∀ e ∈ S, J e ≠ ∅) →
              μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card) ∧
            -- the variance that remains when the unlabelled positions are known
            (∀ g : (Fin (n + 1) → Plane) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (n + 1)))
              (u : Fin (n + 1) → Fin 2 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
              ENNReal.ofReal (∫ m, condVariance M m ∂μ) * ∫⁻ y, exclusionDensity (N * s) r₀ h y ≤
                ∫⁻ y, exclusionDensity (N * s) r₀ h y *
                  ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2)) ∧
            -- the overlap of the unlabelled densities after moving one point by `z`
            ∀ (b b' : Vertex N) (z : Plane), ENNReal.ofReal (s ^ 2 / 4) ≤ volume {x | x ∈ cell (N * s) ∧
                boxOf (N * s) N x = vertexBox b ∧ boxOf (N * s) N (x + z) = vertexBox b'} →
              ENNReal.ofReal ((if b = b' then μ.real {m | m (b, .east) = false} else
                  ∫ m, currentAffinity M m b b' ∂μ) / 32) *
                (n ! * ∫⁻ y, exclusionDensity (N * s) r₀ h y) ≤
              ∫⁻ x in {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧
                  boxOf (N * s) N (x + z) = vertexBox b'},
                ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell (N * s)},
                  (foldedDensity (N * s) r₀ h (Fin.cons x Y : Fin (n + 1) → Plane) *
                    foldedDensity (N * s) r₀ h (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
                      (1 / 2 : ℝ) := by
  obtain ⟨ν, hν, H⟩ := Choice.exists_law M hM p hp hp1
  refine ⟨ν, hν, fun lam hlam => ?_⟩
  obtain ⟨M₁, hM₁, H⟩ := H lam hlam
  refine ⟨M₁, hM₁, fun K => ?_⟩
  obtain ⟨ε, hε, H⟩ := H K
  refine ⟨ε, hε, fun N n _ s r₀ h a J hN hs hr hrs hD => ?_⟩
  obtain ⟨μ, hμ, h1, h2, h3⟩ := H N n s r₀ h a J hN hs hr hrs hD
  exact ⟨μ, hμ, h1, h2, h3⟩

end BoseGas2D.Gas
