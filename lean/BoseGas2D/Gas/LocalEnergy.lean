-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.PairBound
import BoseGas2D.Gas.LocalEnergyFubini

/-!
# The energy of crowded boxes
-/

public section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Local energy.** In a grid of boxes of side `a = L/k`, half of the kinetic energy and half of the
interaction are together at least of the order `1/(a² log a)` for every particle that shares its box
with another one. -/
theorem exists_local_energy {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c a₀ : ℝ, 0 < c ∧ 1 < a₀ ∧ ∀ (L : ℝ) (k : ℕ), 0 < L → 4 ≤ k → a₀ ≤ L / k →
      ∀ (m n : ℕ) (f : (Fin n → Plane) → ℝ), 1 ≤ m → ContDiff ℝ 1 f → IsPeriodic L f →
        ∫ X in cells (Fin n) L, c / ((L / k) ^ 2 * Real.log (L / k)) * crowded L k X * f X ^ 2 ≤
          ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) := by
  obtain ⟨c, a₀, hc, ha, h⟩ := LocalEnergy.local_energy_aux hv
  exact ⟨c, a₀, hc, ha, fun L k hL hk hLk m n f hm hf _ => h L k hL hk hLk m n f hm hf⟩

end BoseGas2D.Gas
