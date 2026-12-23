-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Removal
import BoseGas2D.Gas.ShortageMain

/-!
# A shortage of particles is unlikely
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Shortage.** A repulsive field on the central parts of a set of boxes raises the free energy by at
least the order `u` times the mean number of particles in these boxes. -/
theorem exists_shortage_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ Λ c K ρ₁ : ℝ, 0 < Λ ∧ 0 < c ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
        ρ * L ^ 2 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          L / k ≤ L / 16 → B.Nonempty →
            fieldTrace v L T m n (fun X => -(Λ * energyScale ρ * coreCount L k B X)) ≤
              Real.exp (-c * energyScale ρ / T * (ρ * B.card * (L / k) ^ 2)) *
                fieldTrace v L T m n 0 :=
  Shortage.main hv

end BoseGas2D.Gas
