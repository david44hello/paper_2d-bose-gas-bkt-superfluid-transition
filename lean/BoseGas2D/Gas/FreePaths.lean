-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.FreePathsIrregular

/-!
# Long and irregular free paths are rare

The bounds hold on every time grid, with constants that do not depend on the mesh.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- Paths of diameter larger than `D √δ`, `δ = r h`. -/
theorem exists_isRareTest_long : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (L h D : ℝ) (r : ℕ), 0 < L → 0 < h → 0 ≤ D →
    1 ≤ r → IsRareTest L h (κ * D ^ 2 - C) {l : Fin (r + 1) → Plane | IsLong (D * √(r * h)) l} :=
  ⟨144⁻¹, 4, by norm_num, by norm_num, fun _ _ _ _ _ hh hD hr => FreePaths.isRareTest_long hh hD hr⟩

/-- **Irregular paths.** -/
theorem exists_isRareTest_irregular : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∀ ε, 0 < ε → ε ≤ 1 / 8 →
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ (L h : ℝ), 0 < L → 0 < h → h ≤ 1 →
      (∀ r : ℕ, ρ⁻¹ ≤ r * h → r * h ≤ ρ⁻¹ ^ 2 →
        IsRareTest L h (8 * Real.log (1 / ρ))
          {l : Fin (r + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h l}) ∧
      -- the same for paths with a fixed end
      ∀ (j : ℕ), ρ⁻¹ ≤ (j + 1) * h → (j + 1) * h ≤ ρ⁻¹ ^ 2 → ∀ a z : Plane,
        armIntegral h a z ({w : Fin (j + 1) → Plane | ¬IsRegularArm ρ ε c₀ C₀ h (withEnd w z)}.indicator 1) ≤
          ENNReal.ofReal (ρ ^ 8 * heat (2 * ((j + 1) * h)) (z - a)) := by
  refine ⟨1 / 20, 1280, by norm_num, by norm_num, fun ε hε hε1 => ?_⟩
  obtain ⟨ρ₁, h1, h2, h3⟩ := FreePaths.exists_small_density hε hε1
  refine ⟨ρ₁, h1, h2, fun ρ hρ hρ1 L h _ hh hh1 => ⟨fun r hr1 hr2 => ?_, fun j hj1 hj2 a z => ?_⟩⟩
  · exact FreePaths.isRareTest_irregular (h3 ρ hρ hρ1 h r hh hh1 hr1 hr2)
  · haveI : Fact (0 < h) := ⟨hh⟩
    exact FreePaths.armIntegral_irregular_le (h3 ρ hρ hρ1 h (j + 1) hh hh1
      (by push_cast; exact hj1) (by push_cast; exact hj2)) a z

end BoseGas2D.Gas
