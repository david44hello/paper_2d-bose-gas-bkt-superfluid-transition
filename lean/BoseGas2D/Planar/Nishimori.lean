-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs
public import BoseGas2D.Planar.Synchronization
public import BoseGas2D.Planar.SpinHighTemp
public import BoseGas2D.Planar.SpinPower
public import BoseGas2D.Planar.NishimoriParts

/-!
# The planar XY model on the Nishimori line

Corollary 10.1.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace BoseGas2D.Planar

/-- **Corollary 10.1 (the planar XY model on the Nishimori line).** The disorder average of the
correlation is `averageCorr` on the torus of side `n` and `boxAverageCorr Λ` on a finite part `Λ` of
`ℤ²` with free boundary. The curvature is `I_n(β)`. In order, for `β ≥ 0`:

1. on every torus the correlation is real, nonnegative and nondecreasing in `β`,
2. its limit `L` along finite parts exhausting `ℤ²` exists and has the same properties,
3. for every `ε > 0`, at all `β ≥ β₀(ε)` both lie between two powers of the distance; the lower one
   has the exponent `ε` and a constant that depends on `ε` only,
4. the curvature is nonnegative and nondecreasing in `β`,
5. at large `β` it has a strictly positive lower limit,
6. at small `β > 0` the correlations decay exponentially in the distance, and the curvature in `n`.

The bounds for tori in 3 and 6 hold for all large `n`. -/
theorem nishimori_line :
    (∀ (n : ℕ) [NeZero n] (a b : Vertex n),
      (∀ β, 0 ≤ β → (averageCorr torusSrc target (vonMises β) a b).im = 0 ∧
        0 ≤ (averageCorr torusSrc target (vonMises β) a b).re) ∧
      MonotoneOn (fun β => (averageCorr torusSrc target (vonMises β) a b).re) (Ici 0)) ∧
    ∃ L : ℝ → Site → Site → ℝ,
      (∀ β, 0 ≤ β → ∀ a b, 0 ≤ L β a b ∧
        Tendsto (fun Λ : Finset Site => boxAverageCorr Λ (vonMises β) a b) atTop
          (𝓝 (L β a b : ℂ))) ∧
      (∀ a b, MonotoneOn (fun β => L β a b) (Ici 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ β, β₀ ≤ β →
        ∃ (C c' : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c' ∧
          (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
            c * (1 + (supDist a b : ℝ)) ^ (-ε) ≤
              (averageCorr torusSrc target (vonMises β) a b).re ∧
            (averageCorr torusSrc target (vonMises β) a b).re ≤
              C * (1 + (supDist a b : ℝ)) ^ (-c')) ∧
          ∀ a b : Site, c * (1 + (siteDist a b : ℝ)) ^ (-ε) ≤ L β a b ∧
            L β a b ≤ C * (1 + (siteDist a b : ℝ)) ^ (-c')) ∧
      (∀ (n : ℕ) [NeZero n],
        (∀ β, 0 ≤ β → 0 ≤ curvature torusSrc target (vonMises β) (twist n)) ∧
        MonotoneOn (fun β => curvature torusSrc target (vonMises β) (twist n)) (Ici 0)) ∧
      (∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
        ∀ (n : ℕ) [NeZero n], n₀ ≤ n → c ≤ curvature torusSrc target (vonMises β) (twist n)) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
        (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
          (averageCorr torusSrc target (vonMises β) a b).re ≤ C * Real.exp (-c * supDist a b)) ∧
        (∀ a b : Site, L β a b ≤ C * Real.exp (-c * siteDist a b)) ∧
        ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
          curvature torusSrc target (vonMises β) (twist n) ≤ C * Real.exp (-c * n) :=
  ⟨fun n _ a b => Nishimori.torus_signs n a b, fun β => Nishimori.planeCorr (vonMises β),
    fun β _ a b => ⟨Nishimori.planeCorr_nonneg (isNoise_vonMises β) a b,
      Nishimori.tendsto_boxAverageCorr (isNoise_vonMises β) a b⟩,
    fun a b _ h₁ _ _ h => Nishimori.planeCorr_mono h₁ h a b,
    fun _ hε => Nishimori.power_bounds hε, fun n _ => Nishimori.curvature_signs n,
    Nishimori.curvature_lower, Nishimori.exponential_bounds⟩

end BoseGas2D.Planar
