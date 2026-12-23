-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
import BoseGas2D.Gas.GridLower
import BoseGas2D.Gas.GridUpper
import BoseGas2D.Gas.LimitLower

/-!
# The low-temperature side of the transition

Theorem 1.1(a).
-/

public section

namespace BoseGas2D.Gas

/-- **Theorem 1.1(a).** For every repulsive interaction of finite range there are `ρ₀ < e^{-e}` and `c > 0`
such that at every density `ρ < ρ₀` and every temperature `0 < T ≤ ρ/(ℓ log ℓ)`, `ℓ = log(1/ρ)`, the
superfluid fraction is at least `c T/ρ`, and the one-particle density matrix lies between two inverse
powers, in all large samples of density close to `ρ`. The constants `c'`, `C`, `ν` depend on the
interaction, on `ρ` and on `T` only. -/
theorem low_temperature {v : ℝ → ENNReal} (hv : IsRepulsive v) :
    ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < c ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ →
        ∀ T, 0 < T → T ≤ ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) →
          ∃ c' C ν δ L₀ : ℝ, 0 < c' ∧ 0 < C ∧ 0 < ν ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              c * T / ρ ≤ superfluidFraction v L T (n + 1) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                c' * (1 + torusNorm L z) ^ (-(1 / 2) : ℝ) ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * (1 + torusNorm L z) ^ (-ν) := by
  obtain ⟨cG, ρa, hcG, hρa, HL⟩ := exists_grid_lower hv
  obtain ⟨ρb, hρb, HU⟩ := exists_grid_upper hv
  obtain ⟨ρc, hρc, HP⟩ := exists_partitionFunction_pos hv
  have he : 0 < Real.exp (-Real.exp 1) := Real.exp_pos _
  refine ⟨min (min ρa ρb) (min ρc (Real.exp (-Real.exp 1) / 2)), cG / 4,
    lt_min (lt_min hρa hρb) (lt_min hρc (by positivity)),
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self he), by positivity,
    fun ρ hρ hρ0 T hT hTle => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, -⟩ := (lt_min_iff.1 hρ0).imp lt_min_iff.1 lt_min_iff.1
  obtain ⟨c', La, hc', hLa, Hlow⟩ := HL ρ T hρ hρ1 ⟨hT, hTle⟩
  obtain ⟨C, ν, Lb, hC, hν, hLb, Hup⟩ := HU ρ T hρ hρ2 ⟨hT, hTle⟩
  obtain ⟨Lc, hLc, Hpos⟩ := HP ρ T hρ hρ3 ⟨hT, hTle⟩
  refine ⟨c', C, ν, ρ / 2, max (max La Lb) Lc, hc', hC, hν, by positivity, lt_max_of_lt_right hLc,
    fun n L hL hn => ?_⟩
  obtain ⟨⟨hL1, hL2⟩, hL3⟩ := (max_le_iff.1 hL).imp_left max_le_iff.1
  have hL0 : 0 < L := hLc.trans_le hL3
  have hLsq : 0 < L ^ 2 := by positivity
  rw [abs_le] at hn
  have hdiv : ((n + 1 : ℕ) : ℝ) / L ^ 2 * L ^ 2 = n + 1 := by
    rw [div_mul_cancel₀ _ hLsq.ne']; push_cast; rfl
  have hge : ρ * L ^ 2 / 2 ≤ n + 1 := by nlinarith [hn.1]
  have hle : (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 := by nlinarith [hn.2, mul_pos hρ hLsq]
  have hpos := Hpos L (n + 1) hL3 (by push_cast; exact hle)
  refine ⟨hpos, ?_, fun x z => ?_⟩
  · refine le_trans ?_ (le_superfluidFraction_of_grid hv hL0 hT (n + 1) hcG.le hpos fun m hm => ?_)
    · push_cast
      rw [show cG / 4 * T / ρ = cG * T / (4 * ρ) by ring,
        show L ^ 2 * T / (2 * (n + 1 : ℝ)) * cG = cG * T * L ^ 2 / (2 * (n + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hle (mul_pos hcG hT).le]
    · obtain ⟨p₀, hp⟩ := Hlow L m n hL1 hm hge hle
      exact ⟨p₀, fun p hp' => (hp p hp').1⟩
  · have hz : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
    have hl := le_densityMatrix_of_grid hv hL0 hT n x (x + z)
      (c := c' * (1 + torusNorm L z) ^ (-(1 / 2) : ℝ)) (by positivity) hpos fun m hm => by
        obtain ⟨p₀, hp⟩ := Hlow L m n hL1 hm hge hle
        exact ⟨p₀, fun p hp' => (hp p hp').2 x z⟩
    have hu := densityMatrix_le_of_dyadic hv hL0 hT n x (x + z)
      (B := C * (1 + torusNorm L z) ^ (-ν)) (by positivity) hpos fun m hm => by
        obtain ⟨p₀, hp⟩ := Hup L m n hL2 hm hle
        exact ⟨p₀, fun p hp' => hp p hp' x z⟩
    exact ⟨hl.1, hl.2, hu.2.2⟩

end BoseGas2D.Gas
