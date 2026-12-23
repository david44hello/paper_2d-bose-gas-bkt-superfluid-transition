-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
import BoseGas2D.Gas.Environment
import BoseGas2D.Gas.FlagProbabilitySum

/-!
# Flags are rare
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open Planar (Vertex)

namespace FlagProbability

/-- At small densities a box contains many particles. -/
theorem le_mean_count {ρ L K B δ J : ℝ} {k : ℕ} (hρ : 0 < ρ) (hJ : 1 ≤ J) (hρJ : ρ < Real.exp (-J))
    (hK : 1 ≤ K) (hs : IsScale ρ L K B k δ) : J ≤ ρ * (L / k) ^ 2 := by
  have h1 : J < Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv, lt_neg]
    exact (Real.log_lt_iff_lt_exp hρ).2 hρJ
  have h2 : 0 < Real.log (1 / ρ) := by linarith
  have h3 : 1 ≤ (L / k) ^ 2 * ρ / Real.log (1 / ρ) := by
    have := hK.trans hs.side_lower
    rwa [energyScale, ← mul_div_assoc] at this
  rw [le_div_iff₀ h2, one_mul] at h3
  linarith

end FlagProbability

/-- **Flags are rare.** The mean of the bound for the flags in the law of the paths. The marks have the
probability `J/μ`, `μ = ρ s²`. -/
theorem exists_flag_probability {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (ν q : ℝ) (hν : 0 < ν) (hq : 0 < q) :
    ∃ K B : ℝ, 1 ≤ K ∧ 1 ≤ B ∧ ∀ M₁ : ℕ, ∃ (J : ℝ) (K₁ : ℕ) (q₁ ρ₁ : ℝ), 1 ≤ J ∧ 0 < q₁ ∧ 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q₀ : ℕ) [NeZero k],
        L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 2 →
        IsScale ρ L K B k (1 / T / 2 ^ q₀) → J ≤ ρ * (L / k) ^ 2 ∧
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q₀ ≤ p → ∀ (j' : ℕ), j' + 1 = 2 ^ (p - q₀) →
            ∀ (hj : 2 * (j' + 1) ≤ 2 ^ p - 1) (V : Finset (Vertex k)),
              gridMean v L T m (fun w : Legs n (2 ^ p - 1) =>
                flagBound v k (L / k) (1 / T / 2 ^ p) (guardRadius ρ) ν (J / (ρ * (L / k) ^ 2)) q₁ m K₁ M₁ V
                  (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
                  fun i => secondAnchor hj (w i)) ≤
                ENNReal.ofReal (q ^ V.card) := by
  have hq4 : 0 < q / 4 := by positivity
  obtain ⟨c₁, C₂, K, B, ρ₁, hc₁, -, hK, hB, hρ₁, hE⟩ :=
    exists_environment hv (min ν (1 / 2)) (q / 4) (lt_min hν (by norm_num)) hq4
  refine ⟨K, B, hK, hB, fun M₁ => ?_⟩
  obtain ⟨J, K₁, hJ, hM⟩ := exists_mark_bound c₁ C₂ (q / 4) hc₁ hq4 (121 ^ 2) (2 * M₁)
  have hJ0 : 0 < J := one_pos.trans_le hJ
  refine ⟨J, K₁, q / 4, min ρ₁ (Real.exp (-J)), hJ, hq4, lt_min hρ₁ (Real.exp_pos _), ?_⟩
  intro ρ T hρ hρ' hT
  obtain ⟨L₁, hL₁, hE⟩ := hE ρ T hρ (hρ'.trans_le (min_le_left _ _)) hT
  refine ⟨L₁, hL₁, ?_⟩
  intro L m n k q₀ _ hL hm hn hn' hs
  have hμ := FlagProbability.le_mean_count hρ hJ (hρ'.trans_le (min_le_right _ _)) hK hs
  obtain ⟨p₀, hE⟩ := hE L m n k q₀ hL hm hn hn' hs
  refine ⟨hμ, p₀, fun p hp hqp j' hj' hj V => ?_⟩
  refine (FlagProbability.gridMean_flagBound_le hv.measurable hj hM (hL₁.trans_le hL)
    (min_le_left _ _) ((min_le_right _ _).trans_lt (by norm_num)) hJ0 hμ hq4.le hq4.le hq4.le
    (hE p hp hqp j' hj' hj) V).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  linarith

end BoseGas2D.Gas
