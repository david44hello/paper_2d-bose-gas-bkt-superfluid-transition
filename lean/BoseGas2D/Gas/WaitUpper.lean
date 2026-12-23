-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitDefs
import BoseGas2D.Gas.TiltLimit
import BoseGas2D.Gas.RareArms
import BoseGas2D.Gas.TiltLimitTaylor
import BoseGas2D.Gas.WaitUpperGrid
import BoseGas2D.Gas.WaitUpperLimit

/-!
# The tilt in the gas with a waiting state

The amplitude from the waiting state to the box `c` is larger by the factor `exp F`. A tilt by a function
`f` with `f = F` on `c` and `f = 0` on the other box removes this factor, at the price of the field `|∇f|²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Upper bound for the gas with a waiting state.** -/
theorem exists_waitTrace_le : ∃ C : ℝ, 0 < C ∧ ∀ (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n k : ℕ) [NeZero k]
    (κ E F : ℝ) (c c' : Fin 2 → ZMod k) (f : Plane → ℝ), IsRepulsive v → 0 < L → 0 < T → 0 < κ →
      0 ≤ E → ContDiff ℝ 3 f → (∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) →
      (∀ x, boxOf L k x = c → f x = F) → (∀ x, boxOf L k x = c' → f x = 0) → ∀ ε : ℝ, 0 < ε →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          waitTrace v L (1 / T / 2 ^ p) (Real.exp (-(1 / T / 2 ^ p) * E))
              (boxAmplitude L k c' (1 / T / 2 ^ p * κ))
              (boxAmplitude L k c (1 / T / 2 ^ p * (κ * Real.exp F))) m n (2 ^ p - 1) ≤
            ENNReal.ofReal (∑ i ∈ Finset.range (n + 1),
              Real.exp (-(1 / T) * (E - C * κ * (1 + (L / k) ^ 2)) * i) *
                fieldTrace v L T m (n - i) (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 +
                  C * κ * boxCount L k {c, c'} X) + ε) := by
  refine ⟨5 / 2, by norm_num, ?_⟩
  intro v L T m n k _ κ E F c c' f hv hL hT hκ _ hf hfp hfc hfc' ε hε
  have ht : 0 < 1 / T := one_div_pos.2 hT
  obtain ⟨M, hM⟩ := TiltLimit.exists_isSmooth hL hf hfp
  refine WaitUpper.exists_le_of_tilt hv hL hT m n k {c, c'} (5 / 2 * κ) hf hfp (fun _ => rfl)
    (W := fun p => waitTrace v L (1 / T / 2 ^ p) (Real.exp (-(1 / T / 2 ^ p) * E))
      (boxAmplitude L k c' (1 / T / 2 ^ p * κ))
      (boxAmplitude L k c (1 / T / 2 ^ p * (κ * Real.exp F))) m n (2 ^ p - 1))
    (w := fun i => Real.exp (-(1 / T) * (E - 5 / 2 * κ * (1 + (L / k) ^ 2)) * i))
    (fun i => (Real.exp_pos _).le) ?_ hε
  -- the grids that are fine enough
  set K : ℝ := 2 * (n ^ 2 * m) + κ * (1 + (L / k) ^ 2) with hK
  have hK1 : (0 : ℝ) ≤ 2 * (n ^ 2 * m) := by positivity
  have hK2 : 0 ≤ κ * (1 + (L / k) ^ 2) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * (1 / T * K))
  refine ⟨max 2 N, fun p hp => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  have hpow : (0 : ℝ) < 2 ^ (q + 2 + 1) := by positivity
  have hh : 0 < 1 / T / 2 ^ (q + 2 + 1) := by positivity
  have hsmall : 1 / T / 2 ^ (q + 2 + 1) * K ≤ 1 / 2 := by
    have h1 : (N : ℝ) ≤ 2 ^ (q + 2 + 1) := by
      have h2 : N ≤ 2 ^ (q + 2 + 1) :=
        (by omega : N ≤ q + 2 + 1).trans (Nat.lt_two_pow_self (n := q + 2 + 1)).le
      exact_mod_cast h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hpow]
    linarith
  have e1 := mul_le_mul_of_nonneg_left (by rw [hK]; linarith : 2 * ((n : ℝ) ^ 2 * m) ≤ K) hh.le
  have e2 := mul_le_mul_of_nonneg_left (by rw [hK]; linarith : κ * (1 + (L / k) ^ 2) ≤ K) hh.le
  exact WaitUpper.waitTrace_le_sum hv.measurable hL hh hκ E F hf.continuous.measurable hM.bound hfc hfc'
    m n ((Real.exp_le_exp.2 (by linarith)).trans LoopBounds.exp_half_le_two) (by linarith) q
      (div_mul_cancel₀ _ hpow.ne')

end BoseGas2D.Gas
