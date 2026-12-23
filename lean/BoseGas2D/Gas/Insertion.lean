-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.InsertionScale

/-!
# Insertion of one particle

Proposition 7.1, the upper bound for the increments of the free energy, at low temperature.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Insertion.** One more particle costs a free energy of at most the order `u`. -/
theorem exists_insertion_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → ((n + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 →
        fieldTrace v L T m n 0 ≤
          Real.exp (C * energyScale ρ / T) * fieldTrace v L T m (n + 1) 0 := by
  obtain ⟨R, hR⟩ := hv.finite_range
  set b₀ := |R| + 2 with hb₀
  have hb1 : 1 < b₀ := by linarith [abs_nonneg R]
  have hRb : R ≤ b₀ := by linarith [le_abs_self R]
  refine ⟨2062, Real.exp (-max 14 (8 * Real.log b₀)), by norm_num, Real.exp_pos _,
    fun ρ T hρ hρ1 hlow => ?_⟩
  obtain ⟨hT, hTle⟩ := hlow
  have hlog : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  have hℓ : max 14 (8 * Real.log b₀) ≤ Real.log (1 / ρ) := by
    have := (Real.log_lt_iff_lt_exp hρ).2 hρ1
    rw [hlog]
    linarith
  have hℓ14 := (le_max_left _ _).trans hℓ
  have hρe : ρ = Real.exp (-Real.log (1 / ρ)) := by rw [hlog, neg_neg, Real.exp_log hρ]
  unfold energyScale
  set ℓ := Real.log (1 / ρ)
  have hℓ0 : 0 < ℓ := by linarith
  have hll : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have hu : 0 < ρ / ℓ := div_pos hρ hℓ0
  have htu : Real.log ℓ ≤ 1 / T * (ρ / ℓ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hT]
    rw [le_div_iff₀ (mul_pos hℓ0 hll)] at hTle
    rw [le_div_iff₀ hℓ0]
    linarith
  refine ⟨12 / √(ρ / ℓ), by positivity, fun L m n hL hn => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hLu : 144 ≤ L ^ 2 * (ρ / ℓ) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hu)] at hL
    have h1 := pow_le_pow_left₀ (by norm_num) hL 2
    rw [mul_pow, Real.sq_sqrt hu.le] at h1
    linarith
  rw [Insertion.fieldTrace_zero, Insertion.fieldTrace_zero]
  have h := Insertion.boseTrace_le_of_scales hv.measurable hR hRb hb1 hρe hℓ14
    ((le_max_right _ _).trans hℓ) (one_div_pos.2 hT) htu hL0 hLu m n hn
  have he : 2062 * (ρ / ℓ) / T = 2062 * (1 / T * (ρ / ℓ)) := by ring
  rw [he]
  exact h

end BoseGas2D.Gas
