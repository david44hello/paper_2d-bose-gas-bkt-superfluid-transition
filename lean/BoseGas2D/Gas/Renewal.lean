-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
public import BoseGas2D.Gas.RenewalHigh
public import BoseGas2D.Gas.RenewalDilute

/-!
# From the renewal inequality to a bound for ratios of partition functions
-/

public section

open Finset

namespace BoseGas2D.Gas

namespace Renewal

/-- The denominator in the temperature threshold is at most `log ℓ`. -/
theorem diluteLog_le {Cs ρ : ℝ} (hCs : 0 ≤ Cs) (hx : 1 ≤ Real.log (Real.log (1 / ρ))) :
    diluteLog Cs ρ ≤ Real.log (Real.log (1 / ρ)) := by
  have := Real.log_nonneg hx
  unfold diluteLog
  linarith

/-- The choice of the largest density. -/
theorem exists_small_density (Cs C0 : ℝ) (hC0 : 0 < C0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      1 < diluteLog Cs ρ ∧ C0 * ρ ≤ 1 ∧ 2 * Real.log C0 ≤ Real.log (1 / ρ) ∧
        0 < Real.log (1 / ρ) ∧ 1 ≤ Real.log (Real.log (1 / ρ)) := by
  set M : ℝ := 2 + 2 * |Cs| + 2 * |Real.log C0| with hM
  have hCs := abs_nonneg Cs
  have hCs' := le_abs_self Cs
  have hL := abs_nonneg (Real.log C0)
  have hL' := le_abs_self (Real.log C0)
  refine ⟨Real.exp (-Real.exp M), Real.exp_pos _, ?_, fun ρ hρ hρ₀ => ?_⟩
  · refine Real.exp_lt_exp.2 (neg_lt_neg (Real.exp_lt_exp.2 ?_))
    linarith
  have hl : Real.exp M < Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log hρ hρ₀
    rw [Real.log_exp] at this
    linarith
  have hl0 : 0 < Real.log (1 / ρ) := (Real.exp_pos _).trans hl
  have hx : M < Real.log (Real.log (1 / ρ)) := (Real.lt_log_iff_exp_lt hl0).2 hl
  have hMexp : M + 1 ≤ Real.exp M := Real.add_one_le_exp M
  have hlogρ : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
  refine ⟨?_, ?_, by linarith, hl0, by linarith⟩
  · set x : ℝ := Real.log (Real.log (1 / ρ)) with hxdef
    have hx0 : 0 < x := by linarith
    have h1 : Real.log x ≤ x / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < x / 2 by linarith)
      rw [Real.log_div hx0.ne' (by norm_num)] at h2
      have h3 := Real.log_two_lt_d9
      linarith
    unfold diluteLog
    rw [← hxdef]
    linarith
  · have h1 : Real.log (C0 * ρ) ≤ 0 := by
      rw [Real.log_mul hC0.ne' hρ.ne']
      linarith
    by_contra h
    exact absurd h1 (not_le.2 (Real.log_pos (not_le.1 h)))

/-- The largest length of an inserted cycle, a small multiple of `ℓ / log ℓ`. -/
theorem exists_diluteScale {c₁ C₁ C0 ρ b : ℝ} (hc₁ : 0 < c₁) (hC₁ : 1 ≤ C₁) (hC0 : 0 < C0)
    (hρ : 0 < ρ) (hb : 0 < b)
    (hD : 1 < diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ)
    (hC0ρ : 2 * Real.log C0 ≤ Real.log (1 / ρ)) (hl : 0 < Real.log (1 / ρ))
    (hx : 1 ≤ Real.log (Real.log (1 / ρ))) (low : 1 ≤ C0 * (ρ * b))
    (high : 4 * Real.pi * (ρ * b) ≤ diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ) :
    DiluteScale c₁ C₁ C0 (Real.log (1 / ρ)) (Real.log (Real.log (1 / ρ)))
      (diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ)
      (lossConst c₁ C₁ C0 * Real.log (Real.log (1 / ρ)) / Real.log (1 / ρ)) ρ b
      ⌊Real.log (1 / ρ) / (2 * lossConst c₁ C₁ C0 * Real.log (Real.log (1 / ρ)))⌋₊ := by
  set C4 : ℝ := lossConst c₁ C₁ C0 with hC4
  have hC42 : 2 ≤ C4 := two_le_lossConst hc₁ hC₁ hC0
  have hlogC4 : 0 < Real.log (2 * C4) := Real.log_pos (by linarith)
  set l : ℝ := Real.log (1 / ρ) with hldef
  set x : ℝ := Real.log l with hxdef
  have hx0 : 0 < x := by linarith
  have hden : 0 < 2 * C4 * x := by positivity
  set K : ℕ := ⌊l / (2 * C4 * x)⌋₊ with hKdef
  have hK1 : (K : ℝ) ≤ l / (2 * C4 * x) := Nat.floor_le (by positivity)
  have hK2 : l / (2 * C4 * x) < K + 1 := Nat.lt_floor_add_one _
  have hK3 : (K : ℝ) * (2 * C4 * x) ≤ l := (le_div_iff₀ hden).1 hK1
  refine ⟨hc₁, hC₁, hC0, hρ, hb, hl, hD, diluteLog_le (by linarith) hx, low, high, ?_, ?_, le_rfl,
    ?_, ?_⟩
  · -- the logarithm of the period
    have h1 : 1 / (C0 * ρ) ≤ 1 + b := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hC0 hρ]
    have h2 : Real.log (1 / (C0 * ρ)) = l - Real.log C0 := by
      rw [hldef, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul hC0.ne' hρ.ne']
      ring
    have h3 := Real.log_le_log (by positivity) h1
    rw [h2] at h3
    linarith
  · -- the logarithm of `K`
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]
      simpa using hx0.le
    · refine Real.log_le_log (by exact_mod_cast h0) ?_
      refine le_trans ?_ hK3
      refine le_mul_of_one_le_right (Nat.cast_nonneg _) ?_
      nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hl]
    linarith
  · have h1 : Real.log (l / (2 * C4 * x)) ≤ Real.log (K + 1) :=
      Real.log_le_log (by positivity) hK2.le
    rw [Real.log_div hl.ne' hden.ne', Real.log_mul (by positivity) hx0.ne'] at h1
    unfold diluteLog
    rw [← hldef, ← hxdef]
    linarith

end Renewal

open Renewal

/-- **Proposition 9.1, the part about numbers.** Here `V` is the area, `b = 1/T` the period, `t k` the
weight of the free loops of length `k`, `Z n` and `Z0 n` the interacting and the free partition
functions, and `q n` the mean over the old particles of the contact probability. The constants `C`
and `c` depend on `ρ`, `T` and `C₁` only. -/
theorem exists_ratio_bound (c₁ C₁ : ℝ) (hc₁ : 0 < c₁) (hC₁ : 1 ≤ C₁) :
    ∃ ρ₀ Cs : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < diluteLog Cs ρ ∧
        ∀ T, 4 * Real.pi * ρ / diluteLog Cs ρ ≤ T →
          ∃ C c δ V₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < V₀ ∧
            ∀ (N : ℕ) (V : ℝ), V₀ ≤ V → |N / V - ρ| ≤ δ →
              ∀ (Z Z0 q t : ℕ → ℝ), Z 0 = 1 → Z0 0 = 1 → (∀ n, 0 ≤ Z n) → (∀ n, 0 ≤ q n) →
                (∀ k : ℕ, 1 ≤ k → V / (4 * Real.pi * (k * (1 / T))) ≤ t k ∧
                  t k ≤ C₁ * (V / (k * (1 / T)) + 1) ∧ t k ≤ t 1) →
                (∀ n : ℕ, n * Z0 n = ∑ k ∈ Finset.Icc 1 n, t k * Z0 (n - k)) →
                (∀ n, 0 < Z n → Real.exp (c₁ * V * Real.log (1 + 1 / T) / (1 / T) * q n) * Z n ≤
                  C₁ ^ n * Z0 n) →
                (∀ n K : ℕ, K * (1 / T) ≤ V → ∑ k ∈ Finset.Icc 1 (min n K), t k * Z (n - k) *
                  (1 - k * q (n - k) - C₁ * k * Real.log k / Real.log (1 + 1 / T)) ≤ n * Z n) →
                ∀ k, k ≤ N → Z (N - k) ≤ C * Real.exp (-c * k) * Z N := by
  have hπ := Real.pi_pos
  have hL : 0 < Real.log (4 * C₁) := Real.log_pos (by linarith)
  set C0 : ℝ := 32 * Real.pi + 8 * Real.log (4 * C₁) / c₁ with hC0def
  have hC01 : 32 * Real.pi ≤ C0 := by
    have : 0 < 8 * Real.log (4 * C₁) / c₁ := by positivity
    linarith
  have hC02 : 8 * Real.log (4 * C₁) ≤ c₁ * C0 := by
    have h1 : c₁ * C0 = c₁ * (32 * Real.pi) + 8 * Real.log (4 * C₁) := by
      rw [hC0def]
      field_simp
    have h2 : 0 < c₁ * (32 * Real.pi) := by positivity
    linarith
  have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) hC01
  have hC4 := two_le_lossConst hc₁ hC₁ hC0
  have hlogC4 : 0 < Real.log (2 * lossConst c₁ C₁ C0) := Real.log_pos (by linarith)
  obtain ⟨ρ₀, hρ₀, hρ₀e, hsmall⟩ :=
    exists_small_density (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) C0 hC0
  refine ⟨ρ₀, 5 / 2 + Real.log (2 * lossConst c₁ C₁ C0), hρ₀, hρ₀e, by linarith,
    fun ρ hρ hρlt => ?_⟩
  obtain ⟨hD, hC0ρ, hlogC0, hl, hx⟩ := hsmall ρ hρ hρlt
  refine ⟨hD, fun T hT => ?_⟩
  have hD0 : 0 < diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hb : 0 < 1 / T := by positivity
  rcases le_total (C0 * ρ) T with hhigh | hlow
  · -- high temperature
    refine ⟨1, Real.log 2, ρ, 1 / T, one_pos, Real.log_pos (by norm_num), hρ, hb, ?_⟩
    intro N V hV hNV Z Z0 q t hZ hZ0 hZn hqn ht hfree hent hren k hk
    have H : RenewalData c₁ C₁ (1 / T) V Z Z0 q t := ⟨hZ, hZ0, hZn, hqn, ht, hfree, hent, hren⟩
    have hV0 : 0 < V := hb.trans_le hV
    have h1 : (N : ℝ) ≤ 2 * ρ * V := by
      have h2 := (abs_le.1 hNV).2
      rw [← div_le_iff₀ hV0]
      linarith
    have h3 : C0 * (ρ * (1 / T)) ≤ 1 := by
      rw [← mul_assoc, mul_one_div]
      exact (div_le_one hT0).2 hhigh
    exact H.ratio_high hc₁ hC₁ hρ hC01 hC02 hC0ρ hb h3 hV h1 k hk
  · -- the dilute scale
    have low : 1 ≤ C0 * (ρ * (1 / T)) := by
      rw [← mul_assoc, mul_one_div]
      exact (one_le_div hT0).2 hlow
    have high : 4 * Real.pi * (ρ * (1 / T)) ≤
        diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ := by
      rw [← mul_assoc, mul_one_div, div_le_iff₀ hT0]
      rw [div_le_iff₀ hD0] at hT
      linarith
    have P := exists_diluteScale hc₁ hC₁ hC0 hρ hb hD hlogC0 hl hx low high
    set D : ℝ := diluteLog (5 / 2 + Real.log (2 * lossConst c₁ C₁ C0)) ρ with hDdef
    set K : ℕ := ⌊Real.log (1 / ρ) / (2 * lossConst c₁ C₁ C0 * Real.log (Real.log (1 / ρ)))⌋₊
    refine ⟨ratioConst D K, decayRate D K, ρ / D, 1 / ρ + 4 * Real.pi * (1 / T) * K,
      ratioConst_pos hD K, decayRate_pos P, by positivity, by positivity, ?_⟩
    intro N V hV hNV Z Z0 q t hZ hZ0 hZn hqn ht hfree hent hren k hk
    have H : RenewalData c₁ C₁ (1 / T) V Z Z0 q t := ⟨hZ, hZ0, hZn, hqn, ht, hfree, hent, hren⟩
    have h1 : 0 < 1 / ρ := by positivity
    have h2 : 0 ≤ 4 * Real.pi * (1 / T) * K := by positivity
    have hV0 : 0 < V := by linarith
    have S : LargeSample D ρ (1 / T) V K N := by
      refine ⟨?_, by linarith, ?_⟩
      · have h3 : 1 / ρ ≤ V := by linarith
        rw [div_le_iff₀ hρ] at h3
        linarith
      · have h3 := (abs_le.1 hNV).2
        rw [← div_le_iff₀ hV0]
        have h4 : ρ * (1 + 1 / D) = ρ + ρ / D := by ring
        linarith
    exact H.ratio_dilute P S k hk

end BoseGas2D.Gas
