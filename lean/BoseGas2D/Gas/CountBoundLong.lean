-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.CountBoundPaths
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.Visits
import BoseGas2D.Gas.FreePaths

/-!
# The time scale, and the number of long paths

During a time `τ = β/2^q` of the order `1/u` the paths with a diameter larger than the seventh part of the
side `L/k` of the boxes are rare when `(L/k)² u` is large.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

/-- A part `β/2^q`, `q ≥ 3`, of the period is between `1/u` and `2/u`. -/
theorem exists_time_scale {ρ T : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-Real.exp 8)) (hT : IsLow ρ T) :
    ∃ q : ℕ, 3 ≤ q ∧ 1 ≤ 1 / T / 2 ^ q * energyScale ρ ∧ 1 / T / 2 ^ q * energyScale ρ ≤ 2 := by
  have h1 := FieldBound.lt_log_inv hρ h
  have hT0 : 0 < T := hT.1
  have hl : 0 < Real.log (1 / ρ) := (Real.exp_pos 8).trans h1
  have h2 : 8 < Real.log (Real.log (1 / ρ)) := by rwa [Real.lt_log_iff_exp_lt hl]
  have h3 : 8 < 1 / T * energyScale ρ := by
    have h4 : T * Real.log (Real.log (1 / ρ)) ≤ energyScale ρ := by
      have h5 := hT.2
      rw [le_div_iff₀ (by positivity)] at h5
      unfold energyScale
      rw [le_div_iff₀ hl]
      linarith
    rw [one_div_mul_eq_div, lt_div_iff₀ hT0]
    nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1 / T * energyScale ρ)
    (one_lt_two : (1 : ℝ) < 2)
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have h6 : 1 / T / 2 ^ q * energyScale ρ = 1 / T * energyScale ρ / 2 ^ q := by ring
  refine ⟨q, ?_, ?_, ?_⟩
  · by_contra hq
    have h7 : (2 : ℝ) ^ (q + 1) ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h7
    linarith
  · rw [h6, one_le_div hp]; exact hq1
  · rw [h6, div_le_iff₀ hp]; rw [pow_succ] at hq2; linarith

/-- **Long paths.** The exponential moment of the number of their visits. -/
theorem exists_long_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ρ₁ : ℝ, 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
      ∀ (L : ℝ) (m n k q : ℕ) [NeZero k] (U : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
        (n : ℝ) ≤ 4 * ρ * L ^ 2 → K ≤ (L / k) ^ 2 * energyScale ρ → 3 ≤ q →
        1 ≤ 1 / T / 2 ^ q * energyScale ρ → 1 / T / 2 ^ q * energyScale ρ ≤ 2 → U.Nonempty →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p →
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
              (visitCount L U {l : Fin (2 ^ (p - q) + 1) → Plane | IsLong (L / k / 7) l} w))) ≤
              ENNReal.ofReal (2 * Real.exp (ε * (ρ * (L / k) ^ 2 * U.card))) := by
  obtain ⟨κ, C, K, g₀, ρ₁, hκ, hC, hK, hg₀, hρ₁, hvis⟩ := exists_visit_bound hv 0
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hlong⟩ := exists_isRareTest_long
  let G : ℝ := max g₀ (max (1 / κ) (Real.log (C / ε) / κ))
  have hG₀ : g₀ ≤ G := le_max_left _ _
  have hG₁ : 1 ≤ κ * G := by
    have h : 1 / κ ≤ G := (le_max_left _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀' hκ] at h
  have hG₂ : Real.log (C / ε) ≤ κ * G := by
    have h : Real.log (C / ε) / κ ≤ G := (le_max_right _ _).trans (le_max_right _ _)
    rwa [div_le_iff₀' hκ] at h
  refine ⟨max K (max (2 / κ) (98 * (G + C₁) / κ₁)), ρ₁, hK.trans (le_max_left _ _), hρ₁,
    fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨L₁, hL₁, hvis⟩ := hvis ρ T hρ hρ1 hT
  refine ⟨L₁, hL₁, fun L m n k q _ U hL hm hn hs hq hτ1 hτ2 hU => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  have hT0 : 0 < T := hT.1
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have ha : 0 < L / k := by positivity
  have hτ : 0 < 1 / T / 2 ^ q := by positivity
  have hu : 0 < energyScale ρ := pos_of_mul_pos_right (by linarith) hτ.le
  have hs1 : 2 / κ ≤ (L / k) ^ 2 * energyScale ρ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have hs2 : 98 * (G + C₁) / κ₁ ≤ (L / k) ^ 2 * energyScale ρ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hs
  -- the length of the paths in units of the square root of the time
  let D : ℝ := L / k / 7 / √(1 / T / 2 ^ q)
  have hD : 0 ≤ D := by positivity
  have hD2 : D ^ 2 = (L / k) ^ 2 / (49 * (1 / T / 2 ^ q)) := by
    simp only [D]
    rw [div_pow, Real.sq_sqrt hτ.le, div_pow, div_div]
    norm_num
  have hg : G ≤ κ₁ * D ^ 2 - C₁ := by
    rw [div_le_iff₀ hκ₁] at hs2
    have h1 : (L / k) ^ 2 * energyScale ρ / 98 ≤ D ^ 2 := by
      rw [hD2, div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2 : 0 < (L / k) ^ 2 := by positivity
      nlinarith
    nlinarith
  have hlam : 1 * (1 / T / 2 ^ q) ≤ κ * (L / k) ^ 2 := by
    rw [div_le_iff₀ hκ] at hs1
    refine le_of_mul_le_mul_right ?_ hu
    linarith
  obtain ⟨p₀, h⟩ := hvis L m n k q q U (κ₁ * D ^ 2 - C₁) 1 hL hm hn ((le_max_left _ _).trans hs) hq
    le_rfl hτ1 hτ2 (hG₀.trans hg) zero_le_one (hG₁.trans (by gcongr)) hlam hU
  refine ⟨p₀, fun p hp hqp => ?_⟩
  have hr : ((2 ^ (p - q) : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q := by
    have h2 : (2 : ℝ) ^ p = 2 ^ q * 2 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
    rw [h2]
    push_cast
    field_simp
  have hrare := hlong L (1 / T / 2 ^ p) D (2 ^ (p - q)) hL0 (by positivity) hD Nat.one_le_two_pow
  have hDτ : D * √(((2 ^ (p - q) : ℕ) : ℝ) * (1 / T / 2 ^ p)) = L / k / 7 := by
    rw [hr]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hτ).ne'
  rw [hDτ] at hrare
  have h1 := h p hp hqp _ hrare
  simp only [one_mul] at h1
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have h2 : C * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) ≤ ε := by
    have h3 : Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) ≤ ε / C := by
      rw [← Real.le_log_iff_exp_le (by positivity), ← inv_div, Real.log_inv]
      nlinarith
    calc _ ≤ C * (ε / C) := by gcongr
      _ = ε := by field_simp
  gcongr 2 * Real.exp ?_
  calc _ = C * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) * (ρ * U.card * (L / k) ^ 2) := by ring
    _ ≤ ε * (ρ * U.card * (L / k) ^ 2) := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas.CountBound
