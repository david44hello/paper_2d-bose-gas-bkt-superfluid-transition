-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.Visits
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.FreePaths
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.IsolationBoundProbability
import BoseGas2D.Gas.IsolationBoundScale

/-!
# Isolated particles at a fixed time

Lemma 7.2 at one time of the grid: in most boxes only few particles have another particle within the
distance `ζ/√ρ`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open IsolationBound

open Classical in
/-- **Isolation.** -/
theorem exists_isolation_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (a₀ q : ℝ) (ha₀ : 0 < a₀) (hq : 0 < q) :
    ∃ ζ K₀ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
        ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
          (n : ℝ) ≤ 2 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          (L / k) ^ 2 * energyScale ρ ≤ 4 * K → ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a : Fin (2 ^ p - 1 + 1),
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 2) <
                (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
                  ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ / √ρ).card then 1 else 0) ≤
              ENNReal.ofReal (q ^ U.card) := by
  -- the constants
  obtain ⟨κ₁, C₁, hκ₁, hC₁, hlong⟩ := exists_isRareTest_long
  obtain ⟨c, C, K₂, hc, hC, hK₂, hnear⟩ := exists_near_bound hv
  obtain ⟨κ, C', K₃, g₀, ρ₃, hκ, hC', hK₃, hg₀, hρ₃, hvisit⟩ := exists_visit_bound hv 1
  obtain ⟨D, hD1, hgD, hκD, hCD⟩ :=
    exists_diameter hκ₁ hC₁ hκ hC' hg₀ (by positivity : 0 < a₀ / 20)
  have hD0 : 0 < D := by linarith
  obtain ⟨ζ, hζ, hζ2, hζC⟩ := exists_distance hc hC ha₀
  have hζ1 : ζ ≤ 1 := by linarith
  have hc₁ : 0 < min (c * a₀ / (512 * D ^ 2)) (a₀ / 20) := lt_min (by positivity) (by positivity)
  obtain ⟨K₀, hK₀1, hK₀B, hK₀⟩ := exists_large (B := max (max K₂ K₃) (1 / κ)) hc₁ hq
  obtain ⟨ρ₂, hρ₂, hnear⟩ := hnear (2 * ζ) (by positivity) hζ2
  refine ⟨ζ, K₀, hζ, hζ1, hK₀1, fun K hK => ⟨min (Real.exp (-Real.exp 8)) (min ρ₂ ρ₃),
    lt_min (Real.exp_pos _) (lt_min hρ₂ hρ₃), fun ρ T hρ hρ1 hT => ?_⟩⟩
  have hρ8 := hρ1.trans_le (min_le_left _ _)
  have hρ3 : ρ < Real.exp (-3) := hρ8.trans_le (Real.exp_le_exp.2 (by
    linarith [Real.add_one_le_exp (8 : ℝ)]))
  obtain ⟨L₂, hL₂, hnear⟩ := hnear ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨L₃, hL₃, hvisit⟩ := hvisit ρ T hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  refine ⟨max L₂ L₃, lt_max_of_lt_left hL₂, fun L m n k U hL hm hn hk hKl _ => ?_⟩
  have hL0 : 0 < L := (lt_max_of_lt_left hL₂).trans_le hL
  have hT0 : 0 < T := hT.1
  -- the empty set of boxes
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨0, fun p _ a => ?_⟩
    simp only [Finset.notMem_empty, false_imp_iff, implies_true, if_true, Finset.card_empty,
      pow_zero, ENNReal.ofReal_one]
    exact (gridMean_one hv hL0 hT0 m n _).le
  have : NeZero k := ⟨hk.ne'⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨hu, huρ, hβu⟩ := scale_facts hρ hρ8 hT
  have hKB : max (max K₂ K₃) (1 / κ) ≤ (L / k) ^ 2 * energyScale ρ := (hK₀B.trans hK).trans hKl
  have hK1 : 1 ≤ K := hK₀1.trans hK
  have hs : 0 < L / k := by positivity
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 2 := hn.trans (by gcongr; norm_num)
  -- the times
  have hτu : ζ ^ 2 / (16 * D ^ 2 * ρ) * energyScale ρ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h1 : ζ ^ 2 ≤ 1 := pow_le_one₀ hζ.le hζ1
    have h2 : 1 ≤ D ^ 2 := one_le_pow₀ hD1
    calc ζ ^ 2 * energyScale ρ ≤ 1 * ρ := by gcongr
      _ ≤ 16 * D ^ 2 * ρ := by gcongr; linarith
  obtain ⟨q', q₁, hq'3, hq', hq'l, hq'u, htu, htl⟩ := exists_times (one_div_pos.2 hT0) hu hβu
    (by positivity : 0 < ζ ^ 2 / (16 * D ^ 2 * ρ)) hτu
  have hrk : ζ / √ρ < L / k := FieldBound.pair_distance_lt hρ hρ3 hζ hζ1 hs (hK1.trans hKl)
  -- the two exponential moments
  have hfield := hnear L m n k (boxNear 1 U) ((le_max_left _ _).trans hL) hm hn4 hk
    (((le_max_left _ _).trans (le_max_left _ _)).trans hKB) (hU.mono (FieldBound.subset_boxNear 1 U))
  rw [mul_div_assoc 2 ζ] at hfield
  obtain ⟨p₁, hp₁⟩ := closeSum_moment hv hL0 hT0 hρ hu.le hC m n k q₁ U hfield
  have hlam : 1 * (1 / T / 2 ^ q₁) ≤ κ * (L / k) ^ 2 := by
    have h1 := (le_max_right _ _).trans hKB
    rw [div_le_iff₀ hκ] at h1
    refine le_of_mul_le_mul_right ?_ hu
    have h2 : 1 / T / 2 ^ q₁ * energyScale ρ ≤ 1 := (mul_le_mul_of_nonneg_right htu hu.le).trans hτu
    linarith
  obtain ⟨p₂, hp₂⟩ := hvisit L m n k q' q₁ U (κ₁ * D ^ 2 - C₁) 1 ((le_max_right _ _).trans hL) hm
    hn4 (((le_max_right _ _).trans (le_max_left _ _)).trans hKB) hq'3 hq' hq'l hq'u hgD
    zero_le_one hκD hlam hU
  refine ⟨max q₁ (max p₁ p₂), fun p hp a => ?_⟩
  have hqp : q₁ ≤ p := (le_max_left _ _).trans hp
  have hp1 : p₁ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp2 : p₂ ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hM : ((2 ^ (p - q₁) : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q₁ := by
    have h2 : (2 : ℝ) ^ p = 2 ^ q₁ * 2 ^ (p - q₁) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
    rw [h2]
    push_cast
    field_simp
  have hrare := hlong L (1 / T / 2 ^ p) D (2 ^ (p - q₁)) hL0 (by positivity) hD0.le
    Nat.one_le_two_pow
  rw [hM] at hrare
  have hvis := hp₂ p hp2 hqp _ hrare
  simp only [one_mul] at hvis
  rw [show C' * (ρ * U.card * (L / k) ^ 2) * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) =
    C' * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) * (ρ * (L / k) ^ 2) * U.card by ring] at hvis
  have hbound := close_probability_le hv hU hL0 hT0 hρ hu huρ hζ hD0 hc ha₀ hζC hrk hKl
    (by linarith) htu htl hCD (min_le_left _ _) (min_le_right _ _) (hK₀ K hK) hqp a
    (hp₁ p hp1 hqp) hvis
  convert hbound

end BoseGas2D.Gas
