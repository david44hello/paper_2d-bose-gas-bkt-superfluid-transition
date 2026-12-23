-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.CountBoundMany
import BoseGas2D.Gas.CountBoundFew
import BoseGas2D.Gas.CountBoundRotate

/-!
# Particle numbers at a fixed time

Lemma 7.2 at one time of the grid: in most boxes the number of particles is of the order of its mean.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open Classical in
/-- **Counts.** The probability that all boxes in `U` contain too many particles at the time `a`, or
that all contain too few. -/
theorem exists_count_bounds {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
        ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n →
          (n : ℝ) ≤ 2 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          (L / k) ^ 2 * energyScale ρ ≤ 4 * K → ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a : Fin (2 ^ p - 1 + 1),
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, C * (ρ * (L / k) ^ 2) <
                (Finset.univ.filter fun i => boxOf L k (w i a) = b).card then 1 else 0) ≤
              ENNReal.ofReal (q ^ U.card) ∧
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U,
                (Finset.univ.filter fun i => boxOf L k (w i a) = b).card < c * (ρ * (L / k) ^ 2)
                  then 1 else 0) ≤ ENNReal.ofReal (q ^ U.card) := by
  obtain ⟨C, K₁, ρ₁, hC, hK₁, hρ₁, hmany⟩ := CountBound.exists_many_bound hv
  obtain ⟨c, c', K₂, ρ₂, hc, hc', hK₂, hρ₂, hfew⟩ := CountBound.exists_few_bound hv
  refine ⟨c, C, hc, hC, fun q hq => ⟨max (max K₁ K₂) (max (Real.log (4 / q) / 1)
    (Real.log (4 / q) / c')), hK₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK =>
      ⟨min (Real.exp (-3)) (min ρ₁ ρ₂), by positivity, fun ρ T hρ hρ' hT => ?_⟩⟩⟩
  have hKa : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hKb : K₂ ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hKc : Real.log (4 / q) / 1 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKd : Real.log (4 / q) / c' ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  obtain ⟨hu, -, huρ⟩ := FieldBound.low_facts hρ (hρ'.trans_le (min_le_left _ _)) hT
  obtain ⟨L₁, hL₁, hmany'⟩ := hmany ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨L₂, hL₂, hfew'⟩ := hfew ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  refine ⟨max (max L₁ L₂) √(1024 * K / energyScale ρ),
    lt_max_of_lt_left (lt_max_of_lt_left hL₁), fun L m n k U hL hm hn hn' hk hs hs' => ?_⟩
  have hLa : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hLb : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL0 : 0 < L := hL₁.trans_le hLa
  have hT0 : 0 < T := hT.1
  have hkL : L / k ≤ L / 16 := by
    have h1 := (Real.sqrt_le_iff.1 ((le_max_right _ _).trans hL)).2
    rw [div_le_iff₀ hu] at h1
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    refine le_of_mul_le_mul_right ?_ hu
    linarith
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨0, fun p _ a => ?_⟩
    have h1 := gridMean_one hv hL0 hT0 m n (2 ^ p - 1)
    simp [h1]
  have hM : K * U.card ≤ ρ * (L / k) ^ 2 * U.card := by
    have h1 : (L / k) ^ 2 * energyScale ρ ≤ (L / k) ^ 2 * ρ := by gcongr
    gcongr
    linarith
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 2 := hn'.trans (by gcongr; norm_num)
  obtain ⟨p₁, h₁⟩ := hmany' L m n k U hLa hm hn4 hk (hKa.trans hs) hU
  obtain ⟨p₂, h₂⟩ := hfew' L m n k U hLb hm hn hn' hk (hKb.trans hs) hkL hU
  have hcard : 1 ≤ U.card := hU.card_pos
  refine ⟨max p₁ p₂, fun p hp a => ⟨?_, ?_⟩⟩
  · have h := (h₁ p ((le_max_left _ _).trans hp)).trans (ENNReal.ofReal_le_ofReal
      ((by rw [one_mul] : _ = 4 * Real.exp (-(1 * (ρ * (L / k) ^ 2 * U.card)))).trans_le
        (CountBound.four_mul_exp_le_pow one_pos hq hKc hcard hM)))
    have e := CountBound.gridMean_count_rotate hv hL0 hT0 m (n := n) U
      (P := fun x => C * (ρ * (L / k) ^ 2) < x) measurableSet_Ioi a
    refine le_of_eq_of_le (Eq.trans ?_ (e.trans ?_)) h <;>
      exact congrArg (gridMean v L T m) (funext fun w => by congr)
  · have h := (h₂ p ((le_max_right _ _).trans hp)).trans (ENNReal.ofReal_le_ofReal
      (CountBound.four_mul_exp_le_pow hc' hq hKd hcard hM))
    have e := CountBound.gridMean_count_rotate hv hL0 hT0 m (n := n) U
      (P := fun x => x < c * (ρ * (L / k) ^ 2)) measurableSet_Iio a
    refine le_of_eq_of_le (Eq.trans ?_ (e.trans ?_)) h <;>
      exact congrArg (gridMean v L T m) (funext fun w => by congr)

end BoseGas2D.Gas
