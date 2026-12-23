-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.CountBoundLong
public import BoseGas2D.Gas.CountBoundMean
import BoseGas2D.Gas.Shortage
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.UnfoldHeat

/-!
# Too few particles at the time zero

If all boxes in `U` contain too few particles at the time zero, then their central parts contain too few
particles during a time of the order `1/u`, or there are many long paths.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

/-! ### The number of particles in the central parts is an admitted potential -/

theorem mem_boxCore_add_period {L : ℝ} (hL : 0 < L) (k : ℕ) (x : Plane) (u : Fin 2 → ℤ) :
    x + period L u ∈ boxCore L k ↔ x ∈ boxCore L k := by
  have h : ∀ i, Int.fract ((x + period L u) i * k / L) = Int.fract (x i * k / L) := fun i => by
    have h1 : (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
      rw [PiLp.add_apply, Unfold.period_apply]
      push_cast
      field_simp
    rw [h1, Int.fract_add_intCast]
  simp only [boxCore, mem_ofPred_eq, h]

theorem measurableSet_boxCore (L : ℝ) (k : ℕ) : MeasurableSet (boxCore L k) := by
  have h : boxCore L k = ⋂ i, (fun x : Plane => Int.fract (x i * k / L)) ⁻¹' Icc (1 / 6 : ℝ) (5 / 6) := by
    ext x; simp [boxCore]
  rw [h]
  refine MeasurableSet.iInter fun i => measurableSet_Icc.preimage ?_
  exact measurable_fract.comp (by fun_prop)

theorem isPotential_coreCount {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) (n : ℕ) :
    IsPotential L fun X : Fin n → Plane => (coreCount L k B X : ℝ) := by
  classical
  unfold coreCount
  refine FieldBound.isPotential_count L (fun i => ?_) (fun i X u => ?_) fun i X π => Iff.rfl
  · exact ((FieldBound.measurableSet_boxOf L k (B : Set (Fin 2 → ZMod k))).inter
      (measurableSet_boxCore L k)).preimage (measurable_pi_apply i)
  · rw [FieldBound.boxOf_add_period hL, mem_boxCore_add_period hL]

/-! ### The event and the bounds -/

/-- With at most `R` particles in `U` at the time zero there are at most `2 R` in the central parts in the
mean over the time, or at least `R` visits of long paths. -/
theorem few_event {L T a R : ℝ} (hL : 0 < L) (hT : 0 < T) (ha : 0 ≤ a) {n k p q : ℕ} [NeZero k]
    (hqp : q ≤ p) (U : Finset (Fin 2 → ZMod k)) (w : Legs n (2 ^ p - 1))
    (h : (boxCount L k U fun i => w i 0) ≤ R) :
    1 / T / 2 ^ q * -(a * (2 * R)) ≤ slabSum T p q (fun X => -(a * (coreCount L k U X : ℝ))) w ∨
      R ≤ visitCount L U {l : Fin (2 ^ (p - q) + 1) → Plane | IsLong (L / k / 7) l} w := by
  refine or_iff_not_imp_right.2 fun hN => ?_
  rw [not_le] at hN
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := by positivity
  refine le_slabSum hT hqp fun b hb => ?_
  have h4 := coreCount_le hL (by linarith : L / k / 7 < L / k / 6) U w hb.le
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) ha)

theorem few_numeric {Λ c c₇ M τ u R : ℝ} (hΛc : Λ * (2 * c) = c₇ / 2) (hc₇ : 0 ≤ c₇) (hM : 0 ≤ M)
    (hτu : 1 ≤ τ * u) (hR : R = -(c₇ * u * M)) :
    Real.exp (-(τ * -(Λ * u * (2 * (c * M))))) * (2 * Real.exp (τ * R)) +
      Real.exp (-(c * M)) * (2 * Real.exp (c / 2 * M)) ≤
        4 * Real.exp (-(min (c / 2) (c₇ / 2) * M)) := by
  have h1 : Real.exp (-(τ * -(Λ * u * (2 * (c * M))))) * (2 * Real.exp (τ * R)) ≤
      2 * Real.exp (-(min (c / 2) (c₇ / 2) * M)) := by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have h2 : -(τ * -(Λ * u * (2 * (c * M)))) + τ * R = -(τ * u * (c₇ / 2 * M)) := by
      rw [hR]
      linear_combination (τ * u * M) * hΛc
    have h3 := mul_le_mul_of_nonneg_right hτu (by positivity : 0 ≤ c₇ / 2 * M)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (c₇ / 2)) hM
    linarith
  have h2 : Real.exp (-(c * M)) * (2 * Real.exp (c / 2 * M)) ≤
      2 * Real.exp (-(min (c / 2) (c₇ / 2) * M)) := by
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    have h4 := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (c₇ / 2)) hM
    linarith
  linarith

open Classical in
/-- **Too few particles** at the time zero. -/
theorem exists_few_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c c' K ρ₁ : ℝ, 0 < c ∧ 0 < c' ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k : ℕ) (U : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
        ρ * L ^ 2 / 2 ≤ n → (n : ℝ) ≤ 2 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ →
          L / k ≤ L / 16 → U.Nonempty → ∃ p₀ : ℕ, ∀ p ≥ p₀,
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U,
                (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card < c * (ρ * (L / k) ^ 2)
                  then 1 else 0) ≤
              ENNReal.ofReal (4 * Real.exp (-(c' * (ρ * (L / k) ^ 2 * U.card)))) := by
  obtain ⟨Λ, c₇, K₁, ρ₁, hΛ, hc₇, hK₁, hρ₁, hshort⟩ := exists_shortage_bound hv
  obtain ⟨c, hc, hΛc⟩ : ∃ c : ℝ, 0 < c ∧ Λ * (2 * c) = c₇ / 2 :=
    ⟨c₇ / (4 * Λ), by positivity, by field_simp; norm_num⟩
  obtain ⟨K₂, ρ₂, hK₂, hρ₂, hlong⟩ := exists_long_bound hv (half_pos hc)
  refine ⟨c, min (c / 2) (c₇ / 2), max K₁ K₂, min (Real.exp (-Real.exp 8)) (min ρ₁ ρ₂), hc,
    by positivity, hK₁.trans (le_max_left _ _), by positivity, fun ρ T hρ hρ' hT => ?_⟩
  obtain ⟨q, hq, hτ1, hτ2⟩ := exists_time_scale hρ (hρ'.trans_le (min_le_left _ _)) hT
  obtain ⟨L₁, hL₁, hshort'⟩ := hshort ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  obtain ⟨L₂, hL₂, hlong'⟩ := hlong ρ T hρ
    (hρ'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
  refine ⟨max L₁ L₂, lt_max_of_lt_left hL₁, fun L m n k U hL hm hn hn' hk hK hkL hU => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  have hT0 : 0 < T := hT.1
  have hτ : 0 < 1 / T / 2 ^ q := by positivity
  have hu : 0 < energyScale ρ := pos_of_mul_pos_right (by linarith) hτ.le
  have hn4 : (n : ℝ) ≤ 4 * ρ * L ^ 2 := hn'.trans (by gcongr; norm_num)
  obtain ⟨p₂, hY⟩ := hlong' L m n k q U ((le_max_right _ _).trans hL) hm hn4
    ((le_max_right _ _).trans hK) hq hτ1 hτ2 hU
  have hZ := hshort' L m n k U ((le_max_left _ _).trans hL) hm hn hn' hk
    ((le_max_left _ _).trans hK) hkL hU
  have hW : IsPotential L fun X : Fin n → Plane => -(Λ * energyScale ρ * (coreCount L k U X : ℝ)) := by
    simp_rw [← neg_mul]
    exact FieldBound.isPotential_const_mul (isPotential_coreCount hL0 k U n) _
  obtain ⟨p₁, hX⟩ := exists_gridMean_slabSum_le hv hL0 hT0 m n q hW
    (e := -c₇ * energyScale ρ * (ρ * U.card * (L / k) ^ 2))
    (hZ.trans_eq (by congr 2; ring))
  refine ⟨max q (max p₁ p₂), fun p hp => ?_⟩
  have hqp : q ≤ p := (le_max_left _ _).trans hp
  have hX' := hX p (((le_max_left _ _).trans (le_max_right _ _)).trans hp) hqp
  have hY' := hY p (((le_max_right _ _).trans (le_max_right _ _)).trans hp) hqp
  have hE : ∀ w : Legs n (2 ^ p - 1), (∀ b ∈ U,
      (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card < c * (ρ * (L / k) ^ 2)) →
        1 / T / 2 ^ q * -(Λ * energyScale ρ * (2 * (c * (ρ * (L / k) ^ 2 * U.card)))) ≤
          slabSum T p q (fun X => -(Λ * energyScale ρ * (coreCount L k U X : ℝ))) w ∨
        c * (ρ * (L / k) ^ 2 * U.card) ≤
          visitCount L U {l : Fin (2 ^ (p - q) + 1) → Plane | IsLong (L / k / 7) l} w := by
    intro w hw
    refine few_event hL0 hT0 (by positivity) hqp U w ?_
    have h2 := boxCount_le_of_few (X := fun i => w i 0) hw
    linarith
  have hsum := few_numeric hΛc hc₇.le (by positivity : 0 ≤ ρ * (L / k) ^ 2 * U.card) hτ1
    (by ring : -c₇ * energyScale ρ * (ρ * U.card * (L / k) ^ 2) =
      -(c₇ * energyScale ρ * (ρ * (L / k) ^ 2 * U.card)))
  have hmark := gridMean_event_le hv.measurable hL0 hT0 (measurable_slabSum T p q hW.measurable)
    (mul_nonneg zero_le_two (Real.exp_pos _).le) (mul_nonneg zero_le_two (Real.exp_pos _).le)
    hE hX' hY'
  refine le_of_eq_of_le ?_ (hmark.trans (ENNReal.ofReal_le_ofReal hsum))
  exact congrArg (gridMean v L T m) (funext fun w => by congr)

end BoseGas2D.Gas.CountBound
