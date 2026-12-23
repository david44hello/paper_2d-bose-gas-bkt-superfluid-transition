-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs
import BoseGas2D.Gas.LoopGas
import BoseGas2D.Gas.LoopBounds
import BoseGas2D.Gas.Renewal
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.GridSeq

/-!
# Ratios of partition functions on the time grid
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

open GridSeq

/-- The partition function of `n` particles on the torus of side `L` at temperature `T`, with
`j + 1` time steps and the potential truncated at height `m`. -/
def torusPart (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) : ℝ≥0∞ :=
  part (cellLegs L j) (legKernel (periodicHeat L (1 / T / (j + 1))))
    (legEnergy v L (1 / T / (j + 1)) m) n

theorem measurable_periodicHeat (L : ℝ) {h : ℝ} (hh : 0 ≤ h) : Measurable (periodicHeat L h) := by
  have heq : periodicHeat L h =
      fun z => (∑' u : Fin 2 → ℤ, ENNReal.ofReal (heat h (z + period L u))).toReal := by
    funext z
    rw [ENNReal.tsum_toReal_eq fun u => ENNReal.ofReal_ne_top]
    exact tsum_congr fun u => (ENNReal.toReal_ofReal (heat_nonneg hh _)).symm
  rw [heq]
  refine Measurable.ennreal_toReal (Measurable.ennreal_tsum fun u => ?_)
  exact ENNReal.measurable_ofReal.comp ((measurable_heat h).comp (measurable_id.add_const _))

/-- Two legs that stay at distance larger than the range do not interact. -/
theorem legEnergy_eq_zero {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L h : ℝ) (m : ℕ)
    {j : ℕ} {w w' : Fin (j + 1) → Plane} (hw : ∀ k, R < torusNorm L (w k - w' k)) :
    legEnergy v L h m w w' = 0 := by
  unfold legEnergy
  rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  rw [hR _ (hw k)]; simp

/-- A contact function that is at least `1` on contacts bounds the loss from the interaction. -/
theorem one_le_exp_add_contact {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L h : ℝ)
    (m : ℕ) {j : ℕ} {d : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hd : ∀ w w', (∃ k, torusNorm L (w k - w' k) ≤ R) → 1 ≤ d w w') (w w' : Fin (j + 1) → Plane) :
    1 ≤ ENNReal.ofReal (Real.exp (-legEnergy v L h m w w')) + d w w' := by
  by_cases hc : ∃ k, torusNorm L (w k - w' k) ≤ R
  · exact (hd w w' hc).trans le_add_self
  · push Not at hc
    rw [legEnergy_eq_zero hR L h m hc]; simp

/-- The weights of the free loops satisfy the bounds that the renewal argument needs. -/
theorem loopWeight_bounds {L b C₁ : ℝ} (hL : 0 < L) (hb : 0 < b) (hC₁ : 100 ≤ C₁) {k : ℕ}
    (hk : 1 ≤ k) :
    L ^ 2 / (4 * Real.pi * (k * b)) ≤ L ^ 2 * periodicHeat L (k * b) 0 ∧
      L ^ 2 * periodicHeat L (k * b) 0 ≤ C₁ * (L ^ 2 / (k * b) + 1) ∧
      L ^ 2 * periodicHeat L (k * b) 0 ≤ L ^ 2 * periodicHeat L ((1 : ℕ) * b) 0 := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkb : 0 < k * b := mul_pos hk0 hb
  have hL2 : 0 < L ^ 2 := by positivity
  obtain ⟨h1, h2, -⟩ := periodicHeat_zero_bounds hL hkb
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left h1 hL2.le
  · calc L ^ 2 * periodicHeat L (k * b) 0 ≤ L ^ 2 * (100 * ((k * b)⁻¹ + (L ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left h2 hL2.le
      _ = 100 * (L ^ 2 / (k * b) + 1) := by field_simp
      _ ≤ C₁ * (L ^ 2 / (k * b) + 1) := mul_le_mul_of_nonneg_right hC₁ (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ hL2.le
    refine (periodicHeat_zero_bounds hL (t := (1 : ℕ) * b) (by simpa using hb)).2.2 _ ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hb.le

/-- The partition functions on the time grid satisfy all hypotheses of `exists_ratio_bound`, with
constants that depend on the range of the potential only. -/
theorem exists_grid_sequences {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 1 ≤ C₁ ∧ ∀ (L T : ℝ) (m j r : ℕ), 1 ≤ L → 0 < T → 1 ≤ r →
      j + 1 = 2 * r → (∀ n, torusPart v L T m j n ≠ ∞) ∧ ∃ Z0 q t : ℕ → ℝ,
        Z0 0 = 1 ∧ (∀ n, 0 ≤ q n) ∧
        (∀ k : ℕ, 1 ≤ k → L ^ 2 / (4 * Real.pi * (k * (1 / T))) ≤ t k ∧
          t k ≤ C₁ * (L ^ 2 / (k * (1 / T)) + 1) ∧ t k ≤ t 1) ∧
        (∀ n : ℕ, n * Z0 n = ∑ k ∈ Finset.Icc 1 n, t k * Z0 (n - k)) ∧
        (∀ n, 0 < (torusPart v L T m j n).toReal →
          Real.exp (c₁ * L ^ 2 * Real.log (1 + 1 / T) / (1 / T) * q n) *
            (torusPart v L T m j n).toReal ≤ C₁ ^ n * Z0 n) ∧
        (∀ n K : ℕ, K * (1 / T) ≤ L ^ 2 →
          ∑ k ∈ Finset.Icc 1 (min n K), t k * (torusPart v L T m j (n - k)).toReal *
            (1 - k * q (n - k) - C₁ * k * Real.log k / Real.log (1 + 1 / T)) ≤
              n * (torusPart v L T m j n).toReal) := by
  obtain ⟨R, hR⟩ := hv.finite_range
  obtain ⟨c, C, hc, hC, hcontact⟩ := exists_contact_bounds R
  have hCC : C ≤ max C 100 := le_max_left _ _
  have h100 : (100 : ℝ) ≤ max C 100 := le_max_right _ _
  refine ⟨c, max C 100, hc, by linarith, fun L T m j r hL hT hr hj => ?_⟩
  have hb : 0 < 1 / T := one_div_pos.2 hT
  generalize hbT : 1 / T = b at hb
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log (1 + b) := Real.log_pos (by linarith)
  obtain ⟨A, d, hA, hA0, hd, hd1, hold, hself, hexp⟩ := hcontact L b r j hL hb hr hj
  have hh : 0 ≤ b / ((j : ℝ) + 1) := by positivity
  have hM : Measurable (Function.uncurry
      (legKernel (j := j) (periodicHeat L (b / ((j : ℝ) + 1))))) :=
    measurable_legKernel (measurable_periodicHeat L hh) j
  have hE := measurable_legEnergy hv.measurable L (b / ((j : ℝ) + 1)) m j
  have hE0 := legEnergy_nonneg v L hh m (j := j)
  have hEs := legEnergy_comm v L (b / ((j : ℝ) + 1)) m (j := j)
  have ht : ∀ k : ℕ, 1 ≤ k → loopTrace (cellLegs L j)
      (legKernel (periodicHeat L (b / ((j : ℝ) + 1)))) (fun _ => 1) k =
        ENNReal.ofReal (L ^ 2 * periodicHeat L (k * b) 0) := fun k hk =>
    loopTrace_cellLegs hL0 hb j k hk
  have htb := fun (k : ℕ) (hk : 1 ≤ k) => loopWeight_bounds hL0 hb h100 hk
  have ht0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ L ^ 2 * periodicHeat L (k * b) 0 := fun k hk =>
    le_trans (by positivity) (htb k hk).1
  have htop : ∀ k, 1 ≤ k → loopTrace (cellLegs L j)
      (legKernel (periodicHeat L (b / ((j : ℝ) + 1)))) (fun _ => 1) k ≠ ∞ := fun k hk => by
    rw [ht k hk]; exact ENNReal.ofReal_ne_top
  have hexp' : ∀ k, 1 ≤ k → loopTrace (cellLegs L j)
      (legKernel (periodicHeat L (b / ((j : ℝ) + 1))))
        (fun w => ENNReal.ofReal (Real.exp (c * L ^ 2 * Real.log (1 + b) / b * A w))) k ≤
      ENNReal.ofReal (max C 100) ^ k * loopTrace (cellLegs L j)
        (legKernel (periodicHeat L (b / ((j : ℝ) + 1)))) (fun _ => 1) k := fun k hk =>
    (hexp k hk).trans (by gcongr)
  have hr0 : 0 < c * L ^ 2 * Real.log (1 + b) / b := by positivity
  have hZ := part_ne_top (E := legEnergy v L (b / ((j : ℝ) + 1)) m) hM hE0 htop
  have hP := partMean_ne_top (E := legEnergy v L (b / ((j : ℝ) + 1)) m) hM hE0 hA hr0 htop
    hexp'
  simp only [torusPart, hbT]
  refine ⟨hZ, fun n => (freePart (cellLegs L j)
      (legKernel (periodicHeat L (b / ((j : ℝ) + 1)))) (fun _ => 1) n).toReal,
    fun n => (partMean (cellLegs L j) (legKernel (periodicHeat L (b / ((j : ℝ) + 1))))
      (legEnergy v L (b / ((j : ℝ) + 1)) m) A n / part (cellLegs L j)
        (legKernel (periodicHeat L (b / ((j : ℝ) + 1))))
          (legEnergy v L (b / ((j : ℝ) + 1)) m) n).toReal,
    fun k => L ^ 2 * periodicHeat L (k * b) 0, ?_, fun n => ENNReal.toReal_nonneg, htb,
    freePart_recursion_real hM ht ht0, fun n hn => ?_, fun n K hK => ?_⟩
  · simp only [freePart_zero, ENNReal.toReal_one]
  · exact exp_mean_mul_part_real_le hM hE hE0 hA hA0 hr0.le (by linarith) htop hexp' hn
  · refine renewal_inequality_real hM hE hE0 hEs hd (one_le_exp_add_contact hR L _ m hd1) hA hA0
      (σ := fun k => max C 100 * k * Real.log k / Real.log (1 + b)) ht ht0
      (fun k => ?_) hZ hP (fun k hk _ => hold k hk) (fun k hk hkK => ?_) n
    · exact div_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg k)) hlog.le
    · have hkb : (k : ℝ) * b ≤ L ^ 2 :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hkK) hb.le).trans hK
      refine (hself k hk hkb).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)
      have := Real.log_natCast_nonneg k
      gcongr

/-- **Proposition 9.1 on the time grid.** The constants do not depend on the truncation `m` and on the
number `j + 1 = 2 r` of time steps. -/
theorem exists_torusPart_ratio {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ ρ₀ Cs : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < diluteLog Cs ρ ∧
        ∀ T, 4 * Real.pi * ρ / diluteLog Cs ρ ≤ T →
          ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ →
              ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r → torusPart v L T m j N ≠ ∞ ∧
                ∀ k, k ≤ N → torusPart v L T m j (N - k) ≤
                  ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j N := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hgrid⟩ := exists_grid_sequences hv
  obtain ⟨ρ₀, Cs, hρ₀, hρ₀e, hCs, hratio⟩ := exists_ratio_bound c₁ C₁ hc₁ hC₁
  refine ⟨ρ₀, Cs, hρ₀, hρ₀e, hCs, fun ρ hρ hρlt => ?_⟩
  obtain ⟨hlog, hT⟩ := hratio ρ hρ hρlt
  refine ⟨hlog, fun T hTle => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by have := Real.pi_pos; positivity) hTle
  obtain ⟨C, c, δ, V₀, hC, hc, hδ, hV₀, hmain⟩ := hT T hTle
  refine ⟨C, c, δ, max 1 (√V₀), hC, hc, hδ, by positivity, fun N L hL hN m j r hr hj => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLV : V₀ ≤ L ^ 2 := (Real.sqrt_le_left (by linarith)).1 ((le_max_right _ _).trans hL)
  obtain ⟨hfin, Z0, q, t, hZ00, hq, ht, hrec, hexp, hren⟩ := hgrid L T m j r hL1 hT0 hr hj
  refine ⟨hfin N, fun k hk => ?_⟩
  have h := hmain N (L ^ 2) hLV hN (fun n => (torusPart v L T m j n).toReal) Z0 q t
    (by simp only [torusPart, part_zero, ENNReal.toReal_one]) hZ00
    (fun n => ENNReal.toReal_nonneg) hq ht hrec hexp hren k hk
  rw [← ENNReal.ofReal_toReal (hfin (N - k)), ← ENNReal.ofReal_toReal (hfin N),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

end BoseGas2D.Gas
