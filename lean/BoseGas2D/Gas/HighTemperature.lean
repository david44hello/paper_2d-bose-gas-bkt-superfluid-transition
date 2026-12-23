-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.LoopChain
import BoseGas2D.Gas.Unfold
import BoseGas2D.Gas.GridGas
import BoseGas2D.Gas.ChainSums
import BoseGas2D.Gas.GasLimit

/-!
# The high-temperature side of the transition

Theorem 1.1(b).
-/

public section

namespace BoseGas2D.Gas

open MeasureTheory
open scoped ENNReal Nat

private theorem gridPart_eq {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m j n : ℕ) : gridPart v L T m j n = torusPart v L T m j n :=
  part_planeLegs_eq v hv.measurable hL (by positivity) m j n

/-- The second moment of the winding on the time grid. -/
private theorem gridSecond_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T C c : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hC : 0 < C) (m j n : ℕ)
    (hr : ∀ k, k ≤ n → torusPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j n) :
    gridSecond v L T m j n ≤ ENNReal.ofReal (n * C * L ^ 2 * ∑ k ∈ Finset.Icc 1 n,
      Real.exp (-c * k) * ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u)) *
        gridPart v L T m j n := by
  have hh : (0 : ℝ) < 1 / T / (j + 1) := by positivity
  have hS0 : ∀ k : ℕ, 0 ≤ ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    fun k => tsum_nonneg fun u => mul_nonneg (sq_nonneg _) (heat_nonneg (by positivity) _)
  have hterm : ∀ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
      (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * L ^ 2 * (Real.exp (-c * k) * ∑' u : Fin 2 → ℤ,
        (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))) * gridPart v L T m j n := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.1 hk
    have hkb : (0 : ℝ) < k * (1 / T) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk1
      positivity
    rw [loopSecond_planeLegs hL (by positivity) j k hk1,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun u => mul_nonneg (sq_nonneg _) (heat_nonneg hkb.le _)) (summable_sq_mul_heat hL hkb),
      ← ENNReal.ofReal_mul (by positivity), gridPart_eq hv hL hT, gridPart_eq hv hL hT]
    refine (mul_le_mul' le_rfl (hr k hkn)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (hS0 k))]
    congr 2; ring
  have hw := winding_le_sum_loop (ν := planeLegs L j) (E := legEnergy v L (1 / T / (j + 1)) m)
    (Mu := liftKernel L (1 / T / (j + 1))) (measurable_liftKernel L _ j)
    (fun u : Fin 2 → ℤ => (u 0 : ℝ)) (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L hh.le m) (legEnergy_comm v L _ m) n
  have hfac : (n ! : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  calc gridSecond v L T m j n
      ≤ (n ! : ℝ≥0∞)⁻¹ * (n ! * (n * ∑ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
          (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k))) :=
        mul_le_mul' le_rfl hw
    _ = n * ∑ k ∈ Finset.Icc 1 n, loopSecond (planeLegs L j)
          (liftKernel L (1 / T / (j + 1))) (fun u => (u 0 : ℝ)) k * gridPart v L T m j (n - k) := by
        rw [← mul_assoc, hfac, one_mul]
    _ ≤ n * ∑ k ∈ Finset.Icc 1 n, ENNReal.ofReal (C * L ^ 2 * (Real.exp (-c * k) *
          ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))) *
            gridPart v L T m j n := mul_le_mul' le_rfl (Finset.sum_le_sum hterm)
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hS0 k))),
          ← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 2; ring

/-- The one-particle density matrix on the time grid. -/
private theorem gridOpen_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T C c : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hC : 0 < C) (m j n : ℕ) (x z : Plane)
    (hr : ∀ k, k ≤ n + 1 → torusPart v L T m j (n + 1 - k) ≤
      ENNReal.ofReal (C * Real.exp (-c * k)) * torusPart v L T m j (n + 1)) :
    gridOpen v L T m j n x (x + z) ≤ ENNReal.ofReal (C * ∑ k ∈ Finset.range (n + 1),
      Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z) *
        gridPart v L T m j (n + 1) := by
  have hh : (0 : ℝ) < 1 / T / (j + 1) := by positivity
  have hP0 : ∀ k : ℕ, 0 ≤ periodicHeat L ((k + 1) * (1 / T)) z := fun k =>
    tsum_nonneg fun u => heat_nonneg (by positivity) _
  have hterm : ∀ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
      (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
      (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k) ≤
      ENNReal.ofReal (C * (Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z)) *
        gridPart v L T m j (n + 1) := by
    intro k hk
    have hkn : k + 1 ≤ n + 1 := Finset.mem_range.1 hk
    rw [openChain_planeLegs hL (by positivity) j k x (x + z), add_sub_cancel_left,
      gridPart_eq hv hL hT, gridPart_eq hv hL hT]
    have h1 := hr (k + 1) hkn
    rw [Nat.add_sub_add_right] at h1
    refine (mul_le_mul' le_rfl h1).trans (le_of_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hP0 k)]
    congr 2; ring
  have hw := open_le_sum_chain (ν := planeLegs L j) (E := legEnergy v L (1 / T / (j + 1)) m)
    (M := fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w')
    (measurable_tsum_liftKernel L (1 / T / (j + 1)) j)
    (measurable_legEnergy hv.measurable L _ m j)
    (legEnergy_nonneg v L hh.le m) (legEnergy_comm v L _ m) (startLegs x j)
    (measurable_endWeight L (1 / T / (j + 1)) (x + z) j) n
  have hfac : (n ! : ℝ≥0∞)⁻¹ * (n ! : ℝ≥0∞) = 1 :=
    ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _)
  calc gridOpen v L T m j n x (x + z)
      ≤ (n ! : ℝ≥0∞)⁻¹ * (n ! * ∑ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
          (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
          (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k)) :=
        mul_le_mul' le_rfl hw
    _ = ∑ k ∈ Finset.range (n + 1), openChain (planeLegs L j)
          (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w') (startLegs x j)
          (endWeight L (1 / T / (j + 1)) (x + z)) k * gridPart v L T m j (n - k) := by
        rw [← mul_assoc, hfac, one_mul]
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = _ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
          (fun k _ => mul_nonneg hC.le (mul_nonneg (Real.exp_pos _).le (hP0 k))), ← Finset.mul_sum]

/-- **Theorem 1.1(b).** For every repulsive interaction of finite range there are `ρ₀ < e^{-e}` and
`C_*` such that at every density `ρ < ρ₀` and every temperature
`T ≥ 4πρ/(log ℓ - log log ℓ - C_*)`, `ℓ = log(1/ρ)`, the superfluid fraction and the one-particle
density matrix decay exponentially in all large samples of density close to `ρ`. The constants `C`,
`c` depend on the interaction, on `ρ` and on `T` only. -/
theorem high_temperature {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ ρ₀ Cs : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ 0 < Cs ∧
      ∀ ρ, 0 < ρ → ρ < ρ₀ → 1 < diluteLog Cs ρ ∧
        ∀ T, 4 * Real.pi * ρ / diluteLog Cs ρ ≤ T →
          ∃ C c δ L₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 0 < L₀ ∧
            ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
              0 < (partitionFunction v L T (n + 1) 0).re ∧
              0 ≤ superfluidFraction v L T (n + 1) ∧
              superfluidFraction v L T (n + 1) ≤ C * Real.exp (-c * L) ∧
              ∀ x z : Plane, (densityMatrix v L T n x (x + z)).im = 0 ∧
                0 ≤ (densityMatrix v L T n x (x + z)).re ∧
                (densityMatrix v L T n x (x + z)).re ≤ C * Real.exp (-c * torusNorm L z) := by
  obtain ⟨ρ₀, Cs, hρ₀, hρ₀e, hCs, H⟩ := exists_torusPart_ratio hv
  refine ⟨ρ₀, Cs, hρ₀, hρ₀e, hCs, fun ρ h0 h1 => ⟨(H ρ h0 h1).1, fun T hT => ?_⟩⟩
  have hTpos : 0 < T := lt_of_lt_of_le
    (div_pos (by positivity) (one_pos.trans (H ρ h0 h1).1)) hT
  obtain ⟨C, c, δ, L₀, hC, hc, hδ, hL₀, hr⟩ := (H ρ h0 h1).2 T hT
  have hb : (0 : ℝ) < 1 / T := by positivity
  obtain ⟨C₁, c₁, hC₁, hc₁, hchain⟩ := exists_chain_sum_le hb hc
  obtain ⟨C₂, c₂, hC₂, hc₂, hwind⟩ := exists_winding_sum_le hb hc
  refine ⟨C * C₁ + T / 2 * C * C₂, min c₁ c₂, δ, max L₀ 1, by positivity, lt_min hc₁ hc₂, hδ,
    lt_max_of_lt_left hL₀, fun n L hL hn => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := one_pos.trans_le hL1
  have hr' := hr (n + 1) L ((le_max_left _ _).trans hL) hn
  have hlow : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      ENNReal.ofReal (1 / C) ≤ gridPart v L T m j (n + 1) := by
    intro m j r hr1 hj
    have h2 := (hr' m j r hr1 hj).2 (n + 1) le_rfl
    rw [Nat.sub_self, torusPart, part_zero] at h2
    rw [gridPart_eq hv hLpos hTpos]
    calc ENNReal.ofReal (1 / C) = ENNReal.ofReal (1 / C) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (1 / C) * (ENNReal.ofReal (C * Real.exp (-c * (n + 1 : ℕ))) *
            torusPart v L T m j (n + 1)) := mul_le_mul' le_rfl h2
      _ = ENNReal.ofReal (Real.exp (-c * (n + 1 : ℕ))) * torusPart v L T m j (n + 1) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp
      _ ≤ 1 * torusPart v L T m j (n + 1) := by
          refine mul_le_mul' (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)) le_rfl
          have : (0 : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_nonneg _
          nlinarith
      _ = _ := one_mul _
  have hS0 : ∀ k : ℕ, 0 ≤ ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    fun k => tsum_nonneg fun u => mul_nonneg (sq_nonneg _) (heat_nonneg (by positivity) _)
  have hB : 0 ≤ ((n + 1 : ℕ) : ℝ) * C * L ^ 2 * ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
      ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.exp_pos _).le (hS0 k))
  have hsf := superfluidFraction_le_of_grid hv hLpos hTpos (n + 1) (one_div_pos.2 hC) hB hlow
    (fun m j r hr1 hj => gridSecond_le hv hLpos hTpos hC m j (n + 1) (hr' m j r hr1 hj).2)
  refine ⟨hsf.1, hsf.2.1, hsf.2.2.trans ?_, fun x z => ?_⟩
  · have hw := hwind L (n + 1) hL1
    have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc L ^ 2 * T / (2 * ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * C * L ^ 2 *
          ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
            ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u))
        = T / 2 * C * (L ^ 4 * ∑ k ∈ Finset.Icc 1 (n + 1), Real.exp (-c * k) *
            ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * (1 / T)) (period L u)) := by
          field_simp
      _ ≤ T / 2 * C * (C₂ * Real.exp (-c₂ * L)) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (C * C₁ + T / 2 * C * C₂) * Real.exp (-min c₁ c₂ * L) := by
          have he : Real.exp (-c₂ * L) ≤ Real.exp (-min c₁ c₂ * L) :=
            Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
          rw [← mul_assoc]
          refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
          nlinarith [mul_pos hC hC₁]
  · have hB0 : 0 ≤ C * ∑ k ∈ Finset.range (n + 1),
        Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z :=
      mul_nonneg hC.le (Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le
        (tsum_nonneg fun u => heat_nonneg (by positivity) _))
    have hd := densityMatrix_le_of_grid hv hLpos hTpos n x (x + z) (one_div_pos.2 hC) hB0 hlow
      (fun m j r hr1 hj => gridOpen_le hv hLpos hTpos hC m j n x z (hr' m j r hr1 hj).2)
    refine ⟨hd.1, hd.2.1, hd.2.2.trans ?_⟩
    have ht0 : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
    calc C * ∑ k ∈ Finset.range (n + 1),
          Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * (1 / T)) z
        ≤ C * (C₁ * Real.exp (-c₁ * torusNorm L z)) :=
          mul_le_mul_of_nonneg_left (hchain L n z hL1) hC.le
      _ ≤ (C * C₁ + T / 2 * C * C₂) * Real.exp (-min c₁ c₂ * torusNorm L z) := by
          have he : Real.exp (-c₁ * torusNorm L z) ≤ Real.exp (-min c₁ c₂ * torusNorm L z) :=
            Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
          rw [← mul_assoc]
          refine mul_le_mul ?_ he (Real.exp_pos _).le (by positivity)
          have : 0 < T / 2 * C * C₂ := by positivity
          linarith

end BoseGas2D.Gas
