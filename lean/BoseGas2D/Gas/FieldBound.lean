-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.Colouring
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.LocalEnergy
import BoseGas2D.Gas.IdealRegion
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.FieldBoundIterate

/-!
# The effect of a field on the partition function
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas

open FieldBound in
/-- **Field bound.** An attractive field of the order `u` on a set of boxes changes the free energy by
at most the order `u` times the mean number of particles there. -/
theorem exists_field_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
        (n : ℝ) ≤ 4 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty →
          fieldTrace v L T m n (fun X => Λ * energyScale ρ * boxCount L k B X) ≤
            Real.exp (C * energyScale ρ / T * (ρ * B.card * (L / k) ^ 2)) *
              fieldTrace v L T m n 0 := by
  obtain ⟨K, hK1, h⟩ := exists_general_bound hv
  obtain ⟨C, ρ₁, hC, hρ₁, h⟩ := h Λ hΛ
  refine ⟨C, K, min (Real.exp (-3)) ρ₁, hC, hK1, by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  obtain ⟨L₁, hL₁, h⟩ := h ρ T hρ (hρ1.trans_le (min_le_right _ _)) hT
  refine ⟨L₁, hL₁, fun L m n k B hL hm hn hk hK hB => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  have hw : 0 ≤ Λ * energyScale ρ := by positivity
  have h1 := h L m n k B (fun i X => Λ * energyScale ρ * boxCount L k B X) hL hm hn hK hB
    (fun i => isPotential_const_mul (isPotential_boxCount hL0 k B i) _)
    (fun i e X _ hX => mul_le_mul_of_nonneg_left (by exact_mod_cast boxCount_local L B e X hX) hw)
    (fun i f hf => boxCount_form hL0 hw m k B i hf)
  rwa [← mul_assoc, ← mul_div_assoc] at h1

open FieldBound in
/-- **Isolation.** The same for a stronger field on the particles that have another one within the
distance `r = ζ/√ρ`. -/
theorem exists_near_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ K ∧ ∀ ζ, 0 < ζ → ζ ≤ 1 → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧
      ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ L₁ : ℝ, 0 < L₁ ∧
        ∀ (L : ℝ) (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)), L₁ ≤ L → 1 ≤ m →
          (n : ℝ) ≤ 4 * ρ * L ^ 2 → 0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → B.Nonempty →
            fieldTrace v L T m n (fun X =>
              c * energyScale ρ / ζ ^ 2 * nearCount L (ζ / √ρ) k B X) ≤
              Real.exp (C * energyScale ρ / T * (ρ * B.card * (L / k) ^ 2)) *
                fieldTrace v L T m n 0 := by
  obtain ⟨K, hK1, h⟩ := exists_general_bound hv
  obtain ⟨C, ρa, hC, hρa, h⟩ := h 0 le_rfl
  obtain ⟨c, a₀, hc, ha₀, hlocal⟩ := exists_local_energy hv
  refine ⟨c / 2048, 9 * C, K, by positivity, by positivity, hK1, fun ζ hζ hζ1 => ?_⟩
  obtain ⟨ρb, hρb, hpair⟩ := exists_pair_grid hc ha₀ hζ hζ1
  refine ⟨min (Real.exp (-3)) (min ρa ρb), by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  have hρ3 := hρ1.trans_le (min_le_left _ _)
  obtain ⟨hu, -, -⟩ := low_facts hρ hρ3 hT
  have hT0 : 0 < T := hT.1
  obtain ⟨L₁, hL₁, h⟩ := h ρ T hρ (hρ1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
  refine ⟨L₁, hL₁, fun L m n k B hL hm hn hk hK hB => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : 0 < L / k := by positivity
  have hau := hK1.trans hK
  have hLu : 1 ≤ L ^ 2 * energyScale ρ := by
    refine hau.trans ?_
    gcongr
    exact div_le_self hL0.le hk1
  obtain ⟨k', hk', hak', hr, hck'⟩ := hpair ρ hρ
    (hρ1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) L hL0 hLu
  have hrk : ζ / √ρ < L / k := pair_distance_lt hρ hρ3 hζ hζ1 ha hau
  have hw : 0 ≤ c / 2048 * energyScale ρ / ζ ^ 2 := by positivity
  have hc' : 0 ≤ c / 256 * energyScale ρ / ζ ^ 2 := by positivity
  have h1 := h L m n k (boxNear 1 B)
    (fun i X => c / 2048 * energyScale ρ / ζ ^ 2 * nearCount L (ζ / √ρ) k B X) hL hm hn hK
    (hB.mono (subset_boxNear 1 B))
    (fun i => isPotential_const_mul (isPotential_nearCount hL0 _ k B i) _)
    (fun i e X _ hX => mul_le_mul_of_nonneg_left
      (by exact_mod_cast nearCount_local hL0 hrk B e X hX) hw)
    (fun i f hf => by
      have h2 := nearCount_form (v := v) (m := m) hL0 hc' (by omega : 0 < k') hr B
        (fun f hf hfp => local_energy_mono hL0 hc' hck' ⟨hf, hfp⟩
          (hlocal L k' hL0 hk' hak' m i f hm hf hfp)) hf
      rw [show c / 256 * energyScale ρ / ζ ^ 2 / 8 = c / 2048 * energyScale ρ / ζ ^ 2 by ring] at h2
      simpa using h2)
  have hZ : 0 < fieldTrace v L T m n 0 :=
    fieldTrace_pos hv.measurable hL0 hT0 m n (isPotential_const L n 0)
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ.le)
  have h9 : ((boxNear 1 B).card : ℝ) ≤ 9 * B.card := by
    have h2 := card_boxNear_le 1 B
    have h3 : (boxNear 1 B).card ≤ 9 * B.card := h2.trans (by omega)
    exact_mod_cast h3
  calc _ ≤ C * (energyScale ρ / T * (ρ * (9 * B.card) * (L / k) ^ 2)) := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas
