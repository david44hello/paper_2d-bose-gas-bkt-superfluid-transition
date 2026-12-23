-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.IsolationBoundMean
import BoseGas2D.Gas.IsolationBoundScale

/-!
# The probability of many close pairs for fixed parameters
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.IsolationBound

open Classical in
theorem card_close_eq (L r : ℝ) {k n : ℕ} (b : Fin 2 → ZMod k) (X : Fin n → Plane) :
    (Finset.univ.filter fun i => boxOf L k (X i) = b ∧
      ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r).card = nearCount L r k {b} X := by
  unfold nearCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_singleton]

open Classical in
/-- The bound for fixed parameters, from the two exponential moments. -/
theorem close_probability_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T ρ ζ D c C a₀ c₁ K q e : ℝ}
    {m n k q₁ p : ℕ} [NeZero k] {U : Finset (Fin 2 → ZMod k)} (hU : U.Nonempty) (hL : 0 < L)
    (hT : 0 < T) (hρ : 0 < ρ) (hu : 0 < energyScale ρ) (huρ : energyScale ρ ≤ ρ) (hζ : 0 < ζ)
    (hD : 0 < D) (hc : 0 < c) (ha₀ : 0 < a₀) (hζC : 9 * C ≤ c * a₀ / (16 * ζ ^ 2))
    (hrk : ζ / √ρ < L / k) (hKl : K ≤ (L / k) ^ 2 * energyScale ρ) (hK0 : 0 ≤ K)
    (htu : 1 / T / 2 ^ q₁ ≤ ζ ^ 2 / (16 * D ^ 2 * ρ))
    (htl : ζ ^ 2 / (16 * D ^ 2 * ρ) / 2 ≤ 1 / T / 2 ^ q₁) (he : e ≤ a₀ / 20)
    (hc₁ : c₁ ≤ c * a₀ / (512 * D ^ 2)) (hc₁' : c₁ ≤ a₀ / 20)
    (hK : 4 * Real.exp (-(c₁ * K)) ≤ q) (hqp : q₁ ≤ p) (a : Fin (2 ^ p - 1 + 1))
    (h₁ : gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
      (1 / T / 2 ^ p * closeSum L (2 * (ζ / √ρ)) (c * energyScale ρ / (2 * ζ) ^ 2)
        (boxNear 1 U) q₁ w))) ≤ ENNReal.ofReal (2 * Real.exp
          (9 * C * (energyScale ρ * (1 / T / 2 ^ q₁) * (ρ * (L / k) ^ 2)) * U.card)))
    (h₂ : gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
      (longVisits L (D * √(1 / T / 2 ^ q₁)) U q₁ w))) ≤
        ENNReal.ofReal (2 * Real.exp (e * (ρ * (L / k) ^ 2) * U.card))) :
    gridMean v L T m (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 2) <
        (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
          ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ / √ρ).card then 1 else 0) ≤
      ENNReal.ofReal (q ^ U.card) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hr : 0 < ζ / √ρ := div_pos hζ (Real.sqrt_pos.2 hρ)
  have hmain := gridMean_close_le (A := a₀ * (ρ * (L / k) ^ 2)) hv hL hT m hr hrk
    (mul_sqrt_le hρ hζ hD htu) (by positivity) hqp U h₁ h₂ (by positivity) (by positivity)
  have hevent : (fun w : Legs n (2 ^ p - 1) => if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 2) <
        (Finset.univ.filter fun i => boxOf L k (w i a) = b ∧
          ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ ζ / √ρ).card then (1 : ℝ≥0∞) else 0) =
      fun w => if ∀ b ∈ U, a₀ * (ρ * (L / k) ^ 2) <
        (nearCount L (ζ / √ρ) k {b} (fun i => w i a) : ℝ) then 1 else 0 := by
    funext w
    refine if_congr (forall₂_congr fun b _ => ?_) rfl rfl
    rw [card_close_eq L (ζ / √ρ) b fun i => w i a]
  rw [hevent, gridMean_close_eq hv hL hT m (ζ / √ρ) (a₀ * (ρ * (L / k) ^ 2)) U a]
  have hx : ζ ^ 2 / (32 * D ^ 2) * K ≤
      energyScale ρ * (1 / T / 2 ^ q₁) * (ρ * (L / k) ^ 2) := by
    calc ζ ^ 2 / (32 * D ^ 2) * K ≤ ζ ^ 2 / (32 * D ^ 2) * ((L / k) ^ 2 * energyScale ρ) := by gcongr
      _ = energyScale ρ * (ζ ^ 2 / (16 * D ^ 2 * ρ) / 2) * (ρ * (L / k) ^ 2) := by
        field_simp; ring
      _ ≤ _ := by gcongr
  have hμ : K ≤ ρ * (L / k) ^ 2 := by
    refine hKl.trans ?_
    rw [mul_comm]
    gcongr
  have hexp : c * energyScale ρ / (2 * ζ) ^ 2 * (1 / T / 2 ^ q₁) * (a₀ * (ρ * (L / k) ^ 2) * U.card) / 2 =
      c / (4 * ζ ^ 2) * (energyScale ρ * (1 / T / 2 ^ q₁) * (ρ * (L / k) ^ 2)) * a₀ * U.card / 2 := by
    ring
  rw [hexp] at hmain
  exact hmain.trans (ENNReal.ofReal_le_ofReal (final_estimate (N := U.card) hc ha₀ hζ hD hζC hx
    (by positivity) hμ (by positivity) he hc₁ hc₁' hK0 hK (Finset.card_pos.2 hU)))

end BoseGas2D.Gas.IsolationBound
