-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveMean

/-!
# The choice of the constants

First the length of the arms is chosen, then the exponent `ε` of the shortest time, then the density.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

/-! ### Relations between the scales -/

/-- The number of particles in a box in terms of the logarithm. -/
theorem scale_bounds {ρ L K B δ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hℓ : 0 < Real.log (1 / ρ))
    (hS : IsScale ρ L K B k δ) :
    K * Real.log (1 / ρ) ≤ ρ * (L / k) ^ 2 ∧ ρ * (L / k) ^ 2 ≤ 4 * K * Real.log (1 / ρ) := by
  have h1 := hS.side_lower
  have h2 := hS.side_upper
  unfold energyScale at h1 h2
  rw [← mul_div_assoc] at h1 h2
  rw [le_div_iff₀ hℓ] at h1
  rw [div_le_iff₀ hℓ] at h2
  constructor <;> linarith

theorem guardRadius_sq {ρ : ℝ} (hρ : 0 < ρ) :
    guardRadius ρ ^ 2 = 1 / (ρ * Real.log (1 / ρ) ^ 4) := by
  unfold guardRadius
  rw [div_pow, mul_pow, Real.sq_sqrt hρ.le]
  ring

theorem rpow_window {ρ ε : ℝ} (hρ : 0 < ρ) :
    ρ ^ (-1 + ε) = Real.exp (-(ε * Real.log (1 / ρ))) / ρ := by
  rw [Real.rpow_add hρ, Real.rpow_neg_one, Real.rpow_def_of_pos hρ, one_div, Real.log_inv, div_eq_inv_mul]
  congr 2
  ring

/-- The logarithm of the ratio of the longest and the shortest time. -/
theorem log_window_le {ρ ε δ K : ℝ} (hρ : 0 < ρ) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hℓ : 1 ≤ Real.log (1 / ρ)) (h1 : ρ * δ ≤ 8 * K * Real.log (1 / ρ))
    (h2 : 1 + Real.log (8 * K) + Real.log (Real.log (1 / ρ)) ≤ ε * Real.log (1 / ρ)) :
    1 + Real.log (δ / ρ ^ (-1 + ε)) ≤ 2 * ε * Real.log (1 / ρ) := by
  have h3 : δ / ρ ^ (-1 + ε) = ρ * δ * Real.exp (ε * Real.log (1 / ρ)) := by
    rw [rpow_window hρ, Real.exp_neg]
    field_simp
  set ℓ := Real.log (1 / ρ)
  have h4 : Real.log (δ / ρ ^ (-1 + ε)) ≤ Real.log (8 * K * ℓ * Real.exp (ε * ℓ)) := by
    rw [h3]
    refine Real.log_le_log (by positivity) ?_
    gcongr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp] at h4
  linarith

/-! ### The mean loss -/

/-- The bound for the mean loss, with all constants. The number of the visitors is `N`, the number of
the candidates is `M`. -/
theorem mean_le {ρ ε C₁ D ζ δ s K B c Cv c₂ C₂ η : ℝ} {N M : ℕ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC₁ : 0 < C₁) (hζ : 0 < ζ) (hδ : 0 < δ) (hs : 0 < s) (hK : 1 ≤ K) (hB : 1 ≤ B) (hc : 0 < c)
    (hCv : 0 < Cv) (hc₂ : 0 < c₂) (hC₂ : 0 < C₂) (hε : 0 < ε)
    (hℓ : 1 ≤ Real.log (1 / ρ)) (hμ : ρ * s ^ 2 ≤ 4 * K * Real.log (1 / ρ))
    (hδs : δ ≤ 2 * s ^ 2 / B)
    (hΛ : 1 + Real.log (δ / ρ ^ (-1 + ε)) ≤ 2 * ε * Real.log (1 / ρ))
    (hN : (N : ℝ) ≤ 2 * Cv * (ρ * s ^ 2)) (hM : c / 2 * (ρ * s ^ 2) ≤ M)
    (h1 : (20 * C₂ / c₂ + 4 * C₁ * Cv / c * (22 * Real.exp (D ^ 2 / C₁) + 44) * (512 * C₁ * K / ζ ^ 2) +
      6656 * C₁ ^ 2 * Cv * K) / B ≤ η / 2)
    (h2 : 4 * C₁ * Cv / c * (22 * Real.exp (D ^ 2 / C₁) + 44) * (2 * ε) ≤ η / 4)
    (h3 : 40 * Cv * K / Real.log (1 / ρ) ≤ η / 4) :
    5 * (M * baseLoss ρ (C₂ * Real.exp (-c₂ * s ^ 2 / δ)) N) +
      C₁ / Real.log (1 / ρ) * (N * (realBound ρ ε C₁ D (ζ / √ρ) δ +
        4 * (cellBound ρ ε C₁ (ζ / √ρ) δ s M / s ^ 2))) ≤ η * M := by
  set ℓ := Real.log (1 / ρ) with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  set E := Real.exp (D ^ 2 / C₁) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set X := 512 * C₁ * K / ζ ^ 2 / B with hX
  have hX0 : 0 ≤ X := by positivity
  have hB0 : 0 < B := by linarith
  have hr2 : (ζ / √ρ) ^ 2 = ζ ^ 2 / ρ := by rw [div_pow, Real.sq_sqrt hρ.le]
  have hNℓ : (N : ℝ) ≤ 8 * Cv * K * ℓ := by
    calc (N : ℝ) ≤ 2 * Cv * (4 * K * ℓ) := hN.trans (by gcongr)
      _ = _ := by ring
  have hNM : (N : ℝ) ≤ 4 * Cv / c * M := by
    calc (N : ℝ) ≤ 2 * Cv * (ρ * s ^ 2) := hN
      _ = 4 * Cv / c * (c / 2 * (ρ * s ^ 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  -- the time in units of the isolation radius
  have hT : 64 * C₁ * δ / (ζ / √ρ) ^ 2 ≤ ℓ * X := by
    rw [hr2]
    calc 64 * C₁ * δ / (ζ ^ 2 / ρ) = 64 * C₁ / ζ ^ 2 * (ρ * δ) := by field_simp
      _ ≤ 64 * C₁ / ζ ^ 2 * (8 * K * ℓ / B) := by
          gcongr
          calc ρ * δ ≤ ρ * (2 * s ^ 2 / B) := by gcongr
            _ = 2 * (ρ * s ^ 2) / B := by ring
            _ ≤ 2 * (4 * K * ℓ) / B := by gcongr
            _ = _ := by ring
      _ = _ := by rw [hX]; ring
  have hT' : 4 * C₁ * δ / (ζ / √ρ) ^ 2 ≤ ℓ * X := by
    refine le_trans ?_ hT
    gcongr
    norm_num
  have hreal : realBound ρ ε C₁ D (ζ / √ρ) δ ≤ ℓ * (22 * E * (2 * ε + X)) := by
    unfold realBound
    calc _ ≤ 22 * E * (2 * ε * ℓ + ℓ * X) := by gcongr
      _ = _ := by ring
  have hcell : cellBound ρ ε C₁ (ζ / √ρ) δ s M / s ^ 2 ≤ ℓ * (11 * (2 * ε + X)) + M * (208 * C₁ / B) := by
    unfold cellBound
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    refine add_le_add ?_ ?_
    · calc _ ≤ 11 * (2 * ε * ℓ + ℓ * X) := by gcongr
        _ = _ := by ring
    · rw [div_le_iff₀ (by positivity)]
      calc (M : ℝ) * (104 * C₁ * δ) ≤ M * (104 * C₁ * (2 * s ^ 2 / B)) := by gcongr
        _ = _ := by ring
  -- the escape
  have hesc : C₂ * Real.exp (-c₂ * s ^ 2 / δ) ≤ 2 * C₂ / c₂ / B := by
    have g1 : c₂ * B / 2 ≤ c₂ * s ^ 2 / δ := by
      rw [le_div_iff₀ hδ]
      calc c₂ * B / 2 * δ ≤ c₂ * B / 2 * (2 * s ^ 2 / B) := by gcongr
        _ = _ := by field_simp
    have g2 : Real.exp (-c₂ * s ^ 2 / δ) ≤ (c₂ * B / 2)⁻¹ := by
      calc Real.exp (-c₂ * s ^ 2 / δ) ≤ Real.exp (-(c₂ * B / 2)) := by
            refine Real.exp_le_exp.2 ?_
            rw [neg_mul, neg_div]
            linarith
        _ ≤ _ := by
            rw [Real.exp_neg]
            exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c₂ * B / 2)])
    calc _ ≤ C₂ * (c₂ * B / 2)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hρℓ : ρ * ℓ ≤ 1 := by
    have g1 := Real.add_one_le_exp ℓ
    rw [hℓdef, Real.exp_log (by positivity), ← hℓdef] at g1
    calc ρ * ℓ ≤ ρ * (1 / ρ) := by gcongr; linarith
      _ = 1 := by field_simp
  have hNρ : (N : ℝ) * ρ ^ 4 ≤ 8 * Cv * K / ℓ := by
    have g1 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1.le (by norm_num)
    have g2 : (ρ * ℓ) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hρℓ
    rw [le_div_iff₀ hℓ0]
    calc (N : ℝ) * ρ ^ 4 * ℓ ≤ 8 * Cv * K * ℓ * ρ ^ 2 * ℓ := by gcongr
      _ = 8 * Cv * K * (ρ * ℓ) ^ 2 := by ring
      _ ≤ 8 * Cv * K * 1 := by gcongr
      _ = _ := by ring
  have hbase : 5 * (M * baseLoss ρ (C₂ * Real.exp (-c₂ * s ^ 2 / δ)) N) ≤
      M * (20 * C₂ / c₂ / B + 40 * Cv * K / ℓ) := by
    unfold baseLoss
    calc _ ≤ 5 * (M * (2 * (2 * C₂ / c₂ / B) + 8 * Cv * K / ℓ)) := by gcongr
      _ = _ := by ring
  have hmain : C₁ / ℓ * (N * (realBound ρ ε C₁ D (ζ / √ρ) δ +
      4 * (cellBound ρ ε C₁ (ζ / √ρ) δ s M / s ^ 2))) ≤
      M * (4 * C₁ * Cv / c * (22 * E + 44) * (2 * ε + X) + 6656 * C₁ ^ 2 * Cv * K / B) := by
    calc _ ≤ C₁ / ℓ * (N * (ℓ * (22 * E * (2 * ε + X)) +
            4 * (ℓ * (11 * (2 * ε + X)) + M * (208 * C₁ / B)))) := by gcongr
      _ = C₁ * (22 * E + 44) * (2 * ε + X) * N + 832 * C₁ ^ 2 / B * M * (N / ℓ) := by
          field_simp; ring
      _ ≤ C₁ * (22 * E + 44) * (2 * ε + X) * (4 * Cv / c * M) + 832 * C₁ ^ 2 / B * M * (8 * Cv * K) := by
          gcongr
          rw [div_le_iff₀ hℓ0]
          exact hNℓ
      _ = _ := by ring
  refine (add_le_add hbase hmain).trans ?_
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [← mul_add, mul_comm η]
  refine mul_le_mul_of_nonneg_left ?_ hM0
  have h4 : 20 * C₂ / c₂ / B + 40 * Cv * K / ℓ +
      (4 * C₁ * Cv / c * (22 * E + 44) * (2 * ε + X) + 6656 * C₁ ^ 2 * Cv * K / B) =
      (20 * C₂ / c₂ + 4 * C₁ * Cv / c * (22 * E + 44) * (512 * C₁ * K / ζ ^ 2) +
        6656 * C₁ ^ 2 * Cv * K) / B + 4 * C₁ * Cv / c * (22 * E + 44) * (2 * ε) + 40 * Cv * K / ℓ := by
    rw [hX]; ring
  rw [h4]
  have : 0 ≤ η := by
    have : 0 ≤ 40 * Cv * K / ℓ := by positivity
    linarith
  linarith

end BoseGas2D.Gas.Reserve
