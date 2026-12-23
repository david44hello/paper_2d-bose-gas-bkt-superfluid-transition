-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveScale

/-!
# Small densities

All conditions on the density are conditions on a large logarithm `log(1/ρ)`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

theorem exists_small {p : ℝ → Prop} (h : ∀ᶠ ℓ in atTop, p ℓ) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₂ → p (Real.log (1 / ρ)) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 h
  refine ⟨Real.exp (-(max ℓ₀ 1)), Real.exp_pos _, ?_, fun ρ hρ hρ2 => hℓ₀ _ ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith [le_max_right ℓ₀ 1]
  · have h1 := Real.log_lt_log hρ hρ2
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith [le_max_left ℓ₀ 1]

theorem eventually_log_le {ε : ℝ} (hε : 0 < ε) (a : ℝ) : ∀ᶠ ℓ in atTop, a + Real.log ℓ ≤ ε * ℓ := by
  have h1 := Real.isLittleO_log_id_atTop.bound (by positivity : 0 < ε / 2)
  filter_upwards [h1, eventually_ge_atTop (2 * a / ε), eventually_ge_atTop 1] with ℓ h2 h3 h4
  rw [div_le_iff₀ hε] at h3
  simp only [id, Real.norm_eq_abs] at h2
  rw [abs_of_nonneg (by linarith : 0 ≤ ℓ)] at h2
  linarith [le_abs_self (Real.log ℓ)]

/-- The conditions on the density. -/
structure IsSmallDensity (ρ ε ζ K B R C Cv η : ℝ) : Prop where
  one_le : 1 ≤ Real.log (1 / ρ)
  length_le : B ≤ Real.log (1 / ρ)
  isolation_le : 1 / ζ ≤ Real.log (1 / ρ)
  range_le : R ^ 2 ≤ Real.log (1 / ρ)
  area_le : 1936 * C / η ≤ Real.log (1 / ρ)
  visitors_le : 160 * Cv * K / η ≤ Real.log (1 / ρ)
  log_le : 1 + Real.log (8 * K) + Real.log (Real.log (1 / ρ)) ≤ ε * Real.log (1 / ρ)

theorem exists_isSmallDensity {ε : ℝ} (hε : 0 < ε) (ζ K B R C Cv η : ℝ) :
    ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₂ → IsSmallDensity ρ ε ζ K B R C Cv η := by
  obtain ⟨ρ₂, h1, h2, h3⟩ := exists_small (p := fun ℓ => 1 ≤ ℓ ∧ B ≤ ℓ ∧ 1 / ζ ≤ ℓ ∧ R ^ 2 ≤ ℓ ∧
    1936 * C / η ≤ ℓ ∧ 160 * Cv * K / η ≤ ℓ ∧ 1 + Real.log (8 * K) + Real.log ℓ ≤ ε * ℓ)
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
        (eventually_log_le hε _)))))))
  refine ⟨ρ₂, h1, h2, fun ρ hρ hρ2 => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h3 ρ hρ hρ2
  exact ⟨g1, g2, g3, g4, g5, g6, g7⟩

/-- The relations between the lengths at a small density. -/
structure IsLengthScale (ρ ε ζ K R C η D s δ : ℝ) : Prop where
  range_le : R ≤ s
  guard_pos : 0 < guardRadius ρ
  guard_le : guardRadius ρ ≤ s
  guard_isolation : guardRadius ρ ≤ ζ / √ρ
  short : D * √δ ≤ s / 4
  window : ρ ^ (-1 + ε) ≤ δ
  log_window : 1 + Real.log (δ / ρ ^ (-1 + ε)) ≤ 2 * ε * Real.log (1 / ρ)
  area : 1936 * (C * (ρ * s ^ 2)) * guardRadius ρ ^ 2 ≤ η * s ^ 2

theorem isLengthScale {ρ ε ζ K B R C Cv η D L δ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    (hζ : 0 < ζ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hC : 0 < C) (hη : 0 < η) (hD : 0 < D)
    (hBD : 32 * D ^ 2 ≤ B) (hs : 0 < L / k) (hδ : 0 < δ) (hS : IsScale ρ L K B k δ)
    (H : IsSmallDensity ρ ε ζ K B R C Cv η) : IsLengthScale ρ ε ζ K R C η D (L / k) δ := by
  have hℓ1 := H.one_le
  have hℓ : 0 < Real.log (1 / ρ) := by linarith
  obtain ⟨hμ1, hμ2⟩ := scale_bounds hρ hℓ hS
  have hlow := hS.time_lower
  have hup := hS.time_upper
  have hg := guardRadius_sq hρ
  have hB0 : 0 < B := by linarith
  have hwin := rpow_window (ε := ε) hρ
  have hgpos : 0 < guardRadius ρ := by unfold guardRadius; positivity
  have hiso := H.isolation_le
  have harea := H.area_le
  have hlen := H.length_le
  have hrange := H.range_le
  have hlog := H.log_le
  have hguard : guardRadius ρ = 1 / (√ρ * Real.log (1 / ρ) ^ 2) := rfl
  generalize L / (k : ℝ) = s at *
  set ℓ := Real.log (1 / ρ) with hℓdef
  have hKℓ : ℓ ≤ K * ℓ := le_mul_of_one_le_left hℓ.le hK
  have hμ : 1 ≤ ρ * s ^ 2 := by linarith
  have hℓ4 : ℓ ≤ ℓ ^ 4 := le_self_pow₀ hℓ1 (by norm_num)
  have hρδ : ρ * δ ≤ 8 * K * ℓ := by
    calc ρ * δ ≤ ρ * (2 * s ^ 2 / B) := by gcongr
      _ = 2 * (ρ * s ^ 2) / B := by ring
      _ ≤ 2 * (ρ * s ^ 2) / 1 := by gcongr
      _ ≤ _ := by linarith
  refine ⟨?_, hgpos, ?_, ?_, ?_, ?_, log_window_le hρ hK hδ hℓ1 hρδ hlog, ?_⟩
  · refine le_of_sq_le_sq ?_ hs.le
    calc R ^ 2 ≤ ℓ := hrange
      _ ≤ K * ℓ := hKℓ
      _ ≤ ρ * s ^ 2 := hμ1
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = _ := one_mul _
  · refine le_of_sq_le_sq ?_ hs.le
    rw [hg, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ (ρ * s ^ 2) * ℓ ^ 4 := one_le_mul_of_one_le_of_one_le hμ (hℓ1.trans hℓ4)
      _ = _ := by ring
  · rw [hguard, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [div_le_iff₀ hζ] at hiso
    have h1 : 1 ≤ ζ * ℓ ^ 2 := by nlinarith
    calc √ρ = √ρ * 1 := (mul_one _).symm
      _ ≤ √ρ * (ζ * ℓ ^ 2) := by gcongr
      _ = _ := by ring
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ.le]
    calc D ^ 2 * δ ≤ D ^ 2 * (2 * s ^ 2 / B) := by gcongr
      _ = 32 * D ^ 2 / B * (s ^ 2 / 16) := by ring
      _ ≤ 1 * (s ^ 2 / 16) := by
          gcongr
          rw [div_le_one hB0]
          exact hBD
      _ = _ := by ring
  · rw [hwin]
    calc Real.exp (-(ε * ℓ)) / ρ ≤ 1 / ρ := by
          gcongr
          rw [Real.exp_le_one_iff]
          linarith [mul_pos hε hℓ]
      _ ≤ s ^ 2 / B := by
          rw [div_le_div_iff₀ hρ hB0]
          linarith
      _ ≤ δ := hlow
  · rw [hg]
    rw [div_le_iff₀ hη] at harea
    have h1 : 1936 * (C * (ρ * s ^ 2)) * (1 / (ρ * ℓ ^ 4)) = 1936 * C / ℓ ^ 4 * s ^ 2 := by
      field_simp
    rw [h1]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hℓ4 hη.le]

end BoseGas2D.Gas.Reserve
