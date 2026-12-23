-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs

/-!
# The scales of the arms at small density

With `ℓ = log(1/ρ)` large: `ρ⁻¹ ≤ δ ≤ ρ⁻²`, the distance `r₀ = guardRadius ρ` is small against the side
`s = L/k`, and `log(δ/r₀²)` is small against `ℓ`.
-/

public section

namespace BoseGas2D.Gas.DefectBound

theorem mul_log_le_one {ρ : ℝ} (hρ : 0 < ρ) : ρ * Real.log (1 / ρ) ≤ 1 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / ρ by positivity)
  calc ρ * Real.log (1 / ρ) ≤ ρ * (1 / ρ) := by gcongr; linarith
    _ = 1 := by field_simp

theorem mul_log_sq_le {ρ : ℝ} (hρ : 0 < ρ) (hl : 0 ≤ Real.log (1 / ρ)) :
    ρ * Real.log (1 / ρ) ^ 2 ≤ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hl
  rw [Real.exp_log (by positivity)] at h1
  have h2 : Real.log (1 / ρ) ^ 2 ≤ 2 * (1 / ρ) := by linarith
  calc ρ * Real.log (1 / ρ) ^ 2 ≤ ρ * (2 * (1 / ρ)) := by gcongr
    _ = 2 := by field_simp

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

theorem guardRadius_pos {ρ : ℝ} (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) : 0 < guardRadius ρ := by
  unfold guardRadius
  have := Real.sqrt_pos.2 hρ
  positivity

theorem guardRadius_sq {ρ : ℝ} (hρ : 0 < ρ) :
    guardRadius ρ ^ 2 = 1 / (ρ * Real.log (1 / ρ) ^ 4) := by
  unfold guardRadius
  rw [div_pow, mul_pow, Real.sq_sqrt hρ.le, one_pow, ← pow_mul]

section Scale

variable {ρ L K B δ : ℝ} {k : ℕ}

theorem side_pos (hL : 0 < L) (hs : IsScale ρ L K B k δ) : 0 < L / k :=
  div_pos hL (Nat.cast_pos.2 hs.pos)

theorem log_le_side (hρ : 0 < ρ) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K)
    (hs : IsScale ρ L K B k δ) : Real.log (1 / ρ) ≤ (L / k) ^ 2 * ρ := by
  have h1 := hK.trans hs.side_lower
  rw [energyScale, ← mul_div_assoc, le_div_iff₀ (by linarith), one_mul] at h1
  exact h1

theorem side_le_log (hl : 1 ≤ Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) :
    (L / k) ^ 2 * ρ ≤ 4 * K * Real.log (1 / ρ) := by
  have h1 := hs.side_upper
  rwa [energyScale, ← mul_div_assoc, div_le_iff₀ (by linarith)] at h1

theorem side_sq_le (hB : 1 ≤ B) (hs : IsScale ρ L K B k δ) : (L / k) ^ 2 ≤ B * δ := by
  have h1 := hs.time_lower
  rw [div_le_iff₀ (by linarith)] at h1
  linarith

theorem time_le_side (hB : 1 ≤ B) (hs : IsScale ρ L K B k δ) : δ ≤ 2 * (L / k) ^ 2 :=
  hs.time_upper.trans (div_le_self (by positivity) hB)

theorem inv_le_time (hρ : 0 < ρ) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hlB : B ≤ Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) : ρ⁻¹ ≤ δ := by
  have h1 := log_le_side hρ hl hK hs
  have h2 := side_sq_le hB hs
  have h3 : B * 1 ≤ B * (δ * ρ) := by nlinarith
  have h4 : 1 ≤ δ * ρ := le_of_mul_le_mul_left h3 (by linarith)
  rwa [inv_eq_one_div, div_le_iff₀ hρ]

theorem time_le_inv_sq (hρ : 0 < ρ) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hlK : 16 * K ≤ Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) : δ ≤ ρ⁻¹ ^ 2 := by
  have h1 := side_le_log hl hs
  have h2 := time_le_side hB hs
  have h3 := mul_log_sq_le hρ (by linarith)
  set l := Real.log (1 / ρ) with hldef
  have h4 : δ * ρ ≤ 8 * K * l := by nlinarith
  have h5 : 8 * K * l * ρ ≤ 1 := by
    have h6 : 16 * K * l * ρ ≤ l * l * ρ := by gcongr
    nlinarith
  have h6 : δ * ρ ^ 2 ≤ 1 := by nlinarith
  rw [inv_pow, inv_eq_one_div, le_div_iff₀ (by positivity)]
  exact h6

theorem guardRadius_le_side (hρ : 0 < ρ) (hL : 0 < L) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K)
    (hs : IsScale ρ L K B k δ) : guardRadius ρ * Real.log (1 / ρ) ≤ L / k := by
  have h1 := log_le_side hρ hl hK hs
  have h2 := guardRadius_sq hρ
  have hr := guardRadius_pos hρ (by linarith)
  have hs0 := side_pos hL hs
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := by linarith
  refine (pow_le_pow_iff_left₀ (by positivity) hs0.le two_ne_zero).1 ?_
  rw [mul_pow, h2]
  have h3 : 1 / (ρ * l ^ 4) * l ^ 2 = 1 / (ρ * l ^ 2) := by field_simp
  rw [h3, div_le_iff₀ (by positivity)]
  have h4 : 1 ≤ l ^ 2 := one_le_pow₀ hl
  calc (1 : ℝ) ≤ l * l ^ 2 := one_le_mul_of_one_le_of_one_le hl h4
    _ ≤ (L / k) ^ 2 * ρ * l ^ 2 := by gcongr
    _ = _ := by ring

theorem side_mul_guardRadius_le (hρ : 0 < ρ) (hL : 0 < L) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hlB : 24 * B ≤ Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) :
    24 * (L / k) * guardRadius ρ ≤ δ := by
  have h1 := guardRadius_le_side hρ hL hl hK hs
  have h2 := side_sq_le hB hs
  have hr := guardRadius_pos hρ (by linarith)
  have hs0 := side_pos hL hs
  have h3 : 24 * B * guardRadius ρ ≤ L / k := by nlinarith
  have h4 : B * (24 * (L / k) * guardRadius ρ) ≤ B * δ := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem guardRadius_sq_le (hρ : 0 < ρ) (hL : 0 < L) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hlB : 24 * B ≤ Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) :
    guardRadius ρ ^ 2 ≤ δ := by
  have h1 := guardRadius_le_side hρ hL hl hK hs
  have h2 := side_mul_guardRadius_le hρ hL hl hK hB hlB hs
  have hr := guardRadius_pos hρ (by linarith)
  have hs0 := side_pos hL hs
  have h3 : guardRadius ρ ≤ L / k := by nlinarith
  nlinarith

theorem log_time_div_le (hρ : 0 < ρ) (hL : 0 < L) (hl : 1 ≤ Real.log (1 / ρ)) (hK : 1 ≤ K)
    (hB : 1 ≤ B) (hs : IsScale ρ L K B k δ) :
    Real.log (δ / guardRadius ρ ^ 2) ≤ 8 * K + 10 * √(Real.log (1 / ρ)) := by
  have h1 := side_le_log hl hs
  have h2 := time_le_side hB hs
  have h3 := side_sq_le hB hs
  have hs0 := side_pos hL hs
  have hδ : 0 < δ := by
    have h4 : 0 < B * δ := (pow_pos hs0 2).trans_le h3
    exact pos_of_mul_pos_right h4 (by linarith)
  rw [guardRadius_sq hρ]
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := by linarith
  have h5 : δ / (1 / (ρ * l ^ 4)) = δ * ρ * l ^ 4 := by field_simp
  have h6 : δ * ρ * l ^ 4 ≤ 8 * K * l ^ 5 := by
    have h7 : δ * ρ ≤ 8 * K * l := by nlinarith
    calc δ * ρ * l ^ 4 ≤ 8 * K * l * l ^ 4 := by gcongr
      _ = _ := by ring
  rw [h5]
  have h8 : Real.log (8 * K) ≤ 8 * K := by
    have := Real.log_le_sub_one_of_pos (show 0 < 8 * K by linarith)
    linarith
  have h9 := log_le_two_sqrt hl0
  calc Real.log (δ * ρ * l ^ 4) ≤ Real.log (8 * K * l ^ 5) := Real.log_le_log (by positivity) h6
    _ = Real.log (8 * K) + 5 * Real.log l := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
    _ ≤ _ := by linarith

/-- The heat kernel at twice the time, at distances of the order of the side. -/
theorem heat_two_mul_le (hB : 1 ≤ B) (hδ : 0 < δ) {s : ℝ} (hsB : s ^ 2 ≤ B * δ) {x : Plane}
    (hx : ‖x‖ ≤ 6 * s) : heat (2 * δ) x ≤ Real.exp (9 * B) * heat δ x := by
  have hpi := Real.pi_pos
  have h1 : ‖x‖ ^ 2 / (4 * δ) ≤ 9 * B := by
    have h2 : ‖x‖ ^ 2 ≤ (6 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : Real.exp (-‖x‖ ^ 2 / (4 * (2 * δ))) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
  have h4 : 1 ≤ Real.exp (9 * B) * Real.exp (-‖x‖ ^ 2 / (4 * δ)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff, neg_div]; linarith
  have h5 : (4 * Real.pi * (2 * δ))⁻¹ ≤ (4 * Real.pi * δ)⁻¹ := by gcongr; linarith
  unfold heat
  calc (4 * Real.pi * (2 * δ))⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * (2 * δ)))
      ≤ (4 * Real.pi * δ)⁻¹ * 1 := by gcongr
    _ ≤ (4 * Real.pi * δ)⁻¹ * (Real.exp (9 * B) * Real.exp (-‖x‖ ^ 2 / (4 * δ))) := by gcongr
    _ = _ := by ring

end Scale

/-- The error of the defect bound tends to zero. -/
theorem exists_error_le {A C K η : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ ρ, 0 < ρ → Λ ≤ Real.log (1 / ρ) →
      ρ ^ 8 * A + (C / Real.log (1 / ρ) * (K + 10 * √(Real.log (1 / ρ))) + ρ ^ 4) ≤ η := by
  set M := A + (C * (K + 10) + 1) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨max 1 ((M / η) ^ 2), le_max_left _ _, fun ρ hρ hl => ?_⟩
  have hl1 : 1 ≤ Real.log (1 / ρ) := (le_max_left _ _).trans hl
  have hl2 : (M / η) ^ 2 ≤ Real.log (1 / ρ) := (le_max_right _ _).trans hl
  have h1 := mul_log_le_one hρ
  set l := Real.log (1 / ρ) with hldef
  have hl0 : 0 < l := by linarith
  set q := √l with hq
  have hq2 : q * q = l := Real.mul_self_sqrt hl0.le
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hl1
  have hq0 : 0 < q := by linarith
  have h2 : ρ ≤ 1 / q := by
    rw [le_div_iff₀ hq0]
    calc ρ * q ≤ ρ * l := by gcongr; nlinarith
      _ ≤ 1 := h1
  have hρ1 : ρ ≤ 1 := h2.trans ((div_le_one hq0).2 hq1)
  have h3 : ρ ^ 8 ≤ 1 / q := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans h2
  have h4 : ρ ^ 4 ≤ 1 / q := (pow_le_of_le_one hρ.le hρ1 (by norm_num)).trans h2
  have h5 : C / l * (K + 10 * q) ≤ C * (K + 10) * (1 / q) := by
    rw [← hq2]
    calc C / (q * q) * (K + 10 * q) ≤ C / (q * q) * (K * q + 10 * q) := by
          gcongr; nlinarith
      _ = _ := by field_simp
  have h6 : M / η ≤ q := Real.le_sqrt_of_sq_le hl2
  calc ρ ^ 8 * A + (C / l * (K + 10 * q) + ρ ^ 4)
      ≤ 1 / q * A + (C * (K + 10) * (1 / q) + 1 / q) := by gcongr
    _ = M / q := by rw [hM]; ring
    _ ≤ η := by rw [div_le_iff₀ hq0]; rw [div_le_iff₀ hη] at h6; linarith

end BoseGas2D.Gas.DefectBound
