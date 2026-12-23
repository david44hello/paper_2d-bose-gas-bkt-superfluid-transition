-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs

/-!
# The scales in the proof of Lemma 7.4

Elementary inequalities between the density, the side of the boxes and the length of the arms.
-/

public section

open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.Environment

/-- The length parameter `D` of long arms. -/
theorem exists_long_constant {κ κ₁ C₁ C g₀ a₀ : ℝ} (hκ : 0 < κ) (hκ₁ : 0 < κ₁) (ha₀ : 0 < a₀) :
    ∃ D : ℝ, 0 < D ∧ g₀ ≤ κ₁ * D ^ 2 - C₁ ∧ 1 ≤ κ * (κ₁ * D ^ 2 - C₁) ∧
      C * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) ≤ a₀ / 2 := by
  have h1 : Tendsto (fun D : ℝ => κ₁ * D ^ 2 - C₁) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hκ₁)
  have h2 : Tendsto (fun D : ℝ => κ * (κ₁ * D ^ 2 - C₁)) atTop atTop := h1.const_mul_atTop hκ
  have h3 : Tendsto (fun D : ℝ => C * Real.exp (-(κ * (κ₁ * D ^ 2 - C₁)))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul C
  obtain ⟨D, h4, h5, h6, h7⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((h1.eventually_ge_atTop g₀).and
    ((h2.eventually_ge_atTop 1).and (h3.eventually_le_const (half_pos ha₀))))).exists
  exact ⟨D, h4, h5, h6, by rwa [neg_mul]⟩

/-- All conditions on the logarithm of the density. -/
theorem exists_log_large {a₀ q' g₀ lam κ K C B : ℝ} (ha₀ : 0 < a₀) (hq' : 0 < q') (hκ : 0 < κ)
    (hK : 0 < K) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → Real.exp 8 ≤ Real.log (1 / ρ) ∧
      2 * Real.exp (-(a₀ / 2 * Real.log (1 / ρ))) ≤ q' ∧ g₀ ≤ 8 * Real.log (1 / ρ) ∧
      lam ≤ κ * (8 * Real.log (1 / ρ)) ∧
      C * (4 * K * Real.log (1 / ρ)) * Real.exp (-κ * (8 * Real.log (1 / ρ))) ≤ 1 ∧
      B ≤ K * Real.log (1 / ρ) := by
  have h2 : Tendsto (fun l : ℝ => 2 * Real.exp (-(a₀ / 2 * l))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (half_pos ha₀))).const_mul 2
  have h3 : Tendsto (fun l : ℝ => 8 * l) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  have h4 : Tendsto (fun l : ℝ => κ * (8 * l)) atTop atTop := h3.const_mul_atTop hκ
  have h5 : Tendsto (fun l : ℝ => C * (4 * K * l) * Real.exp (-κ * (8 * l))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (8 * κ) (by positivity)).const_mul
      (C * (4 * K))
    rw [mul_zero] at h
    refine h.congr fun l => ?_
    rw [Real.rpow_one, show -(8 * κ) * l = -κ * (8 * l) by ring]
    ring
  have h6 : Tendsto (fun l : ℝ => K * l) atTop atTop := tendsto_id.const_mul_atTop hK
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (Real.exp 8)).and
    ((h2.eventually_le_const hq').and ((h3.eventually_ge_atTop g₀).and
      ((h4.eventually_ge_atTop lam).and ((h5.eventually_le_const one_pos).and
        (h6.eventually_ge_atTop B))))))
  refine ⟨Real.exp (-l₀), Real.exp_pos _, fun ρ hρ hρ' => hl₀ _ ?_⟩
  rw [one_div, Real.log_inv]
  have h7 := (Real.log_lt_iff_lt_exp hρ).2 hρ'
  linarith

section Scale

variable {ρ L K B δ : ℝ} {k : ℕ}

theorem mul_log_le (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) :
    K * Real.log (1 / ρ) ≤ ρ * (L / k) ^ 2 := by
  have h := hs.side_lower
  unfold energyScale at h
  rw [mul_div_assoc', le_div_iff₀ hl] at h
  linarith

theorem le_mul_log (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) :
    ρ * (L / k) ^ 2 ≤ 4 * K * Real.log (1 / ρ) := by
  have h := hs.side_upper
  unfold energyScale at h
  rw [mul_div_assoc', div_le_iff₀ hl] at h
  linarith

theorem time_mul_energy_le (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) (hB : 0 < B) (hKB : 8 * K ≤ B)
    (hs : IsScale ρ L K B k δ) : δ * energyScale ρ ≤ 1 := by
  have hu : 0 < energyScale ρ := div_pos hρ hl
  calc δ * energyScale ρ ≤ 2 * (L / k) ^ 2 / B * energyScale ρ := by
        gcongr
        exact hs.time_upper
    _ = 2 * ((L / k) ^ 2 * energyScale ρ) / B := by ring
    _ ≤ 2 * (4 * K) / B := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.side_upper zero_le_two) hB.le
    _ ≤ 1 := by
        rw [div_le_one hB]
        linarith

theorem inv_density_le_time (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) (hB : 0 < B)
    (hKB : B ≤ K * Real.log (1 / ρ)) (hs : IsScale ρ L K B k δ) : ρ⁻¹ ≤ δ := by
  refine le_trans ?_ hs.time_lower
  rw [inv_le_iff_one_le_mul₀ hρ, div_mul_eq_mul_div, one_le_div hB]
  have := mul_log_le hρ hl hs
  linarith

theorem time_le_inv_density_sq (hρ : 0 < ρ) (hl : 0 < Real.log (1 / ρ)) (hB : 0 < B) (hKB : 8 * K ≤ B)
    (hs : IsScale ρ L K B k δ) : δ ≤ ρ⁻¹ ^ 2 := by
  have h1 := time_mul_energy_le hρ hl hB hKB hs
  unfold energyScale at h1
  rw [mul_div_assoc', div_le_iff₀ hl, one_mul] at h1
  have h2 : Real.log (1 / ρ) ≤ ρ⁻¹ := by
    rw [one_div]
    exact Real.log_le_self (inv_pos.2 hρ).le
  have h3 : δ ≤ ρ⁻¹ * ρ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hρ]
    exact h1.trans h2
  rwa [pow_two]

/-- For large tori there are many boxes. -/
theorem le_card_side (hu : 0 < energyScale ρ) (hK : 0 < K) (hL : 1 + 4 * K * 1000 ^ 2 / energyScale ρ ≤ L)
    (hs : IsScale ρ L K B k δ) : 1000 ≤ k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast hs.pos
  have h0 : 0 < 4 * K * 1000 ^ 2 / energyScale ρ := by positivity
  have hL1 : 1 ≤ L := by linarith
  have h1 : 4 * K * 1000 ^ 2 ≤ L ^ 2 * energyScale ρ := by
    rw [← div_le_iff₀ hu]
    nlinarith
  have h2 := hs.side_upper
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  have h3 : 4 * K * 1000 ^ 2 ≤ 4 * K * (k : ℝ) ^ 2 := h1.trans h2
  have h4 : (1000 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (1000 : ℝ) ≤ k := le_of_sq_le_sq h4 hk.le
  exact_mod_cast h5

end Scale

/-- A time of the order `1/u` in the dyadic scale. -/
theorem exists_long_time {ρ T : ℝ} (hρ : 0 < ρ) (hT : IsLow ρ T) (hl : Real.exp 8 ≤ Real.log (1 / ρ))
    {q₀ : ℕ} (hδ : 1 / T / 2 ^ q₀ * energyScale ρ ≤ 1) :
    ∃ q' : ℕ, 3 ≤ q' ∧ q' ≤ q₀ ∧ 1 ≤ 1 / T / 2 ^ q' * energyScale ρ ∧
      1 / T / 2 ^ q' * energyScale ρ ≤ 2 := by
  have hl0 : 0 < Real.log (1 / ρ) := (Real.exp_pos 8).trans_le hl
  have hll : 8 ≤ Real.log (Real.log (1 / ρ)) := (Real.le_log_iff_exp_le hl0).2 hl
  have hT0 := hT.1
  have hx : 8 ≤ 1 / T * energyScale ρ := by
    have h1 := hT.2
    rw [le_div_iff₀ (by positivity)] at h1
    unfold energyScale
    rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
    have h2 : 0 ≤ T * Real.log (1 / ρ) := by positivity
    nlinarith
  obtain ⟨q', h1, h2⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1 / T * energyScale ρ) one_lt_two
  have h2q : ∀ q : ℕ, 1 / T / 2 ^ q * energyScale ρ = 1 / T * energyScale ρ / 2 ^ q := fun q => by ring
  rw [h2q, div_le_one (by positivity)] at hδ
  refine ⟨q', ?_, ?_, ?_, ?_⟩
  · have h3 : (2 : ℝ) ^ 3 < 2 ^ (q' + 1) := by
      refine lt_of_le_of_lt ?_ h2
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 h3
    omega
  · exact (pow_le_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (h1.trans hδ)
  · rw [h2q, one_le_div (by positivity)]
    exact h1
  · rw [h2q, div_le_iff₀ (by positivity)]
    rw [pow_succ] at h2
    linarith

theorem mul_time_le {ρ L K B δ κ y : ℝ} {k : ℕ} (hκ : 0 < κ) (hB : 0 < B) (hs : IsScale ρ L K B k δ)
    (hy : 0 ≤ y) (hyB : 2 * y / κ ≤ B) : y * δ ≤ κ * (L / k) ^ 2 := by
  rw [div_le_iff₀ hκ] at hyB
  calc y * δ ≤ y * (2 * (L / k) ^ 2 / B) := mul_le_mul_of_nonneg_left hs.time_upper hy
    _ = 2 * y * (L / k) ^ 2 / B := by ring
    _ ≤ B * κ * (L / k) ^ 2 / B := by gcongr
    _ = κ * (L / k) ^ 2 := by field_simp

/-- The bound for the long visitors. -/
theorem long_number {a₀ μ l C E q' : ℝ} (ha₀ : 0 < a₀) (hμ : 0 ≤ μ) (hl : l ≤ μ) (hC : C * E ≤ a₀ / 2)
    (hq' : 2 * Real.exp (-(a₀ / 2 * l)) ≤ q') :
    2 * Real.exp (-(1 * (a₀ * μ)) + C * μ * E) ≤ q' := by
  refine le_trans ?_ hq'
  have h1 := mul_le_mul_of_nonneg_left hC hμ
  have h2 := mul_le_mul_of_nonneg_left hl (half_pos ha₀).le
  gcongr
  linarith

/-- The parameter of the irregular visits. -/
theorem exists_visit_parameter {q' : ℝ} (hq' : 0 < q') (hq'1 : q' ≤ 1) :
    ∃ lam : ℝ, 0 ≤ lam ∧ 2 * Real.exp (-lam + 1) = q' := by
  refine ⟨1 + Real.log (2 / q'), ?_, ?_⟩
  · have : 0 ≤ Real.log (2 / q') := Real.log_nonneg ((one_le_div hq').2 (by linarith))
    linarith
  · rw [show -(1 + Real.log (2 / q')) + 1 = -Real.log (2 / q') by ring, Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp

/-- The bound for the irregular visitors. -/
theorem irregular_number {lam μ M C E q' : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hμ : μ ≤ M)
    (h : C * M * E ≤ 1) (hq' : 2 * Real.exp (-lam + 1) = q') :
    2 * Real.exp (-(lam * 1) + C * μ * E) ≤ q' := by
  rw [← hq', mul_one]
  have h1 : C * μ * E ≤ C * M * E := by gcongr
  gcongr
  exact h1.trans h

/-- The steps of the time grid. -/
theorem steps_mul {T : ℝ} {p q₀ j' : ℕ} (hqp : q₀ ≤ p) (hj' : j' + 1 = 2 ^ (p - q₀)) :
    ((j' + 1 : ℕ) : ℝ) * (1 / T / 2 ^ p) = 1 / T / 2 ^ q₀ := by
  have h2 : (2 : ℝ) ^ p = 2 ^ q₀ * 2 ^ (p - q₀) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
  rw [hj', h2]
  push_cast
  field_simp

theorem step_le_one {T : ℝ} {p p₀ : ℕ} (hp₀ : 1 / T < 2 ^ p₀) (hp : p₀ ≤ p) : 1 / T / 2 ^ p ≤ 1 := by
  rw [div_le_one (by positivity)]
  exact hp₀.le.trans (pow_le_pow_right₀ one_le_two hp)

end BoseGas2D.Gas.Environment
