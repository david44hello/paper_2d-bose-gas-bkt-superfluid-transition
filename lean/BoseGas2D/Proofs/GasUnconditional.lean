-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Helper: `log u * u^(-η) ≤ 1 / η` for `u ≥ 1` and `η > 0`. -/
lemma log_mul_rpow_neg_le {u η : ℝ} (hu : 1 ≤ u) (hη : 0 < η) :
    Real.log u * u ^ (-η) ≤ 1 / η := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hpow_pos : 0 < u ^ η := Real.rpow_pos_of_pos hu_pos η
  have hlog : Real.log (u ^ η) ≤ u ^ η := by
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    linarith
  rw [Real.log_rpow hu_pos] at hlog
  have hmul : η * Real.log u * u ^ (-η) ≤ 1 := by
    calc
      η * Real.log u * u ^ (-η) ≤ u ^ η * u ^ (-η) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (η + (-η)) := (Real.rpow_add hu_pos η (-η)).symm
      _ = 1 := by simp
  have h2 : η * (Real.log u * u ^ (-η)) ≤ 1 := by linarith
  exact (le_div_iff₀' hη).mpr h2

/-- Proof of `BoseGas2D.canonical_renewal_decay` (Section 9.3, uniform constants). -/
theorem canonical_renewal_decay_proof (K_star : ℕ) (hK : 1 ≤ K_star) (δ a₁_min : ℝ)
    (hδ : 0 < δ) (ha1 : 0 < a₁_min) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (a Z : ℕ → ℝ),
        a₁_min ≤ a 1 →
        (∀ k, 0 ≤ a k) →
        1 + δ ≤ ∑ k ∈ Finset.Icc 1 K_star, a k →
        (∀ j ≤ N, 0 < Z j) →
        (∀ j, 1 ≤ j → j ≤ N →
          ∑ k ∈ Finset.Icc 1 (min j K_star), a k * Z (j - k) ≤ Z j) →
        ∀ j₀ i : ℕ, j₀ + i ≤ N →
          Z j₀ / Z (j₀ + i) ≤ C * Real.exp (-c * (i : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K_star : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hK)
  let c : ℝ := Real.log (1 + δ) / (K_star : ℝ)
  have hc_pos : 0 < c := div_pos (Real.log_pos (by linarith)) hK_pos
  let M_step : ℝ := max 1 (Real.exp c / a₁_min)
  have hM_ge_one : 1 ≤ M_step := le_max_left _ _
  have hM_pos : 0 < M_step := lt_of_lt_of_le zero_lt_one hM_ge_one
  let C : ℝ := M_step ^ (K_star - 1)
  have hC_pos : 0 < C := pow_pos hM_pos _
  refine ⟨C, hC_pos, c, hc_pos, ?_⟩
  intro N a Z ha1_le ha_nonneg hsum hZ_pos hrenew j₀
  have hstep1 : ∀ r : ℕ, j₀ + r ≤ N → Z j₀ * a₁_min ^ r ≤ Z (j₀ + r) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have hr' : j₀ + r ≤ N := by omega
      have hih := ih hr'
      have hj1 : 1 ≤ j₀ + r + 1 := by omega
      have hmin : 1 ∈ Finset.Icc 1 (min (j₀ + r + 1) K_star) := by
        simp only [Finset.mem_Icc]
        exact ⟨le_rfl, le_min hj1 hK⟩
      have hterm : a 1 * Z (j₀ + r + 1 - 1) ≤
          ∑ k ∈ Finset.Icc 1 (min (j₀ + r + 1) K_star), a k * Z (j₀ + r + 1 - k) := by
        refine Finset.single_le_sum (f := fun k => a k * Z (j₀ + r + 1 - k)) ?_ hmin
        intro k hk
        have hkle : j₀ + r + 1 - k ≤ N := by omega
        exact mul_nonneg (ha_nonneg k) (hZ_pos _ hkle).le
      have hren := hrenew (j₀ + r + 1) hj1 hr
      have hsub : j₀ + r + 1 - 1 = j₀ + r := by omega
      rw [hsub] at hterm
      have hmul : a₁_min * (Z j₀ * a₁_min ^ r) ≤ a 1 * Z (j₀ + r) := by
        exact mul_le_mul ha1_le hih (mul_nonneg (hZ_pos j₀ (by omega)).le (pow_nonneg ha1.le _))
          (le_trans ha1.le ha1_le)
      calc
        Z j₀ * a₁_min ^ (r + 1) = a₁_min * (Z j₀ * a₁_min ^ r) := by ring
        _ ≤ a 1 * Z (j₀ + r) := hmul
        _ ≤ Z (j₀ + r + 1) := le_trans hterm hren
  have hind : ∀ i : ℕ, j₀ + i ≤ N → Z j₀ / C ≤ Z (j₀ + i) * Real.exp (-c * (i : ℝ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hiN
      by_cases hiK : i < K_star
      · have hbase := hstep1 i hiN
        have hstep_le : Real.exp c / a₁_min ≤ M_step := le_max_right _ _
        have hexp_pos : 0 < Real.exp c := Real.exp_pos c
        have hinv : (1 : ℝ) / M_step ≤ a₁_min * Real.exp (-c) := by
          have h1 : Real.exp c ≤ M_step * a₁_min := (div_le_iff₀ ha1).mp hstep_le
          have h2 : 1 ≤ M_step * (a₁_min * Real.exp (-c)) := by
            calc
              1 = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add]; simp
              _ ≤ (M_step * a₁_min) * Real.exp (-c) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
              _ = M_step * (a₁_min * Real.exp (-c)) := by ring
          exact (div_le_iff₀' hM_pos).mpr (by linarith)
        have hpow_i : (1 / M_step) ^ i ≤ (a₁_min * Real.exp (-c)) ^ i :=
          pow_le_pow_left₀ (by positivity) hinv i
        have hpow_mono : M_step ^ i ≤ M_step ^ (K_star - 1) :=
          pow_le_pow_right₀ hM_ge_one (by omega)
        have hZ0_pos : 0 < Z j₀ := hZ_pos j₀ (by omega)
        have hexp_eq : Real.exp (-c * (i : ℝ)) = (Real.exp (-c)) ^ i := by
          rw [← Real.exp_nat_mul]
          congr 1; ring
        rw [hexp_eq]
        calc
          Z j₀ / C = Z j₀ / M_step ^ (K_star - 1) := rfl
          _ ≤ Z j₀ / M_step ^ i :=
            div_le_div_of_nonneg_left hZ0_pos.le (pow_pos hM_pos i) hpow_mono
          _ = Z j₀ * (1 / M_step) ^ i := by rw [one_div, inv_pow, div_eq_mul_inv]
          _ ≤ Z j₀ * (a₁_min * Real.exp (-c)) ^ i :=
            mul_le_mul_of_nonneg_left hpow_i hZ0_pos.le
          _ = (Z j₀ * a₁_min ^ i) * (Real.exp (-c)) ^ i := by rw [mul_pow]; ring
          _ ≤ Z (j₀ + i) * (Real.exp (-c)) ^ i :=
            mul_le_mul_of_nonneg_right hbase (pow_nonneg (Real.exp_pos _).le i)
      · have hKi : K_star ≤ i := not_lt.mp hiK
        have hj1 : 1 ≤ j₀ + i := by omega
        have hmin_eq : min (j₀ + i) K_star = K_star := min_eq_right (by omega)
        have hren := hrenew (j₀ + i) hj1 hiN
        rw [hmin_eq] at hren
        have hexp_K : Real.exp (-c * (K_star : ℝ)) = (1 + δ)⁻¹ := by
          have hmul : -c * (K_star : ℝ) = -Real.log (1 + δ) := by
            dsimp only [c]
            field_simp [ne_of_gt hK_pos]
          rw [hmul, Real.exp_neg, Real.exp_log (by linarith)]
        have hsum_le :
            (∑ k ∈ Finset.Icc 1 K_star, a k) * (1 + δ)⁻¹ * (Z j₀ / C) ≤
              (∑ k ∈ Finset.Icc 1 K_star, a k * Z (j₀ + i - k)) * Real.exp (-c * (i : ℝ)) := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_le_sum ?_
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : i - k < i := by omega
          have hk_N : j₀ + (i - k) ≤ N := by omega
          have hih := ih (i - k) hk_lt hk_N
          have hsub_eq : j₀ + i - k = j₀ + (i - k) := by omega
          rw [hsub_eq]
          have hcast : ((i - k : ℕ) : ℝ) = (i : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          have hexp_split : Real.exp (-c * (i : ℝ)) =
              Real.exp (-c * (k : ℝ)) * Real.exp (-c * ((i - k : ℕ) : ℝ)) := by
            rw [← Real.exp_add, hcast]
            congr 1; ring
          have hexp_k : (1 + δ)⁻¹ ≤ Real.exp (-c * (k : ℝ)) := by
            rw [← hexp_K]
            apply Real.exp_le_exp.mpr
            have hkle : (k : ℝ) ≤ (K_star : ℝ) := Nat.cast_le.mpr hk.2
            nlinarith
          have hZ0_nonneg : 0 ≤ Z j₀ / C := div_nonneg (hZ_pos j₀ (by omega)).le hC_pos.le
          calc
            a k * (1 + δ)⁻¹ * (Z j₀ / C)
                ≤ a k * Real.exp (-c * (k : ℝ)) * (Z j₀ / C) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_k (ha_nonneg k)) hZ0_nonneg
            _ ≤ a k * Real.exp (-c * (k : ℝ)) *
                  (Z (j₀ + (i - k)) * Real.exp (-c * ((i - k : ℕ) : ℝ))) := by
                  exact mul_le_mul_of_nonneg_left hih
                    (mul_nonneg (ha_nonneg k) (Real.exp_pos _).le)
            _ = a k * Z (j₀ + (i - k)) * Real.exp (-c * (i : ℝ)) := by
                  rw [hexp_split]; ring
        have hfactor : 1 ≤ (∑ k ∈ Finset.Icc 1 K_star, a k) * (1 + δ)⁻¹ := by
          have h1 : (1 + δ) * (1 + δ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
          calc
            1 = (1 + δ) * (1 + δ)⁻¹ := h1.symm
            _ ≤ (∑ k ∈ Finset.Icc 1 K_star, a k) * (1 + δ)⁻¹ :=
              mul_le_mul_of_nonneg_right hsum (inv_nonneg.mpr (by linarith))
        have hZ0_nonneg : 0 ≤ Z j₀ / C := div_nonneg (hZ_pos j₀ (by omega)).le hC_pos.le
        calc
          Z j₀ / C = 1 * (Z j₀ / C) := (one_mul _).symm
          _ ≤ (∑ k ∈ Finset.Icc 1 K_star, a k) * (1 + δ)⁻¹ * (Z j₀ / C) :=
            mul_le_mul_of_nonneg_right hfactor hZ0_nonneg
          _ ≤ (∑ k ∈ Finset.Icc 1 K_star, a k * Z (j₀ + i - k)) * Real.exp (-c * (i : ℝ)) :=
            hsum_le
          _ ≤ Z (j₀ + i) * Real.exp (-c * (i : ℝ)) :=
            mul_le_mul_of_nonneg_right hren (Real.exp_pos _).le
  intro i hiN
  have h1 := hind i hiN
  have hZi : 0 < Z (j₀ + i) := hZ_pos (j₀ + i) hiN
  rw [div_le_iff₀ hZi]
  have h2 : Z j₀ ≤ C * (Z (j₀ + i) * Real.exp (-c * (i : ℝ))) := (div_le_iff₀' hC_pos).mp h1
  linarith

/-- Proof of `BoseGas2D.gaussian_chain_exponential_decay` (Section 9.4). -/
theorem gaussian_chain_exponential_decay_proof (μ β x : ℝ) (hμ : 0 < μ) (hβ : 0 < β) (_hx : 0 ≤ x)
    (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-μ * (k : ℝ)) * Real.exp (-x ^ 2 / (4 * (k : ℝ) * β)) ≤
      (1 / (1 - Real.exp (-μ / 2))) * Real.exp (-x * Real.sqrt (μ / (2 * β))) := by
  let r : ℝ := Real.exp (-μ / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      Real.exp (-μ * (k : ℝ)) * Real.exp (-x ^ 2 / (4 * (k : ℝ) * β)) ≤
        r ^ k * Real.exp (-x * Real.sqrt (μ / (2 * β))) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk.1)
    have hA_pos : 0 < μ * (k : ℝ) / 2 := by positivity
    have hB_pos : 0 < 4 * (k : ℝ) * β := by positivity
    have hamgm : x * Real.sqrt (μ / (2 * β)) ≤ μ * (k : ℝ) / 2 + x ^ 2 / (4 * (k : ℝ) * β) := by
      have hsq : 0 ≤ (Real.sqrt (μ * (k : ℝ) / 2) - x / Real.sqrt (4 * (k : ℝ) * β)) ^ 2 :=
        sq_nonneg _
      have h1 : Real.sqrt (μ * (k : ℝ) / 2) ^ 2 = μ * (k : ℝ) / 2 := Real.sq_sqrt hA_pos.le
      have h2 : (x / Real.sqrt (4 * (k : ℝ) * β)) ^ 2 = x ^ 2 / (4 * (k : ℝ) * β) := by
        rw [div_pow, Real.sq_sqrt hB_pos.le]
      have hcross : 2 * Real.sqrt (μ * (k : ℝ) / 2) * (x / Real.sqrt (4 * (k : ℝ) * β)) =
          x * Real.sqrt (μ / (2 * β)) := by
        have hrad : Real.sqrt (μ * (k : ℝ) / 2) / Real.sqrt (4 * (k : ℝ) * β) =
            Real.sqrt (μ / (2 * β)) / 2 := by
          rw [← Real.sqrt_div hA_pos.le]
          have hdiv : (μ * (k : ℝ) / 2) / (4 * (k : ℝ) * β) = (μ / (2 * β)) / 4 := by
            field_simp [ne_of_gt hk_pos, ne_of_gt hβ]
          rw [hdiv, Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        calc
          2 * Real.sqrt (μ * (k : ℝ) / 2) * (x / Real.sqrt (4 * (k : ℝ) * β))
              = 2 * x * (Real.sqrt (μ * (k : ℝ) / 2) / Real.sqrt (4 * (k : ℝ) * β)) := by ring
          _ = 2 * x * (Real.sqrt (μ / (2 * β)) / 2) := by rw [hrad]
          _ = x * Real.sqrt (μ / (2 * β)) := by ring
      nlinarith
    have hrpow : r ^ k = Real.exp (-μ / 2 * (k : ℝ)) := by
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hrpow, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hrew : -μ * (k : ℝ) + -x ^ 2 / (4 * (k : ℝ) * β) =
        -μ / 2 * (k : ℝ) + -(μ * (k : ℝ) / 2 + x ^ 2 / (4 * (k : ℝ) * β)) := by ring
    rw [hrew]
    linarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ 1 / (1 - r) := by
    have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
      intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    have h1 : ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ ∑ k ∈ Finset.range (N + 1), r ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => pow_nonneg hr_pos.le k)
    have h2 : ∑ k ∈ Finset.range (N + 1), r ^ k = (1 - r ^ (N + 1)) / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr_lt_one)]
      have hne : r - 1 ≠ 0 := ne_of_lt (by linarith)
      have hne' : 1 - r ≠ 0 := ne_of_gt (by linarith)
      field_simp [hne, hne']
      ring
    have h3 : (1 - r ^ (N + 1)) / (1 - r) ≤ 1 / (1 - r) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have : 0 ≤ r ^ (N + 1) := pow_nonneg hr_pos.le _
      linarith
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  calc
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-μ * (k : ℝ)) * Real.exp (-x ^ 2 / (4 * (k : ℝ) * β))
        ≤ ∑ k ∈ Finset.Icc 1 N, r ^ k * Real.exp (-x * Real.sqrt (μ / (2 * β))) :=
          Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Icc 1 N, r ^ k) * Real.exp (-x * Real.sqrt (μ / (2 * β))) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / (1 - r)) * Real.exp (-x * Real.sqrt (μ / (2 * β))) :=
          mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le

/-- Proof of `BoseGas2D.cell_avg_to_pointwise_power` (Section 9.2). -/
theorem cell_avg_to_pointwise_power_proof (A lam_max C_lip C_sec C_bd K₀ : ℝ)
    (hA : 0 < A) (hlam_pos : 0 < lam_max) (hlam_le : lam_max ≤ 1)
    (hClip : 0 < C_lip) (hCsec : 0 < C_sec) (_hCbd : 0 < C_bd) (hK₀ : 0 < K₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ ν : ℝ, 0 < ν ∧ ∀ (d γ : ℝ), 0 ≤ d → 0 ≤ γ → γ ≤ C_bd →
      (∀ lam : ℝ, 0 < lam → lam ≤ lam_max →
        γ ^ 3 ≤ C_lip * (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-lam + A * lam ^ 2)
          + C_sec * (1 + d) ^ (-(K₀ / 2))) →
      γ ≤ C' * (1 + d) ^ (-ν) := by
  let lam : ℝ := min lam_max (1 / (2 * A))
  have hlam_gt : 0 < lam := lt_min hlam_pos (by positivity)
  have hlam_le_max : lam ≤ lam_max := min_le_left _ _
  have hlam_le_halfA : lam ≤ 1 / (2 * A) := min_le_right _ _
  have hquad : -lam + A * lam ^ 2 ≤ -(lam / 2) := by
    have h1 : A * lam ≤ 1 / 2 := by
      calc
        A * lam ≤ A * (1 / (2 * A)) := mul_le_mul_of_nonneg_left hlam_le_halfA hA.le
        _ = 1 / 2 := by field_simp [ne_of_gt hA]
    nlinarith
  let α : ℝ := min (lam / 4) (K₀ / 2)
  have hα_pos : 0 < α := lt_min (by linarith) (by linarith)
  have hα_le_lam4 : α ≤ lam / 4 := min_le_left _ _
  have hα_le_K0 : α ≤ K₀ / 2 := min_le_right _ _
  let M_cube : ℝ := C_lip * (1 + 4 * K₀ / lam) + C_sec
  have hM_pos : 0 < M_cube := by positivity
  let C' : ℝ := M_cube ^ ((1 : ℝ) / 3)
  let ν : ℝ := α / 3
  have hC'_pos : 0 < C' := Real.rpow_pos_of_pos hM_pos _
  have hν_pos : 0 < ν := by positivity
  refine ⟨C', hC'_pos, ν, hν_pos, ?_⟩
  intro d γ hd hγ_nonneg _ hconj
  have hu_ge : 1 ≤ 1 + d := by linarith
  have hu_pos : 0 < 1 + d := by linarith
  have hraw := hconj lam hlam_gt hlam_le_max
  have hlog_nonneg : 0 ≤ Real.log (1 + d) := Real.log_nonneg hu_ge
  have hpref_nonneg : 0 ≤ C_lip * (1 + K₀ * Real.log (1 + d)) := by positivity
  have hpow1 : (1 + d) ^ (-lam + A * lam ^ 2) ≤ (1 + d) ^ (-(lam / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hu_ge hquad
  have hsplit : (1 + d) ^ (-(lam / 2)) = (1 + d) ^ (-(lam / 4)) * (1 + d) ^ (-(lam / 4)) := by
    rw [← Real.rpow_add hu_pos]
    congr 1; ring
  have hlog_bound : (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 4)) ≤ 1 + 4 * K₀ / lam := by
    have hl := log_mul_rpow_neg_le hu_ge (show (0 : ℝ) < lam / 4 by linarith)
    have hpow_le_one : (1 + d) ^ (-(lam / 4)) ≤ 1 := by
      calc
        (1 + d) ^ (-(lam / 4)) ≤ (1 + d) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu_ge (by linarith)
        _ = 1 := Real.rpow_zero _
    have h1 : K₀ * (Real.log (1 + d) * (1 + d) ^ (-(lam / 4))) ≤ K₀ * (1 / (lam / 4)) :=
      mul_le_mul_of_nonneg_left hl hK₀.le
    have h2 : K₀ * (1 / (lam / 4)) = 4 * K₀ / lam := by
      field_simp [ne_of_gt hlam_gt]
    calc
      (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 4))
          = (1 + d) ^ (-(lam / 4)) + K₀ * (Real.log (1 + d) * (1 + d) ^ (-(lam / 4))) := by ring
      _ ≤ 1 + K₀ * (1 / (lam / 4)) := add_le_add hpow_le_one h1
      _ = 1 + 4 * K₀ / lam := by rw [h2]
  have hpow_lam_α : (1 + d) ^ (-(lam / 4)) ≤ (1 + d) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hu_ge (by linarith)
  have hpow_K0_α : (1 + d) ^ (-(K₀ / 2)) ≤ (1 + d) ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hu_ge (by linarith)
  have hcube : γ ^ 3 ≤ M_cube * (1 + d) ^ (-α) := by
    calc
      γ ^ 3 ≤ C_lip * (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-lam + A * lam ^ 2)
                + C_sec * (1 + d) ^ (-(K₀ / 2)) := hraw
      _ ≤ C_lip * (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 2))
            + C_sec * (1 + d) ^ (-α) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow1 hpref_nonneg)
            (mul_le_mul_of_nonneg_left hpow_K0_α hCsec.le)
      _ = C_lip * ((1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 4))) * (1 + d) ^ (-(lam / 4))
            + C_sec * (1 + d) ^ (-α) := by rw [hsplit]; ring
      _ ≤ C_lip * (1 + 4 * K₀ / lam) * (1 + d) ^ (-α) + C_sec * (1 + d) ^ (-α) := by
          refine add_le_add ?_ le_rfl
          have hstep1 : C_lip * ((1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 4))) ≤
              C_lip * (1 + 4 * K₀ / lam) :=
            mul_le_mul_of_nonneg_left hlog_bound hClip.le
          have hstep2 : 0 ≤ C_lip * (1 + 4 * K₀ / lam) := by positivity
          calc
            C_lip * ((1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-(lam / 4))) * (1 + d) ^ (-(lam / 4))
                ≤ C_lip * (1 + 4 * K₀ / lam) * (1 + d) ^ (-(lam / 4)) :=
                  mul_le_mul_of_nonneg_right hstep1 (Real.rpow_nonneg hu_pos.le _)
            _ ≤ C_lip * (1 + 4 * K₀ / lam) * (1 + d) ^ (-α) :=
                  mul_le_mul_of_nonneg_left hpow_lam_α hstep2
      _ = M_cube * (1 + d) ^ (-α) := by dsimp only [M_cube]; ring
  have hrhs_eq : (C' * (1 + d) ^ (-ν)) ^ 3 = M_cube * (1 + d) ^ (-α) := by
    rw [mul_pow]
    have hC3 : C' ^ 3 = M_cube := by
      dsimp only [C']
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      norm_num
    have hu3 : ((1 + d) ^ (-ν)) ^ 3 = (1 + d) ^ (-α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
      congr 1
      dsimp only [ν]
      ring
    rw [hC3, hu3]
  have h3le : γ ^ 3 ≤ (C' * (1 + d) ^ (-ν)) ^ 3 := by rw [hrhs_eq]; exact hcube
  have hrhs_nonneg : 0 ≤ C' * (1 + d) ^ (-ν) :=
    mul_nonneg hC'_pos.le (Real.rpow_nonneg hu_pos.le _)
  exact le_of_pow_le_pow_left₀ (by norm_num) hrhs_nonneg h3le

end BoseGas2D
