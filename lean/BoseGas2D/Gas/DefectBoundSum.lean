-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The weighted sum of Gaussian factors over the grid times

For times up to `r²` the Gaussian factor is used, for longer times the harmonic sum.
-/

public section

namespace BoseGas2D.Gas.DefectBound

/-- The harmonic sum from `x` to `n`. -/
theorem sum_inv_le {x : ℝ} {n : ℕ} (hx : 0 < x) (hxn : x ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (if x < k then (k : ℝ)⁻¹ else 0) ≤ 1 + Real.log (n / x) := by
  have hn : (0 : ℝ) < n := hx.trans_le hxn
  have hM : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hxn
  have h1 : ∀ m : ℕ, ((harmonic m : ℚ) : ℝ) = ∑ k ∈ Finset.range (m + 1), (k : ℝ)⁻¹ := by
    intro m
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp
  have h2 : ∑ k ∈ Finset.range (n + 1), (if x < k then (k : ℝ)⁻¹ else 0) +
      ∑ k ∈ Finset.range (⌊x⌋₊ + 1), (k : ℝ)⁻¹ = ∑ k ∈ Finset.range (n + 1), (k : ℝ)⁻¹ := by
    have h3 : ∑ k ∈ Finset.range (⌊x⌋₊ + 1), (k : ℝ)⁻¹ =
        ∑ k ∈ Finset.range (n + 1), (if x < k then 0 else (k : ℝ)⁻¹) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : (k : ℝ) ≤ x :=
          (Nat.le_floor_iff hx.le).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        rw [if_neg (not_lt.2 hk')]
      · intro k _ hk
        have hk' : x < k := by
          by_contra hcon
          exact hk (Finset.mem_range.2 (Nat.lt_succ_iff.2 (Nat.le_floor (not_lt.1 hcon))))
        rw [if_pos hk']
    rw [h3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have h4 := harmonic_le_one_add_log n
  have h5 := log_le_harmonic_floor x hx.le
  rw [h1] at h4 h5
  rw [Real.log_div hn.ne' hx.ne']
  linarith

/-- The number of grid times up to `x`. -/
theorem sum_const_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if 1 ≤ k ∧ (k : ℝ) ≤ x then c else 0) ≤ x * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have h1 : (Finset.range (n + 1)).filter (fun k : ℕ => 1 ≤ k ∧ (k : ℝ) ≤ x) ⊆
      Finset.Icc 1 ⌊x⌋₊ := by
    intro k hk
    obtain ⟨_, hk1, hk2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_Icc.2 ⟨hk1, Nat.le_floor hk2⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le hx)

/-- One term of the sum. -/
theorem term_le {E r h T : ℝ} {k : ℕ} (hE : 0 < E) (hr : 0 < r) (hh : 0 < h) (hk : 1 ≤ k)
    (hT : k * h ≤ r ^ 2 → r / 2 ≤ T) :
    (k : ℝ)⁻¹ * Real.exp (-T ^ 2 / (E * (k * h))) ≤
      (if 1 ≤ k ∧ (k : ℝ) ≤ r ^ 2 / h then 4 * E * h / r ^ 2 else 0) +
        if r ^ 2 / h < k then (k : ℝ)⁻¹ else 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hkr : (k : ℝ) ≤ r ^ 2 / h
  · rw [if_pos ⟨hk, hkr⟩, if_neg (not_lt.2 hkr), add_zero]
    have h1 := hT ((le_div_iff₀ hh).1 hkr)
    have h2 : (r / 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    set y := r ^ 2 / (4 * E * (k * h)) with hy
    have hy0 : 0 < y := by positivity
    have h3 : Real.exp (-T ^ 2 / (E * (k * h))) ≤ y⁻¹ := by
      have h4 : -T ^ 2 / (E * (k * h)) ≤ -y := by
        rw [neg_div, neg_le_neg_iff]
        calc y = (r / 2) ^ 2 / (E * (k * h)) := by rw [hy]; field_simp; norm_num
          _ ≤ _ := by gcongr
      calc Real.exp (-T ^ 2 / (E * (k * h))) ≤ Real.exp (-y) := Real.exp_le_exp.2 h4
        _ = (Real.exp y)⁻¹ := Real.exp_neg y
        _ ≤ y⁻¹ := inv_anti₀ hy0 (by linarith [Real.add_one_le_exp y])
    calc (k : ℝ)⁻¹ * Real.exp (-T ^ 2 / (E * (k * h))) ≤ (k : ℝ)⁻¹ * y⁻¹ := by gcongr
      _ = _ := by rw [hy]; field_simp
  · rw [if_neg fun hcon => hkr hcon.2, if_pos (not_le.1 hkr), zero_add]
    have h1 : Real.exp (-T ^ 2 / (E * (k * h))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
    exact mul_le_of_le_one_right (by positivity) h1

/-- **The sum over the grid times.** -/
theorem sum_exp_le {E r h : ℝ} (hE : 0 < E) (hr : 0 < r) (hh : 0 < h) (n : ℕ)
    (hrn : r ^ 2 ≤ n * h) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ k, P k → 1 ≤ k) (T : ℕ → ℝ)
    (hT : ∀ k, P k → k * h ≤ r ^ 2 → r / 2 ≤ T k) :
    ∑ k ∈ Finset.range (n + 1),
        (if P k then (k : ℝ)⁻¹ * Real.exp (-T k ^ 2 / (E * (k * h))) else 0) ≤
      4 * E + 1 + Real.log (n * h / r ^ 2) := by
  have hx : 0 < r ^ 2 / h := by positivity
  have h1 : ∀ k ∈ Finset.range (n + 1),
      (if P k then (k : ℝ)⁻¹ * Real.exp (-T k ^ 2 / (E * (k * h))) else 0) ≤
        (if 1 ≤ k ∧ (k : ℝ) ≤ r ^ 2 / h then 4 * E * h / r ^ 2 else 0) +
          if r ^ 2 / h < k then (k : ℝ)⁻¹ else 0 := by
    intro k _
    by_cases hk : P k
    · rw [if_pos hk]
      exact term_le hE hr hh (hP k hk) (hT k hk)
    · rw [if_neg hk]
      refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib]
  have h2 := sum_const_le (x := r ^ 2 / h) (c := 4 * E * h / r ^ 2) hx.le (by positivity) n
  have h3 := sum_inv_le (n := n) hx ((div_le_iff₀ hh).2 hrn)
  have h4 : r ^ 2 / h * (4 * E * h / r ^ 2) = 4 * E := by field_simp
  have h5 : (n : ℝ) / (r ^ 2 / h) = n * h / r ^ 2 := by field_simp
  rw [h4] at h2
  rw [h5] at h3
  linarith

end BoseGas2D.Gas.DefectBound
