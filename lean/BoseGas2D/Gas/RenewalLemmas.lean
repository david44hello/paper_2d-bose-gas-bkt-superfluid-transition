-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Elementary lemmas for the renewal bound

* `RenewalData`: the hypotheses on the sequences `Z`, `Z0`, `q`, `t`, collected in one structure.
* `renewal_ratio`: a renewal inequality with total weight above one gives exponential growth.
* `free_le_two_pow`, `free_step`: upper bounds for the free partition functions.
-/

public section

open Finset

namespace BoseGas2D.Gas.Renewal

/-- The hypotheses of the renewal bound, with period `b` and area `V`. -/
structure RenewalData (c₁ C₁ b V : ℝ) (Z Z0 q t : ℕ → ℝ) : Prop where
  Z_zero : Z 0 = 1
  Z0_zero : Z0 0 = 1
  Z_nonneg : ∀ n, 0 ≤ Z n
  q_nonneg : ∀ n, 0 ≤ q n
  weight : ∀ k : ℕ, 1 ≤ k → V / (4 * Real.pi * (k * b)) ≤ t k ∧
    t k ≤ C₁ * (V / (k * b) + 1) ∧ t k ≤ t 1
  free : ∀ n : ℕ, n * Z0 n = ∑ k ∈ Icc 1 n, t k * Z0 (n - k)
  entropy : ∀ n, 0 < Z n → Real.exp (c₁ * V * Real.log (1 + b) / b * q n) * Z n ≤ C₁ ^ n * Z0 n
  renewal : ∀ n K : ℕ, K * b ≤ V → ∑ k ∈ Icc 1 (min n K), t k * Z (n - k) *
    (1 - k * q (n - k) - C₁ * k * Real.log k / Real.log (1 + b)) ≤ n * Z n

/-! ### The renewal inequality -/

/-- Iterating the one-step inequality. -/
theorem pow_mul_le_of_step {N : ℕ} {a : ℝ} {Z : ℕ → ℝ} (ha : 0 ≤ a)
    (hstep : ∀ n, 1 ≤ n → n ≤ N → a * Z (n - 1) ≤ Z n) (j i : ℕ) (hi : j + i ≤ N) :
    a ^ i * Z j ≤ Z (j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 := hstep (j + (i + 1)) (by omega) hi
    have h3 : j + (i + 1) - 1 = j + i := by omega
    rw [h3] at h2
    calc a ^ (i + 1) * Z j = a * (a ^ i * Z j) := by ring
      _ ≤ a * Z (j + i) := mul_le_mul_of_nonneg_left h1 ha
      _ ≤ _ := h2

/-- The lower bound for the growth of a sequence with a renewal inequality. -/
theorem renewal_growth {N K : ℕ} {c a : ℝ} {Z w : ℕ → ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hc : 0 ≤ c)
    (hZ : ∀ n, 0 ≤ Z n) (hw : ∀ k ∈ Icc 1 K, 0 ≤ w k)
    (hstep : ∀ n, 1 ≤ n → n ≤ N → a * Z (n - 1) ≤ Z n)
    (hren : ∀ n, 1 ≤ n → K ≤ n → n ≤ N → ∑ k ∈ Icc 1 K, w k * Z (n - k) ≤ Z n)
    (hsum : 1 ≤ ∑ k ∈ Icc 1 K, w k * Real.exp (-c * k)) (j i : ℕ) (hi : j + i ≤ N) :
    Real.exp (-c * K) * a ^ K * Real.exp (c * i) * Z j ≤ Z (j + i) := by
  have hK : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    subst this
    norm_num at hsum
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases lt_or_ge i K with hiK | hiK
    · refine le_trans ?_ (pow_mul_le_of_step ha0.le hstep j i hi)
      refine mul_le_mul_of_nonneg_right ?_ (hZ j)
      have h1 : a ^ K ≤ a ^ i := pow_le_pow_of_le_one ha0.le ha1 hiK.le
      have h2 : Real.exp (-c * K) * Real.exp (c * i) ≤ 1 := by
        rw [← Real.exp_add]
        refine Real.exp_le_one_iff.2 ?_
        have h3 : (i : ℝ) ≤ K := by exact_mod_cast hiK.le
        nlinarith
      calc Real.exp (-c * K) * a ^ K * Real.exp (c * i)
          = (Real.exp (-c * K) * Real.exp (c * i)) * a ^ K := by ring
        _ ≤ 1 * a ^ K := mul_le_mul_of_nonneg_right h2 (pow_nonneg ha0.le _)
        _ ≤ a ^ i := by rwa [one_mul]
    · refine le_trans ?_ (hren (j + i) (by omega) (by omega) hi)
      set M : ℝ := Real.exp (-c * K) * a ^ K * Real.exp (c * i) * Z j with hM
      have hM0 : 0 ≤ M :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg ha0.le _))
          (Real.exp_pos _).le) (hZ j)
      calc M ≤ M * ∑ k ∈ Icc 1 K, w k * Real.exp (-c * k) := le_mul_of_one_le_right hM0 hsum
        _ = ∑ k ∈ Icc 1 K, w k * (M * Real.exp (-c * k)) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
        _ ≤ _ := by
          refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hw k hk)
          obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
          have h1 := ih (i - k) (by omega) (by omega)
          have h2 : j + (i - k) = j + i - k := by omega
          rw [h2] at h1
          refine le_trans (le_of_eq ?_) h1
          have h3 : Real.exp (c * ((i - k : ℕ) : ℝ)) = Real.exp (c * i) * Real.exp (-c * k) := by
            rw [← Real.exp_add, Nat.cast_sub (by omega)]
            congr 1
            ring
          rw [h3, hM]
          ring

/-- **Renewal bound.** A nonnegative sequence with a one-step lower bound and a renewal inequality
of exponentially weighted mass at least one has exponentially decaying backward ratios. -/
theorem renewal_ratio {N K : ℕ} {c a : ℝ} {Z w : ℕ → ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hc : 0 ≤ c)
    (hZ : ∀ n, 0 ≤ Z n) (hw : ∀ k ∈ Icc 1 K, 0 ≤ w k)
    (hstep : ∀ n, 1 ≤ n → n ≤ N → a * Z (n - 1) ≤ Z n)
    (hren : ∀ n, 1 ≤ n → K ≤ n → n ≤ N → ∑ k ∈ Icc 1 K, w k * Z (n - k) ≤ Z n)
    (hsum : 1 ≤ ∑ k ∈ Icc 1 K, w k * Real.exp (-c * k)) (k : ℕ) (hk : k ≤ N) :
    Z (N - k) ≤ (Real.exp (-c * K) * a ^ K)⁻¹ * Real.exp (-c * k) * Z N := by
  have h := renewal_growth ha0 ha1 hc hZ hw hstep hren hsum (N - k) k (by omega)
  have h1 : N - k + k = N := by omega
  rw [h1] at h
  have hκ : 0 < Real.exp (-c * K) * a ^ K := mul_pos (Real.exp_pos _) (pow_pos ha0 _)
  have h2 : Real.exp (-c * k) * Real.exp (c * k) = 1 := by
    rw [← Real.exp_add]
    simp
  calc Z (N - k) = (Real.exp (-c * K) * a ^ K)⁻¹ * Real.exp (-c * k) *
        (Real.exp (-c * K) * a ^ K * Real.exp (c * k) * Z (N - k)) := by
        have h3 : (Real.exp (-c * K) * a ^ K)⁻¹ * (Real.exp (-c * K) * a ^ K) = 1 :=
          inv_mul_cancel₀ hκ.ne'
        calc Z (N - k) = 1 * 1 * Z (N - k) := by ring
          _ = ((Real.exp (-c * K) * a ^ K)⁻¹ * (Real.exp (-c * K) * a ^ K)) *
              (Real.exp (-c * k) * Real.exp (c * k)) * Z (N - k) := by rw [h2, h3]
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The free gas -/

/-- Reflection of a sum over `1 ≤ k ≤ n`. -/
theorem sum_Icc_reflect_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f (n - k) = ∑ j ∈ range n, f j := by
  refine sum_nbij' (fun k => n - k) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := mem_Icc.1 hk
    exact mem_range.2 (by omega)
  · intro j hj
    have := mem_range.1 hj
    exact mem_Icc.2 (by omega)
  · intro k hk
    have := mem_Icc.1 hk
    show n - (n - k) = k
    omega
  · intro j hj
    have := mem_range.1 hj
    show n - (n - j) = j
    omega
  · intro k _
    rfl

/-- The partial sums of the exponential series. -/
theorem mul_sum_pow_div_factorial_le {B : ℝ} (hB : 0 ≤ B) {n m : ℕ} (hnm : n < m) :
    B * ∑ j ∈ range (n + 1), B ^ j / (j.factorial : ℝ) ≤
      m * ∑ j ∈ range (m + 1), B ^ j / (j.factorial : ℝ) := by
  have h1 : B * ∑ j ∈ range (n + 1), B ^ j / (j.factorial : ℝ) ≤
      m * ∑ j ∈ range (n + 1), B ^ (j + 1) / ((j + 1).factorial : ℝ) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj1 : j < n + 1 := mem_range.1 hj
    have hjm : ((j : ℝ) + 1) ≤ m := by exact_mod_cast (by omega : j + 1 ≤ m)
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    have hterm : 0 ≤ B ^ (j + 1) / ((j + 1).factorial : ℝ) := by positivity
    calc B * (B ^ j / (j.factorial : ℝ))
        = ((j : ℝ) + 1) * (B ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          rw [Nat.factorial_succ]
          push_cast
          field_simp
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hjm hterm
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h2 : ∑ j ∈ range (n + 1), B ^ (j + 1) / ((j + 1).factorial : ℝ) ≤
      ∑ j ∈ range (n + 1 + 1), B ^ j / (j.factorial : ℝ) := by
    rw [sum_range_succ' (fun j => B ^ j / (j.factorial : ℝ)) (n + 1)]
    have : 0 ≤ B ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) := by positivity
    linarith
  refine h2.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · exact range_subset_range.2 (by omega)
  · intro j _ _
    positivity

/-- Free partition functions with weights at most `B`: `Z0 n ≤ 2 ^ n exp B`. -/
theorem free_le_two_pow {B : ℝ} {Z0 t : ℕ → ℝ} (hB : 0 ≤ B) (h0 : Z0 0 = 1)
    (ht0 : ∀ k, 1 ≤ k → 0 ≤ t k) (htB : ∀ k, 1 ≤ k → t k ≤ B)
    (hfree : ∀ n : ℕ, n * Z0 n = ∑ k ∈ Icc 1 n, t k * Z0 (n - k)) (n : ℕ) :
    Z0 n ≤ 2 ^ n * Real.exp B := by
  have key : ∀ n : ℕ, Z0 n ≤ 2 ^ n * ∑ j ∈ range (n + 1), B ^ j / (j.factorial : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [h0]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      set P : ℕ → ℝ := fun n => ∑ j ∈ range (n + 1), B ^ j / (j.factorial : ℝ) with hP
      have hP0 : ∀ i, 0 ≤ P i := fun i => sum_nonneg fun j _ => by positivity
      have hPm : ∀ i, i ≤ m → P i ≤ P m := fun i hi =>
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j _ _ => by positivity
      have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      refine le_of_mul_le_mul_left ?_ hn0
      rw [hfree (m + 1)]
      calc ∑ k ∈ Icc 1 (m + 1), t k * Z0 (m + 1 - k)
          ≤ ∑ k ∈ Icc 1 (m + 1), (B * P m) * 2 ^ (m + 1 - k) := by
            refine sum_le_sum fun k hk => ?_
            obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
            have h1 := ih (m + 1 - k) (by omega)
            have h2 : Z0 (m + 1 - k) ≤ 2 ^ (m + 1 - k) * P m :=
              h1.trans (mul_le_mul_of_nonneg_left (hPm _ (by omega)) (by positivity))
            calc t k * Z0 (m + 1 - k) ≤ t k * (2 ^ (m + 1 - k) * P m) :=
                  mul_le_mul_of_nonneg_left h2 (ht0 k hk1)
              _ ≤ B * (2 ^ (m + 1 - k) * P m) :=
                  mul_le_mul_of_nonneg_right (htB k hk1) (mul_nonneg (by positivity) (hP0 m))
              _ = _ := by ring
        _ = (B * P m) * ∑ j ∈ range (m + 1), (2 : ℝ) ^ j := by
            rw [← mul_sum, sum_Icc_reflect_range (fun j => (2 : ℝ) ^ j) (m + 1)]
        _ ≤ (B * P m) * 2 ^ (m + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (hP0 m))
            rw [geom_sum_eq (by norm_num)]
            norm_num
        _ ≤ (((m + 1 : ℕ) : ℝ) * P (m + 1)) * 2 ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (mul_sum_pow_div_factorial_le hB (Nat.lt_succ_self m))
              (by positivity)
        _ = _ := by ring
  exact (key n).trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hB _) (by positivity))

/-- The free partition functions are nonnegative. -/
theorem free_nonneg {Z0 t : ℕ → ℝ} (h0 : Z0 0 = 1) (ht0 : ∀ k, 1 ≤ k → 0 ≤ t k)
    (hfree : ∀ n : ℕ, n * Z0 n = ∑ k ∈ Icc 1 n, t k * Z0 (n - k)) (n : ℕ) : 0 ≤ Z0 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine nonneg_of_mul_nonneg_right (a := (n : ℝ)) ?_ hn0
    rw [hfree n]
    refine sum_nonneg fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    exact mul_nonneg (ht0 k hk1) (ih _ (by omega))

/-- For small particle numbers the shortest loops dominate the free gas. -/
theorem free_step {N : ℕ} {Z0 t : ℕ → ℝ} (h0 : Z0 0 = 1) (ht0 : ∀ k, 1 ≤ k → 0 ≤ t k)
    (ht1 : ∀ k, 1 ≤ k → t k ≤ t 1)
    (hfree : ∀ n : ℕ, n * Z0 n = ∑ k ∈ Icc 1 n, t k * Z0 (n - k)) (hN : 4 * (N : ℝ) ≤ t 1)
    (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : n * Z0 n ≤ 2 * t 1 * Z0 (n - 1) := by
  have hpos := free_nonneg h0 ht0 hfree
  have hlow : ∀ m : ℕ, m + 1 ≤ N → 4 * Z0 m ≤ Z0 (m + 1) := by
    intro m hm
    have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmN : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm
    refine le_of_mul_le_mul_left ?_ hm0
    rw [hfree (m + 1)]
    have h1 : t 1 * Z0 (m + 1 - 1) ≤ ∑ k ∈ Icc 1 (m + 1), t k * Z0 (m + 1 - k) :=
      single_le_sum (f := fun k => t k * Z0 (m + 1 - k))
        (fun k hk => mul_nonneg (ht0 k (mem_Icc.1 hk).1) (hpos _)) (mem_Icc.2 (by omega))
    refine le_trans ?_ h1
    have h2 : m + 1 - 1 = m := by omega
    rw [h2]
    have h3 := hpos m
    nlinarith
  have hsum : ∀ m : ℕ, m ≤ N → ∑ j ∈ range (m + 1), Z0 j ≤ 2 * Z0 m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hlow m hm
      have h3 := hpos m
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hfree (m + 1)]
  have h2 : m + 1 - 1 = m := by omega
  rw [h2]
  calc ∑ k ∈ Icc 1 (m + 1), t k * Z0 (m + 1 - k)
      ≤ ∑ k ∈ Icc 1 (m + 1), t 1 * Z0 (m + 1 - k) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (ht1 k (mem_Icc.1 hk).1) (hpos _)
    _ = t 1 * ∑ j ∈ range (m + 1), Z0 j := by rw [← mul_sum, sum_Icc_reflect_range Z0 (m + 1)]
    _ ≤ t 1 * (2 * Z0 m) := mul_le_mul_of_nonneg_left (hsum m (by omega)) (ht0 1 le_rfl)
    _ = _ := by ring

/-- The harmonic sum is at least the logarithm. -/
theorem log_le_sum_inv (K : ℕ) : Real.log (K + 1) ≤ ∑ k ∈ Icc 1 K, (k : ℝ)⁻¹ := by
  have h := log_add_one_le_harmonic K
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-! ### Consequences of the data -/

namespace RenewalData

variable {c₁ C₁ b V : ℝ} {Z Z0 q t : ℕ → ℝ}

theorem weight_nonneg (H : RenewalData c₁ C₁ b V Z Z0 q t) (hb : 0 < b) (hV : 0 < V) (k : ℕ)
    (hk : 1 ≤ k) : 0 ≤ t k := by
  refine le_trans ?_ (H.weight k hk).1
  positivity

/-- The bound for the contact probability from a bound of `C₁ ^ n * Z0 n` in terms of `Z n`. -/
theorem contact_le (H : RenewalData c₁ C₁ b V Z Z0 q t) {n : ℕ} {E : ℝ} (hZ : 0 < Z n)
    (hE : C₁ ^ n * Z0 n ≤ Real.exp E * Z n) :
    c₁ * V * Real.log (1 + b) / b * q n ≤ E := by
  have h := (H.entropy n hZ).trans hE
  exact Real.exp_le_exp.1 (le_of_mul_le_mul_right h hZ)

end RenewalData

end BoseGas2D.Gas.Renewal
