-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RenewalLemmas

/-!
# The renewal bound at temperatures far above the density

For `T ≥ C₀ ρ` the one-step inequality alone gives `2 Z (n - 1) ≤ Z n` for `1 ≤ n ≤ N`.
-/

public section

open Finset

namespace BoseGas2D.Gas.Renewal

namespace RenewalData

variable {c₁ C₁ b V : ℝ} {Z Z0 q t : ℕ → ℝ}

/-- The one-step inequality. -/
theorem one_step (H : RenewalData c₁ C₁ b V Z Z0 q t) (hbV : b ≤ V) (n : ℕ) (hn : 1 ≤ n) :
    t 1 * Z (n - 1) * (1 - q (n - 1)) ≤ n * Z n := by
  have h := H.renewal n 1 (by simpa using hbV)
  rw [min_eq_right hn] at h
  simpa using h

/-- The contact probability is at most `1/2` in the high temperature regime. -/
theorem contact_le_half (H : RenewalData c₁ C₁ b V Z Z0 q t) {ρ C0 : ℝ} {N : ℕ} (hc₁ : 0 < c₁)
    (hC₁ : 1 ≤ C₁) (hC0 : 0 < C0) (hC0' : 8 * Real.log (4 * C₁) ≤ c₁ * C0)
    (hρ1 : C0 * ρ ≤ 1) (hb : 0 < b) (hbρ : C0 * (ρ * b) ≤ 1) (hV : 0 < V)
    (hNV : (N : ℝ) ≤ 2 * ρ * V) (n : ℕ) (hn : n ≤ N) (hZ : 0 < Z n) (hZ0 : Z0 n ≤ 4 ^ n * Z n) :
    q n ≤ 1 / 2 := by
  set L : ℝ := Real.log (4 * C₁) with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
  have h1 : c₁ * V * Real.log (1 + b) / b * q n ≤ n * L := by
    refine H.contact_le hZ ?_
    have h2 : Real.exp (n * L) = C₁ ^ n * 4 ^ n := by
      rw [Real.exp_nat_mul, hL, Real.exp_log (by linarith), mul_pow, mul_comm]
    rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hZ0 (by positivity)
  have hq := H.q_nonneg n
  -- `log (1 + b) / b ≥ 1 / (1 + b)`
  have hlog : 1 / (1 + b) ≤ Real.log (1 + b) / b := by
    have h3 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + b by linarith)
    rw [le_div_iff₀ hb]
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring
  have h4 : c₁ * V * (1 / (1 + b)) * q n ≤ 2 * ρ * V * L := by
    calc c₁ * V * (1 / (1 + b)) * q n ≤ c₁ * V * (Real.log (1 + b) / b) * q n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) hq
      _ = c₁ * V * Real.log (1 + b) / b * q n := by ring
      _ ≤ n * L := h1
      _ ≤ 2 * ρ * V * L := mul_le_mul_of_nonneg_right (hnN.trans hNV) hL0.le
  have h5 : c₁ * q n ≤ 2 * L * (ρ + ρ * b) := by
    have h6 : V * (c₁ * q n) ≤ V * (2 * L * (ρ + ρ * b)) := by
      have h7 : c₁ * V * (1 / (1 + b)) * q n * (1 + b) = V * (c₁ * q n) := by
        field_simp
      calc V * (c₁ * q n) = c₁ * V * (1 / (1 + b)) * q n * (1 + b) := h7.symm
        _ ≤ 2 * ρ * V * L * (1 + b) := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 hV
  have h8 : C0 * (c₁ * q n) ≤ C0 * (c₁ * (1 / 2)) := by
    calc C0 * (c₁ * q n) ≤ C0 * (2 * L * (ρ + ρ * b)) := mul_le_mul_of_nonneg_left h5 hC0.le
      _ = 2 * L * (C0 * ρ + C0 * (ρ * b)) := by ring
      _ ≤ 2 * L * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ C0 * (c₁ * (1 / 2)) := by linarith
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h8 hC0) hc₁

/-- At high temperature the partition functions double with every particle. -/
theorem doubling (H : RenewalData c₁ C₁ b V Z Z0 q t) {ρ C0 : ℝ} {N : ℕ} (hc₁ : 0 < c₁)
    (hC₁ : 1 ≤ C₁) (hρ : 0 < ρ) (hC0 : 32 * Real.pi ≤ C0)
    (hC0' : 8 * Real.log (4 * C₁) ≤ c₁ * C0) (hρ1 : C0 * ρ ≤ 1) (hb : 0 < b)
    (hbρ : C0 * (ρ * b) ≤ 1) (hbV : b ≤ V) (hNV : (N : ℝ) ≤ 2 * ρ * V) (n : ℕ) (hn : n ≤ N) :
    0 < Z n ∧ Z0 n ≤ 4 ^ n * Z n ∧ (1 ≤ n → 2 * Z (n - 1) ≤ Z n) := by
  have hV : 0 < V := hb.trans_le hbV
  have hπ := Real.pi_pos
  have hC00 : 0 < C0 := lt_of_lt_of_le (by positivity) hC0
  have ht0 := H.weight_nonneg hb hV
  -- the weight of the shortest loop
  have ht1 : 4 * (N : ℝ) ≤ t 1 := by
    refine le_trans ?_ (H.weight 1 le_rfl).1
    rw [le_div_iff₀ (by positivity)]
    push_cast
    calc 4 * (N : ℝ) * (4 * Real.pi * (1 * b)) = (16 * Real.pi * b) * N := by ring
      _ ≤ (16 * Real.pi * b) * (2 * ρ * V) := mul_le_mul_of_nonneg_left hNV (by positivity)
      _ = (32 * Real.pi) * (ρ * b) * V := by ring
      _ ≤ C0 * (ρ * b) * V := by gcongr
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right hbρ hV.le
      _ = V := one_mul V
  have hfree := free_step H.Z0_zero ht0 (fun k hk => (H.weight k hk).2.2) H.free ht1
  induction n with
  | zero => simp [H.Z_zero, H.Z0_zero]
  | succ n ih =>
    obtain ⟨hZ, hZ0, -⟩ := ih (by omega)
    have hq := H.contact_le_half hc₁ hC₁ hC00 hC0' hρ1 hb hbρ hV hNV n (by omega) hZ hZ0
    have h1 := H.one_step hbV (n + 1) (by omega)
    have h2 := hfree (n + 1) (by omega) hn
    have h3 : n + 1 - 1 = n := by omega
    rw [h3] at h1 h2
    have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnN : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
    have ht10 : 0 < t 1 := by linarith
    have h4 : t 1 * Z n * (1 / 2) ≤ ((n + 1 : ℕ) : ℝ) * Z (n + 1) :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ht10.le hZ.le)) h1
    have h5 : 2 * Z n ≤ Z (n + 1) := by
      refine le_of_mul_le_mul_left (le_trans ?_ h4) hn0
      have h6 : ((n + 1 : ℕ) : ℝ) * (2 * Z n) ≤ (t 1 / 4) * (2 * Z n) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    refine ⟨by linarith, ?_, fun _ => by rw [h3]; exact h5⟩
    refine le_of_mul_le_mul_left ?_ hn0
    calc ((n + 1 : ℕ) : ℝ) * Z0 (n + 1) ≤ 2 * t 1 * Z0 n := h2
      _ ≤ 2 * t 1 * (4 ^ n * Z n) := mul_le_mul_of_nonneg_left hZ0 (by positivity)
      _ = 4 ^ (n + 1) * (t 1 * Z n * (1 / 2)) := by ring
      _ ≤ 4 ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * Z (n + 1)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring

/-- The ratio bound at high temperature. -/
theorem ratio_high (H : RenewalData c₁ C₁ b V Z Z0 q t) {ρ C0 : ℝ} {N : ℕ} (hc₁ : 0 < c₁)
    (hC₁ : 1 ≤ C₁) (hρ : 0 < ρ) (hC0 : 32 * Real.pi ≤ C0)
    (hC0' : 8 * Real.log (4 * C₁) ≤ c₁ * C0) (hρ1 : C0 * ρ ≤ 1) (hb : 0 < b)
    (hbρ : C0 * (ρ * b) ≤ 1) (hbV : b ≤ V) (hNV : (N : ℝ) ≤ 2 * ρ * V) (k : ℕ) (hk : k ≤ N) :
    Z (N - k) ≤ 1 * Real.exp (-Real.log 2 * k) * Z N := by
  have hstep : ∀ n, 1 ≤ n → n ≤ N → 2 * Z (n - 1) ≤ Z n := fun n hn hnN =>
    (H.doubling hc₁ hC₁ hρ hC0 hC0' hρ1 hb hbρ hbV hNV n hnN).2.2 hn
  have h := pow_mul_le_of_step (by norm_num) hstep (N - k) k (by omega)
  have h1 : N - k + k = N := by omega
  rw [h1] at h
  have h2 : Real.exp (-Real.log 2 * k) * 2 ^ k = 1 := by
    have h3 : (2 : ℝ) ^ k = Real.exp (Real.log 2 * k) := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h3, ← Real.exp_add]
    simp
  calc Z (N - k) = Real.exp (-Real.log 2 * k) * 2 ^ k * Z (N - k) := by rw [h2, one_mul]
    _ = 1 * Real.exp (-Real.log 2 * k) * (2 ^ k * Z (N - k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end RenewalData

end BoseGas2D.Gas.Renewal
