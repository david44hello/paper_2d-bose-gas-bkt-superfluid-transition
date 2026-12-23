-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.FlowLine

/-!
# The dyadic flow from a site to a large box

The unit mass at the origin moves to the uniform law on a box of side `1, 2, 4, ..., 2^N`, each time
first horizontally and then vertically. The flow is `spreadE` on eastward and `spreadN` on northward
edges, in coordinates relative to the origin. It decays like the inverse distance to the origin.
-/

@[expose] public section
noncomputable section

open Finset

namespace BoseGas2D.Planar

variable {n : ℕ}

/-- The dyadic flow on eastward edges. -/
def spreadE (N : ℕ) (s t : ZMod n) : ℝ :=
  ∑ k ∈ range N, (prof (k + 1) s - prof k s) * unif k t

/-- The dyadic flow on northward edges. -/
def spreadN (N : ℕ) (s t : ZMod n) : ℝ :=
  ∑ k ∈ range N, unif (k + 1) s * (prof (k + 1) t - prof k t)

/-- The potential of the dyadic flow. -/
def spreadPot (N : ℕ) (s t : ZMod n) : ℝ :=
  ∑ k ∈ range N, prof (k + 1) s * (prof (k + 1) t - prof k t)

lemma spreadPot_east (N : ℕ) (s t : ZMod n) :
    spreadPot N s t - spreadPot N s (t - 1) = spreadE N s t - prof N s * unif N t := by
  induction N with
  | zero => simp [spreadPot, spreadE, prof_zero]
  | succ N ih =>
    have h₁ := prof_diff N t
    have h₂ := prof_diff (N + 1) t
    simp only [spreadPot, spreadE, sum_range_succ] at ih ⊢
    linear_combination ih + prof (N + 1) s * (h₂ - h₁)

lemma spreadPot_north (N : ℕ) (s t : ZMod n) :
    spreadPot N (s - 1) t - spreadPot N s t = spreadN N s t - pt 0 s * prof N t := by
  induction N with
  | zero => simp [spreadPot, spreadN, prof_zero]
  | succ N ih =>
    have h₂ := prof_diff (N + 1) s
    simp only [spreadPot, spreadN, sum_range_succ] at ih ⊢
    linear_combination ih - (prof (N + 1) t - prof N t) * h₂

/-- Terms of size `A / 2^k` that vanish beyond distance `B 2^k` have a sum of size `1 / distance`. -/
lemma dyadic_sum_le (d : ℝ) (hd : 0 ≤ d) : ∀ (N : ℕ) (A B : ℝ) (f : ℕ → ℝ), 0 ≤ A → 0 ≤ B →
    (∀ k < N, |f k| ≤ A / 2 ^ k) → (∀ k < N, f k ≠ 0 → d ≤ B * 2 ^ k) →
    (∑ k ∈ range N, |f k|) ≤ 2 * A ∧ (∑ k ∈ range N, |f k|) * d ≤ 2 * A * B := by
  intro N
  induction N with
  | zero => intro A B f hA hB _ _; simp only [range_zero, sum_empty, zero_mul]; constructor <;> positivity
  | succ N ih =>
    intro A B f hA hB h₁ h₂
    obtain ⟨i₁, i₂⟩ := ih (A / 2) (2 * B) (fun k => f (k + 1)) (by positivity) (by positivity)
      (fun k hk => (h₁ (k + 1) (by omega)).trans_eq (by rw [pow_succ]; field_simp))
      (fun k hk h => (h₂ (k + 1) (by omega) h).trans_eq (by rw [pow_succ]; ring))
    have h0 : |f 0| ≤ A := by simpa using h₁ 0 (by omega)
    rw [sum_range_succ']
    refine ⟨by linarith, ?_⟩
    by_cases hf : f 0 = 0
    · rw [hf, abs_zero, add_zero]; linarith
    · have hB' : d ≤ B := by simpa using h₂ 0 (by omega) hf
      calc _ ≤ (2 * A) * B := mul_le_mul (by linarith) hB' hd (by positivity)
        _ = 2 * A * B := by ring

/-- The form in which the decay is used. -/
lemma dyadic_decay {N d : ℕ} {f : ℕ → ℝ} (h₁ : ∀ k < N, |f k| ≤ 1 / 2 ^ k)
    (h₂ : ∀ k < N, f k ≠ 0 → d ≤ 2 ^ (k + 1)) : |∑ k ∈ range N, f k| * (1 + d) ≤ 6 := by
  obtain ⟨i₁, i₂⟩ := dyadic_sum_le d (Nat.cast_nonneg d) N 1 2 f (by norm_num) (by norm_num) h₁
    fun k hk h => by
      have : (d : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h₂ k hk h
      rwa [pow_succ'] at this
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [mul_add, mul_one]
  linarith

variable [NeZero n] {N : ℕ}

omit [NeZero n] in
private lemma pow_le_of_lt(hN : 2 ^ N ≤ n) {k : ℕ} (hk : k ≤ N) : 2 ^ k ≤ n :=
  (Nat.pow_le_pow_right (by norm_num) hk).trans hN

omit [NeZero n] in
private lemma abs_prof_step_le {k : ℕ} (hk : 2 ^ k ≤ n) (x : ZMod n) :
    |prof (k + 1) x - prof k x| ≤ 1 := by
  rw [abs_of_nonneg (prof_step_nonneg k x)]; exact prof_step_le hk x

omit [NeZero n] in
private lemma abs_unif_le {k : ℕ} (hk : 2 ^ k ≤ n) (x : ZMod n) : |unif k x| ≤ 1 / 2 ^ k := by
  rw [abs_of_nonneg (unif_nonneg k x)]; exact unif_le hk x

private lemma circ_le_of_termE {k : ℕ} {s t : ZMod n}
    (h : (prof (k + 1) s - prof k s) * unif k t ≠ 0) : max (circ s) (circ t) ≤ 2 ^ (k + 1) := by
  have a₁ := circ_le_of_prof_step (left_ne_zero_of_mul h)
  have a₂ := circ_le_of_unif (right_ne_zero_of_mul h)
  have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma circ_le_of_termN {k : ℕ} {s t : ZMod n}
    (h : unif (k + 1) s * (prof (k + 1) t - prof k t) ≠ 0) :
    max (circ s) (circ t) ≤ 2 ^ (k + 1) :=
  max_le (circ_le_of_unif (left_ne_zero_of_mul h)) (circ_le_of_prof_step (right_ne_zero_of_mul h))

lemma spreadE_decay (hN : 2 ^ N ≤ n) (s t : ZMod n) :
    |spreadE N s t| * (1 + (max (circ s) (circ t) : ℕ)) ≤ 6 := by
  refine dyadic_decay (fun k hk => ?_) fun k _ h => circ_le_of_termE h
  have hk' := pow_le_of_lt hN hk.le
  rw [abs_mul]
  calc _ ≤ 1 * (1 / 2 ^ k : ℝ) :=
        mul_le_mul (abs_prof_step_le hk' s) (abs_unif_le hk' t) (abs_nonneg _) zero_le_one
    _ = 1 / 2 ^ k := one_mul _

lemma spreadN_decay (hN : 2 ^ N ≤ n) (s t : ZMod n) :
    |spreadN N s t| * (1 + (max (circ s) (circ t) : ℕ)) ≤ 6 := by
  refine dyadic_decay (fun k hk => ?_) fun k _ h => circ_le_of_termN h
  have hk' := pow_le_of_lt hN hk.le
  rw [abs_mul]
  calc _ ≤ (1 / 2 ^ (k + 1) : ℝ) * 1 :=
        mul_le_mul (abs_unif_le (pow_le_of_lt hN hk) s) (abs_prof_step_le hk' t) (abs_nonneg _)
          (by positivity)
    _ ≤ 1 / 2 ^ k := by
        rw [mul_one]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))

private lemma pow_succ_le {k : ℕ} (hk : k ∈ range N) : 2 ^ (k + 1) ≤ 2 ^ N :=
  Nat.pow_le_pow_right (by norm_num) (mem_range.1 hk)

lemma circ_le_of_spreadE {s t : ZMod n} (h : spreadE N s t ≠ 0) :
    max (circ s) (circ t) ≤ 2 ^ N := by
  obtain ⟨k, hk, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (circ_le_of_termE h').trans (pow_succ_le hk)

lemma circ_le_of_spreadN {s t : ZMod n} (h : spreadN N s t ≠ 0) :
    max (circ s) (circ t) ≤ 2 ^ N := by
  obtain ⟨k, hk, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (circ_le_of_termN h').trans (pow_succ_le hk)

lemma circ_le_of_spreadPot {s t : ZMod n} (h : spreadPot N s t ≠ 0) :
    max (circ s) (circ t) ≤ 2 ^ N := by
  obtain ⟨k, hk, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (max_le (circ_le_of_prof (left_ne_zero_of_mul h'))
    (circ_le_of_prof_step (right_ne_zero_of_mul h'))).trans (pow_succ_le hk)

end BoseGas2D.Planar
