-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Chessboard

/-!
# Monotonicity of the trace of a power

For a trace on a semigroup with the Cauchy-Schwarz inequality: if `tr ((V₁ y)⋆ (V₁ y)) ≤
tr ((V₂ y)⋆ (V₂ y))` for all `y`, then the traces of the powers of `V₁⋆ V₁` are at most those of
`V₂⋆ V₂`.
-/

@[expose] public section

open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open Chessboard

variable {K : Type*} [Semigroup K]

/-- The power `a ^ (n + 1)`. -/
def pw (a : K) : ℕ → K
  | 0 => a
  | n + 1 => a * pw a n

theorem pw_mul (a : K) (m n : ℕ) : pw a m * pw a n = pw a (m + n + 1) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih =>
    rw [show m + 1 + n + 1 = (m + n + 1) + 1 by ring, pw, pw, mul_assoc, ih]

theorem pw_succ_right (a : K) (n : ℕ) : pw a (n + 1) = pw a n * a :=
  (pw_mul a n 0).symm

theorem star_pw [StarMul K] {a : K} (ha : star a = a) (n : ℕ) : star (pw a n) = pw a n := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [pw, star_mul, ih, ha, ← pw_succ_right]; rfl

theorem rightProd_const (a : K) (n : ℕ) : rightProd n (fun _ => a) = pw a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rightProd, ih, pw]

theorem rightProd_last {a b : K} (n : ℕ) : ∀ {A : ℕ → K}, (∀ i ≤ n, A i = a) → A (n + 1) = b →
    rightProd (n + 1) A = pw a n * b := by
  induction n with
  | zero => intro A h hb; simp [rightProd, h 0 le_rfl, hb, pw]
  | succ n ih =>
    intro A h hb
    rw [rightProd, ih (fun i hi => h (i + 1) (by omega)) hb, h 0 (Nat.zero_le _), pw, mul_assoc]

theorem dyadicPow_eq_pw (p : ℕ) (a : K) : dyadicPow p a = pw a (2 ^ p - 1) := by
  rw [← dyadicProd_const, dyadicProd_eq_rightProd, rightProd_const]

variable [StarMul K] (tr : K → ℝ≥0∞)

/-- The chessboard estimate for symmetric factors. -/
theorem trace_prod_pow_le (hcomm : ∀ a b, tr (a * b) = tr (b * a))
    (hcs : ∀ a b, tr (a * b) ^ 2 ≤ tr (star a * a) * tr (star b * b)) (p : ℕ) {A : ℕ → K}
    (hA : ∀ i, star (A i) = A i) :
    tr (dyadicProd (p + 1) A) ^ 2 ^ (p + 1) ≤
      ∏ i ∈ Finset.range (2 ^ (p + 1)), tr (dyadicPow (p + 1) (A i)) := by
  refine (trace_dyadicProd_pow_le tr hcomm hcs p A).trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [hA]
  rfl

theorem trace_pow_mono (hcomm : ∀ a b, tr (a * b) = tr (b * a))
    (hcs : ∀ a b, tr (a * b) ^ 2 ≤ tr (star a * a) * tr (star b * b)) {V₁ V₂ : K}
    (hV : ∀ y, tr (star (V₁ * y) * (V₁ * y)) ≤ tr (star (V₂ * y) * (V₂ * y))) (p : ℕ)
    (hfin : tr (dyadicPow (p + 2) (star V₁ * V₁)) ≠ ∞) :
    tr (dyadicPow (p + 2) (star V₁ * V₁)) ≤ tr (dyadicPow (p + 2) (star V₂ * V₂)) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (p + 2) = 2 * m + 4 := by
    refine ⟨2 ^ (p + 1) - 2, ?_⟩
    have h1 : 2 ^ (p + 2) = 2 * 2 ^ (p + 1) := by ring
    have h2 : 2 ≤ 2 ^ (p + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set a := star V₁ * V₁ with ha
  set b := star V₂ * V₂ with hb
  have hsa : star a = a := by rw [ha, star_mul, star_star]
  have hsb : star b = b := by rw [hb, star_mul, star_star]
  set y := pw a m * star V₁ with hy
  have hyy : pw a (2 * m + 2) = y * star y := by
    have h1 : star y = V₁ * pw a m := by rw [hy, star_mul, star_star, star_pw hsa]
    have h2 : pw a m * (a * pw a m) = pw a m * star V₁ * (V₁ * pw a m) := by
      rw [ha]; simp only [mul_assoc]
    rw [h1, hy, ← h2, show 2 * m + 2 = m + (m + 1) + 1 by ring, ← pw_mul]
    rfl
  have hcyc : ∀ V : K, tr (pw a (2 * m + 2) * (star V * V)) = tr (star (V * y) * (V * y)) := by
    intro V
    rw [hyy, mul_assoc, hcomm]
    simp only [star_mul, mul_assoc]
  have hx : tr (dyadicPow (p + 2) a) = tr (pw a (2 * m + 2) * a) := by
    rw [dyadicPow_eq_pw, hm, ← pw_succ_right]
    rfl
  have hle : tr (dyadicPow (p + 2) a) ≤ tr (pw a (2 * m + 2) * b) := by
    rw [hx, ha, hb, hcyc V₁, hcyc V₂]
    exact hV y
  set A : ℕ → K := fun i => if i = 2 * m + 3 then b else a with hA
  have hAs : ∀ i, star (A i) = A i := fun i => by
    simp only [hA]; split_ifs <;> assumption
  have hch := trace_prod_pow_le tr hcomm hcs (p + 1) hAs
  rw [show p + 1 + 1 = p + 2 from rfl, hm, dyadicProd_eq_rightProd, hm,
    show 2 * m + 4 - 1 = 2 * m + 2 + 1 by omega,
    rightProd_last (a := a) (b := b) (2 * m + 2) (fun i hi => by simp only [hA]; rw [ite_eq_right (by omega)])
      (by simp [hA]), show 2 * m + 4 = 2 * m + 3 + 1 by ring, Finset.prod_range_succ] at hch
  have hprod : ∏ i ∈ Finset.range (2 * m + 3), tr (dyadicPow (p + 2) (A i)) =
      tr (dyadicPow (p + 2) a) ^ (2 * m + 3) := by
    rw [Finset.prod_congr rfl fun i hi => by
      simp only [hA]; rw [ite_eq_right (Finset.mem_range.1 hi).ne], Finset.prod_const, Finset.card_range]
  rw [hprod, show A (2 * m + 3) = b by simp [hA]] at hch
  have h1 : tr (dyadicPow (p + 2) a) ^ (2 * m + 3 + 1) ≤
      tr (dyadicPow (p + 2) a) ^ (2 * m + 3) * tr (dyadicPow (p + 2) b) :=
    (pow_le_pow_left' hle _).trans hch
  by_cases h0 : tr (dyadicPow (p + 2) a) = 0
  · rw [h0]; exact zero_le
  · rw [pow_succ] at h1
    exact (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ h0) (ENNReal.pow_ne_top hfin)).1 h1

end BoseGas2D.Gas.RareArms
