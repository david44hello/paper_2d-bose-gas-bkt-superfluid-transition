-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Sums over the numbers of particles

The particles are inside, in the middle and outside. The sums over these numbers are estimated here for
arbitrary sequences.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas.Removal

theorem exp_mul_mono {x y x' y' : ℝ} (h : x + y ≤ x' + y') (S : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp x) * (ENNReal.ofReal (Real.exp y) * S) ≤
      ENNReal.ofReal (Real.exp x') * (ENNReal.ofReal (Real.exp y') * S) := by
  have h1 : ∀ x y : ℝ, ENNReal.ofReal (Real.exp x) * (ENNReal.ofReal (Real.exp y) * S) =
      ENNReal.ofReal (Real.exp (x + y)) * S := fun x y => by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  rw [h1, h1]
  gcongr

/-- A sum of products, where a factor `exp(-a i)` of the first sequence pays for the second one. -/
theorem sum_combine {s : Finset ℕ} {R S : ℕ → ℝ≥0∞} {F : ℕ → ℝ} {P G Q a z : ℝ} (hQ : 0 ≤ Q)
    (h1 : ∀ i ∈ s, R i ≤ ENNReal.ofReal (Real.exp P) * (ENNReal.ofReal (Real.exp (-(a * i))) * S i))
    (h2 : ∀ i ∈ s, F i ≤ Real.exp (a * i) * Q) (h3 : ∑ i ∈ s, S i ≤ ENNReal.ofReal (Real.exp G))
    (h : ENNReal.ofReal z ≤ ∑ i ∈ s, R i * ENNReal.ofReal (F i)) : z ≤ Real.exp (P + G) * Q := by
  have h4 : ∀ i ∈ s, R i * ENNReal.ofReal (F i) ≤ ENNReal.ofReal (Real.exp P * Q) * S i := by
    intro i hi
    have h6 : ENNReal.ofReal (Real.exp (-(a * i))) * ENNReal.ofReal (Real.exp (a * i)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    calc _ ≤ ENNReal.ofReal (Real.exp P) * (ENNReal.ofReal (Real.exp (-(a * i))) * S i) *
          ENNReal.ofReal (Real.exp (a * i) * Q) :=
          mul_le_mul' (h1 i hi) (ENNReal.ofReal_le_ofReal (h2 i hi))
      _ = ENNReal.ofReal (Real.exp P) * (ENNReal.ofReal (Real.exp (-(a * i))) *
          ENNReal.ofReal (Real.exp (a * i))) * ENNReal.ofReal Q * S i := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
      _ = _ := by rw [h6, mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h5 := h.trans (Finset.sum_le_sum h4)
  rw [← Finset.mul_sum] at h5
  have h6 := h5.trans (mul_le_mul' le_rfl h3)
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  refine h6.trans (le_of_eq ?_)
  rw [Real.exp_add]
  ring

/-- The sum over three numbers with a given sum, for a fixed second number. -/
theorem sum_triangle (n : ℕ) (A M O : ℕ → ℝ≥0∞) :
    ∑ k ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun k => k.1 + k.2 ≤ n,
      A k.1 * M k.2 * O (n - k.1 - k.2) =
        ∑ j ∈ Finset.range (n + 1), M j * ∑ i ∈ Finset.range (n - j + 1), A i * O (n - j - i) := by
  rw [Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun i _ => ?_
  · ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · rw [show n - i - j = n - j - i by omega]
    ring

/-- **Inside and outside**, for a given number `j` of particles in the middle. With at least `M` particles
inside `r₀ - j` of them are taken away. -/
theorem outer_le {A O : ℕ → ℝ≥0∞} {Z : ℕ → ℝ} {n r₀ j : ℕ} {M C w c e f g : ℝ}
    (hZ : ∀ i, 0 ≤ Z i) (he : 0 ≤ e) (hf : 1 ≤ f) (hg : 0 ≤ g) (hC : 0 ≤ C) (hc : 0 ≤ c) (hcw : c ≤ w)
    (hrM : (r₀ : ℝ) ≤ M) (hrn : r₀ ≤ n) (hj : j ≤ n)
    (hrec : ∀ n' ≤ n, ∑ i ∈ Finset.range (n' + 1), A i * O (n' - i) ≤ ENNReal.ofReal (e * Z n'))
    (hins : ∀ n' ≤ n, ∀ i ≤ n', Z (n' - i) ≤ Real.exp (C * i) * Z n')
    (hrem : ∀ i r : ℕ, r ≤ r₀ → M ≤ i + r →
      A (r + i) ≤ ENNReal.ofReal (Real.exp (-(c * r)) * f) * A i) :
    ∑ i ∈ Finset.range (n - j + 1),
        (if M ≤ i then ENNReal.ofReal g else 1) * A i * O (n - j - i) ≤
      ENNReal.ofReal (Real.exp ((C + w) * j) *
        (e * Z n + g * (Real.exp (-(c * r₀)) * f * (e * Z (n - r₀))))) := by
  have hw : 0 ≤ w := hc.trans hcw
  -- the sectors with many particles inside
  have h2 : ∑ i ∈ Finset.range (n - j + 1), (if M ≤ i then A i * O (n - j - i) else 0) ≤
      ENNReal.ofReal (Real.exp ((C + w) * j) *
        (Real.exp (-(c * r₀)) * f * (e * Z (n - r₀)))) := by
    rcases le_or_gt r₀ j with h | h
    · calc _ ≤ ∑ i ∈ Finset.range (n - j + 1), A i * O (n - j - i) :=
            Finset.sum_le_sum fun i _ => by split_ifs <;> simp
        _ ≤ ENNReal.ofReal (e * Z (n - j)) := hrec _ (Nat.sub_le _ _)
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h3 := hins (n - r₀) (Nat.sub_le _ _) (j - r₀) (by omega)
            rw [show n - r₀ - (j - r₀) = n - j by omega, Nat.cast_sub h] at h3
            have h4 : Real.exp (C * (j - r₀ : ℝ)) ≤ Real.exp ((C + w) * j) * Real.exp (-(c * r₀)) := by
              rw [← Real.exp_add, Real.exp_le_exp]
              have h5 : c * r₀ ≤ w * j := by
                have : (r₀ : ℝ) ≤ j := by exact_mod_cast h
                gcongr
              have h6 : 0 ≤ C * r₀ := by positivity
              linarith
            calc e * Z (n - j) ≤ e * (Real.exp (C * (j - r₀ : ℝ)) * Z (n - r₀)) := by gcongr
              _ ≤ e * (Real.exp ((C + w) * j) * Real.exp (-(c * r₀)) * f * Z (n - r₀)) := by
                  have := hZ (n - r₀)
                  gcongr
                  exact h4.trans (le_mul_of_one_le_right (by positivity) hf)
              _ = _ := by ring
    · have hr : n - j + 1 = (r₀ - j) + (n - r₀ + 1) := by omega
      rw [hr, Finset.sum_range_add]
      have h3 : ∑ i ∈ Finset.range (r₀ - j), (if M ≤ i then A i * O (n - j - i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h4 : i < r₀ := by have := Finset.mem_range.1 hi; omega
        have h5 : (i : ℝ) < r₀ := by exact_mod_cast h4
        rw [ite_eq_right (by linarith)]
      rw [h3, zero_add]
      calc _ ≤ ∑ i ∈ Finset.range (n - r₀ + 1),
            ENNReal.ofReal (Real.exp (-(c * (r₀ - j : ℕ))) * f) * (A i * O (n - r₀ - i)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with h4
            · rw [← mul_assoc, show n - j - (r₀ - j + i) = n - r₀ - i by omega]
              refine mul_le_mul' (hrem i (r₀ - j) (Nat.sub_le _ _) ?_) le_rfl
              rw [Nat.cast_add] at h4
              linarith
            · exact bot_le
        _ ≤ ENNReal.ofReal (Real.exp (-(c * (r₀ - j : ℕ))) * f) *
              ENNReal.ofReal (e * Z (n - r₀)) := by
            rw [← Finset.mul_sum]
            gcongr
            exact hrec _ (Nat.sub_le _ _)
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := hZ (n - r₀)
            have h6 : Real.exp (-(c * (r₀ - j : ℕ))) ≤
                Real.exp ((C + w) * j) * Real.exp (-(c * r₀)) := by
              rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_sub h.le]
              have h5 : c * j ≤ (C + w) * j := by gcongr; linarith
              linarith
            calc _ ≤ Real.exp ((C + w) * j) * Real.exp (-(c * r₀)) * f * (e * Z (n - r₀)) := by gcongr
              _ = _ := by ring
  have h1 : ∑ i ∈ Finset.range (n - j + 1), A i * O (n - j - i) ≤
      ENNReal.ofReal (Real.exp ((C + w) * j) * (e * Z n)) := by
    refine (hrec _ (Nat.sub_le _ _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := hins n le_rfl j hj
    have := hZ n
    calc e * Z (n - j) ≤ e * (Real.exp (C * j) * Z n) := by gcongr
      _ ≤ e * (Real.exp ((C + w) * j) * Z n) := by
          gcongr
          linarith
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ Finset.range (n - j + 1), (A i * O (n - j - i) +
        ENNReal.ofReal g * (if M ≤ i then A i * O (n - j - i) else 0)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs
        · rw [mul_assoc]
          exact le_add_left le_rfl
        · rw [one_mul]
          exact le_add_right le_rfl
    _ ≤ ENNReal.ofReal (Real.exp ((C + w) * j) * (e * Z n)) + ENNReal.ofReal g *
        ENNReal.ofReal (Real.exp ((C + w) * j) *
          (Real.exp (-(c * r₀)) * f * (e * Z (n - r₀)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
    _ = _ := by
        have h3 := hZ n
        have h4 := hZ (n - r₀)
        rw [← ENNReal.ofReal_mul hg, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end BoseGas2D.Gas.Removal
