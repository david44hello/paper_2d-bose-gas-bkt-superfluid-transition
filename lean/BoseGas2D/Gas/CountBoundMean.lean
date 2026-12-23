-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.SlabMean
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundStep

/-!
# Means over the paths: elementary bounds

Monotonicity, sums and constant factors of the mean, Markov's inequality for two exponential moments, and
the bound for the time average of a field in terms of the change of the free energy.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {m n j : ℕ}

theorem measurable_legsWeight (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j : ℕ) :
    Measurable fun w : Legs n j => legsWeight v L T m w := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  simp_rw [Slab.legsWeight_eq hL m hh]
  exact (Slab.measurable_pathWeight hL hh (fun _ => (Slab.isPotential_energy hv L m).measurable_exp _)
    j).comp (Slab.swap_measurable n j)

theorem gridMean_mono {F G : Legs n j → ℝ≥0∞} (h : ∀ w, F w ≤ G w) :
    gridMean v L T m F ≤ gridMean v L T m G := by
  unfold gridMean
  gcongr with w
  exact h w

theorem gridMean_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (F : Legs n j → ℝ≥0∞) :
    gridMean v L T m (fun w => c * F w) = c * gridMean v L T m F := by
  unfold gridMean
  simp_rw [mul_left_comm _ c]
  rw [lintegral_const_mul' _ _ hc, mul_left_comm]

theorem gridMean_add (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) {F : Legs n j → ℝ≥0∞}
    (hF : Measurable F) (G : Legs n j → ℝ≥0∞) :
    gridMean v L T m (fun w => F w + G w) = gridMean v L T m F + gridMean v L T m G := by
  unfold gridMean
  simp_rw [mul_add]
  have h : Measurable fun w : Legs n j => legsWeight v L T m w * F w :=
    (measurable_legsWeight hv hL hT m n j).mul hF
  rw [lintegral_add_left h, mul_add]

/-- **Markov's inequality for two exponential moments.** On the event at least one of the two exponents
is nonnegative. -/
theorem gridMean_event_le (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) {E : Legs n j → Prop}
    [DecidablePred E] {X Y : Legs n j → ℝ} (hX : Measurable X) {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hE : ∀ w, E w → a ≤ X w ∨ b ≤ Y w)
    (h₁ : gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (X w))) ≤ ENNReal.ofReal x)
    (h₂ : gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (Y w))) ≤ ENNReal.ofReal y) :
    gridMean v L T m (fun w => if E w then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-a) * x + Real.exp (-b) * y) := by
  have h3 : ∀ (c z : ℝ), c ≤ z →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp z) := fun c z h => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  calc _ ≤ gridMean v L T m (fun w =>
        ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (Real.exp (X w)) +
          ENNReal.ofReal (Real.exp (-b)) * ENNReal.ofReal (Real.exp (Y w))) := by
        refine gridMean_mono fun w => ?_
        split_ifs with hw
        · rcases hE w hw with h | h
          · exact (h3 _ _ h).trans le_self_add
          · exact (h3 _ _ h).trans le_add_self
        · exact zero_le
    _ = ENNReal.ofReal (Real.exp (-a)) * gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (X w))) +
          ENNReal.ofReal (Real.exp (-b)) *
            gridMean v L T m (fun w => ENNReal.ofReal (Real.exp (Y w))) := by
        rw [gridMean_add hv hL hT (hX.exp.ennreal_ofReal.const_mul _),
          gridMean_const_mul ENNReal.ofReal_ne_top, gridMean_const_mul ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal x +
          ENNReal.ofReal (Real.exp (-b)) * ENNReal.ofReal y := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The time average of the field `W` during the time `β/2^q`. -/
@[expose] noncomputable def slabSum (T : ℝ) (p q : ℕ) (W : (Fin n → Plane) → ℝ)
    (w : Legs n (2 ^ p - 1)) : ℝ :=
  1 / T / 2 ^ p * ∑ k : Fin (2 ^ p - 1 + 1), if (k : ℕ) < 2 ^ (p - q) then W (fun i => w i k) else 0

theorem measurable_slabSum (T : ℝ) (p q : ℕ) {W : (Fin n → Plane) → ℝ} (hW : Measurable W) :
    Measurable (slabSum T p q W) := by
  unfold slabSum
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ => ?_) _
  split_ifs
  · exact hW.comp (by fun_prop)
  · exact measurable_const

/-- A lower bound for the field at all times gives one for the average. -/
theorem le_slabSum (hT : 0 < T) {p q : ℕ} (hq : q ≤ p) {W : (Fin n → Plane) → ℝ}
    {w : Legs n (2 ^ p - 1)} {A : ℝ}
    (h : ∀ k : Fin (2 ^ p - 1 + 1), (k : ℕ) < 2 ^ (p - q) → A ≤ W fun i => w i k) :
    1 / T / 2 ^ q * A ≤ slabSum T p q W w := by
  have h1 : 2 ^ (p - q) ≤ 2 ^ p - 1 + 1 := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le p q)
  have h2 : (2 : ℝ) ^ p = 2 ^ q * 2 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hq]
  have h3 : 1 / T / 2 ^ q * A = 1 / T / 2 ^ p * (((2 ^ (p - q) : ℕ) : ℝ) * A) := by
    rw [h2]
    push_cast
    field_simp
  rw [h3, ← Slab.sum_ite_lt h1 A]
  unfold slabSum
  gcongr with k
  split_ifs with hk
  · exact h k hk
  · exact le_rfl

/-- The exponential moment of the time average, when the field changes the free energy by at most `e`. -/
theorem exists_gridMean_slabSum_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m n q : ℕ)
    {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {e : ℝ}
    (he : fieldTrace v L T m n W ≤ Real.exp (e / T) * fieldTrace v L T m n 0) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p →
      gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp (slabSum T p q W w))) ≤
        ENNReal.ofReal (2 * Real.exp (1 / T / 2 ^ q * e)) := by
  obtain ⟨p₀, h⟩ := exists_gridMean_slab_le hv hL hT m n q hW
  refine ⟨p₀, fun p hp hqp => (h p hp hqp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h0 : 0 < fieldTrace v L T m n 0 :=
    FieldBound.fieldTrace_pos hv.measurable hL hT m n (FieldBound.isPotential_const L n 0)
  have h1 : 0 < fieldTrace v L T m n W := FieldBound.fieldTrace_pos hv.measurable hL hT m n hW
  have h2 : fieldTrace v L T m n W / fieldTrace v L T m n 0 ≤ Real.exp (e / T) :=
    (div_le_iff₀ h0).2 he
  have h3 : (2 : ℝ) ^ (-(q : ℝ)) = (2 ^ q)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have h4 : 1 / T / 2 ^ q * e = e / T * (2 : ℝ) ^ (-(q : ℝ)) := by
    rw [h3]
    field_simp
  rw [h4, Real.exp_mul]
  gcongr

end BoseGas2D.Gas.CountBound
