-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundStep

/-!
# Convex combinations of fields

The logarithm of the partition function is convex in the field. A combination of fields with weights of
sum at most one costs at most the same combination of the prices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltPrice

open FieldBound (isPotential_sub isPotential_energy isPotential_const)

/-- The partition function decreases in the potential. -/
theorem boseTrace_anti {L : ℝ} (hL : 0 < L) {n : ℕ} {U U' : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (hU' : IsPotential L U') {t : ℝ} (ht : 0 < t) (h : ∀ X, U X ≤ U' X) :
    boseTrace L n U' t ≤ boseTrace L n U t := by
  refine (ENNReal.ofReal_le_ofReal_iff (boseTrace_pos hL hU ht).le).1 ?_
  exact (boseTrace_le_region hL hU' ht).trans ((boseRegion_anti hL hU hU' ht fun X _ => h X).trans
    (boseRegion_le_trace hL hU ht _))

/-- The partition function increases in the field. -/
theorem fieldTrace_mono {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m : ℕ) {n : ℕ} {W W' : (Fin n → Plane) → ℝ} (hW : IsPotential L W) (hW' : IsPotential L W')
    (h : ∀ X, W X ≤ W' X) : fieldTrace v L T m n W ≤ fieldTrace v L T m n W' :=
  boseTrace_anti hL (isPotential_sub (isPotential_energy hv L m n) hW')
    (isPotential_sub (isPotential_energy hv L m n) hW) (by positivity)
    fun X => sub_le_sub_left (h X) _

/-- **Convex combinations of fields.** -/
theorem fieldTrace_mix {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {α : Type*} [Fintype α] {W : α → (Fin n → Plane) → ℝ} (hW : ∀ a, IsPotential L (W a))
    {E θ : α → ℝ} (hθ : ∀ a, 0 ≤ θ a) (hθ1 : ∑ a, θ a ≤ 1)
    (h : ∀ a, fieldTrace v L T m n (W a) ≤ Real.exp (E a) * fieldTrace v L T m n 0) :
    fieldTrace v L T m n (fun X => ∑ a, θ a * W a X) ≤
      Real.exp (∑ a, θ a * E a) * fieldTrace v L T m n 0 := by
  have hU0 := isPotential_energy hv L m n
  have ht : 0 < 1 / T := by positivity
  have hzero : fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
    simp [fieldTrace]
  have hZ : 0 < fieldTrace v L T m n 0 := by
    rw [hzero]
    exact boseTrace_pos hL hU0 ht
  let U : Option α → (Fin n → Plane) → ℝ := fun o =>
    o.elim (energy v L m) fun a X => energy v L m X - W a X
  let w : Option α → ℝ := fun o => o.elim (1 - ∑ a, θ a) θ
  have hU : ∀ o, IsPotential L (U o) := by
    rintro (_ | a)
    · exact hU0
    · exact isPotential_sub hU0 (hW a)
  have hw : ∀ o, 0 ≤ w o := by
    rintro (_ | a)
    · exact sub_nonneg.2 hθ1
    · exact hθ a
  have hw1 : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]
    simp [w]
  have h1 := boseTrace_convex hL hU ht hw hw1
  have h2 : (fun X => ∑ o, w o * U o X) = fun X => energy v L m X - ∑ a, θ a * W a X := by
    funext X
    rw [Fintype.sum_option]
    simp only [w, U, Option.elim, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [h2, Fintype.prod_option] at h1
  refine h1.trans ?_
  simp only [w, U, Option.elim]
  have h3 : ∀ a, boseTrace L n (fun X => energy v L m X - W a X) (1 / T) ^ θ a ≤
      Real.exp (θ a * E a) * fieldTrace v L T m n 0 ^ θ a := fun a => by
    refine (Real.rpow_le_rpow (boseTrace_pos hL (hU (some a)) ht).le (h a) (hθ a)).trans
      (le_of_eq ?_)
    rw [Real.mul_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul, mul_comm (E a)]
  rw [← hzero]
  calc _ ≤ fieldTrace v L T m n 0 ^ (1 - ∑ a, θ a) *
        ∏ a, (Real.exp (θ a * E a) * fieldTrace v L T m n 0 ^ θ a) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hZ.le _)
        exact Finset.prod_le_prod₀
          (fun a _ => Real.rpow_nonneg (boseTrace_pos hL (hU (some a)) ht).le _) fun a _ => h3 a
    _ = _ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.rpow_sum_of_pos hZ,
          mul_left_comm, ← Real.rpow_add hZ, sub_add_cancel, Real.rpow_one]

end BoseGas2D.Gas.TiltPrice
