-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.FieldBoundPotential

/-!
# Particle numbers at different times, and the last constants

The numbers of particles in the boxes have the same law at all times of the grid.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.CountBound

/-- The time of an event about the numbers of particles in boxes can be moved to zero. -/
theorem gridMean_count_rotate {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m : ℕ) {n j k : ℕ} (U : Finset (Fin 2 → ZMod k)) {P : ℝ → Prop} (hP : MeasurableSet {x | P x})
    [∀ x : (Fin 2 → ZMod k) → ℝ, Decidable (∀ b ∈ U, P (x b))] (a : Fin (j + 1)) :
    gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
        P ((Finset.univ.filter fun i => boxOf L k (w i a) = b).card : ℝ) then 1 else 0) =
      gridMean v L T m (fun w : Legs n j => if ∀ b ∈ U,
        P ((Finset.univ.filter fun i => boxOf L k (w i 0) = b).card : ℝ) then 1 else 0) := by
  have hV : ∀ b : Fin 2 → ZMod k, IsPotential L fun X : Fin n → Plane =>
      ((Finset.univ.filter fun i => boxOf L k (X i) = b).card : ℝ) := fun b => by
    simpa only [boxCount, Finset.mem_singleton] using FieldBound.isPotential_boxCount hL k {b} n
  refine gridMean_rotate hv hL hT m n (r := 0) a (by omega) (fun x : Fin n → Fin (0 + 1) → Plane =>
    if ∀ b ∈ U, P ((Finset.univ.filter fun i => boxOf L k (x i 0) = b).card : ℝ) then 1 else 0)
    ?_ (fun w u => ?_) fun w π => ?_
  · refine Measurable.ite ?_ measurable_const measurable_const
    have h : {x : Fin n → Fin (0 + 1) → Plane | ∀ b ∈ U,
        P ((Finset.univ.filter fun i => boxOf L k (x i 0) = b).card : ℝ)} = ⋂ b ∈ U,
          (fun x : Fin n → Fin (0 + 1) → Plane =>
            ((Finset.univ.filter fun i => boxOf L k (x i 0) = b).card : ℝ)) ⁻¹' {x | P x} := by
      ext x; simp
    rw [h]
    exact U.measurableSet_biInter fun b _ => hP.preimage
      ((hV b).measurable.comp (by fun_prop : Measurable fun (x : Fin n → Fin (0 + 1) → Plane) i => x i 0))
  · have h : ∀ b, ((Finset.univ.filter fun i => boxOf L k (w i 0 + period L (u i)) = b).card : ℝ) =
        (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card := fun b =>
      (hV b).periodic (fun i => w i 0) u
    simp only [h]
  · have h : ∀ b, ((Finset.univ.filter fun i => boxOf L k (w (π i) 0) = b).card : ℝ) =
        (Finset.univ.filter fun i => boxOf L k (w i 0) = b).card := fun b =>
      (hV b).symm π fun i => w i 0
    simp only [h]

/-- The exponential bound is smaller than any power, when the boxes are large. -/
theorem four_mul_exp_le_pow {c q K M : ℝ} {N : ℕ} (hc : 0 < c) (hq : 0 < q)
    (hK : Real.log (4 / q) / c ≤ K) (hN : 1 ≤ N) (hM : K * N ≤ M) :
    4 * Real.exp (-(c * M)) ≤ q ^ N := by
  have h1 : Real.exp (-(c * K)) ≤ q / 4 := by
    rw [← Real.le_log_iff_exp_le (by positivity), ← inv_div, Real.log_inv]
    rw [div_le_iff₀' hc] at hK
    linarith
  have h2 : (4 : ℝ) ≤ 4 ^ N := le_self_pow₀ (by norm_num) (by omega)
  calc 4 * Real.exp (-(c * M)) ≤ 4 ^ N * Real.exp (-(c * (K * N))) := by gcongr
    _ = (4 * Real.exp (-(c * K))) ^ N := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
    _ ≤ (4 * (q / 4)) ^ N := by gcongr
    _ = q ^ N := by congr 1; ring

end BoseGas2D.Gas.CountBound
