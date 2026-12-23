-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundArm

import BoseGas2D.Gas.LoopBoundsHeat
import BoseGas2D.Gas.InsertionPeriodic

/-!
# The Gaussian mass of a unit disk on the torus

Upper and lower bounds for the mass that a Gaussian law gives to a unit disk, and the law of
one position
of a free arm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

/-- The points within the distance one of `c` on the torus. -/
def unitDisk (L : ℝ) (c : Plane) : Set Plane := {y | torusNorm L (y - c) ≤ 1}

theorem measurableSet_unitDisk (L : ℝ) (c : Plane) : MeasurableSet (unitDisk L c) :=
  measurableSet_le ((Unfold.measurable_torusNorm L).comp (measurable_id.sub_const c))
    measurable_const

theorem measurable_indicator_unitDisk (L : ℝ) (c : Plane) :
    Measurable ((unitDisk L c).indicator (1 : Plane → ℝ≥0∞)) :=
  measurable_one.indicator (measurableSet_unitDisk L c)

/-- The area of the disk on the torus. -/
theorem lintegral_cell_unitDisk_le {L : ℝ} (hL : 0 < L) (c : Plane) :
    ∫⁻ x in cell L, (unitDisk L c).indicator 1 x ≤ ENNReal.ofReal Real.pi := by
  have hm : Measurable ((Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet
  calc ∫⁻ x in cell L, (unitDisk L c).indicator 1 x
      ≤ ∫⁻ x in cell L, ∑' u : Fin 2 → ℤ,
          (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) (x + period L u) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ unitDisk L c
        · obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL (x - c)
          refine le_trans ?_ (ENNReal.le_tsum u)
          have hx' : x + period L u ∈ Metric.closedBall c 1 := by
            rw [mem_closedBall_iff_norm, add_sub_right_comm, ← hu]
            exact hx
          rw [indicator_of_mem hx, indicator_of_mem hx']
          rfl
        · rw [indicator_of_notMem hx]
          exact zero_le
    _ = ∫⁻ x, (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) x := by
        have hmu : ∀ u : Fin 2 → ℤ, Measurable fun x : Plane =>
            (Metric.closedBall c 1).indicator (1 : Plane → ℝ≥0∞) (x + period L u) := fun u =>
          hm.comp (measurable_add_const _)
        rw [lintegral_tsum fun u => (hmu u).aemeasurable, ← LoopBounds.lintegral_eq_tsum_cell hL]
    _ = ENNReal.ofReal Real.pi := by
        rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
          EuclideanSpace.volume_closedBall_fin_two]
        simp

/-- The mass of the disk under a Gaussian law at the time `t`. -/
theorem lintegral_heat_unitDisk_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t ≤ L ^ 2)
    (c m : Plane) :
    ∫⁻ y, ENNReal.ofReal (heat t (y - m)) * (unitDisk L c).indicator 1 y ≤
      ENNReal.ofReal (4 / t * Real.pi) := by
  have hp : LoopBounds.Periodic L ((unitDisk L c).indicator 1) := by
    intro u x
    have : x + period L u ∈ unitDisk L c ↔ x ∈ unitDisk L c := by
      unfold unitDisk
      rw [mem_ofPred_eq, mem_ofPred_eq, add_sub_right_comm, Unfold.torusNorm_add_period]
    by_cases hx : x ∈ unitDisk L c
    · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]; rfl
    · rw [indicator_of_notMem hx, indicator_of_notMem (this.not.2 hx)]
  rw [← LoopBounds.lintegral_cell_pheat_mul hL t m (measurable_indicator_unitDisk L c) hp]
  calc ∫⁻ x in cell L, LoopBounds.pheat L t (x - m) * (unitDisk L c).indicator 1 x
      ≤ ∫⁻ x in cell L, ENNReal.ofReal (4 / t) * (unitDisk L c).indicator 1 x :=
        lintegral_mono fun x => mul_le_mul_left ((LoopBounds.pheat_le_zero hL ht _).trans
          (LoopBounds.pheat_zero_le hL ht htL)) _
    _ ≤ ENNReal.ofReal (4 / t) * ENNReal.ofReal Real.pi := by
        rw [lintegral_const_mul _ (measurable_indicator_unitDisk L c)]
        exact mul_le_mul_right (lintegral_cell_unitDisk_le hL c) _
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- **Upper bound.** -/
theorem tube_upper {L t σ : ℝ} (hL : 0 < L) (ht : 1 ≤ t) (hσ1 : t / 4 ≤ σ) (hσ2 : σ ≤ t)
    (htL : 2 * t ≤ L ^ 2) (c m : Plane) :
    ∫⁻ y, ENNReal.ofReal (heat σ (y - m)) * (unitDisk L c).indicator 1 y ≤
      ENNReal.ofReal (32 * Real.pi / t * Real.exp (-torusNorm L (c - m) ^ 2 / (16 * t))) := by
  have ht0 : 0 < t := by linarith
  have hσ0 : 0 < σ := by linarith
  have hpi := Real.pi_pos
  set D := torusNorm L (c - m) with hD
  have hD0 : 0 ≤ D := Unfold.torusNorm_nonneg _ _
  have key : ∀ y, ENNReal.ofReal (heat σ (y - m)) * (unitDisk L c).indicator 1 y ≤
      ENNReal.ofReal (16 * Real.exp (-D ^ 2 / (16 * t))) *
        (ENNReal.ofReal (heat (2 * t) (y - m)) * (unitDisk L c).indicator 1 y) := by
    intro y
    by_cases hy : y ∈ unitDisk L c
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one, mul_one,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL (y - c)
      have hy1 : ‖y - c + period L u‖ ≤ 1 := hu ▸ hy
      have hDn : D ≤ ‖y - m‖ + 1 := by
        refine (Insertion.torusNorm_le L (c - m) (-u)).trans ?_
        rw [show c - m + period L (-u) = (y - m) - (y - c + period L u) by
          rw [Unfold.period_neg]; abel]
        exact (norm_sub_le _ _).trans (by linarith)
      set n := ‖y - m‖ with hn
      have hn0 : 0 ≤ n := norm_nonneg _
      have hD2 : D ^ 2 ≤ 2 * n ^ 2 + 2 := by nlinarith [sq_nonneg (n - 1)]
      have h1 : heat σ (y - m) ≤ (Real.pi * t)⁻¹ * Real.exp (-n ^ 2 / (4 * t)) := by
        unfold heat
        refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        · refine inv_anti₀ (by positivity) ?_
          nlinarith
        · rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      have h2 : Real.exp (-n ^ 2 / (4 * t)) ≤
          2 * Real.exp (-D ^ 2 / (16 * t)) * Real.exp (-n ^ 2 / (4 * (2 * t))) := by
        have h3 : Real.exp (1 / 8) ≤ 2 := by
          have := Real.exp_one_lt_d9
          have h4 : Real.exp (1 / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by norm_num)
          have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
        have h6 : -n ^ 2 / (4 * t) ≤ 1 / 8 + (-D ^ 2 / (16 * t) + -n ^ 2 / (4 * (2 * t))) := by
          have h7 : 1 / 8 + (-D ^ 2 / (16 * t) + -n ^ 2 / (4 * (2 * t))) - -n ^ 2 / (4 * t) =
              (2 * t + (2 * n ^ 2 - D ^ 2)) / (16 * t) := by
            field_simp
            ring
          have h8 : 0 ≤ (2 * t + (2 * n ^ 2 - D ^ 2)) / (16 * t) :=
            div_nonneg (by linarith) (by positivity)
          linarith
        refine (Real.exp_le_exp.2 h6).trans ?_
        rw [Real.exp_add, Real.exp_add, ← mul_assoc]
        gcongr
      calc heat σ (y - m) ≤ (Real.pi * t)⁻¹ * Real.exp (-n ^ 2 / (4 * t)) := h1
        _ ≤ (Real.pi * t)⁻¹ *
            (2 * Real.exp (-D ^ 2 / (16 * t)) * Real.exp (-n ^ 2 / (4 * (2 * t)))) := by gcongr
        _ = 16 * Real.exp (-D ^ 2 / (16 * t)) * heat (2 * t) (y - m) := by
            unfold heat
            rw [← hn]
            field_simp
            ring
    · rw [indicator_of_notMem hy]
      simp
  refine (lintegral_mono key).trans ?_
  have hm : Measurable fun y => ENNReal.ofReal (heat (2 * t) (y - m)) *
      (unitDisk L c).indicator 1 y :=
    Measurable.mul (by fun_prop) (measurable_indicator_unitDisk L c)
  rw [lintegral_const_mul _ hm]
  refine (mul_le_mul_right (lintegral_heat_unitDisk_le hL (by positivity) htL c m) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

/-- **Lower bound.** -/
theorem disk_lower {L t σ Γ : ℝ} (ht : 0 < t) (hσ1 : t / 2 ≤ σ) (hσ2 : σ ≤ t) (c m : Plane)
    (u : Fin 2 → ℤ) (hc : ‖c - period L u - m‖ + 1 ≤ Γ * √t) :
    ENNReal.ofReal (Real.exp (-(Γ ^ 2 / 2)) / (4 * t)) ≤
      ∫⁻ y, ENNReal.ofReal (heat σ (y - m)) * (unitDisk L c).indicator 1 y := by
  have hσ0 : 0 < σ := by linarith
  have hpi := Real.pi_pos
  set B := Metric.closedBall (c - period L u) 1 with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hlow : ∀ y ∈ B, (4 * Real.pi * t)⁻¹ * Real.exp (-(Γ ^ 2 / 2)) ≤ heat σ (y - m) := by
    intro y hy
    rw [hB, mem_closedBall_iff_norm] at hy
    have h1 : ‖y - m‖ ≤ Γ * √t := by
      rw [show y - m = (y - (c - period L u)) + (c - period L u - m) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    have h2 : ‖y - m‖ ^ 2 ≤ Γ ^ 2 * t := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt ht.le]
    unfold heat
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · exact inv_anti₀ (by positivity) (by gcongr)
    · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_nonneg Γ, mul_le_mul_of_nonneg_left hσ1 (sq_nonneg Γ)]
  calc ENNReal.ofReal (Real.exp (-(Γ ^ 2 / 2)) / (4 * t))
      = ∫⁻ _ in B, ENNReal.ofReal ((4 * Real.pi * t)⁻¹ * Real.exp (-(Γ ^ 2 / 2))) := by
        rw [setLIntegral_const, hB, EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_one,
          one_pow, one_mul, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ ∫⁻ y in B, ENNReal.ofReal (heat σ (y - m)) :=
        setLIntegral_mono' hBm fun y hy => ENNReal.ofReal_le_ofReal (hlow y hy)
    _ = ∫⁻ y, B.indicator (fun y => ENNReal.ofReal (heat σ (y - m))) y :=
        (lintegral_indicator hBm _).symm
    _ ≤ _ := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ B
        · have hy' : y ∈ unitDisk L c := by
            refine (Insertion.torusNorm_le L (y - c) u).trans ?_
            rw [hB, mem_closedBall_iff_norm] at hy
            rwa [show y - c + period L u = y - (c - period L u) by abel]
          rw [indicator_of_mem hy, indicator_of_mem hy', Pi.one_apply, mul_one]
        · rw [indicator_of_notMem hy]
          exact zero_le

/-- The point at the time `k h` on the segment from `a` to `z`, for an arm of `n + 1` steps. -/
def meanPoint (n : ℕ) (a z : Plane) (k : ℕ) : Plane := a + ((k : ℝ) / (n + 1)) • (z - a)

/-- The law of the position of an arm of`n + 1` steps after `i + 1` steps. -/
theorem lintegral_bridge {h : ℝ} (hh : 0 < h) (n i : ℕ) (hi : i < n) (a z : Plane)
    {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ENNReal.ofReal (heat ((i + 1) * h) (y - a)) *
        (ENNReal.ofReal (heat ((n - i) * h) (z - y)) * g y) =
      ENNReal.ofReal (heat ((n + 1) * h) (z - a)) *
        ∫⁻ y, ENNReal.ofReal (heat ((i + 1) * h * ((n - i) * h) / ((n + 1) * h))
          (y - meanPoint n a z (i + 1))) * g y := by
  have hni : (0 : ℝ) < n - i := by
    have : (i : ℝ) < n := by exact_mod_cast hi
    linarith
  have h1 : 0 < ((i : ℝ) + 1) * h := by positivity
  have h2 : 0 < ((n : ℝ) - i) * h := by positivity
  have h3 : ((i : ℝ) + 1) * h + (n - i) * h = (n + 1) * h := by ring
  have h4 : ((n + 1) * h)⁻¹ • ((((n : ℝ) - i) * h) • a + (((i : ℝ) + 1) * h) • z) =
      meanPoint n a z (i + 1) := by
    ext l
    simp only [meanPoint, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Unfold.heat_nonneg h1 _), Unfold.heat_mul_heat h1 h2, h3,
    h4, ENNReal.ofReal_mul (Unfold.heat_nonneg (by positivity) _), mul_assoc]

end BoseGas2D.Gas.ContactBound
