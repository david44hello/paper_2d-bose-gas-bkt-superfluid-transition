-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs
import BoseGas2D.Gas.Trotter
import BoseGas2D.Gas.Unfold
import BoseGas2D.Gas.GasLimitPartition

/-!
# From the time grid to the gas

Bounds on the time grid that are uniform in the number of steps and in the truncation of the potential
hold for the superfluid fraction and for the one-particle density matrix.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- The partition function on the time grid, with legs in the plane. -/
def gridPart (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) : ℝ≥0∞ :=
  part (planeLegs L j) (fun w w' => ∑' u, liftKernel L (1 / T / (j + 1)) u w w')
    (legEnergy v L (1 / T / (j + 1)) m) n

/-- The second moment of the horizontal winding on the time grid, not normalized. -/
def gridSecond (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → Fin (j + 1) → Plane,
    (∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
      (∏ i, liftKernel L (1 / T / (j + 1)) (u i) (w i) (w (π i))) *
        ENNReal.ofReal ((∑ i, (u i 0 : ℝ)) ^ 2)) *
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w))
        ∂(Measure.pi fun _ => planeLegs L j)

/-- The one-particle density matrix of `n + 1` particles on the time grid, not normalized. -/
def gridOpen (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) (x y : Plane) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Plane,
    (∑ π : Equiv.Perm (Fin (n + 1)), ∏ i,
      if π i = 0 then
        endWeight L (1 / T / (j + 1)) y ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
      else ∑' u, liftKernel L (1 / T / (j + 1)) u
        ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
        ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m)
        (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane)))
        ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j)

section Grid

open Limit

variable {v : ℝ → ℝ≥0∞} {L T : ℝ}

private theorem gridPart_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    gridPart v L T m j n = ENNReal.ofReal (closedSum L n (fun _ => 1)
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_closed hL n π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_one fun _ => zero_le_one
  rw [closedSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_closed_eq hv hL (by positivity) m j n]
  unfold gridPart part
  simp_rw [links_tsum_eq, ENNReal.ofReal_one]

private theorem gridSecond_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    gridSecond v L T m j n = ENNReal.ofReal (closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2)
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_closed hL n π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_sq fun _ => sq_nonneg _
  rw [closedSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_closed_eq hv hL (by positivity) m j n]
  rfl

private theorem gridOpen_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ)
    (x y : Plane) :
    gridOpen v L T m j n x y = ENNReal.ofReal (openSum L n x y
      (gridKernel (energy v L m) (1 / T / (j + 1)) j)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := sum_tsum_lintegral (fun π => isFrame_open hL n x y π)
    (isDominated_gridKernel hv L ht m j) hL ht isWeight_one fun _ => zero_le_one
  simp only [ENNReal.ofReal_one] at h
  rw [openSum, ← inv_factorial_mul_ofReal, ← h, ← lintegral_open_eq hv hL (by positivity) m j n]
  rfl

private theorem le_closedSum_of_grid (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (n : ℕ) {z : ℝ}
    (hlow : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r → ENNReal.ofReal z ≤ gridPart v L T m j n) :
    z ≤ closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  refine sub_nonneg.1 (nonneg_of_grid hv L ht (F := fun K => closedSum L n (fun _ => 1) K - z)
    (fun K K' hK hlim => (tendsto_closedSum hL ht isWeight_one hK hlim).sub_const z)
    fun m j r hr hj => sub_nonneg.2 ?_)
  have h := hlow m j r hr hj
  rw [gridPart_eq hv hL hT] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (closedSum_nonneg (isDominated_gridKernel hv L ht m j) fun _ => zero_le_one)).1 h

end Grid

/-- A lower bound for the partition function and an upper bound for the second moment of the winding
pass to the limit. -/
theorem superfluidFraction_le_of_grid {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) {z B : ℝ} (hz : 0 < z) (hB : 0 ≤ B)
    (hlow : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r → ENNReal.ofReal z ≤ gridPart v L T m j n)
    (hup : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      gridSecond v L T m j n ≤ ENNReal.ofReal B * gridPart v L T m j n) :
    0 < (partitionFunction v L T n 0).re ∧ 0 ≤ superfluidFraction v L T n ∧
      superfluidFraction v L T n ≤ L ^ 2 * T / (2 * n) * B := by
  open Limit in
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hpos := hz.trans_le (le_closedSum_of_grid hvm hL hT n hlow)
  have hK := isDominated_planeKernel (ι := Fin n) hvm L ht
  have hsecond := closedSum_nonneg (L := L) hK
    fun u : Fin n → Fin 2 → ℤ => sq_nonneg (∑ i, (u i 0 : ℝ))
  have hle : closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel v L (1 / T)) ≤
      B * closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) := by
    refine sub_nonneg.1 (nonneg_of_grid hvm L ht (F := fun K => B * closedSum L n (fun _ => 1) K -
      closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) K) (fun K K' hK hlim =>
        ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul B).sub
          (tendsto_closedSum hL ht isWeight_sq hK hlim)) fun m j r hr hj => sub_nonneg.2 ?_)
    have h := hup m j r hr hj
    rw [gridPart_eq hvm hL hT, gridSecond_eq hvm hL hT, ← ENNReal.ofReal_mul hB] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB
      (closedSum_nonneg (isDominated_gridKernel hvm L ht m j) fun _ => zero_le_one))).1 h
  have hfac : 0 ≤ L ^ 2 * T / (2 * n) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rwa [partitionFunction_zero hvm hL hT, Complex.ofReal_re]
  · rw [superfluidFraction_eq hvm hL hT n hpos]
    exact mul_nonneg hfac (div_nonneg hsecond hpos.le)
  · rw [superfluidFraction_eq hvm hL hT n hpos]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hpos).2 hle) hfac

/-- An upper bound for the one-particle density matrix passes to the limit. -/
theorem densityMatrix_le_of_grid {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (n : ℕ) (x y : Plane) {z B : ℝ} (hz : 0 < z) (hB : 0 ≤ B)
    (hlow : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r → ENNReal.ofReal z ≤ gridPart v L T m j (n + 1))
    (hup : ∀ m j r : ℕ, 1 ≤ r → j + 1 = 2 * r →
      gridOpen v L T m j n x y ≤ ENNReal.ofReal B * gridPart v L T m j (n + 1)) :
    (densityMatrix v L T n x y).im = 0 ∧ 0 ≤ (densityMatrix v L T n x y).re ∧
      (densityMatrix v L T n x y).re ≤ B := by
  open Limit in
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hpos := hz.trans_le (le_closedSum_of_grid hvm hL hT (n + 1) hlow)
  have hK := isDominated_planeKernel (ι := Fin (n + 1)) hvm L ht
  have hle : openSum L n x y (planeKernel v L (1 / T)) ≤
      B * closedSum L (n + 1) (fun _ => 1) (planeKernel v L (1 / T)) := by
    refine sub_nonneg.1 (nonneg_of_grid hvm L ht
      (F := fun K => B * closedSum L (n + 1) (fun _ => 1) K - openSum L n x y K)
      (fun K K' hK hlim => ((tendsto_closedSum hL ht isWeight_one hK hlim).const_mul B).sub
        (tendsto_openSum hL ht x y hK hlim)) fun m j r hr hj => sub_nonneg.2 ?_)
    have h := hup m j r hr hj
    rw [gridPart_eq hvm hL hT, gridOpen_eq hvm hL hT, ← ENNReal.ofReal_mul hB] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB
      (closedSum_nonneg (isDominated_gridKernel hvm L ht m j) fun _ => zero_le_one))).1 h
  rw [densityMatrix_eq hvm hL hT, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg (openSum_nonneg hK) hpos.le, (div_le_iff₀ hpos).2 hle⟩

end BoseGas2D.Gas
