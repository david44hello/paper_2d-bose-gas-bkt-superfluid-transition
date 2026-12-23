-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
public import BoseGas2D.Gas.Cut
public import BoseGas2D.Gas.CutPath
import BoseGas2D.Gas.UnfoldGrid
import BoseGas2D.Gas.GasLimitPartition
import BoseGas2D.Gas.ArmsCutPath
import BoseGas2D.Gas.ArmsCutShift

/-!
# The law of the arms at given anchors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- The integral of `Φ` over all first arms from `A` and second arms to `b`, `j' + 1` steps of length
`h` each, with their interactions and integrated over the middle points. -/
def armsMean (v : ℝ → ℝ≥0∞) (L h : ℝ) (m j' : ℕ) {n : ℕ} (A b : Fin n → Plane)
    (Φ : (Fin n → Fin (j' + 1) → Plane) → (Fin n → Fin (j' + 1) → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, Cut.pathInt (energy v L m) h j' A y fun P => Cut.pathInt (energy v L m) h j' y b fun Q => Φ P Q

namespace ArmsCut

open Cut

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n : ℕ}

private theorem step_pos (hT : 0 < T) (j : ℕ) : 0 < 1 / T / ((j : ℝ) + 1) := by positivity

private theorem restWeight_eq (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j r : ℕ) (b A : Fin n → Plane) :
    restWeight v L T m j r b A =
      ∑' g : Move n, armsKernel v L T m j (j + 1 - 2 * r) b (move L g A) :=
  (tsum_move fun g => armsKernel v L T m j (j + 1 - 2 * r) b (move L g A)).symm

private theorem lintegral_legsWeight (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n j : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n =
      ∫⁻ w : Legs n j, legsWeight v L T m w ∂Measure.pi fun _ => planeLegs L j := by
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  unfold gridPart part
  rw [← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
  rfl

private theorem legsWeight_eq (v : ℝ → ℝ≥0∞) (L T : ℝ) (m : ℕ) {j : ℕ} (w : Legs n j) :
    legsWeight v L T m w = ∑' g : Move n,
      (∏ i, liftKernel L (1 / T / (j + 1)) (g.shift i) (w i) (w (g.perm i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w)) := by
  rw [ENNReal.tsum_mul_right, tsum_move, legsWeight]
  simp_rw [Limit.links_tsum_eq, mul_one]

private theorem gridPart_ne_top (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j n : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n ≠ ∞ := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have h := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π)
    (Limit.isDominated_gridKernel hv L ht m j) hL ht Limit.isWeight_one fun _ => zero_le_one
  have h2 := Limit.lintegral_closed_eq hv hL (step_pos hT j) m j n fun _ => 1
  rw [ENNReal.ofReal_one] at h
  rw [lintegral_legsWeight]
  unfold legsWeight
  simp_rw [Limit.links_tsum_eq]
  rw [h2, h]
  exact ENNReal.ofReal_ne_top

/-- The mean over the arms depends measurably on the anchors. -/
private theorem measurable_armsMean (hv : Measurable v) (L h : ℝ) (m j' : ℕ)
    {Φ : (Fin n → Fin (j' + 1) → Plane) → (Fin n → Fin (j' + 1) → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hΦ : Measurable fun x : (Fin n → Fin (j' + 1) → Plane) × (Fin n → Fin (j' + 1) → Plane) ×
      (Fin n → Plane) => Φ x.1 x.2.1 x.2.2) :
    Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      armsMean v L h m j' p.1 p.2 fun P Q => Φ P Q p.2 := by
  have h1 := (measurable_first (Unfold.measurable_energy hv L m) h hΦ).lintegral_prod_right'
    (ν := volume)
  exact h1

/-- The integral over the legs in terms of the cut. -/
private theorem lintegral_legsWeight_arms (hv : Measurable v) (hT : 0 < T) (m j j' : ℕ)
    (hj : 2 * (j' + 1) ≤ j)
    {Φ : (Fin n → Fin (j' + 1) → Plane) → (Fin n → Fin (j' + 1) → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hΦ : Measurable fun x : (Fin n → Fin (j' + 1) → Plane) × (Fin n → Fin (j' + 1) → Plane) ×
      (Fin n → Plane) => Φ x.1 x.2.1 x.2.2) :
    ∫⁻ w : Legs n j, legsWeight v L T m w * Φ (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) (fun i => secondAnchor hj (w i))
          ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
        restWeight v L T m j (j' + 1) b A * armsMean v L (1 / T / (j + 1)) m j' A b fun P Q => Φ P Q b := by
  have hU := Unfold.measurable_energy (ι := Fin n) hv L m
  have hU0 := Unfold.energy_nonneg (ι := Fin n) v L m
  have hh := step_pos hT j
  have hΨ : Measurable fun w : Fin n → Fin (j + 1) → Plane => Φ (fun i => firstArm hj (w i))
      (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i) := by
    have h1 : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        ((fun i => firstArm hj (w i), fun i => secondArm hj (w i), fun i => secondAnchor hj (w i)) :
          (Fin n → Fin (j' + 1) → Plane) × (Fin n → Fin (j' + 1) → Plane) × (Fin n → Plane)) := by
      unfold firstArm secondArm secondAnchor
      fun_prop
    exact hΦ.comp h1
  have hterm : ∀ g : Move n, Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      (∏ i, liftKernel L (1 / T / (j + 1)) (g.shift i) (w i) (w (g.perm i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L (1 / T / (j + 1)) m) w)) *
          Φ (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
            fun i => secondAnchor hj (w i) := fun g =>
    (Unfold.measurable_gasWeight hv L _ m j n g.perm g.shift).mul hΨ
  simp_rw [legsWeight_eq, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun g => (hterm g).aemeasurable]
  simp_rw [lintegral_legs_eq hv m j n _ _ hΨ]
  -- the rest of the period for one move
  have hR : ∀ g : Move n, Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      armsKernel v L T m j (j + 1 - 2 * (j' + 1)) p.2 (move L g p.1) := fun g =>
    (measurable_ofReal_gridKernel hU _ _).comp
      (measurable_snd.prodMk ((measurable_move L g).comp measurable_fst))
  have hM := measurable_armsMean hv L (1 / T / (j + 1)) m j' hΦ
  have hcut : ∀ (g : Move n) (A : Fin n → Plane),
      pathInt (energy v L m) (1 / T / (j + 1)) j A (fun i => A (g.perm i) + period L (g.shift i))
        (fun w => Φ (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i))
          fun i => secondAnchor hj (w i)) =
      ∫⁻ b, armsKernel v L T m j (j + 1 - 2 * (j' + 1)) b (move L g A) *
        armsMean v L (1 / T / (j + 1)) m j' A b fun P Q => Φ P Q b := by
    intro g A
    have h1 := pathInt_split_two (l := j - 2 * (j' + 1)) (l' := j - (j' + 1)) (j := j) hU hU0 hh
      (by omega) (by omega) (by omega) (by omega) A (fun i => A (g.perm i) + period L (g.shift i)) hΦ
    have h2 : (⟨2 * (j' + 1), by omega⟩ : Fin (j + 1)) = ⟨j' + 1 + (j' + 1 + 0), by omega⟩ :=
      Fin.ext (by simp; omega)
    unfold armsKernel armsMean
    rw [show j + 1 - 2 * (j' + 1) - 1 = j - 2 * (j' + 1) by omega]
    refine Eq.trans ?_ h1
    congr 1
    funext w
    congr 1
    funext i
    exact congrArg (w i) h2
  simp_rw [hcut]
  have hA : ∀ g : Move n, Measurable fun A : Fin n → Plane =>
      ∫⁻ b, armsKernel v L T m j (j + 1 - 2 * (j' + 1)) b (move L g A) *
        armsMean v L (1 / T / (j + 1)) m j' A b fun P Q => Φ P Q b := fun g =>
    ((hR g).mul hM).lintegral_prod_right'
  rw [← lintegral_tsum fun g => (hA g).aemeasurable]
  refine lintegral_congr fun A => ?_
  simp_rw [restWeight_eq, ← ENNReal.tsum_mul_right]
  exact (lintegral_tsum fun g => (((hR g).mul hM).comp measurable_prodMk_left).aemeasurable).symm

/-- The one-particle density matrix as an integral over the cell. -/
private theorem gridOpen_eq (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m n j : ℕ)
    (x x' : Plane) :
    (n ! : ℝ≥0∞) * gridOpen v L T m j n x x' =
      ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        openKernel v L (1 / T / (j + 1)) m j x x' Y := by
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 := Limit.lintegral_open_eq hv hL (step_pos hT j) m j n x x'
  rw [gridOpen, ← mul_assoc, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), one_mul, h1]
  simp_rw [mul_one, openKernel]
  have hm : ∀ g : Move (n + 1), Measurable fun Y : Fin n → Plane =>
      ENNReal.ofReal (gridKernel (energy v L m) (1 / T / (j + 1)) j
        (Fin.cons x Y : Fin (n + 1) → Plane) (move L g (Fin.cons x' Y : Fin (n + 1) → Plane))) :=
    fun g => (measurable_ofReal_gridKernel (Unfold.measurable_energy hv L m) _ j).comp
      ((Limit.measurable_cons n x).prodMk ((measurable_move L g).comp (Limit.measurable_cons n x')))
  rw [lintegral_tsum fun g => (hm g).aemeasurable, tsum_move]
  rfl

end ArmsCut

/-- A mean value of a function of the arms near the cut in terms of the cut. -/
theorem gridMean_eq_arms {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j j' : ℕ) (hj : 2 * (j' + 1) ≤ j)
    (Φ : (Fin n → Fin (j' + 1) → Plane) → (Fin n → Fin (j' + 1) → Plane) → (Fin n → Plane) → ℝ≥0∞)
    (hΦ : Measurable fun x : (Fin n → Fin (j' + 1) → Plane) × (Fin n → Fin (j' + 1) → Plane) ×
      (Fin n → Plane) => Φ x.1 x.2.1 x.2.2) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n * gridMean v L T m (fun w : Legs n j =>
        Φ (fun i => firstArm hj (w i)) (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) =
      ∫⁻ A in {A : Fin n → Plane | ∀ i, A i ∈ cell L}, ∫⁻ b,
        restWeight v L T m j (j' + 1) b A * armsMean v L (1 / T / (j + 1)) m j' A b fun P Q => Φ P Q b := by
  open ArmsCut in
  rw [← lintegral_legsWeight_arms hv.measurable hT m j j' hj hΦ, gridMean, ← mul_assoc]
  by_cases h0 : (n ! : ℝ≥0∞) * gridPart v L T m j n = 0
  · rw [h0, zero_mul, zero_mul]
    have hm : Measurable fun w : Legs n j => legsWeight v L T m w := by
      simp_rw [legsWeight_eq]
      exact Measurable.ennreal_tsum fun g =>
        Unfold.measurable_gasWeight hv.measurable L _ m j n g.perm g.shift
    rw [lintegral_legsWeight, lintegral_eq_zero_iff hm] at h0
    symm
    rw [lintegral_eq_zero_of_ae_eq_zero]
    filter_upwards [h0] with w hw
    have hw' : legsWeight v L T m w = 0 := hw
    rw [hw', zero_mul]
    rfl
  · rw [ENNReal.mul_inv_cancel h0 (gridPart_ne_top hv.measurable hL hT m j n), one_mul]

/-- The one-particle density matrix depends on the difference of its arguments only. -/
theorem gridOpen_translate {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j : ℕ) (x z : Plane) : gridOpen v L T m j n x (x + z) = gridOpen v L T m j n 0 z := by
  open ArmsCut in
  have hvm := hv.measurable
  have hh := step_pos hT j
  have h0 : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [← ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _), gridOpen_eq hvm hL hT,
    gridOpen_eq hvm hL hT, ← setLIntegral_cell_translate hL
      (measurable_openKernel hvm L _ m j x (x + z)) (openKernel_period hvm hL hh m j x (x + z)) x]
  refine lintegral_congr fun Y => ?_
  have h1 := openKernel_translate hvm L hh m j 0 z x Y
  rwa [zero_add, add_comm z x] at h1

end BoseGas2D.Gas
