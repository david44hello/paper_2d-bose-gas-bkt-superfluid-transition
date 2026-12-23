-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SlabPaths
public import BoseGas2D.Gas.Chessboard
public import BoseGas2D.Gas.GasLimitPartition

/-!
# Integrals over paths as traces of kernels on the torus

The integral over the closed paths with periodic symmetric factors is the trace of a product of
symmetric kernels on the cell. For factors that do not depend on the time it is the sum of the traces of
the kernel on the time grid over all permutations and shifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

open Unfold Chessboard

variable {n : ℕ} {L h : ℝ}

/-- The kernel of `j + 1` steps with the factor `E k` at the beginning of the step `k`, closed by the
sum over the action. -/
def chainK (L h : ℝ) : ℕ → (ℕ → (Fin n → Plane) → ℝ≥0∞) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞
  | 0, E, X, Y => E 0 X * closeK L h X Y
  | j + 1, E, X, Y => E 0 X * ∫⁻ Z, stepK h X Z * chainK L h j (fun k => E (k + 1)) Z Y

/-! ### Paths -/

/-- The weight of a path that ends at `Y`. -/
def openWeight (L h : ℝ) (E : ℕ → (Fin n → Plane) → ℝ≥0∞) (Y : Fin n → Plane) {j : ℕ}
    (X : Fin (j + 1) → Fin n → Plane) : ℝ≥0∞ :=
  steps h X * closeK L h (X (Fin.last j)) Y * ∏ k : Fin (j + 1), E k (X k)

theorem measurable_openWeight' (hL : 0 < L) (hh : 0 < h) {E : ℕ → (Fin n → Plane) → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) (Y : Fin n → Plane) (j : ℕ) :
    Measurable fun X : Fin (j + 1) → Fin n → Plane => openWeight L h E Y X := by
  unfold openWeight
  exact ((measurable_steps' h j).mul (measurable_closeK hL hh (measurable_pi_apply _)
    measurable_const)).mul (measurable_factors hE j)

theorem openWeight_cons (E : ℕ → (Fin n → Plane) → ℝ≥0∞) (Y Z : Fin n → Plane) {j : ℕ}
    (X : Fin (j + 1) → Fin n → Plane) :
    openWeight L h E Y (Fin.cons Z X : Fin (j + 1 + 1) → Fin n → Plane) =
      E 0 Z * (stepK h Z (X 0) * openWeight L h (fun k => E (k + 1)) Y X) := by
  unfold openWeight
  rw [steps_cons, Fin.prod_univ_succ, ← Fin.succ_last]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  ring

theorem lintegral_openWeight (hL : 0 < L) (hh : 0 < h) (Y : Fin n → Plane) :
    ∀ (j : ℕ) {E : ℕ → (Fin n → Plane) → ℝ≥0∞} (_ : ∀ k, Measurable (E k)) (X : Fin n → Plane),
      ∫⁻ Q : Fin j → Fin n → Plane,
        openWeight L h E Y (Fin.cons X Q : Fin (j + 1) → Fin n → Plane) = chainK L h j E X Y
  | 0, E, _, X => by
    rw [volume_pi, lintegral_pi_isEmpty _ _ Fin.elim0]
    simp [openWeight, steps, chainK, mul_comm]
  | j + 1, E, hE, X => by
    have hm := measurable_openWeight' hL hh (fun k => hE (k + 1)) Y j
    have hm1 : Measurable fun Q : Fin (j + 1) → Fin n → Plane =>
        stepK h X (Q 0) * openWeight L h (fun k => E (k + 1)) Y Q :=
      measurable_mul (by fun_prop) hm
    simp_rw [openWeight_cons]
    rw [lintegral_const_mul _ hm1, volume_pi, lintegral_pi_cons _ hm1, chainK]
    congr 1
    refine lintegral_congr fun Z => ?_
    simp only [Fin.cons_zero]
    have hm2 : Measurable fun Q : Fin j → Fin n → Plane =>
        openWeight L h (fun k => E (k + 1)) Y (Fin.cons Z Q : Fin (j + 1) → Fin n → Plane) :=
      hm.comp (measurable_cons measurable_const measurable_id)
    rw [lintegral_const_mul _ hm2, ← lintegral_openWeight hL hh Y j (fun k => hE (k + 1)) Z]
    rfl

/-- The integral over the closed paths. -/
theorem lintegral_pathWeight (hL : 0 < L) (hh : 0 < h) (j : ℕ)
    {E : ℕ → (Fin n → Plane) → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) :
    ∫⁻ X : Fin (j + 1) → Fin n → Plane, pathWeight L h E X ∂pathM L n j =
      ∫⁻ X, chainK L h j E X X ∂cellConf L n := by
  rw [lintegral_pathM_cons L j (measurable_pathWeight hL hh hE j)]
  refine lintegral_congr fun X => ?_
  rw [← lintegral_openWeight hL hh X j hE X]
  rfl

/-! ### Kernels on the cell -/

/-- One step on the torus, symmetrized, with a factor at its beginning. -/
def symKer (hL : 0 < L) (hh : 0 < h) {E : (Fin n → Plane) → ℝ≥0∞} (hE : Measurable E) :
    Ker (cellConf L n) :=
  ⟨fun X Y => E X * ((n ! : ℝ≥0∞)⁻¹ * closeK L h X Y),
    (hE.comp measurable_fst).mul
      ((measurable_closeK hL hh measurable_fst measurable_snd).const_mul _)⟩

theorem symKer_apply (hL : 0 < L) (hh : 0 < h) {E : (Fin n → Plane) → ℝ≥0∞} (hE : Measurable E)
    (X Y : Fin n → Plane) :
    (symKer hL hh hE).1 X Y = E X * ((n ! : ℝ≥0∞)⁻¹ * closeK L h X Y) := rfl

theorem factorial_ne_zero' (n : ℕ) : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero

theorem factorial_mul_inv (n : ℕ) (a : ℝ≥0∞) : (n ! : ℝ≥0∞) * ((n ! : ℝ≥0∞)⁻¹ * a) = a := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel (factorial_ne_zero' n) (ENNReal.natCast_ne_top _), one_mul]

theorem isInv_rightProd (hL : 0 < L) (hh : 0 < h) {E : ℕ → (Fin n → Plane) → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) (hEi : ∀ k, IsInv L (E k)) (j : ℕ) (Y : Fin n → Plane) :
    IsInv L fun X => (rightProd j fun k => symKer hL hh (hE k)).1 X Y := by
  intro π u X
  have h1 : ∀ Z, closeK L h (act L π u X) Z = closeK L h X Z := fun Z =>
    closeK_act_left h Z π u X
  cases j with
  | zero =>
    change (symKer hL hh (hE 0)).1 _ _ = (symKer hL hh (hE 0)).1 _ _
    rw [symKer_apply, symKer_apply, hEi, h1]
  | succ j =>
    change ∫⁻ Z, (symKer hL hh (hE 0)).1 _ Z * _ ∂_ = ∫⁻ Z, (symKer hL hh (hE 0)).1 _ Z * _ ∂_
    simp_rw [symKer_apply, hEi 0 π u X, h1]

theorem chainK_eq (hL : 0 < L) (hh : 0 < h) (Y : Fin n → Plane) :
    ∀ (j : ℕ) {E : ℕ → (Fin n → Plane) → ℝ≥0∞} (hE : ∀ k, Measurable (E k))
      (_ : ∀ k, IsInv L (E k)) (X : Fin n → Plane),
      chainK L h j E X Y =
        (n ! : ℝ≥0∞) * (rightProd j fun k => symKer hL hh (hE k)).1 X Y
  | 0, E, hE, _, X => by
    change E 0 X * closeK L h X Y = _ * (E 0 X * ((n ! : ℝ≥0∞)⁻¹ * closeK L h X Y))
    rw [mul_left_comm, factorial_mul_inv]
  | j + 1, E, hE, hEi, X => by
    set B : Ker (cellConf L n) := rightProd j fun k => symKer hL hh (hE (k + 1)) with hB
    have hBm : Measurable fun Z => B.1 Z Y := B.measurable_comp measurable_id measurable_const
    have hcm : Measurable fun Z => closeK L h X Z * B.1 Z Y :=
      (measurable_closeK hL hh measurable_const measurable_id).mul hBm
    have hBi : IsInv L fun Z => (n ! : ℝ≥0∞) * B.1 Z Y := fun π u Z =>
      congrArg _ (isInv_rightProd hL hh (fun k => hE (k + 1)) (fun k => hEi (k + 1)) j Y π u Z)
    change E 0 X * ∫⁻ Z, stepK h X Z * chainK L h j (fun k => E (k + 1)) Z Y =
      _ * ∫⁻ Z, (symKer hL hh (hE 0)).1 X Z * B.1 Z Y ∂_
    simp_rw [chainK_eq hL hh Y j (fun k => hE (k + 1)) (fun k => hEi (k + 1)), symKer_apply]
    rw [lintegral_step hL hh X (hBm.const_mul _) hBi]
    have h1 : ∀ Z, closeK L h X Z * ((n ! : ℝ≥0∞) * B.1 Z Y) =
        (n ! : ℝ≥0∞) * (closeK L h X Z * B.1 Z Y) := fun Z => mul_left_comm _ _ _
    have h2 : ∀ Z, E 0 X * ((n ! : ℝ≥0∞)⁻¹ * closeK L h X Z) * B.1 Z Y =
        E 0 X * (n ! : ℝ≥0∞)⁻¹ * (closeK L h X Z * B.1 Z Y) := fun Z => by ring
    simp_rw [h1, h2]
    rw [lintegral_const_mul _ hcm, lintegral_const_mul _ hcm]
    ring

/-- **The integral over the closed paths is a trace on the cell.** -/
theorem lintegral_pathWeight_eq (hL : 0 < L) (hh : 0 < h) (j : ℕ)
    {E : ℕ → (Fin n → Plane) → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) (hEi : ∀ k, IsInv L (E k)) :
    ∫⁻ X : Fin (j + 1) → Fin n → Plane, pathWeight L h E X ∂pathM L n j =
      (n ! : ℝ≥0∞) * cyclicTrace (cellConf L n) fun i : Fin (j + 1) => (symKer hL hh (hE i)).1 := by
  rw [lintegral_pathWeight hL hh j hE, cyclicTrace_eq_trace rfl fun k => symKer hL hh (hE k), trace]
  simp_rw [chainK_eq hL hh _ j hE hEi]
  exact lintegral_const_mul _ (Ker.measurable_comp (rightProd j fun k => symKer hL hh (hE k))
    measurable_id measurable_id)

/-! ### Factors that do not depend on the time -/

theorem measurable_gridKernel' {V : (Fin n → Plane) → ℝ} (hV : Measurable V) (h : ℝ) (j : ℕ)
    {γ : Type*} [MeasurableSpace γ] {f g : γ → Fin n → Plane} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun c => ENNReal.ofReal (gridKernel V h j (f c) (g c)) :=
  ((measurable_gridKernel hV h j).comp (hf.prodMk hg)).ennreal_ofReal

theorem chainK_const (hL : 0 < L) (hh : 0 < h) {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (hV0 : ∀ X, 0 ≤ V X) (Y : Fin n → Plane) : ∀ (j : ℕ) (X : Fin n → Plane),
    chainK L h j (fun _ X => ENNReal.ofReal (Real.exp (-h * V X))) X Y =
      ∑ π : Equiv.Perm (Fin n), ∑' u, ENNReal.ofReal (gridKernel V h j X (act L π u Y))
  | 0, X => by
    rw [chainK, closeK_eq hL hh, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_freeKernel hh]
    rfl
  | j + 1, X => by
    have hm : ∀ π (u : Fin n → Fin 2 → ℤ), Measurable fun Z =>
        stepK h X Z * ENNReal.ofReal (gridKernel V h j Z (act L π u Y)) := fun π u =>
      measurable_mul (by fun_prop) (measurable_gridKernel' hV h j measurable_id measurable_const)
    rw [chainK]
    simp_rw [chainK_const hL hh hV hV0 Y j, ofReal_gridKernel_succ hV hV0 hh, Finset.mul_sum,
      ← ENNReal.tsum_mul_left]
    rw [lintegral_finsetSum _ fun π _ => Measurable.ennreal_tsum (hm π), Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [lintegral_tsum fun u => (hm π u).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    simp_rw [ofReal_freeKernel hh]
    rfl

theorem isDominated_grid {V : (Fin n → Plane) → ℝ} (hV : Measurable V) (hV0 : ∀ X, 0 ≤ V X)
    {t : ℝ} (ht : 0 < t) (j : ℕ) : Limit.IsDominated t (gridKernel V (t / (j + 1)) j) where
  measurable := measurable_gridKernel hV _ j
  nonneg X Y := (gridKernel_nonneg_le hV hV0 ht j X Y).1
  le X Y := (gridKernel_nonneg_le hV hV0 ht j X Y).2

theorem cellVol_eq (L : ℝ) (n : ℕ) : Limit.cellVol L n = cellConf L n := restrict_cell_pi L n

/-- The trace with one potential, as a sum over permutations and shifts. -/
theorem cyclicTrace_const (hL : 0 < L) {V : (Fin n → Plane) → ℝ} (hV : IsPotential L V)
    (hV0 : ∀ X, 0 ≤ V X) {t : ℝ} (ht : 0 < t) (j : ℕ) (hh : 0 < t / ((j : ℝ) + 1)) :
    cyclicTrace (cellConf L n) (fun _ : Fin (j + 1) =>
      (symKer hL hh (hV.measurable_exp (-(t / ((j : ℝ) + 1))))).1) =
        ENNReal.ofReal (Limit.closedSum L n (fun _ => 1) (gridKernel V (t / (j + 1)) j)) := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have h1 := lintegral_pathWeight_eq hL hh j
    (E := fun _ X => ENNReal.ofReal (Real.exp (-(t / ((j : ℝ) + 1)) * V X)))
    (fun _ => hV.measurable_exp _) fun _ => hV.isInv_exp _
  have h2 := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π)
    (isDominated_grid hV.measurable hV0 ht j) hL ht Limit.isWeight_one fun _ => zero_le_one
  have hm : ∀ π (u : Fin n → Fin 2 → ℤ), Measurable fun X =>
      ENNReal.ofReal (gridKernel V (t / (j + 1)) j X (act L π u X)) := fun π u =>
    measurable_gridKernel' hV.measurable _ j measurable_id (measurable_act L π u)
  rw [lintegral_pathWeight hL hh j fun _ => hV.measurable_exp _] at h1
  simp_rw [chainK_const hL hh hV.measurable hV0] at h1
  rw [lintegral_finsetSum _ fun π _ => Measurable.ennreal_tsum (hm π)] at h1
  simp_rw [fun π => lintegral_tsum (μ := cellConf L n) fun u => (hm π u).aemeasurable] at h1
  simp_rw [ENNReal.ofReal_one, mul_one, cellVol_eq] at h2
  rw [Limit.closedSum, ← Limit.inv_factorial_mul_ofReal, cellVol_eq, ← h2]
  refine Eq.trans ?_ (congrArg _ h1.symm)
  rw [← mul_assoc, ENNReal.inv_mul_cancel (factorial_ne_zero' n) (ENNReal.natCast_ne_top _), one_mul]

end BoseGas2D.Gas.Slab
