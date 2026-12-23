-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitLowerKer
public import BoseGas2D.Gas.GasLimit
public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.SlabPaths
import BoseGas2D.Gas.GasLimitGrid

/-!
# The open system on the torus

The one-particle density matrix on the time grid is a trace of powers of one step on the torus. If the
interaction of the open leg is dropped at its beginning and at its end, two free steps split off.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitLower

open Chessboard
open LoopBounds (pheat measurable_pheat)

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m n : ℕ}

/-! ### The steps -/

/-- The configurations of `n` points in the cell. -/
abbrev confM (L : ℝ) (n : ℕ) : Measure (Fin n → Plane) :=
  Measure.pi fun _ => (volume : Measure Plane).restrict (cell L)

/-- One free step on the torus. -/
def freeT (L h : ℝ) (n : ℕ) : Ker (confM L n) :=
  ⟨fun X Y => ∏ i, pheat L h (Y i - X i), Finset.measurable_fun_prod _ fun i _ =>
    (measurable_pheat L h).comp (by fun_prop)⟩

theorem freeT_apply (X Y : Fin n → Plane) :
    (freeT L h n).1 X Y = ∏ i, pheat L h (Y i - X i) := rfl

/-- The factor of the interaction in one step. -/
def wt (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n : ℕ} (X : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-h * energy v L m X))

theorem measurable_wt (hv : Measurable v) (L h : ℝ) (m n : ℕ) :
    Measurable (wt v L h m : (Fin n → Plane) → ℝ≥0∞) :=
  (Real.measurable_exp.comp ((Unfold.measurable_energy hv L m).const_mul (-h))).ennreal_ofReal

/-- One step on the torus with the interaction at its beginning. -/
def gk (hv : Measurable v) (L h : ℝ) (m n : ℕ) : Ker (confM L n) :=
  ⟨fun X Y => wt v L h m X * (freeT L h n).1 X Y,
    ((measurable_wt hv L h m n).comp measurable_fst).mul (freeT L h n).2⟩

theorem gk_apply (hv : Measurable v) (X Y : Fin n → Plane) :
    (gk hv L h m n).1 X Y = wt v L h m X * (freeT L h n).1 X Y := rfl

theorem wt_perm (hv : Measurable v) (π : Equiv.Perm (Fin n)) (X : Fin n → Plane) :
    wt v L h m (X ∘ π) = wt v L h m X := by
  unfold wt
  rw [(Slab.isPotential_energy hv L m).symm π X]

theorem wt_period (hv : Measurable v) (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    wt v L h m (fun i => X i + period L (u i)) = wt v L h m X := by
  unfold wt
  rw [(Slab.isPotential_energy hv L m).periodic X u]

theorem equi_gk (hv : Measurable v) : Equi (gk hv L h m n) := by
  intro π X Y
  rw [gk_apply, gk_apply, wt_perm hv, freeT_apply, freeT_apply]
  congr 1
  exact Equiv.prod_comp π fun i => pheat L h (Y i - X i)

theorem freeT_period (X Y : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    (freeT L h n).1 (fun i => X i + period L (u i)) Y = (freeT L h n).1 X Y := by
  rw [freeT_apply, freeT_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LoopBounds.pheat_sub_comm, LoopBounds.pheat_sub_add_period, LoopBounds.pheat_sub_comm]

theorem kp_gk_period (hv : Measurable v) (j : ℕ) (X Y : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    (kp (gk hv L h m n) j).1 (fun i => X i + period L (u i)) Y =
      (kp (gk hv L h m n) j).1 X Y := by
  have h1 : ∀ Z, (gk hv L h m n).1 (fun i => X i + period L (u i)) Z = (gk hv L h m n).1 X Z :=
    fun Z => by rw [gk_apply, gk_apply, wt_period hv, freeT_period]
  cases j with
  | zero => exact h1 Y
  | succ j =>
    rw [kp_succ, mul_apply, mul_apply]
    simp_rw [h1]

/-! ### Folding -/

/-- Folding of one step. -/
theorem lintegral_stepK_shift (hL : 0 < L) (X : Fin n → Plane) {H : (Fin n → Plane) → ℝ≥0∞}
    (hH : Measurable H) (hi : ∀ (u : Fin n → Fin 2 → ℤ) Z, H (fun i => Z i + period L (u i)) = H Z) :
    ∫⁻ Z, Slab.stepK h X Z * H Z = ∫⁻ Z, (freeT L h n).1 X Z * H Z ∂confM L n := by
  have hm : ∀ u : Fin n → Fin 2 → ℤ, Measurable fun Z : Fin n → Plane =>
      Slab.stepK h X (Slab.act L 1 u Z) * H (Slab.act L 1 u Z) := fun u =>
    (Slab.measurable_stepK h measurable_const (Slab.measurable_act L 1 u)).mul
      (hH.comp (Slab.measurable_act L 1 u))
  have hs : Measurable fun Z : Fin n → Plane => Slab.stepK h X Z :=
    Slab.measurable_stepK h measurable_const measurable_id
  rw [Slab.lintegral_conf_eq hL (Unfold.measurable_mul hs hH)]
  unfold Slab.cellConf
  rw [← lintegral_tsum fun u => (hm u).aemeasurable]
  refine lintegral_congr fun Z => ?_
  have h1 : ∀ u : Fin n → Fin 2 → ℤ, H (Slab.act L 1 u Z) = H Z := fun u => hi u Z
  simp_rw [h1]
  rw [ENNReal.tsum_mul_right, freeT_apply]
  congr 1
  unfold Slab.stepK Slab.act pheat
  rw [Unfold.prod_tsum fun i u => ENNReal.ofReal (heat h (Z i - X i + period L u))]
  simp_rw [add_sub_right_comm, Equiv.Perm.one_apply]

/-- The kernel on the time grid, summed over the lifts of the end point. -/
theorem tsum_gridKernel (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (Y : Fin n → Plane) :
    ∀ (j : ℕ) (X : Fin n → Plane), ∑' u : Fin n → Fin 2 → ℤ, ENNReal.ofReal
      (gridKernel (energy v L m) h j X fun i => Y i + period L (u i)) =
        (kp (gk hv L h m n) j).1 X Y
  | 0, X => by
    rw [kp_zero, gk_apply, freeT_apply]
    unfold pheat
    rw [Unfold.prod_tsum fun i u => ENNReal.ofReal (heat h (Y i - X i + period L u)),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le, Unfold.ofReal_freeKernel hh]
    simp_rw [add_sub_right_comm]
    rfl
  | j + 1, X => by
    have hU : Measurable (energy v L m : (Fin n → Plane) → ℝ) := Unfold.measurable_energy hv L m
    have hg : ∀ u : Fin n → Fin 2 → ℤ, Measurable fun Z : Fin n → Plane => ENNReal.ofReal
        (gridKernel (energy v L m) h j Z fun i => Y i + period L (u i)) := fun u =>
      ((measurable_gridKernel hU h j).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hs : Measurable fun Z : Fin n → Plane => Slab.stepK h X Z :=
      Slab.measurable_stepK h measurable_const measurable_id
    have h1 : ∀ u : Fin n → Fin 2 → ℤ, ENNReal.ofReal
        (gridKernel (energy v L m) h (j + 1) X fun i => Y i + period L (u i)) =
        wt v L h m X * ∫⁻ Z, Slab.stepK h X Z * ENNReal.ofReal
          (gridKernel (energy v L m) h j Z fun i => Y i + period L (u i)) := by
      intro u
      rw [Unfold.ofReal_gridKernel_succ hU (Unfold.energy_nonneg v L m) hh]
      simp_rw [Unfold.ofReal_freeKernel hh]
      rfl
    simp_rw [h1]
    rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun u =>
      (Unfold.measurable_mul hs (hg u)).aemeasurable]
    simp_rw [ENNReal.tsum_mul_left, tsum_gridKernel hv hL hh Y j]
    have hk : Measurable fun Z : Fin n → Plane => (kp (gk hv L h m n) j).1 Z Y :=
      (kp (gk hv L h m n) j).measurable_comp measurable_id measurable_const
    have hf : Measurable fun Z : Fin n → Plane => (freeT L h n).1 X Z :=
      (freeT L h n).measurable_comp measurable_const measurable_id
    rw [lintegral_stepK_shift hL X hk fun u Z => kp_gk_period hv j Z Y u, kp_succ, mul_apply,
      ← lintegral_const_mul _ (Unfold.measurable_mul hf hk)]
    refine lintegral_congr fun Z => ?_
    rw [gk_apply, mul_assoc]

theorem measurable_consC (n : ℕ) (x : Plane) :
    Measurable fun X : Fin n → Plane => (Fin.cons x X : Fin (n + 1) → Plane) :=
  Unfold.measurable_cons measurable_const measurable_id

/-- **The open system** as a trace of a power of one step on the torus. -/
theorem gridOpen_eq (hv : Measurable v) {T : ℝ} (hL : 0 < L) (hT : 0 < T) (m j n : ℕ)
    (x y : Plane) :
    gridOpen v L T m j n x y = (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)),
      ∫⁻ X, (kp (gk hv L (1 / T / (j + 1)) m (n + 1)) j).1 (Fin.cons x X : Fin (n + 1) → Plane)
        ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) ∂confM L n := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  have hU : Measurable (energy v L m : (Fin (n + 1) → Plane) → ℝ) := Unfold.measurable_energy hv L m
  rw [gridOpen, Limit.lintegral_open_eq hv hL hh m j n x y]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [mul_one]
  rw [← lintegral_tsum]
  · rw [show Limit.cellVol L n = confM L n from Unfold.restrict_cell_pi L n]
    refine lintegral_congr fun X => ?_
    exact tsum_gridKernel hv hL hh ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) j _
  · intro u
    refine Measurable.aemeasurable ?_
    refine ((measurable_gridKernel hU _ j).comp
      ((measurable_consC n x).prodMk ?_)).ennreal_ofReal
    exact measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply (π i)).comp (measurable_consC n y)).add_const _)

/-! ### The free particle -/

/-- The particles without the particle `0`. -/
def tailC (Y : Fin (n + 1) → Plane) : Fin n → Plane := fun i => Y i.succ

@[fun_prop]
theorem measurable_tailC : Measurable (tailC : (Fin (n + 1) → Plane) → Fin n → Plane) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply i.succ

theorem tailC_cons (x : Plane) (X : Fin n → Plane) :
    tailC (Fin.cons x X : Fin (n + 1) → Plane) = X := by
  funext i
  simp [tailC]

theorem energy_tailC_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (Y : Fin (n + 1) → Plane) :
    energy v L m (tailC Y) ≤ energy v L m Y := by
  unfold energy
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h0 : ∀ i j : Fin (n + 1),
      0 ≤ if i = j then 0 else (min (v (torusNorm L (Y i - Y j))) m).toReal := by
    intro i j
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => h0 _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [Fin.sum_univ_succ]
  refine le_add_of_nonneg_of_le (h0 _ _) (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  simp only [tailC, Fin.succ_inj]

theorem wt_le_tailC (hh : 0 ≤ h) (Y : Fin (n + 1) → Plane) :
    wt v L h m Y ≤ wt v L h m (tailC Y) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (energy_tailC_le v L m Y) hh
  linarith

theorem freeT_succ (Y Z : Fin (n + 1) → Plane) :
    (freeT L h (n + 1)).1 Y Z = pheat L h (Z 0 - Y 0) * (freeT L h n).1 (tailC Y) (tailC Z) := by
  rw [freeT_apply, Fin.prod_univ_succ]
  rfl

theorem gk_le (hv : Measurable v) (hh : 0 ≤ h) (Y Z : Fin (n + 1) → Plane) :
    (gk hv L h m (n + 1)).1 Y Z ≤
      pheat L h (Z 0 - Y 0) * (gk hv L h m n).1 (tailC Y) (tailC Z) := by
  rw [gk_apply, gk_apply, freeT_succ, mul_left_comm]
  gcongr
  exact wt_le_tailC hh Y

theorem lintegral_confM_mul {f : Plane → ℝ≥0∞} {g : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : ∫⁻ W, f (W 0) * g (tailC W) ∂confM L (n + 1) =
      (∫⁻ w in cell L, f w) * ∫⁻ W, g W ∂confM L n := by
  have hm : Measurable fun W : Fin (n + 1) → Plane => f (W 0) * g (tailC W) := by fun_prop
  rw [Unfold.lintegral_pi_cons _ hm]
  simp_rw [tailC_cons, Fin.cons_zero]
  rw [← lintegral_mul_const _ hf]
  exact lintegral_congr fun x => lintegral_const_mul _ hg

/-- The integral over one intermediate configuration, when the particle `0` is free. -/
theorem lintegral_split_le (hL : 0 < L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (A B : Ker (confM L n)) (y₀ z₀ : Plane) (Y Z : Fin n → Plane) :
    ∫⁻ W, (pheat L s (W 0 - y₀) * A.1 Y (tailC W)) * (pheat L t (z₀ - W 0) * B.1 (tailC W) Z)
      ∂confM L (n + 1) = pheat L (s + t) (z₀ - y₀) * (A * B).1 Y Z := by
  rw [← LoopBounds.lintegral_pheat_mul_pheat hL hs ht, mul_apply, ← lintegral_confM_mul
    (f := fun w => pheat L s (w - y₀) * pheat L t (z₀ - w)) (g := fun W => A.1 Y W * B.1 W Z)
    (by fun_prop) ((A.measurable_comp measurable_const measurable_id).mul
      (B.measurable_comp measurable_id measurable_const))]
  exact lintegral_congr fun W => by ring

theorem kp_gk_le (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (Z : Fin (n + 1) → Plane) :
    ∀ (j : ℕ) (Y : Fin (n + 1) → Plane), (kp (gk hv L h m (n + 1)) j).1 Y Z ≤
      pheat L ((j + 1) * h) (Z 0 - Y 0) * (kp (gk hv L h m n) j).1 (tailC Y) (tailC Z)
  | 0, Y => by
    rw [Nat.cast_zero, zero_add, one_mul]
    exact gk_le hv hh.le Y Z
  | j + 1, Y => by
    rw [kp_succ, kp_succ, mul_apply,
      show ((j + 1 : ℕ) + 1 : ℝ) * h = h + (j + 1) * h by push_cast; ring,
      ← lintegral_split_le hL hh (by positivity)]
    exact lintegral_mono fun W => mul_le_mul' (gk_le hv hh.le Y W) (kp_gk_le hv hL hh Z j W)

/-- The same bound, when the interaction at the first time is kept. -/
theorem kp_gk_le' (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (j : ℕ) (Y Z : Fin (n + 1) → Plane) :
    (kp (gk hv L h m (n + 1)) (j + 1)).1 Y Z ≤ wt v L h m Y *
      (pheat L ((j + 2) * h) (Z 0 - Y 0) *
        (freeT L h n * kp (gk hv L h m n) j).1 (tailC Y) (tailC Z)) := by
  have hm : Measurable fun W : Fin (n + 1) → Plane =>
      (pheat L h (W 0 - Y 0) * (freeT L h n).1 (tailC Y) (tailC W)) *
        (pheat L ((j + 1) * h) (Z 0 - W 0) * (kp (gk hv L h m n) j).1 (tailC W) (tailC Z)) := by
    refine Measurable.mul (Measurable.mul (by fun_prop) ?_) (Measurable.mul (by fun_prop) ?_)
    · exact (freeT L h n).measurable_comp measurable_const measurable_tailC
    · exact (kp (gk hv L h m n) j).measurable_comp measurable_tailC measurable_const
  rw [kp_succ, mul_apply, show ((j : ℝ) + 2) * h = h + (j + 1) * h by ring,
    ← lintegral_split_le hL hh (by positivity), ← lintegral_const_mul _ hm]
  refine lintegral_mono fun W => ?_
  rw [gk_apply, freeT_succ, mul_assoc]
  gcongr
  exact kp_gk_le hv hL hh Z j W

/-! ### The system with one particle that is open -/

/-- The weight of the open system between the configurations `Q` and `Q'`, when the particle `0` is
absent during `α + 1` slices. -/
def midW (hv : Measurable v) (L h : ℝ) (m : ℕ) (π : Equiv.Perm (Fin (n + 1))) (M α : ℕ)
    (z : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane)) : ℝ≥0∞ :=
  (kp (gk hv L h m (n + 1)) M).1 z.1 z.2 * (wt v L h m z.2 *
    (freeT L h n * kp (gk hv L h m n) α).1 (tailC (z.2 ∘ ⇑π⁻¹)) (tailC z.1))

/-- The open system with the weights `g₂` and `g₁` of the ends of the open leg. -/
def phi (hv : Measurable v) (L h : ℝ) (m : ℕ) (π : Equiv.Perm (Fin (n + 1))) (M α : ℕ)
    (g₁ g₂ : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, g₂ (z.1 0) * g₁ ((z.2 ∘ ⇑π⁻¹) 0) * midW hv L h m π M α z
    ∂((confM L (n + 1)).prod (confM L (n + 1)))

theorem measurable_midW (hv : Measurable v) (L h : ℝ) (m : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (M α : ℕ) : Measurable (midW hv L h m π M α) := by
  unfold midW
  refine ((kp (gk hv L h m (n + 1)) M).measurable_comp measurable_fst measurable_snd).mul
    (((measurable_wt hv L h m (n + 1)).comp measurable_snd).mul ?_)
  exact (freeT L h n * kp (gk hv L h m n) α).measurable_comp
    (measurable_tailC.comp ((measurable_comp_perm π⁻¹).comp measurable_snd))
    (measurable_tailC.comp measurable_fst)

/-- **Dropping the interaction** of the open leg during `e + 2` steps at both ends. -/
theorem lintegral_open_le (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (π : Equiv.Perm (Fin (n + 1)))
    (M e : ℕ) (x y : Plane) :
    ∫⁻ X, (kp (gk hv L h m (n + 1)) ((e + 1) + (M + (e + 1) + 1) + 1)).1
        (Fin.cons x X : Fin (n + 1) → Plane) ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) ∂confM L n ≤
      phi hv L h m π M (e + (e + 1) + 1) (fun q => pheat L ((e + 2) * h) (y - q))
        fun q => pheat L ((e + 2) * h) (q - x) := by
  set G := gk hv L h m (n + 1) with hG
  set g := gk hv L h m n with hg
  have hperm : Measurable fun Q : Fin (n + 1) → Plane => Q ∘ ⇑π⁻¹ := measurable_comp_perm π⁻¹
  have h1 : ∀ X : Fin n → Plane, (kp G ((e + 1) + (M + (e + 1) + 1) + 1)).1
      (Fin.cons x X : Fin (n + 1) → Plane) ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) ≤
      ∫⁻ Q, (pheat L ((e + 2) * h) (Q 0 - x) * (kp g (e + 1)).1 X (tailC Q)) *
        ∫⁻ Q', (kp G M).1 Q Q' * (wt v L h m Q' * (pheat L ((e + 2) * h) (y - (Q' ∘ ⇑π⁻¹) 0) *
          (freeT L h n * kp g e).1 (tailC (Q' ∘ ⇑π⁻¹)) X)) ∂confM L (n + 1) ∂confM L (n + 1) := by
    intro X
    rw [kp_add, kp_add, mul_apply]
    refine lintegral_mono fun Q => mul_le_mul' ?_ ?_
    · have h2 := kp_gk_le (m := m) hv hL hh Q (e + 1) (Fin.cons x X : Fin (n + 1) → Plane)
      rwa [tailC_cons, Fin.cons_zero,
        show (((e + 1 : ℕ) : ℝ) + 1) * h = (e + 2) * h by push_cast; ring] at h2
    · rw [mul_apply]
      refine lintegral_mono fun Q' => mul_le_mul_right ?_ _
      rw [((equi_gk hv).kp (e + 1)).apply_perm π Q']
      have h2 := kp_gk_le' (m := m) hv hL hh e (Q' ∘ ⇑π⁻¹) (Fin.cons y X : Fin (n + 1) → Plane)
      rwa [tailC_cons, Fin.cons_zero, wt_perm hv] at h2
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_triple (f := fun (X : Fin n → Plane) (Q : Fin (n + 1) → Plane) =>
      pheat L ((e + 2) * h) (Q 0 - x) * (kp g (e + 1)).1 X (tailC Q))
    (k := fun (Q' : Fin (n + 1) → Plane) (X : Fin n → Plane) =>
      wt v L h m Q' * (pheat L ((e + 2) * h) (y - (Q' ∘ ⇑π⁻¹) 0) *
        (freeT L h n * kp g e).1 (tailC (Q' ∘ ⇑π⁻¹)) X)) ?_ (kp G M).2 ?_]
  · refine lintegral_congr fun z => ?_
    have hA : Measurable fun X : Fin n → Plane =>
        (freeT L h n * kp g e).1 (tailC (z.2 ∘ ⇑π⁻¹)) X * (kp g (e + 1)).1 X (tailC z.1) :=
      ((freeT L h n * kp g e).measurable_comp measurable_const measurable_id).mul
        ((kp g (e + 1)).measurable_comp measurable_id measurable_const)
    have h3 : ∀ X : Fin n → Plane, wt v L h m z.2 * (pheat L ((e + 2) * h) (y - (z.2 ∘ ⇑π⁻¹) 0) *
        (freeT L h n * kp g e).1 (tailC (z.2 ∘ ⇑π⁻¹)) X) *
          (pheat L ((e + 2) * h) (z.1 0 - x) * (kp g (e + 1)).1 X (tailC z.1)) =
        (wt v L h m z.2 * pheat L ((e + 2) * h) (y - (z.2 ∘ ⇑π⁻¹) 0) *
          pheat L ((e + 2) * h) (z.1 0 - x)) *
        ((freeT L h n * kp g e).1 (tailC (z.2 ∘ ⇑π⁻¹)) X * (kp g (e + 1)).1 X (tailC z.1)) :=
      fun X => by ring
    simp_rw [h3]
    rw [lintegral_const_mul _ hA, ← mul_apply, mul_assoc (freeT L h n), ← kp_add, midW]
    ring
  · exact Measurable.mul ((measurable_pheat L _).comp (by fun_prop))
      ((kp g (e + 1)).measurable_comp measurable_fst (measurable_tailC.comp measurable_snd))
  · refine ((measurable_wt hv L h m (n + 1)).comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact (measurable_pheat L _).comp (measurable_const.sub
        ((measurable_pi_apply 0).comp (hperm.comp measurable_fst)))
    · exact (freeT L h n * kp g e).measurable_comp
        (measurable_tailC.comp (hperm.comp measurable_fst)) measurable_snd

end BoseGas2D.Gas.WaitLower
