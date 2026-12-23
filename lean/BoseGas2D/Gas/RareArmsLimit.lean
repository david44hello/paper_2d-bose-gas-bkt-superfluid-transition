-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.GasLimitPartition
public import BoseGas2D.Gas.UnfoldFold
public import BoseGas2D.Gas.UnfoldGrid

/-!
# The partition function with a field on the time grid

For a bounded symmetric potential the partition functions on the time grid converge to the trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

variable {n : ℕ} {L : ℝ}

/-- The partition function on the time grid of the torus with the potential `U`. -/
def fieldGrid (L t : ℝ) (U : (Fin n → Plane) → ℝ) (j : ℕ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → Fin (j + 1) → Plane,
    (∑ π : Equiv.Perm (Fin n), links (legKernel (periodicHeat L (t / (j + 1)))) π w) *
      ENNReal.ofReal (Real.exp (-(t / (j + 1)) * ∑ k, U fun i => w i k))
        ∂(Measure.pi fun _ => cellLegs L j)

theorem measurable_expSum {U : (Fin n → Plane) → ℝ} (hU : Measurable U) (h : ℝ) (j : ℕ) :
    Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      ENNReal.ofReal (Real.exp (-h * ∑ k, U fun i => w i k)) := by
  refine (Real.measurable_exp.comp (Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ =>
    hU.comp ?_) _)).ennreal_ofReal
  fun_prop

/-- **Folding** of a gas of legs against a function that is periodic in every position. -/
theorem fold_gas {h : ℝ} (hL : 0 < L) (hh : 0 < h) (j : ℕ)
    {G : (Fin n → Fin (j + 1) → Plane) → ℝ≥0∞} (hG : Measurable G)
    (hp : ∀ (c : Fin n → Fin (j + 1) → Fin 2 → ℤ) w, G (fun i k => w i k + period L (c i k)) = G w) :
    ∫⁻ w, (∑ π : Equiv.Perm (Fin n), links (fun w w' => ∑' u, liftKernel L h u w w') π w) * G w
        ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ w, (∑ π : Equiv.Perm (Fin n), links (legKernel (periodicHeat L h)) π w) * G w
        ∂(Measure.pi fun _ => cellLegs L j) := by
  have hq := Unfold.measurable_ofReal_periodicHeat hL hh
  set c : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞ := fun w w' =>
    ENNReal.ofReal (periodicHeat L h (w' 0 - w (Fin.last j))) with hc
  have hcp : ∀ (a a' : Fin (j + 1) → Fin 2 → ℤ) (w w' : Fin (j + 1) → Plane),
      c (fun k => w k + period L (a k)) (fun k => w' k + period L (a' k)) = c w w' := by
    intro a a' w w'
    simp only [hc]
    rw [← Unfold.periodicHeat_add_period L h (w' 0 - w (Fin.last j)) (a' 0 - a (Fin.last j)),
      Unfold.period_sub]
    congr 2
    abel
  simp_rw [Unfold.sum_links_split (Unfold.tsum_liftKernel hL hh),
    Unfold.sum_links_split (Unfold.legKernel_split _), mul_assoc]
  refine Unfold.fold_family (fun (a : Fin (j + 1) → Fin 2 → ℤ) (w : Fin (j + 1) → Plane) k =>
    w k + period L (a k)) (fun _ => 0) (fun w => by simp [Unfold.period_zero])
    (Unfold.measurable_steps (by fun_prop) j) (Unfold.measurable_steps hq j)
    (fun G hG hp => Unfold.fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine (Finset.measurable_fun_sum _ fun π _ => ?_).mul hG
    exact Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop)
  · rw [hp]
    congr 1
    refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun i _ => ?_
    exact hcp (a i) (a (π i)) (w i) (w (π i))

theorem isDominated_grid {U : (Fin n → Plane) → ℝ} (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {t : ℝ}
    (ht : 0 < t) (j : ℕ) : Limit.IsDominated t (gridKernel U (t / (j + 1)) j) where
  measurable := measurable_gridKernel hU _ j
  nonneg X Y := (gridKernel_nonneg_le hU hU0 ht j X Y).1
  le X Y := (gridKernel_nonneg_le hU hU0 ht j X Y).2

/-- The partition function on the grid as a sum over permutations and shifts. -/
theorem fieldGrid_eq (hL : 0 < L) {U : (Fin n → Plane) → ℝ} (hU : Measurable U)
    (hU0 : ∀ X, 0 ≤ U X) (hp : IsPeriodic L U) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    fieldGrid L t U j =
      ENNReal.ofReal (Limit.closedSum L n (fun _ => 1) (gridKernel U (t / (j + 1)) j)) := by
  have := Limit.isFiniteMeasure_cellVol hL n
  set h := t / ((j : ℝ) + 1) with hhdef
  have hh : 0 < h := by positivity
  have hK := isDominated_grid hU hU0 ht j
  have hs := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π) hK hL ht
    Limit.isWeight_one fun _ => zero_le_one
  rw [Limit.closedSum, ← Limit.inv_factorial_mul_ofReal, ← hs, fieldGrid]
  congr 1
  have hE := measurable_expSum hU h j
  rw [← fold_gas hL hh j hE fun c w => by
    congr 4
    funext k
    exact hp (fun i => w i k) fun i => c i k]
  have hm : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
      Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
          ENNReal.ofReal (Real.exp (-h * ∑ k, U fun i => w i k)) := fun π u =>
    (Finset.measurable_fun_prod _ fun i _ => by fun_prop).mul hE
  simp_rw [Limit.links_tsum_eq, mul_one, Finset.sum_mul, ← ENNReal.tsum_mul_right]
  rw [lintegral_finsetSum _ fun π _ => Measurable.tsum fun u => hm π u]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_tsum fun u => (hm π u).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [ENNReal.ofReal_one, mul_one, Unfold.lintegral_family_planeLegs L (hm π u), Limit.cellVol,
    Unfold.restrict_cell_pi]
  refine lintegral_congr fun X => ?_
  rw [Unfold.ofReal_gridKernel hU hU0 hh]
  refine lintegral_congr fun Q => ?_
  simp_rw [Unfold.liftKernel_eq, Fin.cons_zero]
  rfl

theorem gridKernel_add_const (U : (Fin n → Plane) → ℝ) (B h : ℝ) (j : ℕ) (X Y : Fin n → Plane) :
    gridKernel (fun X => U X + B) h j X Y =
      Real.exp (-((j + 1) * h * B)) * gridKernel U h j X Y := by
  induction j generalizing X with
  | zero =>
    rw [gridKernel, gridKernel, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  | succ j ih =>
    rw [gridKernel, gridKernel]
    simp_rw [ih]
    have h1 : ∀ Q, freeKernel h X Q * (Real.exp (-((j + 1) * h * B)) * gridKernel U h j Q Y) =
        Real.exp (-((j + 1) * h * B)) * (freeKernel h X Q * gridKernel U h j Q Y) := fun Q => by ring
    simp_rw [h1]
    rw [integral_const_mul, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem boundedKernel_add_const {U : (Fin n → Plane) → ℝ} (hU : Measurable U) {C : ℝ}
    (hC : ∀ X, |U X| ≤ C) (B : ℝ) {t : ℝ} (ht : 0 < t) (X Y : Fin n → Plane) :
    boundedKernel (fun X => U X + B) t X Y = Real.exp (-(t * B)) * boundedKernel U t X Y := by
  have h1 := tendsto_gridKernel (hU.add_const B) (B := C + |B|)
    (fun X => (abs_add_le _ _).trans (add_le_add_left (hC X) _)) ht X Y
  have h2 := (tendsto_gridKernel hU hC ht X Y).const_mul (Real.exp (-(t * B)))
  refine tendsto_nhds_unique (h1.congr fun j => ?_) h2
  rw [gridKernel_add_const, mul_div_cancel₀ t (by positivity : (j : ℝ) + 1 ≠ 0)]

/-- The trace as a sum over permutations and shifts. -/
theorem closedSum_boundedKernel (hL : 0 < L) {U : (Fin n → Plane) → ℝ} {t : ℝ} (ht : 0 < t)
    (hK : Limit.IsDominated t (boundedKernel U t)) :
    Limit.closedSum L n (fun _ => 1) (boundedKernel U t) = boseTrace L n U t := by
  classical
  have := Limit.isFiniteMeasure_cellVol hL n
  unfold boseTrace symTrace Limit.closedSum Limit.shiftSum
  have hcard : (Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin n))) : ℝ) = ((n ! : ℕ) : ℝ) := by
    rw [Fintype.card_congr Subgroup.topEquiv.toEquiv, Fintype.card_perm, Fintype.card_fin]
  rw [hcard]
  congr 1
  rw [← Equiv.sum_comp (Subgroup.topEquiv (G := Equiv.Perm (Fin n))).toEquiv]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hF := Limit.isFrame_closed hL n (π : Equiv.Perm (Fin n))
  have hsum : Summable fun u : Fin n → Fin 2 → ℤ => ∫ X, ‖boundedKernel U t X fun i =>
      (X ∘ (π : Equiv.Perm (Fin n))) i + period L (u i)‖ ∂Limit.cellVol L n := by
    refine (hF.summable_shiftTrace hK hL ht).congr fun u => ?_
    exact integral_congr_ae (Eventually.of_forall fun X => (Real.norm_of_nonneg (hK.nonneg _ _)).symm)
  have h1 := integral_tsum_of_summable_integral_norm
    (fun u => hF.integrable_kernel hK ht L u) hsum
  simp_rw [one_mul]
  exact h1

/-- **The limit of the partition functions on the time grid.** -/
theorem tendsto_fieldGrid (hL : 0 < L) {U : (Fin n → Plane) → ℝ} (hU : IsPotential L U) {t : ℝ}
    (ht : 0 < t) :
    Tendsto (fun j => fieldGrid L t U j) atTop (𝓝 (ENNReal.ofReal (boseTrace L n U t))) := by
  obtain ⟨B, hB⟩ := hU.bounded
  have hm : Measurable fun X => U X + B := hU.measurable.add_const B
  have h0 : ∀ X, 0 ≤ U X + B := fun X => by linarith [(abs_le.1 (hB X)).1]
  have hb : ∀ X, |U X + B| ≤ 2 * B := fun X => by
    rw [abs_of_nonneg (h0 X)]; linarith [(abs_le.1 (hB X)).2]
  have hp : IsPeriodic L fun X => U X + B := fun X u =>
    congrArg (· + B) (hU.periodic X u)
  have hdom : Limit.IsDominated t (boundedKernel (fun X => U X + B) t) :=
    Limit.IsDominated.of_tendsto (fun j => isDominated_grid hm h0 ht j)
      (tendsto_gridKernel hm hb ht)
  have h1 := Limit.tendsto_closedSum hL ht (Limit.isWeight_one (n := n))
    (fun j => isDominated_grid hm h0 ht j) (tendsto_gridKernel hm hb ht)
  have h2 : ∀ j : ℕ, fieldGrid L t U j = ENNReal.ofReal (Real.exp (t * B) *
      Limit.closedSum L n (fun _ => 1) (gridKernel (fun X => U X + B) (t / (j + 1)) j)) := by
    intro j
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ← fieldGrid_eq hL hm h0 hp ht j, fieldGrid, fieldGrid,
      mul_left_comm]
    congr 1
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun w => ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · refine (Finset.measurable_fun_sum _ fun π _ => Finset.measurable_fun_prod _ fun i _ => ?_).mul
        (measurable_expSum hm _ j)
      exact Unfold.measurable_legKernel (Unfold.measurable_ofReal_periodicHeat hL (by positivity))
        (measurable_pi_apply _) (measurable_pi_apply _)
  have h3 : Real.exp (t * B) * Limit.closedSum L n (fun _ => 1)
      (boundedKernel (fun X => U X + B) t) = boseTrace L n U t := by
    rw [closedSum_boundedKernel hL ht hdom]
    unfold boseTrace symTrace
    simp_rw [boundedKernel_add_const hU.measurable hB B ht, tsum_mul_left, integral_const_mul,
      ← Finset.mul_sum]
    rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add]
    simp
  simp_rw [h2]
  rw [← h3]
  exact ENNReal.tendsto_ofReal (h1.const_mul _)

end BoseGas2D.Gas.RareArms
