-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SlabTrace
public import BoseGas2D.Gas.Trial

/-!
# The limit of the traces on the time grid

The traces with a bounded potential converge to the partition function `boseTrace`, which is positive.
A constant in the potential gives an exponential factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

variable {n : ℕ} {L t : ℝ} {V : (Fin n → Plane) → ℝ}

/-! ### Constants in the potential -/

theorem gridKernel_add_const (V : (Fin n → Plane) → ℝ) (c h : ℝ) (Y : Fin n → Plane) :
    ∀ (j : ℕ) (X : Fin n → Plane), gridKernel (fun X => V X + c) h j X Y =
      Real.exp (-(c * ((j + 1) * h))) * gridKernel V h j X Y
  | 0, X => by
    rw [gridKernel, gridKernel, ← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  | j + 1, X => by
    rw [gridKernel, gridKernel]
    simp_rw [gridKernel_add_const V c h Y j, mul_left_comm (freeKernel h X _)]
    rw [integral_const_mul, ← mul_assoc (Real.exp _) (Real.exp _),
      ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem boundedKernel_add_const (hV : Measurable V) {B : ℝ} (hB : ∀ X, |V X| ≤ B) (ht : 0 < t)
    (c : ℝ) (X Y : Fin n → Plane) :
    boundedKernel (fun X => V X + c) t X Y = Real.exp (-(c * t)) * boundedKernel V t X Y := by
  have h1 := tendsto_gridKernel (U := fun X => V X + c) (hV.add_const c) (B := B + |c|)
    (fun X => (abs_add_le _ _).trans (add_le_add (hB X) le_rfl)) ht X Y
  have h2 := (tendsto_gridKernel hV hB ht X Y).const_mul (Real.exp (-(c * t)))
  refine tendsto_nhds_unique h1 (h2.congr fun j => ?_)
  rw [gridKernel_add_const, mul_div_cancel₀ t (by positivity : (j : ℝ) + 1 ≠ 0)]

theorem boseTrace_add_const (hV : IsPotential L V) (ht : 0 < t) (c : ℝ) :
    boseTrace L n (fun X => V X + c) t = Real.exp (-(c * t)) * boseTrace L n V t := by
  obtain ⟨B, hB⟩ := hV.bounded
  unfold boseTrace symTrace
  simp_rw [boundedKernel_add_const hV.measurable hB ht c, tsum_mul_left, integral_const_mul,
    ← Finset.mul_sum]
  ring

/-! ### Bounds from below -/

theorem gridKernel_zero (h : ℝ) (hh : 0 < h) (Y : Fin n → Plane) :
    ∀ (j : ℕ) (X : Fin n → Plane), gridKernel (fun _ => 0) h j X Y = freeKernel ((j + 1) * h) X Y
  | 0, X => by simp [gridKernel]
  | j + 1, X => by
    rw [gridKernel]
    simp_rw [gridKernel_zero h hh Y j]
    rw [Trotter.integral_freeKernel_mul hh (by positivity)]
    simp only [mul_zero, Real.exp_zero, one_mul]
    congr 1
    push_cast
    ring

theorem le_gridKernel (hV : Measurable V) (hV0 : ∀ X, 0 ≤ V X) {B : ℝ} (hB : ∀ X, V X ≤ B)
    (ht : 0 < t) (j : ℕ) (X Y : Fin n → Plane) :
    Real.exp (-(B * t)) * freeKernel t X Y ≤ gridKernel V (t / (j + 1)) j X Y := by
  have h1 := gridKernel_anti hV (measurable_const (a := B)) hV0 hB ht j X Y
  have h2 := gridKernel_add_const (fun _ : Fin n → Plane => (0 : ℝ)) B (t / (j + 1)) Y j X
  simp only [zero_add] at h2
  rwa [h2, gridKernel_zero _ (by positivity), mul_div_cancel₀ t (by positivity : (j : ℝ) + 1 ≠ 0)]
    at h1

theorem isDominated_bounded (hV : Measurable V) (hV0 : ∀ X, 0 ≤ V X) {B : ℝ} (hB : ∀ X, |V X| ≤ B)
    (ht : 0 < t) : Limit.IsDominated t (boundedKernel V t) :=
  Limit.IsDominated.of_tendsto (fun j => isDominated_grid hV hV0 ht j)
    fun X Y => tendsto_gridKernel hV hB ht X Y

theorem le_boundedKernel (hV : Measurable V) (hV0 : ∀ X, 0 ≤ V X) {B : ℝ} (hB : ∀ X, |V X| ≤ B)
    (ht : 0 < t) (X Y : Fin n → Plane) :
    Real.exp (-(B * t)) * freeKernel t X Y ≤ boundedKernel V t X Y :=
  ge_of_tendsto' (tendsto_gridKernel hV hB ht X Y) fun j =>
    le_gridKernel hV hV0 (fun X => (le_abs_self _).trans (hB X)) ht j X Y

theorem cellVol_univ_pos (hL : 0 < L) (n : ℕ) : 0 < (Limit.cellVol L n).real univ := by
  have := Limit.isFiniteMeasure_cellVol hL n
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [cellVol_eq, cellConf, Measure.pi_univ]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [Measure.restrict_apply_univ, Unfold.volume_cell hL]
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem closedSum_pos (hL : 0 < L) (ht : 0 < t) {K : (Fin n → Plane) → (Fin n → Plane) → ℝ}
    (hK : Limit.IsDominated t K) {c : ℝ} (hc : 0 < c)
    (hle : ∀ X Y, c * freeKernel t X Y ≤ K X Y) : 0 < Limit.closedSum L n (fun _ => 1) K := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have hF := Limit.isFrame_closed hL n
  have hs := fun π => (hF π).summable_weight hK hL ht Limit.isWeight_one
  have h0 : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ), 0 ≤ (1 : ℝ) *
      Limit.shiftTrace (Limit.cellVol L n) (fun X => X) (fun X => X ∘ π) L K u := fun π u =>
    mul_nonneg zero_le_one (Limit.shiftTrace_nonneg hK u)
  -- the diagonal term
  have hd : 0 < Limit.shiftTrace (Limit.cellVol L n) (fun X => X)
      (fun X => X ∘ (1 : Equiv.Perm (Fin n))) L K 0 := by
    have hX : ∀ X : Fin n → Plane,
        c * freeKernel t X X = c * freeKernel t (0 : Fin n → Plane) 0 := fun X => by
      simp only [freeKernel, sub_self]
    have hp : 0 < c * freeKernel t (0 : Fin n → Plane) 0 := mul_pos hc (Trotter.freeKernel_pos ht _ _)
    have h1 : ∫ _X, c * freeKernel t (0 : Fin n → Plane) 0 ∂Limit.cellVol L n ≤
        Limit.shiftTrace (Limit.cellVol L n) (fun X => X)
          (fun X => X ∘ (1 : Equiv.Perm (Fin n))) L K 0 := by
      refine integral_mono (integrable_const _) ((hF 1).integrable_kernel hK ht L 0) fun X => ?_
      have h2 : (fun i => (X ∘ (1 : Equiv.Perm (Fin n))) i + period L ((0 : Fin n → Fin 2 → ℤ) i)) =
          X := by
        funext i
        simp [Unfold.period_zero]
      change _ ≤ K X fun i => (X ∘ (1 : Equiv.Perm (Fin n))) i +
        period L ((0 : Fin n → Fin 2 → ℤ) i)
      rw [h2, ← hX X]
      exact hle X X
    refine lt_of_lt_of_le ?_ h1
    rw [integral_const, smul_eq_mul]
    exact mul_pos (cellVol_univ_pos hL n) hp
  unfold Limit.closedSum Limit.shiftSum
  refine mul_pos (inv_pos.2 (by exact_mod_cast n.factorial_pos)) ?_
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun π _ => tsum_nonneg (h0 π)) (Finset.mem_univ 1))
  refine lt_of_lt_of_le hd ?_
  have h3 := (hs 1).le_tsum 0 fun u _ => h0 1 u
  rwa [one_mul] at h3

/-! ### The limit -/

theorem boseTrace_eq (hL : 0 < L) (ht : 0 < t) (hK : Limit.IsDominated t (boundedKernel V t)) :
    boseTrace L n V t = Limit.closedSum L n (fun _ => 1) (boundedKernel V t) := by
  classical
  have := Limit.isFiniteMeasure_cellVol hL n
  have hF := Limit.isFrame_closed hL n
  have h1 : ∀ π : Equiv.Perm (Fin n), ∫ X in cells (Fin n) L, ∑' u : Fin n → Fin 2 → ℤ,
      boundedKernel V t X (fun i => X (π i) + period L (u i)) = ∑' u, (1 : ℝ) *
        Limit.shiftTrace (Limit.cellVol L n) (fun X => X) (fun X => X ∘ π) L (boundedKernel V t) u := by
    intro π
    simp_rw [one_mul]
    refine (integral_tsum_of_summable_integral_norm (μ := Limit.cellVol L n)
      (fun u => (hF π).integrable_kernel hK ht L u) ?_).symm
    refine ((hF π).summable_shiftTrace hK hL ht).congr fun u => ?_
    exact integral_congr_ae (Eventually.of_forall fun X =>
      (Real.norm_of_nonneg (hK.nonneg _ _)).symm)
  have hcard : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin n))) = n ! := by
    rw [Fintype.card_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin n))).toEquiv, Fintype.card_perm,
      Fintype.card_fin]
  unfold boseTrace symTrace Limit.closedSum Limit.shiftSum
  congr 1
  · congr 2
  · simp_rw [← h1]
    exact Fintype.sum_equiv (Subgroup.topEquiv (G := Equiv.Perm (Fin n))).toEquiv _ _ fun π => rfl

theorem tendsto_gridTrace (hL : 0 < L) (hV : IsPotential L V) (hV0 : ∀ X, 0 ≤ V X) (ht : 0 < t) :
    Tendsto (fun j : ℕ => Limit.closedSum L n (fun _ => 1) (gridKernel V (t / (j + 1)) j)) atTop
      (𝓝 (boseTrace L n V t)) := by
  obtain ⟨B, hB⟩ := hV.bounded
  rw [boseTrace_eq hL ht (isDominated_bounded hV.measurable hV0 hB ht)]
  exact Limit.tendsto_closedSum hL ht Limit.isWeight_one
    (fun j => isDominated_grid hV.measurable hV0 ht j) fun X Y =>
      tendsto_gridKernel hV.measurable hB ht X Y

theorem gridTrace_pos (hL : 0 < L) (hV : IsPotential L V) (hV0 : ∀ X, 0 ≤ V X) (ht : 0 < t) (j : ℕ) :
    0 < Limit.closedSum L n (fun _ => 1) (gridKernel V (t / (j + 1)) j) := by
  obtain ⟨B, hB⟩ := hV.bounded
  exact closedSum_pos hL ht (isDominated_grid hV.measurable hV0 ht j) (Real.exp_pos _)
    (le_gridKernel hV.measurable hV0 (fun X => (le_abs_self _).trans (hB X)) ht j)

/-- The partition function with a nonnegative potential is positive. -/
theorem boseTrace_pos_of_nonneg (hL : 0 < L) (hV : IsPotential L V) (hV0 : ∀ X, 0 ≤ V X)
    (ht : 0 < t) : 0 < boseTrace L n V t := by
  obtain ⟨B, hB⟩ := hV.bounded
  have hK := isDominated_bounded hV.measurable hV0 hB ht
  rw [boseTrace_eq hL ht hK]
  exact closedSum_pos hL ht hK (Real.exp_pos _) (le_boundedKernel hV.measurable hV0 hB ht)

end BoseGas2D.Gas.Slab
