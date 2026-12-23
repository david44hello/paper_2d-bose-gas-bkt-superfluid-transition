-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltLimitBound
public import BoseGas2D.Gas.SlabLimit

/-!
# The limit of the traces with a tilt

The kernels of `2^p` double steps with a tilt are bounded by dominated kernels that converge to the
kernel of the gas with the additional field. So the traces are at most the trace of the limit plus a
small error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.TiltLimit

open Unfold

variable {n : ℕ} {f : Plane → ℝ} {M L t : ℝ} {U : (Fin n → Plane) → ℝ}

/-! ### The potential with the field -/

theorem sum_gradSq_le (hf : IsSmooth f M) (X : Fin n → Plane) :
    ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 ≤ n * M ^ 2 := by
  calc _ ≤ ∑ _i : Fin n, M ^ 2 := Finset.sum_le_sum fun i _ => gradSq_le hf (X i)
    _ = _ := by simp

theorem isPotential_tiltV (hf : IsSmooth f M)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) (hU : IsPotential L U) :
    IsPotential L (tiltV f U) where
  measurable := measurable_tiltV hf hU.measurable
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    refine ⟨B + n * M ^ 2, fun X => ?_⟩
    have h1 := abs_le.1 (hB X)
    have h2 := sum_gradSq_le hf X
    have h3 : 0 ≤ ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold tiltV
    exact abs_le.2 ⟨by linarith, by linarith⟩
  periodic X u := by
    unfold tiltV
    rw [hU.periodic X u]
    simp_rw [fderiv_periodic hfp]
  symm π X := by
    unfold tiltV
    rw [hU.symm π X]
    congr 1
    exact Equiv.sum_comp π fun i => ‖fderiv ℝ f (X i)‖ ^ 2

/-! ### The error -/

theorem stepErr_le {κ x l : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (n m : ℕ) (hx : (n * m : ℕ) * κ ≤ x)
    (hl : 0 < l) (hQ : Real.exp x - 1 + 2 * x ≤ l ^ 2) :
    stepErr ((1 - κ) ^ n) ((1 + κ) ^ n) l 1 m ≤ l := by
  have h1 : ((1 + κ) ^ n) ^ m ≤ Real.exp x := by
    rw [← pow_mul]
    have h2 : 1 + κ ≤ Real.exp κ := by linarith [Real.add_one_le_exp κ]
    calc (1 + κ) ^ (n * m) ≤ Real.exp κ ^ (n * m) := pow_le_pow_left₀ (by linarith) h2 _
      _ = Real.exp ((n * m : ℕ) * κ) := (Real.exp_nat_mul κ (n * m)).symm
      _ ≤ _ := Real.exp_le_exp.2 hx
  have h3 : 1 - x ≤ ((1 - κ) ^ n) ^ m := by
    rw [← pow_mul]
    have h4 := one_add_mul_le_pow (a := -κ) (by linarith) (n * m)
    rw [← sub_eq_add_neg] at h4
    linarith
  unfold stepErr
  have h5 : (1 : ℝ) ^ 2 * ((1 + κ) ^ n) ^ m - 2 * 1 * ((1 - κ) ^ n) ^ m + 1 ≤ l ^ 2 := by linarith
  have h6 : l ^ 2 / (2 * l) = l / 2 := by field_simp
  have h7 := div_le_div_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * l)
  rw [h6] at h7
  linarith

/-- The half step on the grid with `2^p` double steps. -/
def stepH (t : ℝ) (p : ℕ) : ℝ := t / 2 ^ (p + 1)

/-- The constant in the errors of the moments. -/
def errK (M : ℝ) : ℝ := |momentC M| + |momentK M|

/-- The exponent of the errors. -/
def errX (n : ℕ) (M t : ℝ) (p : ℕ) : ℝ := n * (t / 2) * errK M * √(stepH t p)

/-- The size of the error. -/
def errL (n : ℕ) (M t : ℝ) (p : ℕ) : ℝ :=
  √(Real.exp (errX n M t p) - 1 + 2 * errX n M t p + stepH t p)

theorem stepH_pos (ht : 0 < t) (p : ℕ) : 0 < stepH t p := by unfold stepH; positivity

theorem two_mul_stepH (t : ℝ) (p : ℕ) : 2 * stepH t p = t / 2 ^ p := by
  unfold stepH
  rw [pow_succ]
  field_simp

theorem tendsto_stepH (t : ℝ) : Tendsto (stepH t) atTop (𝓝 0) :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).comp
    (tendsto_add_atTop_nat 1)

theorem errK_nonneg (M : ℝ) : 0 ≤ errK M := by unfold errK; positivity

theorem errX_nonneg (n : ℕ) (M : ℝ) (ht : 0 < t) (p : ℕ) : 0 ≤ errX n M t p := by
  have := errK_nonneg M
  unfold errX
  positivity

theorem errL_arg_pos (n : ℕ) (M : ℝ) (ht : 0 < t) (p : ℕ) :
    0 < Real.exp (errX n M t p) - 1 + 2 * errX n M t p + stepH t p := by
  have h1 := errX_nonneg n M ht p
  have h2 := Real.one_le_exp h1
  linarith [stepH_pos ht p]

theorem tendsto_errL (n : ℕ) (M t : ℝ) : Tendsto (errL n M t) atTop (𝓝 0) := by
  have h1 := tendsto_stepH t
  have h2 : Tendsto (errX n M t) atTop (𝓝 0) := by
    have h3 := h1.sqrt.const_mul (n * (t / 2) * errK M)
    rwa [Real.sqrt_zero, mul_zero] at h3
  have h4 := (((h2.rexp.sub_const 1).add (h2.const_mul 2)).add h1).sqrt
  change Tendsto (fun p => √(Real.exp (errX n M t p) - 1 + 2 * errX n M t p + stepH t p)) atTop (𝓝 0)
  simpa using h4

/-! ### The kernels that dominate -/

/-- The constant in the bound by the heat kernel. -/
def domK (n : ℕ) (M t : ℝ) : ℝ := Real.exp (17 * domC M * n * t) * 4 ^ n

/-- The constant in the bound of the error. -/
def domG (n : ℕ) (M t : ℝ) : ℝ := Real.exp (17 * domC M * n * t) * (2 * Real.pi * t)⁻¹ ^ n

/-- The kernels that dominate the products of the double steps. -/
def topK (f : Plane → ℝ) (U : (Fin n → Plane) → ℝ) (M t : ℝ) (p : ℕ) (X Y : Fin n → Plane) : ℝ :=
  (domK n M t)⁻¹ * min (domK n M t * freeKernel (2 * t) X Y)
    (gridKernel (tiltV f U) (t / 2 ^ p) (2 ^ p - 1) X Y + 2 * (domG n M t * errL n M t p))

theorem domK_pos (n : ℕ) (M t : ℝ) : 0 < domK n M t := by unfold domK; positivity

theorem domG_nonneg (n : ℕ) (M : ℝ) (ht : 0 < t) : 0 ≤ domG n M t := by
  have := Real.pi_pos
  unfold domG
  positivity

theorem isDominated_topK (hf : IsSmooth f M) (hU : Measurable U) (hV0 : ∀ X, 0 ≤ tiltV f U X)
    (ht : 0 < t) (p : ℕ) : Limit.IsDominated (2 * t) (topK f U M t p) where
  measurable := by
    unfold topK Function.uncurry
    refine Measurable.const_mul (Measurable.min ?_ ?_) _
    · exact (Trotter.measurable_freeKernel (2 * t)).const_mul _
    · exact (measurable_gridKernel (measurable_tiltV hf hU) _ _).add_const _
  nonneg X Y := by
    have h1 := (Trotter.grid_bounds hV0 (by positivity : 0 < t / 2 ^ p) (2 ^ p - 1) X Y).1
    have h2 := freeKernel_nonneg' (by positivity : 0 < 2 * t) X Y
    have h3 := domK_pos n M t
    have h4 := domG_nonneg n M ht
    have h5 : 0 ≤ errL n M t p := Real.sqrt_nonneg _
    exact mul_nonneg (inv_nonneg.2 h3.le) (le_min (by positivity) (by positivity))
  le X Y := by
    have h3 := domK_pos n M t
    unfold topK
    rw [inv_mul_le_iff₀ h3]
    exact min_le_left _ _

/-- **The products of the double steps are dominated** on sufficiently fine grids. -/
theorem iterK_le_topK (hf : IsSmooth f M) (hU : Measurable U) (hV0 : ∀ X, 0 ≤ tiltV f U X)
    (ht : 0 < t) {p : ℕ} (hp : 1 ≤ p) (h1 : stepH t p ≤ 1) (h2 : 16 * domC M * stepH t p ≤ 1)
    (h3 : errK M * √(stepH t p) ^ 3 ≤ 1) (X Y : Fin n → Plane) :
    iterK volume (tiltK f U (stepH t p)) (2 ^ p - 1) X Y ≤
      ENNReal.ofReal (topK f U M t p X Y) * ENNReal.ofReal (domK n M t) := by
  have hh := stepH_pos ht p
  have hpi := Real.pi_pos
  have hC := one_le_domC hf
  have hKp := domK_pos n M t
  have hE := errK_nonneg M
  have hU0 : ∀ X, 0 ≤ U X := fun X => by
    have h1 := hV0 X
    have h3 : 0 ≤ ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold tiltV at h1
    linarith
  have hpow : ∀ q : ℕ, ((2 ^ q - 1 : ℕ) : ℝ) + 1 = 2 ^ q := fun q => by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hexp : ∀ k : ℕ, (k : ℝ) * stepH t p ≤ t →
      (Real.exp (17 * domC M * stepH t p) ^ n) ^ k ≤ Real.exp (17 * domC M * n * t) := by
    intro k hk
    rw [← pow_mul, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    calc (n : ℝ) * k * (17 * domC M * stepH t p) = 17 * domC M * n * (k * stepH t p) := by ring
      _ ≤ _ := by gcongr
  rw [← ENNReal.ofReal_mul' hKp.le]
  have h4 : topK f U M t p X Y * domK n M t = min (domK n M t * freeKernel (2 * t) X Y)
      (gridKernel (tiltV f U) (t / 2 ^ p) (2 ^ p - 1) X Y + 2 * (domG n M t * errL n M t p)) := by
    unfold topK
    field_simp
  rw [h4]
  have htwo : (2 : ℝ) ^ p * stepH t p = t / 2 := by
    unfold stepH
    rw [pow_succ]
    field_simp
  rw [ENNReal.ofReal_min]
  refine le_min ?_ ?_
  · -- the bound by a heat kernel
    refine (iterK_tiltK_le hf hh h2 hU0 (2 ^ p - 1) X Y).trans (ENNReal.ofReal_le_ofReal ?_)
    have h5 : 0 < 1 - 8 * domC M * stepH t p := by linarith
    have h6 : (((2 ^ p - 1 : ℕ) : ℝ) + 1) * (2 * stepH t p / (1 - 8 * domC M * stepH t p)) =
        t / (1 - 8 * domC M * stepH t p) := by
      rw [hpow, ← mul_div_assoc]
      congr 1
      linarith
    have h7 : t ≤ t / (1 - 8 * domC M * stepH t p) := by
      rw [le_div_iff₀ h5]
      have : 0 ≤ t * (8 * domC M * stepH t p) := by positivity
      linarith
    have h8 : t / (1 - 8 * domC M * stepH t p) ≤ 2 * t := by
      rw [div_le_iff₀ h5]
      nlinarith
    have h9 := Trotter.freeKernel_le ht (by linarith) h8 X Y
    rw [Fintype.card_fin] at h9
    rw [h6, Nat.sub_add_cancel Nat.one_le_two_pow]
    have h10 := hexp (2 ^ p) (by push_cast; linarith)
    calc _ ≤ Real.exp (17 * domC M * n * t) * (4 ^ n * freeKernel (2 * t) X Y) :=
          mul_le_mul h10 h9 (freeKernel_nonneg' (by linarith) X Y) (Real.exp_pos _).le
      _ = _ := by rw [domK]; ring
  · -- the comparison with the kernel on the grid
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have hidx : 2 ^ (q + 1) - 1 = (2 ^ q - 1) + ((2 ^ q - 1) + 1) := by rw [pow_succ]; omega
    set h := stepH t (q + 1) with hhdef
    have hs0 : 0 ≤ √h := Real.sqrt_nonneg h
    have hs3 : √h ^ 3 = h * √h := by rw [pow_succ, Real.sq_sqrt hh.le]
    have hhalf : (2 : ℝ) ^ q * h = t / 4 := by
      rw [pow_succ] at htwo
      linarith
    have hc1 : momentC M * √h ^ 3 ≤ errK M * √h ^ 3 := by
      gcongr
      exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hc2 : momentK M * √h ^ 3 ≤ errK M * √h ^ 3 := by
      gcongr
      exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
    have hl : 0 < errL n M t (q + 1) := Real.sqrt_pos.2 (errL_arg_pos n M ht (q + 1))
    have hmain := iterK_tiltK_le_gridKernel hf hU hV0 hh h1 h2 hc1 hc2 (by positivity) h3 hl
      (2 ^ q - 1) X Y
    rw [hidx]
    refine hmain.trans ?_
    have h5 := (Trotter.grid_bounds hV0 (by positivity : 0 < t / 2 ^ (q + 1))
      ((2 ^ q - 1) + ((2 ^ q - 1) + 1)) X Y).1
    have h6 := domG_nonneg n M ht
    rw [ENNReal.ofReal_add h5 (by positivity), hhdef, two_mul_stepH, ← hhdef]
    gcongr
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat, ENNReal.ofReal_mul h6,
      Nat.sub_add_cancel hq1, hpow]
    gcongr
    · -- the constant
      have h7 : 4 * Real.pi * (2 ^ q * (2 * h)) = 2 * Real.pi * t := by
        calc _ = 8 * Real.pi * (2 ^ q * h) := by ring
          _ = _ := by rw [hhalf]; ring
      rw [← two_mul_stepH, ← hhdef, h7, domG]
      gcongr
      exact hexp (2 ^ q) (by push_cast; linarith)
    · -- the error
      refine stepErr_le (x := errX n M t (q + 1)) (by positivity) h3 n (2 ^ q) ?_ hl ?_
      · rw [hs3, errX, ← hhdef]
        push_cast
        calc (n : ℝ) * 2 ^ q * (errK M * (h * √h)) = n * (2 ^ q * h) * errK M * √h := by ring
          _ ≤ _ := by
            rw [hhalf]
            gcongr
            norm_num
      · rw [errL, Real.sq_sqrt (errL_arg_pos n M ht (q + 1)).le]
        linarith

/-! ### The limit -/

theorem isWeight_const {c : ℝ} (hc : 0 ≤ c) : Limit.IsWeight fun _ : Fin n → Fin 2 → ℤ => c :=
  ⟨c, hc, fun u => by
    rw [abs_of_nonneg hc]
    exact le_mul_of_one_le_right hc (Limit.one_le_windFactor u)⟩

theorem closedSum_const_mul (L : ℝ) (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ) :
    Limit.closedSum L n (fun _ => c) (fun X Y => c⁻¹ * K X Y) = Limit.closedSum L n (fun _ => 1) K := by
  unfold Limit.closedSum Limit.shiftSum Limit.shiftTrace
  simp_rw [integral_const_mul, mul_inv_cancel_left₀ hc, one_mul]

theorem tendsto_topK (hL : 0 < L) (hf : IsSmooth f M) (hU : Measurable U)
    (hV : IsPotential L (tiltV f U)) (hV0 : ∀ X, 0 ≤ tiltV f U X) (ht : 0 < t) :
    Tendsto (fun p => Limit.closedSum L n (fun _ => domK n M t) (topK f U M t p)) atTop
      (𝓝 (boseTrace L n (tiltV f U) t)) := by
  obtain ⟨B, hB⟩ := hV.bounded
  have hKp := domK_pos n M t
  have hK := Slab.isDominated_bounded hV.measurable hV0 hB ht
  have hj : Tendsto (fun p : ℕ => 2 ^ p - 1) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  have hcast : ∀ p : ℕ, ((2 ^ p - 1 : ℕ) : ℝ) + 1 = 2 ^ p := fun p => by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  rw [Slab.boseTrace_eq hL ht hK, ← closedSum_const_mul L n hKp.ne']
  refine Limit.tendsto_closedSum hL (by positivity) (isWeight_const hKp.le)
    (fun p => isDominated_topK hf hU hV0 ht p) fun X Y => ?_
  refine Tendsto.const_mul _ ?_
  have h1 := (tendsto_gridKernel hV.measurable hB ht X Y).comp hj
  have h2 : Tendsto (fun p : ℕ => gridKernel (tiltV f U) (t / 2 ^ p) (2 ^ p - 1) X Y) atTop
      (𝓝 (boundedKernel (tiltV f U) t X Y)) := by
    refine h1.congr fun p => ?_
    simp only [Function.comp_apply, hcast]
  have h3 := h2.add (((tendsto_errL n M t).const_mul (domG n M t)).const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at h3
  have h4 := (tendsto_const_nhds (x := domK n M t * freeKernel (2 * t) X Y)).min h3
  have h5 : boundedKernel (tiltV f U) t X Y ≤ domK n M t * freeKernel (2 * t) X Y := by
    refine (hK.le X Y).trans ?_
    have h6 := Trotter.freeKernel_le ht (by linarith) (by linarith : t ≤ 2 * t) X Y
    rw [Fintype.card_fin] at h6
    refine h6.trans ?_
    have h7 := freeKernel_nonneg' (by positivity : 0 < 2 * t) X Y
    have h8 : (1 : ℝ) ≤ Real.exp (17 * domC M * n * t) := by
      have := one_le_domC hf
      exact Real.one_le_exp (by positivity)
    rw [domK]
    gcongr
    exact le_mul_of_one_le_left (by positivity) h8
  rwa [min_eq_right h5] at h4

/-- **The limit of the traces** for a nonnegative potential with the field. -/
theorem exists_trace_le (hL : 0 < L) (hf : IsSmooth f M) (hU : Measurable U)
    (hV : IsPotential L (tiltV f U)) (hV0 : ∀ X, 0 ≤ tiltV f U X) (ht : 0 < t) {ε : ℝ}
    (hε : 0 < ε) : ∃ p₀ : ℕ, ∀ p ≥ p₀, (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n),
      ∑' u : Fin n → Fin 2 → ℤ, ∫⁻ X, iterK volume (tiltK f U (stepH t p)) (2 ^ p - 1) X
        (fun i => (X ∘ π) i + period L (u i)) ∂Slab.cellConf L n ≤
          ENNReal.ofReal (boseTrace L n (tiltV f U) t + ε) := by
  have := Limit.isFiniteMeasure_cellVol hL n
  have hs := tendsto_stepH t
  have h1 : ∀ᶠ p in atTop, stepH t p ≤ 1 := hs.eventually (Iic_mem_nhds one_pos)
  have h2 : ∀ᶠ p in atTop, 16 * domC M * stepH t p ≤ 1 := by
    have h := hs.const_mul (16 * domC M)
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds one_pos)
  have h3 : ∀ᶠ p in atTop, errK M * √(stepH t p) ^ 3 ≤ 1 := by
    have h := (hs.sqrt.pow 3).const_mul (errK M)
    rw [Real.sqrt_zero, zero_pow three_ne_zero, mul_zero] at h
    exact h.eventually (Iic_mem_nhds one_pos)
  have h4 := (tendsto_topK hL hf hU hV hV0 ht).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (((h1.and h2).and h3).and (h4.and (eventually_ge_atTop 1)))
  refine ⟨p₀, fun p hp => ?_⟩
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4, c5⟩ := hp₀ p hp
  have hsum := Limit.sum_tsum_lintegral (fun π => Limit.isFrame_closed hL n π)
    (isDominated_topK (n := n) hf hU hV0 ht p) hL (by positivity) (isWeight_const (domK_pos n M t).le)
    fun _ => (domK_pos n M t).le
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_of_lt c4))
  rw [Limit.closedSum, ← Limit.inv_factorial_mul_ofReal, ← hsum, Slab.cellVol_eq]
  gcongr with π _ u
  rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun X => iterK_le_topK hf hU hV0 ht c5 c1 c2 c3 X _

end BoseGas2D.Gas.TiltLimit
