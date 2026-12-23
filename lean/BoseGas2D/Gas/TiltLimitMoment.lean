-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltLimitStep

/-!
# The factor of a double step after division by the exponential of the field

After the division by `exp(2h |∇f|²)` the factor of a double step has the mean one and the mean square
one up to errors of the order `h^{3/2}`. The kernel of a double step is at most the heat kernel at a
slightly later time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

open Unfold

variable {f : Plane → ℝ} {M h : ℝ}

/-- The factor of a double step divided by the exponential of the field `ω`. -/
def midFac (f : Plane → ℝ) (h : ℝ) (ω : Plane → ℝ) (x z : Plane) : ℝ :=
  midMean f h x z * Real.exp (-(2 * h * ω z))

/-- A field that is close to `|∇f(x)|²` near `x`. -/
structure IsField (f : Plane → ℝ) (M : ℝ) (x : Plane) (ω : Plane → ℝ) : Prop where
  measurable : Measurable ω
  nonneg : ∀ z, 0 ≤ ω z
  le : ∀ z, ω z ≤ M ^ 2
  near : ∀ z, |ω z - ‖fderiv ℝ f x‖ ^ 2| ≤ 2 * M ^ 2 * ‖z - x‖

theorem gradSq_le (hf : IsSmooth f M) (x : Plane) : ‖fderiv ℝ f x‖ ^ 2 ≤ M ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (hf.first x) 2

theorem measurable_gradSq (hf : IsSmooth f M) : Measurable fun x => ‖fderiv ℝ f x‖ ^ 2 :=
  (hf.contDiff_one.continuous.norm.pow 2).measurable

theorem gradSq_sub_le (hf : IsSmooth f M) (x z : Plane) :
    |‖fderiv ℝ f z‖ ^ 2 - ‖fderiv ℝ f x‖ ^ 2| ≤ 2 * M ^ 2 * ‖z - x‖ := by
  have h1 := hf.fderiv_sub_le x (z - x)
  rw [add_sub_cancel] at h1
  have h2 := (abs_norm_sub_norm_le (fderiv ℝ f z) (fderiv ℝ f x)).trans h1
  have h3 : |‖fderiv ℝ f z‖ + ‖fderiv ℝ f x‖| ≤ 2 * M := by
    rw [abs_of_nonneg (by positivity)]
    linarith [hf.first x, hf.first z]
  have hM := hf.pos
  rw [sq_sub_sq, abs_mul]
  calc _ ≤ (2 * M) * (M * ‖z - x‖) := by gcongr
    _ = _ := by ring

theorem isField_const (hf : IsSmooth f M) (x : Plane) :
    IsField f M x fun _ => ‖fderiv ℝ f x‖ ^ 2 where
  measurable := measurable_const
  nonneg _ := sq_nonneg _
  le _ := gradSq_le hf x
  near z := by
    rw [sub_self, abs_zero]
    positivity

theorem isField_end (hf : IsSmooth f M) (x : Plane) : IsField f M x fun z => ‖fderiv ℝ f z‖ ^ 2 where
  measurable := measurable_gradSq hf
  nonneg _ := sq_nonneg _
  le z := gradSq_le hf z
  near z := gradSq_sub_le hf x z

theorem midFac_nonneg (f : Plane → ℝ) (h : ℝ) (ω : Plane → ℝ) (x z : Plane) : 0 ≤ midFac f h ω x z :=
  mul_nonneg (midMean_nonneg f h x z) (Real.exp_pos _).le

theorem midFac_le (hf : IsSmooth f M) (hh : 0 < h) {ω : Plane → ℝ} (hω : ∀ z, 0 ≤ ω z)
    (x z : Plane) : midFac f h ω x z ≤ Real.exp (4 * M) := by
  have h1 : Real.exp (-(2 * h * ω z)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by positivity) (hω z)))
  calc midFac f h ω x z ≤ midMean f h x z * 1 :=
        mul_le_mul_of_nonneg_left h1 (midMean_nonneg f h x z)
    _ ≤ _ := by rw [mul_one]; exact midMean_le hf h x z

theorem measurable_midFac (hf : IsSmooth f M) (h : ℝ) {ω : Plane → ℝ} (hω : Measurable ω)
    (x : Plane) : Measurable fun z => midFac f h ω x z := by
  unfold midFac
  exact Measurable.mul ((measurable_midMean hf h).comp (measurable_const.prodMk measurable_id))
    (Real.measurable_exp.comp (hω.const_mul _).neg)

/-- The constant for the first order. -/
def momentA (M : ℝ) : ℝ := tiltC M * (2 + 36 * gaussL) + 2 * M ^ 2

/-- The constant for the error of the exponential of the field. -/
def momentB (M : ℝ) : ℝ :=
  Real.exp (4 * M) * (4 * (M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) + 8 * M ^ 2)

/-- The constant for the mean. -/
def momentC (M : ℝ) : ℝ :=
  momentB M * 72 * gaussL + 4 * (M ^ 2) ^ 2 + (1 + 2 * M ^ 2) * (tiltC M * 72 * gaussL ^ 2)

/-- The constant for the mean square. -/
def momentK (M : ℝ) : ℝ := 2 * momentC M + momentA M ^ 2 * 72 * gaussL

theorem gaussL_pos : 0 < gaussL := one_pos.trans_le one_le_gaussL

section Bounds

variable {x : Plane} {ω : Plane → ℝ}

/-- The factor is close to one. -/
theorem abs_midFac_sub_one_le (hf : IsSmooth f M) (hh : 0 < h) (hω : IsField f M x ω) (w : Plane) :
    |midFac f h ω x (x + √(2 * h) • w) - 1| ≤ h * momentA M * (1 + ‖w‖) ^ 2 := by
  set z := x + √(2 * h) • w with hz
  have hC := one_le_tiltC hf
  have hL := one_le_gaussL
  have hw := norm_nonneg w
  have h1 : ‖z - x‖ ^ 2 = 2 * h * ‖w‖ ^ 2 := by
    rw [hz, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
  have h2 := abs_midMean_sub_one_le hf hh x z
  rw [h1] at h2
  have hN : 1 ≤ (1 + ‖w‖) ^ 2 := one_le_pow₀ (by linarith)
  have hN' : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by gcongr; linarith
  have h3 : |midMean f h x z - 1| ≤ h * (tiltC M * (2 + 36 * gaussL)) * (1 + ‖w‖) ^ 2 := by
    refine h2.trans ?_
    have h4 : 2 * h * ‖w‖ ^ 2 + 36 * gaussL * h ≤ h * (2 + 36 * gaussL) * (1 + ‖w‖) ^ 2 := by
      have h5 : 36 * gaussL * h * 1 ≤ 36 * gaussL * h * (1 + ‖w‖) ^ 2 := by gcongr
      have h6 : 2 * h * ‖w‖ ^ 2 ≤ 2 * h * (1 + ‖w‖) ^ 2 := by gcongr
      linarith
    calc _ ≤ tiltC M * (h * (2 + 36 * gaussL) * (1 + ‖w‖) ^ 2) := by gcongr
      _ = _ := by ring
  set y := 2 * h * ω z with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) (hω.nonneg z)
  have hy1 : y ≤ 2 * h * M ^ 2 := mul_le_mul_of_nonneg_left (hω.le z) (by positivity)
  have e1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hy0)
  have e2 : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have e3 : |Real.exp (-y) - 1| ≤ 2 * h * M ^ 2 * (1 + ‖w‖) ^ 2 := by
    have h7 : 2 * h * M ^ 2 * 1 ≤ 2 * h * M ^ 2 * (1 + ‖w‖) ^ 2 := by gcongr
    have h8 : 0 ≤ 2 * h * M ^ 2 * (1 + ‖w‖) ^ 2 := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have e4 : midFac f h ω x z - 1 = (midMean f h x z - 1) * Real.exp (-y) + (Real.exp (-y) - 1) := by
    rw [midFac]; ring
  rw [e4]
  refine (abs_add_le _ _).trans ?_
  have e5 : |(midMean f h x z - 1) * Real.exp (-y)| ≤ |midMean f h x z - 1| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) e1
  have e6 : h * momentA M * (1 + ‖w‖) ^ 2 = h * (tiltC M * (2 + 36 * gaussL)) * (1 + ‖w‖) ^ 2 +
      2 * h * M ^ 2 * (1 + ‖w‖) ^ 2 := by rw [momentA]; ring
  rw [e6]
  linarith

/-- The exponential of the field may be replaced by its expansion at `x`. -/
theorem abs_midFac_sub_le (hf : IsSmooth f M) (hh : 0 < h) (hh1 : h ≤ 1) (hω : IsField f M x ω)
    (w : Plane) : |midFac f h ω x (x + √(2 * h) • w) -
      (1 - 2 * h * ‖fderiv ℝ f x‖ ^ 2) * midMean f h x (x + √(2 * h) • w)| ≤
        momentB M * √h ^ 3 * (1 + ‖w‖) ^ 4 := by
  set z := x + √(2 * h) • w with hz
  set s := √h with hs
  set W := ‖fderiv ℝ f x‖ ^ 2 with hW
  have hs0 : 0 ≤ s := Real.sqrt_nonneg h
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  have hw := norm_nonneg w
  have hM := hf.pos
  have h1 : ‖z - x‖ ≤ 2 * s * (1 + ‖w‖) ^ 4 := by
    rw [hz, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_mul two_pos.le]
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left two_pos.le]; norm_num
    have h3 : ‖w‖ ≤ (1 + ‖w‖) ^ 4 := by
      calc ‖w‖ ≤ (1 + ‖w‖) ^ 1 := by rw [pow_one]; linarith
        _ ≤ (1 + ‖w‖) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
  set y := 2 * h * ω z with hy
  have hy0 : 0 ≤ y := mul_nonneg (by positivity) (hω.nonneg z)
  have hy1 : y ≤ 2 * h * M ^ 2 := mul_le_mul_of_nonneg_left (hω.le z) (by positivity)
  have hy2 : y ≤ 2 * M ^ 2 := by
    refine hy1.trans ?_
    have : 2 * h * M ^ 2 ≤ 2 * 1 * M ^ 2 := by gcongr
    linarith
  have hN : 1 ≤ (1 + ‖w‖) ^ 4 := one_le_pow₀ (by linarith)
  have hs3 : h * s = s ^ 3 := by rw [← hs2]; ring
  have hs4 : h ^ 2 ≤ s ^ 3 := by
    rw [← hs2, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have e1 : |Real.exp (-y) - 1 + y| ≤
      4 * (M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) * (s ^ 3 * (1 + ‖w‖) ^ 4) := by
    have h2 := abs_exp_sub_two (-y)
    rw [sub_neg_eq_add, neg_sq, abs_neg, abs_of_nonneg hy0] at h2
    refine h2.trans ?_
    calc y ^ 2 * Real.exp y ≤ (2 * h * M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) := by gcongr
      _ = 4 * (M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) * (h ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr
  have e2 : |2 * h * (ω z - W)| ≤ 8 * M ^ 2 * (s ^ 3 * (1 + ‖w‖) ^ 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * h * |ω z - W| ≤ 2 * h * (2 * M ^ 2 * (2 * s * (1 + ‖w‖) ^ 4)) := by
          gcongr
          exact (hω.near z).trans (by gcongr)
      _ = 8 * M ^ 2 * ((h * s) * (1 + ‖w‖) ^ 4) := by ring
      _ = _ := by rw [hs3]
  have e3 : midFac f h ω x z - (1 - 2 * h * W) * midMean f h x z =
      midMean f h x z * ((Real.exp (-y) - 1 + y) - 2 * h * (ω z - W)) := by
    rw [midFac, hy]; ring
  rw [e3, abs_mul, abs_of_nonneg (midMean_nonneg f h x z)]
  have e4 : |(Real.exp (-y) - 1 + y) - 2 * h * (ω z - W)| ≤
      (4 * (M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) + 8 * M ^ 2) * (s ^ 3 * (1 + ‖w‖) ^ 4) := by
    refine (abs_sub _ _).trans ?_
    linarith
  calc _ ≤ Real.exp (4 * M) * ((4 * (M ^ 2) ^ 2 * Real.exp (2 * M ^ 2) + 8 * M ^ 2) *
        (s ^ 3 * (1 + ‖w‖) ^ 4)) := by
        gcongr
        exact midMean_le hf h x z
    _ = _ := by rw [momentB]; ring

theorem integrable_comp_step {φ : Plane → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C)
    (x : Plane) (s : ℝ) : Integrable (fun w : Plane => φ (x + s • w)) gauss :=
  Integrable.of_bound (hφ.comp (by fun_prop)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun w => hC _)

theorem momentB_nonneg (M : ℝ) : 0 ≤ momentB M := by unfold momentB; positivity

/-- **The mean of the factor.** -/
theorem abs_integral_midFac_sub_one_le (hf : IsSmooth f M) (hh : 0 < h) (hh1 : h ≤ 1)
    (hω : IsField f M x ω) :
    |(∫ z, heat (2 * h) (z - x) * midFac f h ω x z) - 1| ≤ momentC M * √h ^ 3 := by
  have h2h : 0 < 2 * h := by positivity
  have hm1 := measurable_midFac hf h hω.measurable x
  have hm2 : Measurable fun z => midMean f h x z :=
    (measurable_midMean hf h).comp (measurable_const.prodMk measurable_id)
  have i1 : Integrable (fun w => midFac f h ω x (x + √(2 * h) • w)) gauss :=
    integrable_comp_step hm1 (C := Real.exp (4 * M)) (fun z => by
      rw [abs_of_nonneg (midFac_nonneg f h ω x z)]
      exact midFac_le hf hh hω.nonneg x z) x _
  have i2 : Integrable (fun w => midMean f h x (x + √(2 * h) • w)) gauss :=
    integrable_comp_step hm2 (C := Real.exp (4 * M)) (fun z => by
      rw [abs_of_nonneg (midMean_nonneg f h x z)]
      exact midMean_le hf h x z) x _
  have hmean := abs_integral_midMean_sub_le hf hh hh1 x
  rw [integral_heat_scale h2h x hm2] at hmean
  rw [integral_heat_scale h2h x hm1]
  set W := ‖fderiv ℝ f x‖ ^ 2 with hW
  set s := √h with hs
  set I := ∫ w, midMean f h x (x + √(2 * h) • w) ∂gauss with hI
  have hs0 : 0 ≤ s := Real.sqrt_nonneg h
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  have hs4 : h ^ 2 ≤ s ^ 3 := by
    rw [← hs2, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have h1 := abs_integral_gauss_le (φ := fun w => midFac f h ω x (x + √(2 * h) • w) -
    (1 - 2 * h * W) * midMean f h x (x + √(2 * h) • w)) (fun w => abs_midFac_sub_le hf hh hh1 hω w)
    (mul_nonneg (momentB_nonneg M) (by positivity))
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at h1
  have hW0 : 0 ≤ W := sq_nonneg _
  have hW1 : W ≤ M ^ 2 := gradSq_le hf x
  have hCt := one_le_tiltC hf
  have e1 : |(1 - 2 * h * W) * (I - (1 + 2 * h * W))| ≤
      (1 + 2 * M ^ 2) * (tiltC M * 72 * gaussL ^ 2 * s ^ 3) := by
    rw [abs_mul]
    have h3 : |1 - 2 * h * W| ≤ 1 + 2 * M ^ 2 := by
      have h4 : 2 * h * W ≤ 2 * 1 * M ^ 2 := by gcongr
      have h5 : 0 ≤ 2 * h * W := by positivity
      exact abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have e2 : (2 * h * W) ^ 2 ≤ 4 * (M ^ 2) ^ 2 * s ^ 3 := by
    calc (2 * h * W) ^ 2 = 4 * W ^ 2 * h ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e3 : 0 ≤ (2 * h * W) ^ 2 := sq_nonneg _
  have e4 : (∫ w, midFac f h ω x (x + √(2 * h) • w) ∂gauss) - 1 =
      ((∫ w, midFac f h ω x (x + √(2 * h) • w) ∂gauss) - (1 - 2 * h * W) * I) +
        (1 - 2 * h * W) * (I - (1 + 2 * h * W)) - (2 * h * W) ^ 2 := by ring
  rw [e4]
  have b1 := abs_le.1 h1
  have b2 := abs_le.1 e1
  have e5 : momentC M * s ^ 3 = momentB M * s ^ 3 * 72 * gaussL + 4 * (M ^ 2) ^ 2 * s ^ 3 +
      (1 + 2 * M ^ 2) * (tiltC M * 72 * gaussL ^ 2 * s ^ 3) := by rw [momentC]; ring
  rw [e5]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The mean square of the factor.** -/
theorem integral_midFac_sq_le (hf : IsSmooth f M) (hh : 0 < h) (hh1 : h ≤ 1)
    (hω : IsField f M x ω) :
    ∫ z, heat (2 * h) (z - x) * midFac f h ω x z ^ 2 ≤ 1 + momentK M * √h ^ 3 := by
  have h2h : 0 < 2 * h := by positivity
  have hm1 := measurable_midFac hf h hω.measurable x
  have hmean := abs_integral_midFac_sub_one_le hf hh hh1 hω
  rw [integral_heat_scale h2h x hm1] at hmean
  rw [integral_heat_scale h2h x (φ := fun z => midFac f h ω x z ^ 2) (hm1.pow_const 2)]
  set e : Plane → ℝ := fun w => midFac f h ω x (x + √(2 * h) • w) with he
  have hb : ∀ z, |midFac f h ω x z| ≤ Real.exp (4 * M) := fun z => by
    rw [abs_of_nonneg (midFac_nonneg f h ω x z)]
    exact midFac_le hf hh hω.nonneg x z
  have i1 : Integrable e gauss := integrable_comp_step hm1 hb x _
  have i2 : Integrable (fun w => (e w - 1) ^ 2) gauss :=
    integrable_comp_step (φ := fun z => (midFac f h ω x z - 1) ^ 2) ((hm1.sub_const 1).pow_const 2)
      (C := (Real.exp (4 * M) + 1) ^ 2) (fun z => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        gcongr
        refine (abs_sub _ _).trans ?_
        rw [abs_one]
        linarith [hb z]) x _
  have i3 : Integrable (fun w => 2 * e w - 1) gauss := (i1.const_mul 2).sub (integrable_const 1)
  have h1 : ∫ w, e w ^ 2 ∂gauss = 2 * (∫ w, e w ∂gauss) - 1 + ∫ w, (e w - 1) ^ 2 ∂gauss := by
    have h2 : ∀ w, e w ^ 2 = (2 * e w - 1) + (e w - 1) ^ 2 := fun w => by ring
    simp_rw [h2]
    rw [integral_add i3 i2, integral_sub (i1.const_mul 2) (integrable_const 1), integral_const_mul]
    simp
  set s := √h with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg h
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hh1
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  have hs4 : h ^ 2 ≤ s ^ 3 := by
    rw [← hs2, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 (by norm_num)
  have hL := gaussL_pos
  have h3 := abs_integral_gauss_le (φ := fun w => (e w - 1) ^ 2) (c := momentA M ^ 2 * s ^ 3)
    (fun w => ?_) (by positivity)
  · have b1 := abs_le.1 hmean
    have b2 := abs_le.1 h3
    have e5 : momentK M * s ^ 3 = 2 * (momentC M * s ^ 3) +
        momentA M ^ 2 * s ^ 3 * 72 * gaussL := by rw [momentK]; ring
    rw [h1, e5]
    linarith
  · have h4 := abs_midFac_sub_one_le hf hh hω w
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |e w - 1| ^ 2 ≤ (h * momentA M * (1 + ‖w‖) ^ 2) ^ 2 := by gcongr
      _ = momentA M ^ 2 * h ^ 2 * (1 + ‖w‖) ^ 4 := by ring
      _ ≤ _ := by gcongr

end Bounds

/-! ### The bound by a heat kernel -/

/-- The constant in the change of the time. -/
def domC (M : ℝ) : ℝ := tiltC M * (36 * gaussL)

theorem one_le_domC (hf : IsSmooth f M) : 1 ≤ domC M := by
  have h1 := one_le_tiltC hf
  have h2 := one_le_gaussL
  unfold domC
  nlinarith

theorem inv_one_sub_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : (1 - y)⁻¹ ≤ Real.exp (2 * y) := by
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  have h2 := Real.add_one_le_exp (2 * y)
  have h3 : (2 * y + 1) * (1 - y) ≤ Real.exp (2 * y) * (1 - y) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith

/-- **Domination of a double step** by the heat kernel at a later time. -/
theorem heat_mul_midMean_le (hf : IsSmooth f M) (hh : 0 < h) (hs : 16 * domC M * h ≤ 1)
    (x z : Plane) : heat (2 * h) (z - x) * midMean f h x z ≤
      Real.exp (17 * domC M * h) * heat (2 * h / (1 - 8 * domC M * h)) (z - x) := by
  set C := domC M with hC
  set y := 8 * C * h with hy
  set A := ‖z - x‖ ^ 2 with hA
  have hC1 : 1 ≤ C := one_le_domC hf
  have hC0 : 0 < C := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 2 := by rw [hy]; linarith
  have h1y : 0 < 1 - y := by linarith
  have hA0 : 0 ≤ A := by positivity
  have hpi := Real.pi_pos
  have h1 : midMean f h x z ≤ Real.exp (C * A + C * h) := by
    have h2 := (abs_le.1 (abs_midMean_sub_one_le hf hh x z)).2
    have h3 : tiltC M * A ≤ C * A := by
      have h4 := one_le_tiltC hf
      have h5 := one_le_gaussL
      rw [hC, domC]
      gcongr
      nlinarith
    have h6 : tiltC M * (A + 36 * gaussL * h) = tiltC M * A + C * h := by rw [hC, domC]; ring
    rw [← hA, h6] at h2
    linarith [Real.add_one_le_exp (C * A + C * h)]
  have h2 : heat (2 * h) (z - x) * Real.exp (C * A + C * h) =
      (1 - y)⁻¹ * Real.exp (C * h) * heat (2 * h / (1 - y)) (z - x) := by
    unfold heat
    rw [← hA]
    have h3 : -A / (4 * (2 * h)) + (C * A + C * h) = C * h + -A / (4 * (2 * h / (1 - y))) := by
      rw [hy]
      have : 1 - 8 * C * h ≠ 0 := h1y.ne'
      field_simp
      ring
    rw [mul_assoc, ← Real.exp_add, h3, Real.exp_add]
    field_simp
  calc _ ≤ heat (2 * h) (z - x) * Real.exp (C * A + C * h) :=
        mul_le_mul_of_nonneg_left h1 (heat_nonneg (by positivity) _)
    _ = (1 - y)⁻¹ * Real.exp (C * h) * heat (2 * h / (1 - y)) (z - x) := h2
    _ ≤ Real.exp (2 * y) * Real.exp (C * h) * heat (2 * h / (1 - y)) (z - x) := by
        have := heat_nonneg (t := 2 * h / (1 - y)) (by positivity) (z - x)
        gcongr
        exact inv_one_sub_le hy0 hy1
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        rw [hy]
        ring

end BoseGas2D.Gas.TiltLimit
