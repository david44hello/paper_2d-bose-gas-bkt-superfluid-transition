-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltLimitMoment
public import BoseGas2D.Gas.TiltLimitIter
public import BoseGas2D.Gas.UnfoldGrid

/-!
# Products of double steps with a tilt for several particles

The kernel of many double steps with the tilt `f` and the potential energy `U` is at most the kernel on
the time grid with the potential `U - ∑ |∇f|²` plus a small error, and it is at most a constant times
a heat kernel.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

open Unfold

variable {n : ℕ} {f : Plane → ℝ} {M h : ℝ} {U : (Fin n → Plane) → ℝ}

/-! ### The heat kernel of several particles -/

theorem freeKernel_nonneg' {t : ℝ} (ht : 0 < t) (X Y : Fin n → Plane) : 0 ≤ freeKernel t X Y :=
  Finset.prod_nonneg fun _ _ => heat_nonneg ht _

theorem lintegral_freeKernel_mul' {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (X Y : Fin n → Plane) :
    ∫⁻ Q, ENNReal.ofReal (freeKernel s X Q) * ENNReal.ofReal (freeKernel t Q Y) =
      ENNReal.ofReal (freeKernel (s + t) X Y) := by
  rw [← Trotter.integral_freeKernel_mul hs ht,
    ofReal_integral_eq_lintegral_ofReal (Trotter.integrable_freeKernel_mul hs ht X Y)
      (Filter.Eventually.of_forall fun Q =>
        mul_nonneg (freeKernel_nonneg' hs _ _) (freeKernel_nonneg' ht _ _))]
  exact lintegral_congr fun Q => (ENNReal.ofReal_mul (freeKernel_nonneg' hs _ _)).symm

theorem iterK_mono {S : Type*} [MeasurableSpace S] {μ : Measure S} {A B : S → S → ℝ≥0∞}
    (hle : ∀ x z, A x z ≤ B x z) : ∀ (j : ℕ) (x y : S), iterK μ A j x y ≤ iterK μ B j x y
  | 0, x, y => hle x y
  | j + 1, x, y => lintegral_mono fun z => mul_le_mul' (hle x z) (iterK_mono hle j z y)

theorem iterK_freeKernel {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    ∀ (j : ℕ) (X Y : Fin n → Plane),
      iterK volume (fun X Y => ENNReal.ofReal (c * freeKernel t X Y)) j X Y =
        ENNReal.ofReal (c ^ (j + 1) * freeKernel (((j : ℝ) + 1) * t) X Y)
  | 0, X, Y => by simp [iterK]
  | j + 1, X, Y => by
    change ∫⁻ Z, ENNReal.ofReal (c * freeKernel t X Z) * iterK volume _ j Z Y = _
    simp_rw [iterK_freeKernel hc ht j, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_mul (pow_nonneg hc (j + 1))]
    have h1 : ∀ Z : Fin n → Plane, ENNReal.ofReal c * ENNReal.ofReal (freeKernel t X Z) *
        (ENNReal.ofReal (c ^ (j + 1)) * ENNReal.ofReal (freeKernel (((j : ℝ) + 1) * t) Z Y)) =
          (ENNReal.ofReal c * ENNReal.ofReal (c ^ (j + 1))) * (ENNReal.ofReal (freeKernel t X Z) *
            ENNReal.ofReal (freeKernel (((j : ℝ) + 1) * t) Z Y)) := fun Z => by ring
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      lintegral_freeKernel_mul' ht (by positivity), ← ENNReal.ofReal_mul hc, ← pow_succ',
      ENNReal.ofReal_mul (pow_nonneg hc _)]
    congr 3
    push_cast
    ring

theorem freeKernel_le_inv {t σ : ℝ} (ht : 0 < t) (hσ : t ≤ σ) (X Y : Fin n → Plane) :
    freeKernel σ X Y ≤ (4 * Real.pi * t)⁻¹ ^ n := by
  have hpi := Real.pi_pos
  have h1 : ∀ z : Plane, heat σ z ≤ (4 * Real.pi * t)⁻¹ := by
    intro z
    have h2 : Real.exp (-‖z‖ ^ 2 / (4 * σ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by linarith))
    have h3 : (4 * Real.pi * σ)⁻¹ ≤ (4 * Real.pi * t)⁻¹ := by gcongr
    unfold heat
    calc _ ≤ (4 * Real.pi * t)⁻¹ * 1 := by gcongr
      _ = _ := mul_one _
  unfold freeKernel
  calc _ ≤ ∏ _i : Fin n, (4 * Real.pi * t)⁻¹ :=
        Finset.prod_le_prod₀ (fun i _ => heat_nonneg (ht.trans_le hσ) _) fun i _ => h1 _
    _ = _ := by simp

/-! ### Products of factors that are one on average -/

/-- The product over the particles of factors with the mean and the mean square near one. -/
theorem isMeanOne_prod (hh : 0 < h) {e : Plane → Plane → ℝ} {C κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hm : ∀ x, Measurable fun z => e x z) (h0 : ∀ x z, 0 ≤ e x z) (hC : ∀ x z, e x z ≤ C)
    (hmean : ∀ x, 1 - κ ≤ ∫ z, heat (2 * h) (z - x) * e x z)
    (hsq : ∀ x, ∫ z, heat (2 * h) (z - x) * e x z ^ 2 ≤ 1 + κ) :
    IsMeanOne volume (fun X Z : Fin n → Plane => ENNReal.ofReal (freeKernel (2 * h) X Z))
      (fun X Z => ∏ i, e (X i) (Z i)) ((1 - κ) ^ n) ((1 + κ) ^ n) where
  nonneg X Z := Finset.prod_nonneg fun i _ => h0 _ _
  low := pow_nonneg (by linarith) n
  low_le := pow_le_one₀ (by linarith) (by linarith)
  high := one_le_pow₀ (by linarith)
  quad X α β c hα hβ hq := by
    have h2 : 0 < 2 * h := by positivity
    have hC0 : 0 ≤ C := (h0 0 0).trans (hC 0 0)
    have i0 : ∀ x : Plane, Integrable fun z : Plane => heat (2 * h) (z - x) := fun x =>
      (integrable_heat h2).comp_sub_right x
    have i1 : ∀ x : Plane, Integrable fun z => heat (2 * h) (z - x) * e x z := fun x =>
      (i0 x).mul_bdd (c := C) (hm x).aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (h0 x z)]; exact hC x z)
    have i2 : ∀ x : Plane, Integrable fun z => heat (2 * h) (z - x) * e x z ^ 2 := fun x =>
      (i0 x).mul_bdd (c := C ^ 2) ((hm x).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (h0 x z) (hC x z) 2)
    -- the products over the particles
    have e0 : ∀ Z : Fin n → Plane, freeKernel (2 * h) X Z = ∏ i, heat (2 * h) (Z i - X i) :=
      fun Z => rfl
    have e1 : ∀ Z : Fin n → Plane, freeKernel (2 * h) X Z * ∏ i, e (X i) (Z i) =
        ∏ i, heat (2 * h) (Z i - X i) * e (X i) (Z i) := fun Z =>
      (Finset.prod_mul_distrib).symm
    have e2 : ∀ Z : Fin n → Plane, freeKernel (2 * h) X Z * (∏ i, e (X i) (Z i)) ^ 2 =
        ∏ i, heat (2 * h) (Z i - X i) * e (X i) (Z i) ^ 2 := fun Z => by
      rw [← Finset.prod_pow, e0, ← Finset.prod_mul_distrib]
    have j0 : Integrable fun Z : Fin n → Plane => freeKernel (2 * h) X Z := by
      simp_rw [e0]
      exact Integrable.fintype_prod_dep (f := fun i z => heat (2 * h) (z - X i)) fun i => i0 (X i)
    have j1 : Integrable fun Z : Fin n → Plane => freeKernel (2 * h) X Z * ∏ i, e (X i) (Z i) := by
      simp_rw [e1]
      exact Integrable.fintype_prod_dep (f := fun i z => heat (2 * h) (z - X i) * e (X i) z)
        fun i => i1 (X i)
    have j2 : Integrable fun Z : Fin n → Plane =>
        freeKernel (2 * h) X Z * (∏ i, e (X i) (Z i)) ^ 2 := by
      simp_rw [e2]
      exact Integrable.fintype_prod_dep (f := fun i z => heat (2 * h) (z - X i) * e (X i) z ^ 2)
        fun i => i2 (X i)
    have m0 : ∫ Z : Fin n → Plane, freeKernel (2 * h) X Z = 1 := by
      simp_rw [e0]
      rw [integral_fintype_prod_volume_eq_prod fun (i : Fin n) z => heat (2 * h) (z - X i)]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [integral_sub_right_eq_self (fun z => heat (2 * h) z), integral_heat h2]
    have m1 : (1 - κ) ^ n ≤ ∫ Z : Fin n → Plane, freeKernel (2 * h) X Z * ∏ i, e (X i) (Z i) := by
      simp_rw [e1]
      rw [integral_fintype_prod_volume_eq_prod
        fun (i : Fin n) z => heat (2 * h) (z - X i) * e (X i) z]
      calc (1 - κ) ^ n = ∏ _i : Fin n, (1 - κ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by linarith) fun i _ => hmean (X i)
    have m2 : ∫ Z : Fin n → Plane, freeKernel (2 * h) X Z * (∏ i, e (X i) (Z i)) ^ 2 ≤
        (1 + κ) ^ n := by
      simp_rw [e2]
      rw [integral_fintype_prod_volume_eq_prod
        fun (i : Fin n) z => heat (2 * h) (z - X i) * e (X i) z ^ 2]
      calc _ ≤ ∏ _i : Fin n, (1 + κ) := Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun z =>
            mul_nonneg (heat_nonneg h2 _) (sq_nonneg _)) fun i _ => hsq (X i)
        _ = _ := by simp
    -- the quadratic polynomial
    have k1 : Integrable fun Z : Fin n → Plane =>
        α * (freeKernel (2 * h) X Z * (∏ i, e (X i) (Z i)) ^ 2) -
          2 * β * (freeKernel (2 * h) X Z * ∏ i, e (X i) (Z i)) :=
      (j2.const_mul α).sub (j1.const_mul (2 * β))
    have k2 : ∀ Z : Fin n → Plane, freeKernel (2 * h) X Z *
        (α * (∏ i, e (X i) (Z i)) ^ 2 - 2 * β * (∏ i, e (X i) (Z i)) + c) =
          α * (freeKernel (2 * h) X Z * (∏ i, e (X i) (Z i)) ^ 2) -
            2 * β * (freeKernel (2 * h) X Z * ∏ i, e (X i) (Z i)) + c * freeKernel (2 * h) X Z :=
      fun Z => by ring
    have k3 : Integrable fun Z : Fin n → Plane => freeKernel (2 * h) X Z *
        (α * (∏ i, e (X i) (Z i)) ^ 2 - 2 * β * (∏ i, e (X i) (Z i)) + c) := by
      simp_rw [k2]
      exact k1.add (j0.const_mul c)
    simp_rw [← ENNReal.ofReal_mul (freeKernel_nonneg' h2 X _)]
    rw [← ofReal_integral_eq_lintegral_ofReal k3 (Filter.Eventually.of_forall fun Z =>
      mul_nonneg (freeKernel_nonneg' h2 X Z) (hq _ (Finset.prod_nonneg fun i _ => h0 _ _)))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [k2]
    rw [integral_add k1 (j0.const_mul c), integral_sub (j2.const_mul α) (j1.const_mul (2 * β)),
      integral_const_mul, integral_const_mul, integral_const_mul, m0, mul_one]
    have p1 := mul_le_mul_of_nonneg_left m2 hα
    have p2 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ 2 * β)
    linarith

/-! ### The kernels -/

/-- The kernel of one double step for all particles, with the potential energy `U`. -/
def tiltK (f : Plane → ℝ) (U : (Fin n → Plane) → ℝ) (h : ℝ) (X Z : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(2 * h) * U X)) * ∏ i, planeStep f h (X i) (Z i)

/-- The potential energy with the field of the tilt. -/
def tiltV (f : Plane → ℝ) (U : (Fin n → Plane) → ℝ) (X : Fin n → Plane) : ℝ :=
  U X - ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2

/-- The factor of one double step for all particles. -/
def tiltE (f : Plane → ℝ) (h : ℝ) (X Z : Fin n → Plane) : ℝ :=
  ∏ i, midFac f h (fun _ => ‖fderiv ℝ f (X i)‖ ^ 2) (X i) (Z i)

theorem measurable_tiltV (hf : IsSmooth f M) (hU : Measurable U) : Measurable (tiltV f U) := by
  unfold tiltV
  exact hU.sub (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_gradSq hf).comp (measurable_pi_apply i))

theorem measurable_tiltE (hf : IsSmooth f M) (h : ℝ) :
    Measurable (Function.uncurry (tiltE (n := n) f h)) := by
  unfold tiltE Function.uncurry midFac
  refine Finset.measurable_fun_prod _ fun i _ => Measurable.mul ?_ ?_
  · have h1 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) => (p.1 i, p.2 i) := by fun_prop
    exact (measurable_midMean hf h).comp h1
  · exact Real.measurable_exp.comp ((((measurable_gradSq hf).comp
      ((measurable_pi_apply i).comp measurable_fst)).const_mul (2 * h)).neg)

theorem tiltK_eq (hf : IsSmooth f M) (hh : 0 < h) (U : (Fin n → Plane) → ℝ) (X Z : Fin n → Plane) :
    tiltK f U h X Z = ENNReal.ofReal (gridKernel (tiltV f U) (2 * h) 0 X Z) *
      ENNReal.ofReal (tiltE f h X Z) := by
  have h2 : 0 < 2 * h := by positivity
  have h0 : ∀ i, 0 ≤ heat (2 * h) (Z i - X i) * midMean f h (X i) (Z i) := fun i =>
    mul_nonneg (heat_nonneg h2 _) (midMean_nonneg f h _ _)
  have hE : 0 ≤ tiltE f h X Z := Finset.prod_nonneg fun i _ => midFac_nonneg f h _ _ _
  unfold tiltK
  simp_rw [planeStep_eq hf hh]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul' hE, gridKernel]
  congr 1
  have h1 : Real.exp (-(2 * h) * tiltV f U X) = Real.exp (-(2 * h) * U X) *
      ∏ i, Real.exp (2 * h * ‖fderiv ℝ f (X i)‖ ^ 2) := by
    rw [← Real.exp_sum, ← Real.exp_add, tiltV, ← Finset.mul_sum]
    congr 1
    ring
  have h3 : (∏ i, Real.exp (2 * h * ‖fderiv ℝ f (X i)‖ ^ 2)) *
      ∏ i, Real.exp (-(2 * h * ‖fderiv ℝ f (X i)‖ ^ 2)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold tiltE midFac freeKernel
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  calc _ = Real.exp (-(2 * h) * U X) * ((∏ i, heat (2 * h) (Z i - X i)) *
        ∏ i, midMean f h (X i) (Z i)) * 1 := by ring
    _ = _ := by rw [← h3]; ring

/-- The kernels on the time grid as iterated kernels. -/
theorem iterK_gridKernel {V : (Fin n → Plane) → ℝ} (hV : Measurable V) (hV0 : ∀ X, 0 ≤ V X) {s : ℝ}
    (hs : 0 < s) : ∀ (j : ℕ) (X Y : Fin n → Plane),
      iterK volume (fun X Y => ENNReal.ofReal (gridKernel V s 0 X Y)) j X Y =
        ENNReal.ofReal (gridKernel V s j X Y)
  | 0, X, Y => rfl
  | j + 1, X, Y => by
    change ∫⁻ Z, ENNReal.ofReal (gridKernel V s 0 X Z) * iterK volume _ j Z Y = _
    simp_rw [iterK_gridKernel hV hV0 hs j]
    rw [ofReal_gridKernel_succ hV hV0 hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Z => ?_
    rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

/-- **The upper bound by a heat kernel.** -/
theorem iterK_tiltK_le (hf : IsSmooth f M) (hh : 0 < h) (hs : 16 * domC M * h ≤ 1)
    (hU0 : ∀ X, 0 ≤ U X) (j : ℕ) (X Y : Fin n → Plane) :
    iterK volume (tiltK f U h) j X Y ≤ ENNReal.ofReal ((Real.exp (17 * domC M * h) ^ n) ^ (j + 1) *
      freeKernel (((j : ℝ) + 1) * (2 * h / (1 - 8 * domC M * h))) X Y) := by
  have h2 : 0 < 2 * h := by positivity
  have h3 : 0 < 2 * h / (1 - 8 * domC M * h) := div_pos h2 (by linarith)
  rw [← iterK_freeKernel (by positivity) h3]
  refine iterK_mono (fun X Z => ?_) j X Y
  have h1 : ENNReal.ofReal (Real.exp (-(2 * h) * U X)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    nlinarith [mul_nonneg h2.le (hU0 X)]
  have h0 : ∀ i, 0 ≤ heat (2 * h) (Z i - X i) * midMean f h (X i) (Z i) := fun i =>
    mul_nonneg (heat_nonneg h2 _) (midMean_nonneg f h _ _)
  unfold tiltK
  refine (mul_le_mul' h1 le_rfl).trans ?_
  simp_rw [planeStep_eq hf hh]
  rw [one_mul, ← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∏ i, Real.exp (17 * domC M * h) * heat (2 * h / (1 - 8 * domC M * h)) (Z i - X i) :=
        Finset.prod_le_prod₀ (fun i _ => h0 i) fun i _ => heat_mul_midMean_le hf hh hs _ _
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [freeKernel]

/-- **Comparison** of the double steps with the kernel on the time grid. -/
theorem iterK_tiltK_le_gridKernel (hf : IsSmooth f M) (hU : Measurable U)
    (hV0 : ∀ X, 0 ≤ tiltV f U X) (hh : 0 < h) (hh1 : h ≤ 1) (hs : 16 * domC M * h ≤ 1) {κ : ℝ}
    (hκ : momentC M * √h ^ 3 ≤ κ) (hκ' : momentK M * √h ^ 3 ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    {l : ℝ} (hl : 0 < l) (i : ℕ) (X Y : Fin n → Plane) :
    iterK volume (tiltK f U h) (i + (i + 1)) X Y ≤
      ENNReal.ofReal (gridKernel (tiltV f U) (2 * h) (i + (i + 1)) X Y) +
        2 * (ENNReal.ofReal ((Real.exp (17 * domC M * h) ^ n) ^ (i + 1) *
          (4 * Real.pi * (((i : ℝ) + 1) * (2 * h)))⁻¹ ^ n) *
            ENNReal.ofReal (stepErr ((1 - κ) ^ n) ((1 + κ) ^ n) l 1 (i + 1))) := by
  have h2 : 0 < 2 * h := by positivity
  have hV := measurable_tiltV hf hU
  have hU0 : ∀ X, 0 ≤ U X := fun X => by
    have h1 := hV0 X
    have h3 : 0 ≤ ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    unfold tiltV at h1
    linarith
  have hC := one_le_domC hf
  have hpi := Real.pi_pos
  have hE1 : 1 ≤ (Real.exp (17 * domC M * h) ^ n) ^ (i + 1) :=
    one_le_pow₀ (one_le_pow₀ (Real.one_le_exp (by positivity)))
  have hi : 0 < ((i : ℝ) + 1) * (2 * h) := by positivity
  rw [← iterK_gridKernel hV hV0 h2]
  refine iterK_le (P := fun X Z => ENNReal.ofReal (freeKernel (2 * h) X Z)) (e := tiltE f h)
    (Trotter.measurable_grid hV (2 * h) 0).ennreal_ofReal
    (Trotter.measurable_freeKernel (2 * h)).ennreal_ofReal (measurable_tiltE hf h)
    (fun X Z => ENNReal.ofReal_le_ofReal ?_) (tiltK_eq hf hh U) ?_ ?_ hl ?_ ?_ X Y
  · have h3 := (Trotter.grid_bounds hV0 h2 0 X Z).2
    simpa using h3
  · -- the walk forwards
    refine isMeanOne_prod (e := fun x z => midFac f h (fun _ => ‖fderiv ℝ f x‖ ^ 2) x z) hh hκ0 hκ1
      (fun x => measurable_midFac hf h measurable_const x) (fun x z => midFac_nonneg f h _ x z)
      (fun x z => midFac_le hf hh (isField_const hf x).nonneg x z) (fun x => ?_) fun x => ?_
    · have h3 := abs_le.1 (abs_integral_midFac_sub_one_le hf hh hh1 (isField_const hf x))
      linarith
    · have h3 := integral_midFac_sq_le hf hh hh1 (isField_const hf x)
      linarith
  · -- the walk backwards
    have h3 := isMeanOne_prod (n := n)
      (e := fun x z => midFac f h (fun z => ‖fderiv ℝ f z‖ ^ 2) x z) hh hκ0 hκ1
      (fun x => measurable_midFac hf h (measurable_gradSq hf) x) (fun x z => midFac_nonneg f h _ x z)
      (fun x z => midFac_le hf hh (isField_end hf x).nonneg x z) (fun x => by
        have h3 := abs_le.1 (abs_integral_midFac_sub_one_le hf hh hh1 (isField_end hf x))
        linarith) fun x => by
        have h3 := integral_midFac_sq_le hf hh hh1 (isField_end hf x)
        linarith
    have h4 : (fun X Z : Fin n → Plane => ENNReal.ofReal (freeKernel (2 * h) Z X)) =
        fun X Z => ENNReal.ofReal (freeKernel (2 * h) X Z) := by
      funext X Z
      unfold freeKernel
      simp_rw [fun i => heat_sub_comm (2 * h) (X i) (Z i)]
    have h5 : (fun X Z : Fin n → Plane => tiltE f h Z X) =
        fun X Z => ∏ i, midFac f h (fun z => ‖fderiv ℝ f z‖ ^ 2) (X i) (Z i) := by
      funext X Z
      unfold tiltE midFac
      simp_rw [fun i => midMean_comm f h (Z i) (X i)]
    rw [h4, h5]
    exact h3
  · intro X Y
    refine (iterK_tiltK_le hf hh hs hU0 i X Y).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    refine freeKernel_le_inv hi ?_ X Y
    have h3 : 0 < 1 - 8 * domC M * h := by linarith
    have h4 : 2 * h ≤ 2 * h / (1 - 8 * domC M * h) := by
      rw [le_div_iff₀ h3]
      have h5 : 0 ≤ 2 * h * (8 * domC M * h) := by positivity
      linarith
    gcongr
  · intro X Y
    rw [iterK_gridKernel hV hV0 h2]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Trotter.grid_bounds hV0 h2 i X Y).2.trans ((freeKernel_le_inv hi le_rfl X Y).trans ?_)
    exact le_mul_of_one_le_left (by positivity) hE1

end BoseGas2D.Gas.TiltLimit
