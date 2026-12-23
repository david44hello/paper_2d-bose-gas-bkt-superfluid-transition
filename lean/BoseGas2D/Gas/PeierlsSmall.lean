-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsGrid
public import BoseGas2D.Gas.PeierlsGauss

/-!
# The energy as a derivative at time zero

For a Lipschitz function `f` the quotient `(‖f‖² - ⟨f, A f⟩) / h` with
`A = exp(-hU/2) exp(hΔ) exp(-hU/2)` converges for `h → 0` to a number that is at most the energy of
`f`. Lipschitz functions are differentiable almost everywhere, and the limit is by dominated
convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι] {L : ℝ} {U f g : (ι → Plane) → ℝ} {B h : ℝ}

/-! ### An exact formula -/

theorem good_free (hh : 0 < h) : Good L (⊤ : Subgroup (Equiv.Perm ι)) 1 h (freeKernel h) where
  dom := Dominated.free hh
  symm := freeKernel_symm h
  shift X Y u := freeKernel_add h X Y (lat L u)
  perm π _ X Y := freeKernel_comp_perm h X Y π

omit [Fintype ι] in
theorem obs_one : Obs L fun _ : ι → Plane => (1 : ℝ) :=
  ⟨measurable_const, ⟨1, zero_le_one, fun _ => by simp⟩, fun _ _ => rfl⟩

/-- The defect of the free kernel as an integral of squares of differences. -/
theorem free_defect (hL : 0 < L) (hh : 0 < h) (hg : Obs L g) :
    (∫ X in cells ι L, g X ^ 2) - ∫ X in cells ι L, g X * act (freeKernel h) g X =
      2⁻¹ * ∫ X in cells ι L, ∫ Y, (g X - g Y) ^ 2 * freeKernel h X Y := by
  have hG := good_free (ι := ι) (L := L) hh
  have hi := integrable_freeKernel (ι := ι) hh
  have h1 : ∀ X, ∫ Y, (g X - g Y) ^ 2 * freeKernel h X Y =
      g X ^ 2 - 2 * (g X * act (freeKernel h) g X) + act (freeKernel h) (fun Y => g Y ^ 2) X * 1 :=
    fun X => by
      have h2 : ∀ Y, (g X - g Y) ^ 2 * freeKernel h X Y =
          g X ^ 2 * freeKernel h X Y - 2 * g X * (freeKernel h X Y * g Y) +
            freeKernel h X Y * g Y ^ 2 := fun Y => by ring
      have i1 : Integrable fun Y => g X ^ 2 * freeKernel h X Y := (hi X).const_mul _
      have i2 : Integrable fun Y => 2 * g X * (freeKernel h X Y * g Y) :=
        (integrable_act hG.dom hh hg X).const_mul _
      have i3 : Integrable fun Y => freeKernel h X Y * g Y ^ 2 := integrable_act hG.dom hh hg.sq X
      have i12 : Integrable fun Y => g X ^ 2 * freeKernel h X Y -
          2 * g X * (freeKernel h X Y * g Y) := i1.sub i2
      simp_rw [h2]
      rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
        integral_freeKernel hh]
      unfold act
      ring
  have h3 : ∫ X in cells ι L, act (freeKernel h) (fun Y => g Y ^ 2) X * 1 =
      ∫ X in cells ι L, g X ^ 2 := by
    rw [← hG.integral_act_comm hL hh hg.sq obs_one]
    simp only [act, mul_one, integral_freeKernel hh]
  have j1 := hg.sq.integrableOn
  have j2 := (hg.mul (hG.obs_act hh hg)).integrableOn
  have j3 := ((hG.obs_act hh hg.sq).mul obs_one).integrableOn
  have j12 : IntegrableOn (fun X => g X ^ 2 - 2 * (g X * act (freeKernel h) g X)) (cells ι L) :=
    j1.sub (j2.const_mul 2)
  simp_rw [h1]
  rw [integral_add j12 j3, integral_sub j1 (j2.const_mul 2),
    integral_const_mul, h3]
  ring

omit [Fintype ι] in
theorem obs_half_mul (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) (hh : 0 < h)
    (hf : Obs L f) : Obs L fun X => half U h X * f X := by
  refine Obs.mul ⟨measurable_half hU h, ⟨Real.exp (h * B / 2), (Real.exp_pos _).le, fun X => ?_⟩,
    fun X u => ?_⟩ hf
  · rw [abs_of_pos (half_pos X)]
    exact half_le hB hh X
  · unfold half
    rw [show U (X + lat L u) = U X from hUp X u]

theorem act_symKernel_zero (X : ι → Plane) :
    f X * act (symKernel U h 0) f X =
      half U h X * f X * act (freeKernel h) (fun Y => half U h Y * f Y) X := by
  unfold act
  simp_rw [symKernel_zero]
  rw [← integral_const_mul, ← integral_const_mul]
  congr 1 with Y
  ring

/-- The difference of the damped function at two points, on the scale of the increment. -/
def incr (U f : (ι → Plane) → ℝ) (h : ℝ) (X W : ι → Plane) : ℝ :=
  (√h)⁻¹ * (half U h X * f X - half U h (X + √h • W) * f (X + √h • W))

/-- The defect splits into a potential part and a part with the increments. -/
theorem defect_eq (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hh : 0 < h) (hf : Obs L f) :
    h⁻¹ * ((∫ X in cells ι L, f X ^ 2) - ∫ X in cells ι L, f X * act (symKernel U h 0) f X) =
      (∫ X in cells ι L, h⁻¹ * stepW U h X * f X ^ 2) +
        2⁻¹ * ∫ X in cells ι L, ∫ W, incr U f h X W ^ 2 * freeKernel 1 0 W := by
  have hg := obs_half_mul hU hB hUp hh hf
  have h1 := free_defect hL hh hg
  simp_rw [fun X => integral_scale hh (fun Y => (half U h X * f X - half U h Y * f Y) ^ 2) X]
    at h1
  have h2 : ∫ X in cells ι L, h⁻¹ * stepW U h X * f X ^ 2 =
      h⁻¹ * ((∫ X in cells ι L, f X ^ 2) - ∫ X in cells ι L, (half U h X * f X) ^ 2) := by
    rw [← integral_sub hf.sq.integrableOn hg.sq.integrableOn, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only
    rw [mul_pow, pow_two (half U h X), half_mul_half, stepW]
    ring
  have h3 : ∀ X W, incr U f h X W ^ 2 * freeKernel 1 0 W =
      h⁻¹ * ((half U h X * f X - half U h (X + √h • W) * f (X + √h • W)) ^ 2 *
        freeKernel 1 0 W) := fun X W => by
    rw [incr, mul_pow, inv_pow, Real.sq_sqrt hh.le, mul_assoc]
  simp_rw [h3, integral_const_mul, act_symKernel_zero]
  rw [h2]
  linear_combination h⁻¹ * h1

/-! ### Bounds and limits of the increments -/

omit [Fintype ι] in
theorem abs_half_sub_one_le (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (h1 : h * B ≤ 1) (X : ι → Plane) :
    |half U h X - 1| ≤ h * B := by
  have h2 : |-h * U X / 2| ≤ h * B / 2 := by
    rw [abs_div, abs_mul, abs_neg, abs_of_pos hh, abs_of_pos (two_pos (α := ℝ))]
    have := mul_le_mul_of_nonneg_left (hB X) hh.le
    linarith
  have h3 := Real.abs_exp_sub_one_le (h2.trans (by linarith))
  unfold half
  linarith

theorem abs_incr_le {C : ℝ≥0} (hf : LipschitzWith C f) {M : ℝ} (hM : ∀ X, |f X| ≤ M)
    (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (h1 : h * B ≤ 1) (X W : ι → Plane) :
    |incr U f h X W| ≤ 2 * C * ‖W‖ + √h * (2 * B * M) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hss : √h * √h = h := Real.mul_self_sqrt hh.le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM X)
  set Y := X + √h • W with hY
  have e1 := abs_half_sub_one_le hB hh h1 X
  have e2 := abs_half_sub_one_le hB hh h1 Y
  have e3 : |half U h X| ≤ 2 := by
    rw [abs_of_pos (half_pos X)]
    linarith [(abs_le.1 e1).2]
  have e4 : |half U h X - half U h Y| ≤ 2 * (h * B) := by
    have := abs_sub_le (half U h X) 1 (half U h Y)
    rw [abs_sub_comm 1] at this
    linarith
  have e5 : |f X - f Y| ≤ C * (√h * ‖W‖) := by
    have := hf.dist_le_mul X Y
    rwa [Real.dist_eq, dist_eq_norm, hY, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hs.le] at this
  have e6 : |half U h X * f X - half U h Y * f Y| ≤
      2 * (C * (√h * ‖W‖)) + 2 * (h * B) * M := by
    have : half U h X * f X - half U h Y * f Y =
        half U h X * (f X - f Y) + (half U h X - half U h Y) * f Y := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul e3 e5 (abs_nonneg _) two_pos.le)
      (mul_le_mul e4 (hM Y) (abs_nonneg _) ((abs_nonneg _).trans e4))
  rw [incr, abs_mul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs]
  refine e6.trans (le_of_eq ?_)
  linear_combination (-2 * B * M) * hss

/-- The increments converge to the derivative. -/
theorem tendsto_incr {M : ℝ} (hM : ∀ X, |f X| ≤ M) (hB : ∀ X, |U X| ≤ B) {η : ℕ → ℝ}
    (hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (𝓝 0)) {X : ι → Plane}
    (hX : DifferentiableAt ℝ f X) (W : ι → Plane) :
    Tendsto (fun n => incr U f (η n) X W) atTop (𝓝 (-(fderiv ℝ f X W))) := by
  have hs : ∀ n, 0 < √(η n) := fun n => Real.sqrt_pos.2 (hη0 n)
  have hsl : Tendsto (fun n => √(η n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hη
    rw [Real.sqrt_zero] at this
    exact this
  have h1 : Tendsto (fun n => (√(η n))⁻¹ * (f X - f (X + √(η n) • W))) atTop
      (𝓝 (-(fderiv ℝ f X W))) := by
    have h2 : HasDerivAt (fun s : ℝ => f (X + s • W)) (fderiv ℝ f X W) 0 :=
      hX.hasFDerivAt.hasLineDerivAt W
    have h3 := (h2.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hsl, Eventually.of_forall fun n => (hs n).ne'⟩)).neg
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    ring
  have h4 : Tendsto (fun n => half U (η n) X) atTop (𝓝 1) := by
    simpa [half] using ((hη.neg.mul_const (U X)).div_const 2).rexp
  have h5 : Tendsto (fun n => (√(η n))⁻¹ *
      ((half U (η n) X - half U (η n) (X + √(η n) • W)) * f (X + √(η n) • W))) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, η n * B ≤ 1 := by
      have : Tendsto (fun n => η n * B) atTop (𝓝 0) := by simpa using hη.mul_const B
      exact this.eventually (Iic_mem_nhds one_pos)
    refine squeeze_zero_norm' (a := fun n => √(η n) * (2 * B * M)) ?_
      (by simpa using hsl.mul_const (2 * B * M))
    filter_upwards [hev] with n hn
    have e1 := abs_half_sub_one_le hB (hη0 n) hn X
    have e2 := abs_half_sub_one_le hB (hη0 n) hn (X + √(η n) • W)
    have e4 : |half U (η n) X - half U (η n) (X + √(η n) • W)| ≤ 2 * (η n * B) := by
      have := abs_sub_le (half U (η n) X) 1 (half U (η n) (X + √(η n) • W))
      rw [abs_sub_comm 1] at this
      linarith
    have hss : √(η n) * √(η n) = η n := Real.mul_self_sqrt (hη0 n).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (hs n)), inv_mul_le_iff₀ (hs n), abs_mul]
    refine (mul_le_mul e4 (hM _) (abs_nonneg _) ((abs_nonneg _).trans e4)).trans (le_of_eq ?_)
    linear_combination (-2 * B * M) * hss
  have h6 := (h4.mul h1).add h5
  rw [one_mul, add_zero] at h6
  refine h6.congr fun n => ?_
  unfold incr
  ring

/-! ### The gradient -/

variable [DecidableEq ι]

theorem fderiv_apply_eq (D : (ι → Plane) →L[ℝ] ℝ) (W : ι → Plane) :
    D W = ∑ i, ∑ k : Fin 2, D (Pi.single i (EuclideanSpace.single k 1)) * W i k := by
  have h : W = ∑ i, ∑ k : Fin 2, W i k •
      (Pi.single i (EuclideanSpace.single k (1 : ℝ)) : ι → Plane) := by
    funext j
    ext l
    simp only [Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [Ne.symm hij]) (by simp)]
    fin_cases l <;> simp
  conv_lhs => rw [h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

theorem integral_fderiv_sq_le (f : (ι → Plane) → ℝ) (X : ι → Plane) :
    ∫ W, (fderiv ℝ f X W) ^ 2 * freeKernel 1 0 W ≤ 2 * gradSq f X := by
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun W => ?_)) (second_moment_le fun i k =>
    fderiv ℝ f X (Pi.single i (EuclideanSpace.single k 1)))
  exact congrArg (fun y => y ^ 2 * freeKernel 1 0 W) (fderiv_apply_eq (fderiv ℝ f X) W)

theorem gradSq_nonneg (f : (ι → Plane) → ℝ) (X : ι → Plane) : 0 ≤ gradSq f X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem integrableOn_gradSq {C : ℝ≥0} (hf : LipschitzWith C f) :
    IntegrableOn (gradSq f) (cells ι L) := by
  unfold gradSq
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
  set e : ι → Plane := Pi.single i (EuclideanSpace.single k 1)
  refine Integrable.of_bound (C := (C * ‖e‖) ^ 2)
    ((measurable_fderiv_apply_const ℝ f e).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun X => ?_)
  rw [norm_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f X).le_opNorm e).trans ?_) 2
  exact mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _)

/-! ### The limit -/

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_incr (hU : Measurable U) (hf : Measurable f) (h : ℝ) :
    Measurable (Function.uncurry (incr U f h)) := by
  have h1 : Measurable fun X => half U h X * f X := (measurable_half hU h).mul hf
  exact ((h1.comp measurable_fst).sub (h1.comp (measurable_fst.add
    (measurable_snd.const_smul √h)))).const_mul _

omit [DecidableEq ι] in
theorem integrable_incr_bound (a b : ℝ) :
    Integrable fun W : ι → Plane => (a * ‖W‖ ^ 2 + b) * freeKernel 1 0 W := by
  have := (integrable_norm_sq_mul_freeKernel (ι := ι)).const_mul a |>.add
    ((integrable_freeKernel (ι := ι) one_pos 0).const_mul b)
  refine this.congr (ae_of_all _ fun W => ?_)
  simp only [Pi.add_apply]
  ring

omit [DecidableEq ι] in
theorem incr_sq_le {C : ℝ≥0} (hf : LipschitzWith C f) {M : ℝ} (hM : ∀ X, |f X| ≤ M)
    (hB : ∀ X, |U X| ≤ B) (hh : 0 < h) (h1 : h * B ≤ 1) (h2 : h ≤ 1) (X W : ι → Plane) :
    incr U f h X W ^ 2 * freeKernel 1 0 W ≤
      (8 * (C : ℝ) ^ 2 * ‖W‖ ^ 2 + 8 * (B * M) ^ 2) * freeKernel 1 0 W := by
  refine mul_le_mul_of_nonneg_right ?_ (freeKernel_pos one_pos 0 W).le
  have h3 := abs_incr_le hf hM hB hh h1 X W
  have h4 : incr U f h X W ^ 2 ≤ (2 * C * ‖W‖ + √h * (2 * B * M)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h5 : (√h * (2 * B * M)) ^ 2 ≤ 4 * (B * M) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (B * M))]
  nlinarith [sq_nonneg (2 * C * ‖W‖ - √h * (2 * B * M))]

omit [DecidableEq ι] in
theorem norm_incr_sq (X W : ι → Plane) :
    ‖incr U f h X W ^ 2 * freeKernel 1 0 W‖ = incr U f h X W ^ 2 * freeKernel 1 0 W :=
  Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (freeKernel_pos one_pos 0 W).le)

omit [DecidableEq ι] in
/-- The limit of the part with the increments. -/
theorem tendsto_integral_incr {C : ℝ≥0} (hfm : Measurable f) (hf : LipschitzWith C f) {M : ℝ}
    (hM : ∀ X, |f X| ≤ M) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {η : ℕ → ℝ}
    (hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => ∫ X in cells ι L, ∫ W, incr U f (η n) X W ^ 2 * freeKernel 1 0 W) atTop
      (𝓝 (∫ X in cells ι L, ∫ W, (fderiv ℝ f X W) ^ 2 * freeKernel 1 0 W)) := by
  have hev1 : ∀ᶠ n in atTop, η n * B ≤ 1 := by
    have : Tendsto (fun n => η n * B) atTop (𝓝 0) := by simpa using hη.mul_const B
    exact this.eventually (Iic_mem_nhds one_pos)
  have hev2 : ∀ᶠ n in atTop, η n ≤ 1 := hη.eventually (Iic_mem_nhds one_pos)
  have hbd := integrable_incr_bound (ι := ι) (8 * (C : ℝ) ^ 2) (8 * (B * M) ^ 2)
  have hms : ∀ n, Measurable (Function.uncurry fun X W : ι → Plane =>
      incr U f (η n) X W ^ 2 * freeKernel 1 0 W) := fun n =>
    ((measurable_incr hU hfm (η n)).pow_const 2).mul
      ((measurable_freeKernel_right 1 0).comp measurable_snd)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => ∫ W : ι → Plane, (8 * (C : ℝ) ^ 2 * ‖W‖ ^ 2 + 8 * (B * M) ^ 2) * freeKernel 1 0 W)
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n =>
      ((hms n).stronglyMeasurable.integral_prod_right (ν := volume)).aestronglyMeasurable
  · filter_upwards [hev1, hev2] with n h1 h2
    refine ae_of_all _ fun X => norm_integral_le_of_norm_le hbd (ae_of_all _ fun W => ?_)
    rw [norm_incr_sq]
    exact incr_sq_le hf hM hB (hη0 n) h1 h2 X W
  · refine ae_restrict_of_ae ?_
    filter_upwards [hf.ae_differentiableAt (μ := (volume : Measure (ι → Plane)))] with X hX
    refine tendsto_integral_filter_of_dominated_convergence
      (fun W => (8 * (C : ℝ) ^ 2 * ‖W‖ ^ 2 + 8 * (B * M) ^ 2) * freeKernel 1 0 W) ?_ ?_ hbd ?_
    · exact Eventually.of_forall fun n =>
        ((hms n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · filter_upwards [hev1, hev2] with n h1 h2
      refine ae_of_all _ fun W => ?_
      rw [norm_incr_sq]
      exact incr_sq_le hf hM hB (hη0 n) h1 h2 X W
    · refine ae_of_all _ fun W => ?_
      have := ((tendsto_incr hM hB hη0 hη hX W).pow 2).mul_const (freeKernel 1 0 W)
      rwa [neg_sq] at this

omit [DecidableEq ι] in
/-- The limit of the potential part. -/
theorem tendsto_integral_step (hf : Obs L f) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    {η : ℕ → ℝ} (hη0 : ∀ n, 0 < η n) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => ∫ X in cells ι L, (η n)⁻¹ * stepW U (η n) X * f X ^ 2) atTop
      (𝓝 (∫ X in cells ι L, U X * f X ^ 2)) := by
  have hev1 : ∀ᶠ n in atTop, η n * B ≤ 1 := by
    have : Tendsto (fun n => η n * B) atTop (𝓝 0) := by simpa using hη.mul_const B
    exact this.eventually (Iic_mem_nhds one_pos)
  refine tendsto_integral_filter_of_dominated_convergence (fun X => 2 * B * f X ^ 2) ?_ ?_
    (hf.sq.integrableOn.const_mul _) ?_
  · exact Eventually.of_forall fun n => (((measurable_stepW hU (η n)).const_mul _).mul
      (hf.measurable.pow_const 2)).aestronglyMeasurable
  · filter_upwards [hev1] with n h1
    refine ae_of_all _ fun X => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg (f X))]
    exact mul_le_mul_of_nonneg_right (abs_inv_mul_stepW_le hB (hη0 n) h1 X) (sq_nonneg _)
  · exact ae_of_all _ fun X => (tendsto_stepW hη0 hη X).mul_const _

/-- **The energy as a derivative at time zero.** -/
theorem exists_tendsto_defect (hL : 0 < L) {C : ℝ≥0} (hf : Obs L f) (hC : LipschitzWith C f)
    (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) :
    ∃ q, q ≤ formEnergy L U f ∧ ∀ η : ℕ → ℝ, (∀ n, 0 < η n) → Tendsto η atTop (𝓝 0) →
      Tendsto (fun n => (η n)⁻¹ * ((∫ X in cells ι L, f X ^ 2) -
        ∫ X in cells ι L, f X * act (symKernel U (η n) 0) f X)) atTop (𝓝 q) := by
  obtain ⟨M, _, hM⟩ := hf.bounded
  refine ⟨(∫ X in cells ι L, U X * f X ^ 2) +
    2⁻¹ * ∫ X in cells ι L, ∫ W, (fderiv ℝ f X W) ^ 2 * freeKernel 1 0 W, ?_,
    fun η hη0 hη => ?_⟩
  · have hg := integrableOn_gradSq (L := L) hC
    have hUf : IntegrableOn (fun X => U X * f X ^ 2) (cells ι L) :=
      (Obs.mul ⟨hU, ⟨B, bound_nonneg hB, hB⟩, fun X u => hUp X u⟩ hf.sq).integrableOn
    have h1 : ∫ X in cells ι L, ∫ W, (fderiv ℝ f X W) ^ 2 * freeKernel 1 0 W ≤
        ∫ X in cells ι L, 2 * gradSq f X :=
      integral_mono_of_nonneg (ae_of_all _ fun X => integral_nonneg fun W =>
        mul_nonneg (sq_nonneg _) (freeKernel_pos one_pos 0 W).le) (hg.const_mul 2)
        (ae_of_all _ fun X => integral_fderiv_sq_le f X)
    rw [integral_const_mul] at h1
    rw [formEnergy, integral_add hg hUf]
    linarith
  · simp_rw [fun n => defect_eq hL hU hB hUp (hη0 n) hf]
    exact (tendsto_integral_step hf hU hB hη0 hη).add
      ((tendsto_integral_incr hf.measurable hC hM hU hB hη0 hη).const_mul _)

end BoseGas2D.Gas.Peierls
