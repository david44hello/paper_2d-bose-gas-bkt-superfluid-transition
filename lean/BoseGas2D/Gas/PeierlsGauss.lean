-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PeierlsSum

/-!
# Gaussian increments

The free kernel at time `h` is the law of `√h W`, where `W` has the density `p = freeKernel 1 0`.
The second moment of a linear functional `D` of `W` is at most `2 |D|²`. This follows from the
exponential moment `exp(s² |D|²)` of `s D(W)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

open Trotter

variable {ι : Type*} [Fintype ι]

/-! ### Scaling -/

omit [Fintype ι] in
theorem measurable_section {K : (ι → Plane) → (ι → Plane) → ℝ}
    (hK : Measurable (Function.uncurry K)) (X : ι → Plane) : Measurable fun Y => K X Y :=
  hK.comp (measurable_const.prodMk measurable_id)

theorem measurable_freeKernel_right (t : ℝ) (X : ι → Plane) :
    Measurable fun Y : ι → Plane => freeKernel t X Y :=
  measurable_section (measurable_freeKernel t) X

theorem heat_scale {h : ℝ} (hh : 0 < h) (w : Plane) : heat 1 w = h * heat h (√h • w) := by
  have h1 : -(√h * ‖w‖) ^ 2 / (4 * h) = -‖w‖ ^ 2 / (4 * 1) := by
    rw [mul_pow, Real.sq_sqrt hh.le]
    field_simp
  unfold heat
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h), h1]
  field_simp

theorem freeKernel_scale {h : ℝ} (hh : 0 < h) (X W : ι → Plane) :
    freeKernel 1 0 W = h ^ Fintype.card ι * freeKernel h X (X + √h • W) := by
  unfold freeKernel
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, sub_zero, Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, heat_scale hh]

theorem finrank_config : Module.finrank ℝ (ι → Plane) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

/-- An integral with the free kernel in terms of the standard increment. -/
theorem integral_scale {h : ℝ} (hh : 0 < h) (φ : (ι → Plane) → ℝ) (X : ι → Plane) :
    ∫ Y, φ Y * freeKernel h X Y = ∫ W, φ (X + √h • W) * freeKernel 1 0 W := by
  set F : (ι → Plane) → ℝ := fun Z =>
    φ (X + Z) * (h ^ Fintype.card ι * freeKernel h X (X + Z))
  have h1 : ∫ W, φ (X + √h • W) * freeKernel 1 0 W = ∫ W, F (√h • W) := by
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [F]
    rw [freeKernel_scale hh X W]
  have h2 : √h ^ Module.finrank ℝ (ι → Plane) = h ^ Fintype.card ι := by
    rw [finrank_config, pow_mul, Real.sq_sqrt hh.le]
  have h3 : ∫ Z, F Z = h ^ Fintype.card ι * ∫ Y, φ Y * freeKernel h X Y := by
    rw [← integral_const_mul,
      ← integral_add_left_eq_self (fun Y => h ^ Fintype.card ι * (φ Y * freeKernel h X Y)) X]
    refine integral_congr_ae (ae_of_all _ fun Z => ?_)
    simp only [F]
    ring
  rw [h1, Measure.integral_comp_smul volume F, h2, h3, abs_of_pos (by positivity), smul_eq_mul]
  have : h ^ Fintype.card ι ≠ 0 := by positivity
  field_simp

/-! ### The exponential moment -/

/-- The exponential moment of one particle. -/
theorem integral_exp_heat (d : Fin 2 → ℝ) (s : ℝ) :
    ∫ w : Plane, Real.exp (s * ∑ k, d k * w k) * heat 1 w = Real.exp (s ^ 2 * ∑ k, d k ^ 2) := by
  have h : ∀ w : Plane, Real.exp (s * ∑ k, d k * w k) * heat 1 w =
      ((4 * Real.pi)⁻¹ * Real.exp (s ^ 2 * ∑ k, d k ^ 2)) *
        Real.exp (-(1 / 4) * ‖w - WithLp.toLp 2 fun k => 2 * s * d k‖ ^ 2) := fun w => by
    have h1 : s * ∑ k, d k * w k + -‖w‖ ^ 2 / (4 * 1) = s ^ 2 * ∑ k, d k ^ 2 +
        -(1 / 4) * ‖w - WithLp.toLp 2 fun k => 2 * s * d k‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
        PiLp.sub_apply]
      ring
    rw [mul_assoc, ← Real.exp_add, ← h1, Real.exp_add, heat, mul_one]
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gauss (by norm_num)]
  have := Real.pi_ne_zero
  field_simp

/-- The exponential moment of a linear functional. -/
theorem integral_exp_freeKernel (d : ι → Fin 2 → ℝ) (s : ℝ) :
    ∫ W : ι → Plane, Real.exp (s * ∑ i, ∑ k, d i k * W i k) * freeKernel 1 0 W =
      Real.exp (s ^ 2 * ∑ i, ∑ k, d i k ^ 2) := by
  have h : ∀ W : ι → Plane, Real.exp (s * ∑ i, ∑ k, d i k * W i k) * freeKernel 1 0 W =
      ∏ i, Real.exp (s * ∑ k, d i k * W i k) * heat 1 (W i) := fun W => by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    simp [freeKernel]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod fun (i : ι) (w : Plane) =>
    Real.exp (s * ∑ k, d i k * w k) * heat 1 w]
  simp_rw [integral_exp_heat]
  rw [← Real.exp_sum, ← Finset.mul_sum]

theorem integrable_exp_freeKernel (d : ι → Fin 2 → ℝ) (s : ℝ) :
    Integrable fun W : ι → Plane => Real.exp (s * ∑ i, ∑ k, d i k * W i k) * freeKernel 1 0 W := by
  by_contra hne
  have h := integral_exp_freeKernel d s
  rw [integral_undef hne] at h
  exact (Real.exp_pos _).ne h

/-! ### The second moment -/

theorem two_add_sq_le (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h1 : Real.cosh x = 1 + 2 * Real.sinh (x / 2) ^ 2 := by
    have h2 := Real.cosh_two_mul (x / 2)
    rw [mul_div_cancel₀ x two_ne_zero, Real.cosh_sq] at h2
    linarith
  have h3 : (x / 2) ^ 2 ≤ Real.sinh (x / 2) ^ 2 := by
    rcases le_total 0 (x / 2) with h | h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.2 h) 2
    · have h4 := Real.self_le_sinh_iff.2 (neg_nonneg.2 h)
      rw [Real.sinh_neg] at h4
      nlinarith
  have h5 := Real.cosh_eq x
  linarith

theorem integrable_sq_mul_freeKernel (d : ι → Fin 2 → ℝ) :
    Integrable fun W : ι → Plane => (∑ i, ∑ k, d i k * W i k) ^ 2 * freeKernel 1 0 W := by
  refine ((integrable_exp_freeKernel d 1).add (integrable_exp_freeKernel d (-1))).mono' ?_
    (ae_of_all _ fun W => ?_)
  · have h0 : Measurable fun W : ι → Plane => (∑ i, ∑ k, d i k * W i k) ^ 2 := by fun_prop
    exact (h0.mul (measurable_freeKernel_right 1 0)).aestronglyMeasurable
  · have hp := (freeKernel_pos one_pos 0 W).le
    have h2 := two_add_sq_le (∑ i, ∑ k, d i k * W i k)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul, one_mul, neg_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hp

theorem second_moment_step (d : ι → Fin 2 → ℝ) (s : ℝ) :
    s ^ 2 * ∫ W : ι → Plane, (∑ i, ∑ k, d i k * W i k) ^ 2 * freeKernel 1 0 W ≤
      2 * (Real.exp (s ^ 2 * ∑ i, ∑ k, d i k ^ 2) - 1) := by
  have h1 := integrable_exp_freeKernel d s
  have h2 := integrable_exp_freeKernel d (-s)
  have h3 : ∫ W : ι → Plane, (2 * freeKernel 1 0 W +
      s ^ 2 * ((∑ i, ∑ k, d i k * W i k) ^ 2 * freeKernel 1 0 W)) ≤
      ∫ W : ι → Plane, (Real.exp (s * ∑ i, ∑ k, d i k * W i k) * freeKernel 1 0 W +
        Real.exp (-s * ∑ i, ∑ k, d i k * W i k) * freeKernel 1 0 W) := by
    refine integral_mono (((integrable_freeKernel one_pos 0).const_mul 2).add
      ((integrable_sq_mul_freeKernel d).const_mul _)) (h1.add h2) fun W => ?_
    have hp := (freeKernel_pos one_pos 0 W).le
    have h4 := two_add_sq_le (s * ∑ i, ∑ k, d i k * W i k)
    have h5 := mul_le_mul_of_nonneg_right h4 hp
    simp only
    rw [neg_mul]
    linarith
  rw [integral_add ((integrable_freeKernel one_pos 0).const_mul 2)
    ((integrable_sq_mul_freeKernel d).const_mul _), integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_freeKernel one_pos, integral_exp_freeKernel,
    integral_exp_freeKernel, neg_sq] at h3
  linarith

/-- The second moment of a linear functional. -/
theorem second_moment_le (d : ι → Fin 2 → ℝ) :
    ∫ W : ι → Plane, (∑ i, ∑ k, d i k * W i k) ^ 2 * freeKernel 1 0 W ≤
      2 * ∑ i, ∑ k, d i k ^ 2 := by
  set A := ∑ i, ∑ k, d i k ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := min (1 / (A + 1)) (η / (2 * A ^ 2 + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have h1 : ε * A ≤ 1 := by
    calc ε * A ≤ 1 / (A + 1) * A := mul_le_mul_of_nonneg_right (min_le_left _ _) hA
      _ ≤ 1 := by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have h2 : ε * (2 * A ^ 2) ≤ η := by
    calc ε * (2 * A ^ 2) ≤ η / (2 * A ^ 2 + 1) * (2 * A ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ η := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  have h3 := second_moment_step d √ε
  rw [Real.sq_sqrt hε.le] at h3
  have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := ε * A)
    (by rwa [abs_of_nonneg (by positivity)]))).2
  refine le_of_mul_le_mul_left (h3.trans ?_) hε
  nlinarith [mul_le_mul_of_nonneg_left h2 hε.le]

/-- A Gaussian bound for the square of the norm times the density. -/
theorem norm_sq_mul_freeKernel_le (W : ι → Plane) :
    ‖W‖ ^ 2 * freeKernel 1 0 W ≤ 8 * 2 ^ Fintype.card ι * freeKernel 2 0 W := by
  have hpi := Real.pi_pos
  set S := ∑ i, ‖W i‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : ‖W‖ ^ 2 ≤ S := by
    have h2 : ‖W‖ ≤ √S := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
      Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i))
    calc _ ≤ √S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = S := Real.sq_sqrt hS
  have h3 : freeKernel 1 0 W = 2 ^ Fintype.card ι * Real.exp (-(S / 8)) * freeKernel 2 0 W := by
    have h4 : ∀ w : Plane, heat 1 w = 2 * Real.exp (-(‖w‖ ^ 2 / 8)) * heat 2 w := fun w => by
      have h5 : -‖w‖ ^ 2 / (4 * 1) = -(‖w‖ ^ 2 / 8) + -‖w‖ ^ 2 / (4 * 2) := by ring
      unfold heat
      rw [h5, Real.exp_add]
      field_simp
    unfold freeKernel
    simp only [Pi.zero_apply, sub_zero, h4]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div]
  have h6 : S * Real.exp (-(S / 8)) ≤ 8 := by
    have h7 := Real.add_one_le_exp (S / 8)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hp := (freeKernel_pos (ι := ι) two_pos 0 W).le
  rw [h3]
  calc _ ≤ S * (2 ^ Fintype.card ι * Real.exp (-(S / 8)) * freeKernel 2 0 W) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (S * Real.exp (-(S / 8))) * (2 ^ Fintype.card ι * freeKernel 2 0 W) := by ring
    _ ≤ 8 * (2 ^ Fintype.card ι * freeKernel 2 0 W) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
    _ = _ := by ring

theorem integrable_norm_sq_mul_freeKernel :
    Integrable fun W : ι → Plane => ‖W‖ ^ 2 * freeKernel 1 0 W := by
  refine ((integrable_freeKernel two_pos 0).const_mul (8 * 2 ^ Fintype.card ι)).mono' ?_
    (ae_of_all _ fun W => ?_)
  · have h0 : Measurable fun W : ι → Plane => ‖W‖ ^ 2 := by fun_prop
    exact (h0.mul (measurable_freeKernel_right 1 0)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (freeKernel_pos one_pos 0 W).le)]
    exact norm_sq_mul_freeKernel_le W

end BoseGas2D.Gas.Peierls
