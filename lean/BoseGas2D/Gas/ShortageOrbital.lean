-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageChain
public import BoseGas2D.Gas.ShortageBoxes
import BoseGas2D.Gas.IdealRegion

/-!
# Shortage: an orbital in the central quarters of a set of boxes
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

theorem gradP_le {f : Plane → ℝ} {x : Plane} {C : ℝ} (h : ‖fderiv ℝ f x‖ ≤ C) :
    gradP f x ≤ 2 * C ^ 2 := by
  have h1 : ∀ j : Fin 2, fderiv ℝ f x (EuclideanSpace.single j 1) ^ 2 ≤ C ^ 2 := fun j => by
    have h2 := (fderiv ℝ f x).le_opNorm (EuclideanSpace.single j 1)
    rw [show ‖(EuclideanSpace.single j 1 : Plane)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at h2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h2.trans h) 2
  rw [gradP, Fin.sum_univ_two]
  linarith [h1 0, h1 1]

theorem gradP_const_mul {f : Plane → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : Plane) :
    gradP (fun x => c * f x) x = c ^ 2 * gradP f x := by
  simp only [gradP, fderiv_const_mul (hf x), smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- **The orbital.** Equal bumps in the central quarters of the boxes. -/
theorem exists_orbital : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 2 → ZMod k)),
    0 < L → B.Nonempty → ∃ f : Plane → ℝ,
      IsOrbital L f (144 / (B.card * (L / k) ^ 2)) (C / (L / k) ^ 2) ∧
        ∀ x, f x ≠ 0 → boxOf L (k * 24) x ∈ window B 9 14 := by
  obtain ⟨C, hC, h⟩ := exists_box_cutoff
  refine ⟨165888 * C ^ 2, by positivity, fun L k _ B hL hB => ?_⟩
  obtain ⟨θ, hd, hp, h01, hin, hout, hg⟩ := h L (k * 24) (window B 11 12) hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hB0 : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hs : 0 < L / k := by positivity
  set A := B.card * (L / k) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have hdiff : Differentiable ℝ θ := hd.differentiable one_ne_zero
  have hsupp : ∀ x, θ x ≠ 0 → boxOf L (k * 24) x ∈ window B 9 14 := fun x hx => by
    have h1 : boxOf L (k * 24) x ∈ boxNear 2 (window B 11 12) := by
      by_contra hn
      exact hx (hout x hn)
    have h2 := mem_of_mem_boxNear (r := 2) (by norm_num) (by norm_num) h1
    exact (mem_window L x).2 ⟨h2.1, fun i => by have := h2.2 i; push_cast at this; omega⟩
  set G := C * (k * 24 : ℕ) / L with hG
  have hG0 : 0 ≤ G := by positivity
  have hθt : IsTame θ := by
    refine ⟨⟨G.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) hdiff fun x => ?_⟩, 1,
      fun x => ?_⟩
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hG0]
      exact hg x
    · rw [abs_of_nonneg (h01 x).1]
      exact (h01 x).2
  -- the norm
  set N := ∫ x in cell L, θ x ^ 2 with hN
  have hNA : A / 144 ≤ N := by
    have hm : MeasurableSet {x : Plane | boxOf L (k * 24) x ∈ window B 11 12} :=
      measurableSet_boxOf L (k * 24) (window B 11 12 : Set (Fin 2 → ZMod (k * 24)))
    have h1 := le_volume_window hL B
    have h2 : volume ({x : Plane | boxOf L (k * 24) x ∈ window B 11 12} ∩ cell L) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt
        (by rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_lt_top)).ne
    have h3 : A / 144 ≤
        (volume : Measure Plane).real ({x | boxOf L (k * 24) x ∈ window B 11 12} ∩ cell L) :=
      (ENNReal.ofReal_le_iff_le_toReal h2).1 h1
    refine h3.trans ?_
    have h4 : ∫ x in cell L, {x : Plane | boxOf L (k * 24) x ∈ window B 11 12}.indicator 1 x =
        (volume : Measure Plane).real ({x | boxOf L (k * 24) x ∈ window B 11 12} ∩ cell L) := by
      rw [integral_indicator_one hm, measureReal_restrict_apply hm]
    rw [← h4]
    have b1 : IsBdd ({x : Plane | boxOf L (k * 24) x ∈ window B 11 12}.indicator (1 : Plane → ℝ)) :=
      ⟨measurable_one.indicator hm, 1, fun x => by
        by_cases hx : x ∈ {x : Plane | boxOf L (k * 24) x ∈ window B 11 12} <;> simp [hx]⟩
    refine integral_mono (b1.integrableOn_cell hL) (hθt.isBdd.sq.integrableOn_cell hL) fun x => ?_
    by_cases hx : x ∈ {x : Plane | boxOf L (k * 24) x ∈ window B 11 12}
    · rw [indicator_of_mem hx, Pi.one_apply]
      simp only
      rw [hin x hx]
      norm_num
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  have hN0 : 0 < N := (by positivity : 0 < A / 144).trans_le hNA
  have hNi : N⁻¹ ≤ 144 / A := by
    rw [show 144 / A = (A / 144)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) hNA
  -- the kinetic energy
  have hE : ∫ x in cell L, gradP θ x ≤ 2 * G ^ 2 * A := by
    have hm : MeasurableSet {x : Plane | boxOf L k x ∈ B} :=
      measurableSet_boxOf L k (B : Set (Fin 2 → ZMod k))
    have h1 := volume_boxes_le hL B
    have h3 : (volume : Measure Plane).real ({x | boxOf L k x ∈ B} ∩ cell L) ≤ A :=
      ENNReal.toReal_le_of_le_ofReal hA0.le h1
    have b1 : IsBdd ({x : Plane | boxOf L k x ∈ B}.indicator (1 : Plane → ℝ)) :=
      ⟨measurable_one.indicator hm, 1, fun x => by
        by_cases hx : x ∈ {x : Plane | boxOf L k x ∈ B} <;> simp [hx]⟩
    have b2 : IsBdd fun x => 2 * G ^ 2 * {x : Plane | boxOf L k x ∈ B}.indicator (1 : Plane → ℝ) x :=
      (isBdd_const _).mul b1
    calc _ ≤ ∫ x in cell L,
          2 * G ^ 2 * {x : Plane | boxOf L k x ∈ B}.indicator (1 : Plane → ℝ) x := by
          refine integral_mono (hθt.isBdd_gradP.integrableOn_cell hL) (b2.integrableOn_cell hL)
            fun x => ?_
          by_cases hx : x ∈ {x : Plane | boxOf L k x ∈ B}
          · simp only [indicator_of_mem hx, Pi.one_apply, mul_one]
            exact gradP_le (hg x)
          · have h0 : θ x = 0 := by
              by_contra h0
              exact hx ((mem_window L x).1 (hsupp x h0)).1
            have hmin : IsLocalMin θ x := Filter.Eventually.of_forall fun y => by
              rw [h0]; exact (h01 y).1
            simp [indicator_of_notMem hx, gradP, hmin.fderiv_eq_zero]
      _ = 2 * G ^ 2 * (volume : Measure Plane).real ({x | boxOf L k x ∈ B} ∩ cell L) := by
          rw [integral_const_mul, integral_indicator_one hm, measureReal_restrict_apply hm]
      _ ≤ _ := by gcongr
  have hr : (√N)⁻¹ ^ 2 = N⁻¹ := by rw [inv_pow, Real.sq_sqrt hN0.le]
  refine ⟨fun x => (√N)⁻¹ * θ x, ⟨(isTame_const _).mul hθt, hdiff.const_mul _,
    fun x u => by simp only [hp], fun x => ?_, ?_, ?_⟩,
    fun x hx => hsupp x (right_ne_zero_of_mul hx)⟩
  · rw [mul_pow, hr]
    refine (mul_le_of_le_one_right (inv_nonneg.2 hN0.le) ?_).trans hNi
    exact pow_le_one₀ (h01 x).1 (h01 x).2
  · simp_rw [mul_pow, hr]
    rw [integral_const_mul, ← hN, inv_mul_cancel₀ hN0.ne']
  · simp_rw [gradP_const_mul hdiff, hr]
    rw [integral_const_mul]
    calc _ ≤ 144 / A * (2 * G ^ 2 * A) := by
          refine mul_le_mul hNi hE (integral_nonneg fun x => gradP_nonneg _ _) (by positivity)
      _ = _ := by
          rw [hG]
          push_cast
          field_simp
          norm_num

end BoseGas2D.Gas.Shortage
