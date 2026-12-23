-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldHeat

/-!
# Taylor expansions of a periodic function

A periodic function `f` of class `C³` has bounded derivatives. The exponentials of the differences
`f(x) + f(z) - 2 f(y)` are expanded to the third order in the distance of the three points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

open Unfold

/-- A continuous periodic function is bounded. -/
theorem exists_bound_of_periodic {E : Type*} [NormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {F : Plane → E} (hF : Continuous F) (hp : ∀ x (u : Fin 2 → ℤ), F (x + period L u) = F x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖F x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Plane) (2 * L)).exists_bound_of_continuousOn
    hF.continuousOn
  have hmain : ∀ x, ‖F x‖ ≤ C := fun x => ?_
  · exact ⟨C, (norm_nonneg _).trans (hmain 0), hmain⟩
  set u : Fin 2 → ℤ := fun i => ⌊x i / L⌋ with hu
  have hx : x - period L u ∈ cell L := (sub_period_mem_cell_iff hL x u).2 hu.symm
  have h1 : ‖x - period L u‖ ≤ 2 * L := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_sq_plane]
    have h2 := hx 0
    have h3 := hx 1
    nlinarith [h2.1, h2.2, h3.1, h3.2]
  have h4 := hC (x - period L u) (mem_closedBall_zero_iff.2 h1)
  rwa [← hp (x - period L u) u, sub_add_cancel] at h4

theorem fderiv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ}
    {F : Plane → E} (hp : ∀ x (u : Fin 2 → ℤ), F (x + period L u) = F x) (x : Plane)
    (u : Fin 2 → ℤ) : fderiv ℝ F (x + period L u) = fderiv ℝ F x := by
  rw [← fderiv_comp_add_right]
  congr 1
  exact funext fun y => hp y u

/-- A periodic function of class `C¹` is a Lipschitz function. -/
theorem exists_lipschitz_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : ℝ}
    (hL : 0 < L) {F : Plane → E} (hF : ContDiff ℝ 1 F)
    (hp : ∀ x (u : Fin 2 → ℤ), F (x + period L u) = F x) :
    ∃ C, 0 ≤ C ∧ ∀ x v, ‖F (x + v) - F x‖ ≤ C * ‖v‖ := by
  have h1 : ContDiff ℝ 0 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  obtain ⟨C, hC, hle⟩ := exists_bound_of_periodic hL h1.continuous (fderiv_periodic hp)
  refine ⟨C, hC, fun x v => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (C := C) (x := x)
    (y := x + v) (fun y _ => hF.differentiable (by norm_num) y) (fun y _ => hle y) convex_univ
    (mem_univ _) (mem_univ _)
  rwa [add_sub_cancel_left] at h

/-- Bounds for a function and its derivatives. -/
structure IsSmooth (f : Plane → ℝ) (M : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 f
  one_le : 1 ≤ M
  bound : ∀ x, |f x| ≤ M
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ M
  second : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M
  second_sub_le : ∀ x v,
    ‖fderiv ℝ (fderiv ℝ f) (x + v) - fderiv ℝ (fderiv ℝ f) x‖ ≤ M * ‖v‖

theorem exists_isSmooth {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) : ∃ M, IsSmooth f M := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  have p1 := fderiv_periodic hfp
  have p2 := fderiv_periodic p1
  obtain ⟨C₀, q0, hC₀⟩ := exists_bound_of_periodic hL hf.continuous hfp
  obtain ⟨C₁, q1, hC₁⟩ := exists_bound_of_periodic hL h1.continuous p1
  obtain ⟨C₂, q2, hC₂⟩ := exists_bound_of_periodic hL h2.continuous p2
  obtain ⟨C₃, q3, hC₃⟩ := exists_lipschitz_of_periodic hL h2 p2
  refine ⟨1 + C₀ + C₁ + C₂ + C₃, hf, by linarith, fun x => ?_, fun x => ?_, fun x => ?_,
    fun x v => ?_⟩
  · have := hC₀ x
    rw [Real.norm_eq_abs] at this
    linarith
  · have := hC₁ x; linarith
  · have := hC₂ x; linarith
  · exact (hC₃ x v).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-! ### Taylor's formula -/

section Taylor

variable {f : Plane → ℝ} {M : ℝ}

theorem IsSmooth.differentiable (hf : IsSmooth f M) : Differentiable ℝ f :=
  hf.contDiff.differentiable (by norm_num)

theorem IsSmooth.contDiff_one (hf : IsSmooth f M) : ContDiff ℝ 2 (fderiv ℝ f) :=
  hf.contDiff.fderiv_right (by norm_num)

theorem IsSmooth.contDiff_two (hf : IsSmooth f M) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
  hf.contDiff_one.fderiv_right (by norm_num)

theorem IsSmooth.pos (hf : IsSmooth f M) : 0 < M := one_pos.trans_le hf.one_le

theorem IsSmooth.sub_le (hf : IsSmooth f M) (x v : Plane) : |f (x + v) - f x| ≤ M * ‖v‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (C := M) (x := x)
    (y := x + v) (fun y _ => hf.differentiable y) (fun y _ => hf.first y) convex_univ (mem_univ _)
    (mem_univ _)
  rwa [add_sub_cancel_left] at h

theorem IsSmooth.fderiv_sub_le (hf : IsSmooth f M) (x v : Plane) :
    ‖fderiv ℝ f (x + v) - fderiv ℝ f x‖ ≤ M * ‖v‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (C := M) (x := x)
    (y := x + v) (fun y _ => hf.contDiff_one.differentiable (by norm_num) y) (fun y _ => hf.second y)
    convex_univ (mem_univ _) (mem_univ _)
  rwa [add_sub_cancel_left] at h

theorem IsSmooth.taylor_two (hf : IsSmooth f M) (x v : Plane) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ M * ‖v‖ ^ 2 := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := fderiv ℝ f x)
    (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖) (x := x) (y := x + v)
    (fun y _ => hf.differentiable y) (fun y hy => ?_) (convex_closedBall x ‖v‖)
    (Metric.mem_closedBall_self (norm_nonneg v)) (by simp)
  · rw [add_sub_cancel_left] at h
    refine h.trans (le_of_eq ?_)
    ring
  · have h1 := hf.fderiv_sub_le x (y - x)
    rw [add_sub_cancel] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hf.pos.le)
    rwa [← dist_eq_norm]

theorem IsSmooth.fderiv_taylor (hf : IsSmooth f M) (x v : Plane) :
    ‖fderiv ℝ f (x + v) - fderiv ℝ f x - fderiv ℝ (fderiv ℝ f) x v‖ ≤ M * ‖v‖ ^ 2 := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (φ := fderiv ℝ (fderiv ℝ f) x)
    (s := Metric.closedBall x ‖v‖) (C := M * ‖v‖) (x := x) (y := x + v)
    (fun y _ => hf.contDiff_one.differentiable (by norm_num) y) (fun y hy => ?_)
    (convex_closedBall x ‖v‖) (Metric.mem_closedBall_self (norm_nonneg v)) (by simp)
  · rw [add_sub_cancel_left] at h
    refine h.trans (le_of_eq ?_)
    ring
  · have h1 := hf.second_sub_le x (y - x)
    rw [add_sub_cancel] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hf.pos.le)
    rwa [← dist_eq_norm]

theorem IsSmooth.taylor_three (hf : IsSmooth f M) (x v : Plane) :
    |f (x + v) - f x - fderiv ℝ f x v - 2⁻¹ * fderiv ℝ (fderiv ℝ f) x v v| ≤ M * ‖v‖ ^ 3 := by
  set D := fderiv ℝ f x with hD
  set D₂ := fderiv ℝ (fderiv ℝ f) x with hD₂
  set ψ : ℝ → ℝ := fun τ => f (x + τ • v) - τ * D v - 2⁻¹ * τ ^ 2 * D₂ v v with hψ
  have hder : ∀ τ : ℝ, HasDerivAt ψ (fderiv ℝ f (x + τ • v) v - D v - τ * D₂ v v) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add x
    have h2 := (hf.differentiable (x + τ • v)).hasFDerivAt.comp_hasDerivAt τ h1
    have h3 : HasDerivAt (fun τ : ℝ => τ * D v) (D v) τ := by
      simpa using (hasDerivAt_id τ).mul_const (D v)
    have h4 : HasDerivAt (fun τ : ℝ => 2⁻¹ * τ ^ 2 * D₂ v v) (τ * D₂ v v) τ := by
      refine (((hasDerivAt_pow 2 τ).const_mul (2⁻¹ : ℝ)).mul_const (D₂ v v)).congr_deriv ?_
      push_cast
      ring
    exact (h2.sub h3).sub h4
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := ψ) (C := M * ‖v‖ ^ 3)
    (fun τ _ => (hder τ).hasDerivWithinAt) fun τ hτ => ?_
  · have h5 : ψ 1 - ψ 0 = f (x + v) - f x - D v - 2⁻¹ * D₂ v v := by
      simp only [hψ, one_smul, zero_smul, add_zero]
      ring
    rwa [h5] at h
  · have h1 : fderiv ℝ f (x + τ • v) v - D v - τ * D₂ v v =
        (fderiv ℝ f (x + τ • v) - D - D₂ (τ • v)) v := by
      simp
    rw [h1]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h2 := hf.fderiv_taylor x (τ • v)
    have h3 : ‖τ • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ.1]
      exact mul_le_of_le_one_left (norm_nonneg v) hτ.2.le
    calc _ ≤ M * ‖τ • v‖ ^ 2 * ‖v‖ := by gcongr
      _ ≤ M * ‖v‖ ^ 2 * ‖v‖ := by have := hf.pos; gcongr
      _ = _ := by ring

end Taylor

/-! ### The exponential -/

theorem abs_exp_sub_two (b : ℝ) : |Real.exp b - 1 - b| ≤ b ^ 2 * Real.exp |b| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (b : ℂ) 2
  have h1 : Complex.exp (b : ℂ) - ∑ m ∈ Finset.range 2, (b : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp b - 1 - b : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    simp
    ring
  rwa [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h

theorem abs_exp_sub_three (a : ℝ) :
    |Real.exp a - 1 - a - a ^ 2 / 2| ≤ |a| ^ 3 * Real.exp |a| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (a : ℂ) 3
  have h1 : Complex.exp (a : ℂ) - ∑ m ∈ Finset.range 3, (a : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp a - 1 - a - a ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    simp [Nat.factorial]
    ring
  rwa [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h

/-! ### The tilt of a double step -/

/-- The part of the first order. -/
def tiltOne (f : Plane → ℝ) (x w w' : Plane) : ℝ := fderiv ℝ f x (w' - w)

/-- The part of the second order. -/
def tiltTwo (f : Plane → ℝ) (x w w' : Plane) : ℝ :=
  2⁻¹ * fderiv ℝ (fderiv ℝ f) x (w + w') (w + w') - fderiv ℝ (fderiv ℝ f) x w w

/-- The constant in the errors. -/
def tiltC (M : ℝ) : ℝ := 39 * M ^ 3 * Real.exp (4 * M)

theorem abs_tilt_le {f : Plane → ℝ} {M : ℝ} (hf : IsSmooth f M) (x y z : Plane) :
    |f x + f z - 2 * f y| ≤ 4 * M := by
  have h1 := abs_le.1 (hf.bound x)
  have h2 := abs_le.1 (hf.bound y)
  have h3 := abs_le.1 (hf.bound z)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_apply_two_le {f : Plane → ℝ} {M : ℝ} (hf : IsSmooth f M) (x v : Plane) {N : ℝ}
    (hv : ‖v‖ ≤ N) : |fderiv ℝ (fderiv ℝ f) x v v| ≤ M * N ^ 2 := by
  have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) x v) v
  have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ f) x) v
  have h3 := hf.second x
  have hM := hf.pos
  have hN : 0 ≤ N := (norm_nonneg v).trans hv
  rw [Real.norm_eq_abs] at h1
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) x v‖ * ‖v‖ := h1
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖) * ‖v‖ := by gcongr
    _ ≤ (M * N) * N := by gcongr
    _ = _ := by ring

/-- **Expansion of a double step** to the third order. -/
theorem abs_exp_tilt_sub_le {f : Plane → ℝ} {M : ℝ} (hf : IsSmooth f M) (x w w' : Plane) {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    |Real.exp (f x + f (x + s • (w + w')) - 2 * f (x + s • w)) - 1 - s * tiltOne f x w w' -
        s ^ 2 * (tiltTwo f x w w' + 2⁻¹ * tiltOne f x w w' ^ 2)| ≤
      tiltC M * s ^ 3 * (1 + ‖w‖ + ‖w'‖) ^ 4 := by
  set a := f x + f (x + s • (w + w')) - 2 * f (x + s • w) with ha
  set ℓ := tiltOne f x w w' with hℓ
  set q := tiltTwo f x w w' with hq
  set N := 1 + ‖w‖ + ‖w'‖ with hN
  have hM := hf.one_le
  have hM0 := hf.pos
  have hw := norm_nonneg w
  have hw' := norm_nonneg w'
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have n1 : ‖w‖ ≤ N := by linarith
  have n2 : ‖w + w'‖ ≤ N := (norm_add_le _ _).trans (by linarith)
  have n3 : ‖w' - w‖ ≤ N := (norm_sub_le _ _).trans (by linarith)
  have hsm : ∀ {v : Plane}, ‖v‖ ≤ N → ‖s • v‖ ≤ s * N := fun {v} hv => by
    rw [norm_smul, Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hv hs
  -- the remainder of the third order
  have r1 : |a - s * ℓ - s ^ 2 * q| ≤ 3 * M * (s * N) ^ 3 := by
    have h1 := hf.taylor_three x (s • (w + w'))
    have h2 := hf.taylor_three x (s • w)
    have h1' : M * ‖s • (w + w')‖ ^ 3 ≤ M * (s * N) ^ 3 := by gcongr; exact hsm n2
    have h2' : M * ‖s • w‖ ^ 3 ≤ M * (s * N) ^ 3 := by gcongr; exact hsm n1
    have h3 : a - s * ℓ - s ^ 2 * q =
        (f (x + s • (w + w')) - f x - fderiv ℝ f x (s • (w + w')) -
          2⁻¹ * fderiv ℝ (fderiv ℝ f) x (s • (w + w')) (s • (w + w'))) -
        2 * (f (x + s • w) - f x - fderiv ℝ f x (s • w) -
          2⁻¹ * fderiv ℝ (fderiv ℝ f) x (s • w) (s • w)) := by
      simp only [ha, hℓ, hq, tiltOne, tiltTwo, map_smul, map_add, map_sub,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
      ring
    rw [h3]
    have h4 := abs_le.1 (h1.trans h1')
    have h5 := abs_le.1 (h2.trans h2')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have r2 : |a| ≤ 3 * M * (s * N) := by
    have h1 := hf.sub_le x (s • (w + w'))
    have h2 := hf.sub_le x (s • w)
    have h1' : M * ‖s • (w + w')‖ ≤ M * (s * N) := by gcongr; exact hsm n2
    have h2' : M * ‖s • w‖ ≤ M * (s * N) := by gcongr; exact hsm n1
    have h4 := abs_le.1 (h1.trans h1')
    have h5 := abs_le.1 (h2.trans h2')
    exact abs_le.2 ⟨by rw [ha]; linarith, by rw [ha]; linarith⟩
  have r3 : |ℓ| ≤ M * N := by
    refine (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (w' - w)).trans ?_
    have := hf.first x
    gcongr
  have r4 : |q| ≤ 3 / 2 * M * N ^ 2 := by
    have h4 := abs_le.1 (abs_apply_two_le hf x (w + w') n2)
    have h5 := abs_le.1 (abs_apply_two_le hf x w n1)
    exact abs_le.2 ⟨by rw [hq, tiltTwo]; linarith, by rw [hq, tiltTwo]; linarith⟩
  have r5 : |a| ≤ 4 * M := abs_tilt_le hf _ _ _
  -- the exponential
  have e1 : |Real.exp a - 1 - a - a ^ 2 / 2| ≤ 27 * M ^ 3 * (s * N) ^ 3 * Real.exp (4 * M) := by
    refine (abs_exp_sub_three a).trans ?_
    calc |a| ^ 3 * Real.exp |a| ≤ (3 * M * (s * N)) ^ 3 * Real.exp (4 * M) := by gcongr
      _ = _ := by ring
  have hsN : (s * N) ^ 3 ≤ s ^ 3 * N ^ 4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 (by norm_num)) (by positivity)
  have e2 : |a ^ 2 - s ^ 2 * ℓ ^ 2| ≤ 18 * M ^ 2 * (s ^ 3 * N ^ 4) := by
    have h1 : a ^ 2 - s ^ 2 * ℓ ^ 2 = (a - s * ℓ) * (a + s * ℓ) := by ring
    have h2 : |a - s * ℓ| ≤ 9 / 2 * M * (s ^ 2 * N ^ 3) := by
      have h3 : a - s * ℓ = (a - s * ℓ - s ^ 2 * q) + s ^ 2 * q := by ring
      have h4 : |s ^ 2 * q| ≤ s ^ 2 * (3 / 2 * M * N ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        gcongr
      have h5 : s ^ 2 * (3 / 2 * M * N ^ 2) ≤ 3 / 2 * M * (s ^ 2 * N ^ 3) := by
        have : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
        calc _ = 3 / 2 * M * (s ^ 2 * N ^ 2) := by ring
          _ ≤ _ := by gcongr
      have h6 : 3 * M * (s * N) ^ 3 ≤ 3 * M * (s ^ 2 * N ^ 3) := by
        rw [mul_pow]
        have : s ^ 3 ≤ s ^ 2 := pow_le_pow_of_le_one hs hs1 (by norm_num)
        gcongr
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      linarith
    have h7 : |a + s * ℓ| ≤ 4 * M * (s * N) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hs]
      have := mul_le_mul_of_nonneg_left r3 hs
      linarith
    rw [h1, abs_mul]
    calc _ ≤ (9 / 2 * M * (s ^ 2 * N ^ 3)) * (4 * M * (s * N)) := by gcongr
      _ = _ := by ring
  have hE : 1 ≤ Real.exp (4 * M) := Real.one_le_exp (by linarith)
  set E := Real.exp (4 * M) with hEdef
  set K := s ^ 3 * N ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  have hid : Real.exp a - 1 - s * ℓ - s ^ 2 * (q + 2⁻¹ * ℓ ^ 2) =
      (Real.exp a - 1 - a - a ^ 2 / 2) + (a - s * ℓ - s ^ 2 * q) +
        2⁻¹ * (a ^ 2 - s ^ 2 * ℓ ^ 2) := by ring
  rw [hid]
  have t1 : 27 * M ^ 3 * (s * N) ^ 3 * E ≤ 27 * M ^ 3 * K * E := by gcongr
  have t2 : 3 * M * (s * N) ^ 3 ≤ 3 * M * K := by gcongr
  have t3 : M ≤ M ^ 3 * E := by
    have h1 : M ^ 1 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    rw [pow_one] at h1
    calc M ≤ M ^ 3 * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr
  have t4 : M ^ 2 ≤ M ^ 3 * E := by
    have h1 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    calc M ^ 2 ≤ M ^ 3 * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr
  have t5 : 3 * M * K ≤ 3 * (M ^ 3 * E) * K := by gcongr
  have t6 : 18 * M ^ 2 * K ≤ 18 * (M ^ 3 * E) * K := by gcongr
  have t7 : tiltC M * s ^ 3 * N ^ 4 = 39 * (M ^ 3 * E) * K := by
    rw [tiltC, hK, ← hEdef]; ring
  rw [t7]
  have b1 := abs_le.1 e1
  have b2 := abs_le.1 r1
  have b3 := abs_le.1 e2
  have b4 : 27 * M ^ 3 * K * E = 27 * (M ^ 3 * E) * K := by ring
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Expansion around the middle** to the second order. -/
theorem abs_exp_middle_sub_le {f : Plane → ℝ} {M : ℝ} (hf : IsSmooth f M) (x z w : Plane) (s : ℝ) :
    |Real.exp (f x + f z - 2 * f ((2⁻¹ : ℝ) • (x + z) + s • w)) - 1 +
        2 * s * fderiv ℝ f ((2⁻¹ : ℝ) • (x + z)) w| ≤
      tiltC M * (‖z - x‖ ^ 2 + s ^ 2 * ‖w‖ ^ 2) := by
  set m := (2⁻¹ : ℝ) • (x + z) with hm
  set b := f x + f z - 2 * f (m + s • w) with hb
  set β := f x + f z - 2 * f m with hβ
  set A := ‖z - x‖ ^ 2 with hA
  set B := s ^ 2 * ‖w‖ ^ 2 with hB
  have hM := hf.one_le
  have hM0 := hf.pos
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hx : x = m + (-(2⁻¹ : ℝ)) • (z - x) := by rw [hm]; module
  have hz : z = m + (2⁻¹ : ℝ) • (z - x) := by rw [hm]; module
  have r1 : |β| ≤ M / 2 * A := by
    have h1 := hf.taylor_two m ((-(2⁻¹ : ℝ)) • (z - x))
    have h2 := hf.taylor_two m ((2⁻¹ : ℝ) • (z - x))
    rw [← hx, map_smul, norm_smul, mul_pow, ← hA] at h1
    rw [← hz, map_smul, norm_smul, mul_pow, ← hA] at h2
    norm_num at h1 h2
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    exact abs_le.2 ⟨by rw [hβ]; linarith, by rw [hβ]; linarith⟩
  have r2 : |f (m + s • w) - f m - s * fderiv ℝ f m w| ≤ M * B := by
    have h1 := hf.taylor_two m (s • w)
    rwa [map_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
  have r3 : (f (m + s • w) - f m) ^ 2 ≤ M ^ 2 * B := by
    have h1 := hf.sub_le m (s • w)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, sq_abs] at h2
    exact h2
  have r4 : |b| ≤ 4 * M := abs_tilt_le hf _ _ _
  have r5 : β ^ 2 ≤ 2 * M ^ 2 * A := by
    have h1 : |β| ≤ 4 * M := abs_tilt_le hf _ _ _
    rw [← sq_abs, sq]
    calc _ ≤ (4 * M) * (M / 2 * A) := by gcongr
      _ = _ := by ring
  have r6 : b ^ 2 ≤ 4 * M ^ 2 * A + 8 * M ^ 2 * B := by
    have h1 : b = β - 2 * (f (m + s • w) - f m) := by rw [hb, hβ]; ring
    rw [h1]
    nlinarith [sq_nonneg (β + 2 * (f (m + s • w) - f m))]
  have hE : 1 ≤ Real.exp (4 * M) := Real.one_le_exp (by linarith)
  set E := Real.exp (4 * M) with hEdef
  have e1 : |Real.exp b - 1 - b| ≤ (4 * M ^ 2 * A + 8 * M ^ 2 * B) * E := by
    exact (abs_exp_sub_two b).trans
      (mul_le_mul r6 (Real.exp_le_exp.2 r4) (Real.exp_pos _).le (by positivity))
  have t3 : M ≤ M ^ 3 * E := by
    have h1 : M ^ 1 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    rw [pow_one] at h1
    calc M ≤ M ^ 3 * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr
  have t4 : M ^ 2 * E ≤ M ^ 3 * E := by
    have h1 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM (by norm_num)
    gcongr
  have t5 : M * A ≤ M ^ 3 * E * A := by gcongr
  have t6 : M * B ≤ M ^ 3 * E * B := by gcongr
  have t7 : M ^ 2 * E * A ≤ M ^ 3 * E * A := by gcongr
  have t8 : M ^ 2 * E * B ≤ M ^ 3 * E * B := by gcongr
  have p1 : 0 ≤ M ^ 3 * E * A := by positivity
  have p2 : 0 ≤ M ^ 3 * E * B := by positivity
  have t9 : tiltC M * (A + B) = 39 * (M ^ 3 * E * A) + 39 * (M ^ 3 * E * B) := by
    rw [tiltC, ← hEdef]; ring
  have t10 : (4 * M ^ 2 * A + 8 * M ^ 2 * B) * E = 4 * (M ^ 2 * E * A) + 8 * (M ^ 2 * E * B) := by
    ring
  have hid : Real.exp b - 1 + 2 * s * fderiv ℝ f m w = (Real.exp b - 1 - b) + β -
      2 * (f (m + s • w) - f m - s * fderiv ℝ f m w) := by
    rw [hb, hβ]; ring
  rw [hid, t9]
  rw [t10] at e1
  have b1 := abs_le.1 e1
  have b2 := abs_le.1 r1
  have b3 := abs_le.1 r2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end BoseGas2D.Gas.TiltLimit
