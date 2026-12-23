-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinCurvatureAux

/-!
# The averaged curvature as a squared score

Differentiating the normalization `∫ Z_t = 1` twice turns the averaged curvature into
`∫ (∂_t Z_t)² / Z_0`. A test that rotates with the twist bounds it from below, and added noise can
only lower it.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

open SpinCurvature

attribute [local instance] SpinCurvature.isProbabilityMeasure_volume

variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V} {w : UnitAddCircle → ℝ}

theorem curvature_eq (hw : IsNoise w) (h : E → ℝ) :
    curvature src tgt w h =
      ∫ ω : E → UnitAddCircle, slope src tgt w h ω ^ 2 / partition src tgt w ω := by
  obtain ⟨Z₁, Z₂, hZ⟩ := exists_partition_C2 src tgt hw h
  have hpos := partition_pos (src := src) (tgt := tgt) hw
  have hc := continuous_partition (src := src) (tgt := tgt) hw
  have hlog := iteratedDeriv_log hZ hpos
  have hG : Continuous fun ω : E → UnitAddCircle =>
      iteratedDeriv 2 (fun τ : ℝ => Real.log (partition src tgt w (shiftBy h τ ω))) 0 := by
    simp only [hlog]
    exact ((hZ.c₂.mul hc).sub (hZ.c₁.mul hZ.c₁)).div (hc.pow 2) fun ω => (pow_pos (hpos ω) 2).ne'
  have hq : Continuous fun ω => Z₁ ω ^ 2 / partition src tgt w ω :=
    (hZ.c₁.pow 2).div hc fun ω => (hpos ω).ne'
  rw [curvature, ← integral_mul_partition (src := src) (tgt := tgt) hw hG
    (fun ω θ => by simp only [shiftBy_add, partition_add_edgeGrad]), hZ.slope_eq]
  have e : ∀ ω, iteratedDeriv 2 (fun τ : ℝ => Real.log (partition src tgt w (shiftBy h τ ω))) 0 *
      partition src tgt w ω = Z₂ ω - Z₁ ω ^ 2 / partition src tgt w ω := by
    intro ω
    have := (hpos ω).ne'
    rw [hlog]
    field_simp
  simp only [e]
  rw [integral_sub (integrable_of_cont hZ.c₂) (integrable_of_cont hq), integral_second_eq_zero hZ]
  ring

theorem curvature_nonneg (hw : IsNoise w) (h : E → ℝ) : 0 ≤ curvature src tgt w h := by
  rw [curvature_eq hw]
  exact integral_nonneg fun ω => div_nonneg (sq_nonneg _) (partition_pos hw ω).le

/-- A test of modulus at most one whose mean is `z e(τ)` at the twist `τ`, with `z ≥ 1/2`, forces
the curvature to be at least `π²`. -/
theorem curvature_ge_of_test (hw : IsNoise w) (h : E → ℝ) {W : (E → UnitAddCircle) → ℂ}
    (hW : Measurable W) (hW1 : ∀ y, ‖W y‖ ≤ 1) {z : ℝ} (hz : 1 / 2 ≤ z)
    (hmean : ∀ τ : ℝ, ∫ θ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle,
      W (signal src tgt h τ θ ω) * ((∏ e, w (ω e) : ℝ) : ℂ) = z * eTurn (τ : UnitAddCircle)) :
    Real.pi ^ 2 ≤ curvature src tgt w h := by
  obtain ⟨Z₁, Z₂, hZ⟩ := exists_partition_C2 src tgt hw h
  have hpi := Real.pi_pos
  have hpos := partition_pos (src := src) (tgt := tgt) hw
  have hc := continuous_partition (src := src) (tgt := tgt) hw
  obtain ⟨C, hC⟩ := exists_bound hZ.c₁
  have hd := hasDerivAt_integral_of_bound (μ := (volume : Measure (E → UnitAddCircle))) (C := C)
    (F := fun τ ω => W ω * (partition src tgt w (shiftBy h τ ω) : ℂ))
    (F₁ := fun τ ω => W ω * (Z₁ (shiftBy h τ ω) : ℂ))
    (fun τ => integrable_test_mul hW hW1 (hc.comp (continuous_shiftBy h τ)))
    (fun τ => (integrable_test_mul hW hW1 (hZ.c₁.comp (continuous_shiftBy h τ))).1)
    (fun τ ω => by
      rw [norm_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hW1 ω)).trans (hC _))
    (fun ω τ => (hZ.d₁ ω τ).ofReal_comp.const_mul (W ω)) 0
  simp only [← mean_signal hw h hW hW1, hmean, shiftBy_zero] at hd
  have heq := hd.unique (hasDerivAt_eTurn z)
  -- the derivative of the mean at zero has modulus `2πz ≥ π`
  have h₁ : Real.pi ≤ ∫ ω, |Z₁ ω| := by
    have hn : ‖(z : ℂ) * (2 * Real.pi * Complex.I)‖ = 2 * Real.pi * z := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
        Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos (show 0 < z by linarith)]
      ring
    have hle : ‖∫ ω, W ω * (Z₁ ω : ℂ)‖ ≤ ∫ ω, |Z₁ ω| := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (integrable_test_mul hW hW1 hZ.c₁).norm (integrable_of_cont hZ.c₁.abs) fun ω => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hW1 ω)
    rw [heq, hn] at hle
    nlinarith
  have hq : Integrable fun ω => Z₁ ω ^ 2 / partition src tgt w ω :=
    integrable_of_cont ((hZ.c₁.pow 2).div hc fun ω => (hpos ω).ne')
  have hZi : Integrable (partition src tgt w) := integrable_of_cont hc
  -- Cauchy-Schwarz against `Z`, in the form of an arithmetic-geometric mean
  have h₂ : ∫ ω, |Z₁ ω| ≤
      ∫ ω, ((2 * Real.pi)⁻¹ * (Z₁ ω ^ 2 / partition src tgt w ω) +
        Real.pi / 2 * partition src tgt w ω) := by
    refine integral_mono (integrable_of_cont hZ.c₁.abs)
      ((hq.const_mul _).add (hZi.const_mul _)) fun ω => ?_
    have hp := hpos ω
    have e : (2 * Real.pi)⁻¹ * (Z₁ ω ^ 2 / partition src tgt w ω) +
        Real.pi / 2 * partition src tgt w ω - |Z₁ ω| =
        (|Z₁ ω| - Real.pi * partition src tgt w ω) ^ 2 / (2 * Real.pi * partition src tgt w ω) := by
      rw [← sq_abs (Z₁ ω)]
      field_simp
      ring
    have : 0 ≤ (|Z₁ ω| - Real.pi * partition src tgt w ω) ^ 2 /
      (2 * Real.pi * partition src tgt w ω) := by positivity
    simp only
    linarith
  rw [integral_add (hq.const_mul _) (hZi.const_mul _), integral_const_mul, integral_const_mul,
    integral_partition hw, ← hZ.slope_eq, ← curvature_eq hw, hZ.slope_eq] at h₂
  have h₃ : Real.pi / 2 ≤ (2 * Real.pi)⁻¹ * curvature src tgt w h := by linarith
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h₃
  nlinarith

/-- Added noise lowers the curvature. -/
theorem curvature_le_of_convolution {w' : UnitAddCircle → ℝ} (hw : IsNoise w) (hw' : IsNoise w')
    (κ : Measure UnitAddCircle) [IsProbabilityMeasure κ]
    (h : ∀ u, w' u = ∫ φ, w (u - φ) ∂κ) (g : E → ℝ) :
    curvature src tgt w' g ≤ curvature src tgt w g := by
  obtain ⟨Z₁, Z₂, hZ⟩ := exists_partition_C2 src tgt hw g
  obtain ⟨Z₁', Z₂', hZ'⟩ := exists_partition_C2 src tgt hw' g
  have hpos := partition_pos (src := src) (tgt := tgt) hw
  have hpos' := partition_pos (src := src) (tgt := tgt) hw'
  have hq : Continuous fun ω => Z₁ ω ^ 2 / partition src tgt w ω :=
    (hZ.c₁.pow 2).div hZ.c₀ fun ω => (hpos ω).ne'
  have hq' : Continuous fun ω => Z₁' ω ^ 2 / partition src tgt w' ω :=
    (hZ'.c₁.pow 2).div hZ'.c₀ fun ω => (hpos' ω).ne'
  have hsub : ∀ y : E → UnitAddCircle, Continuous fun φ : E → UnitAddCircle => y - φ :=
    fun y => continuous_const.sub continuous_id
  have hjoint : Continuous fun p : (E → UnitAddCircle) × (E → UnitAddCircle) =>
      Z₁ (p.1 - p.2) ^ 2 / partition src tgt w (p.1 - p.2) :=
    hq.comp (continuous_fst.sub continuous_snd)
  have hle : ∀ y, Z₁' y ^ 2 / partition src tgt w' y ≤
      ∫ φ, Z₁ (y - φ) ^ 2 / partition src tgt w (y - φ) ∂(Measure.pi fun _ : E => κ) := by
    intro y
    have hp := hpos' y
    rw [partition_conv hw κ h] at hp ⊢
    rw [deriv_conv hw κ h hZ hZ']
    exact sq_integral_div_le (integrable_of_cont (hZ.c₁.comp (hsub y)))
      (integrable_of_cont (hZ.c₀.comp (hsub y))) (integrable_of_cont (hq.comp (hsub y)))
      (fun φ => hpos _) hp
  rw [curvature_eq hw, curvature_eq hw', hZ.slope_eq, hZ'.slope_eq]
  calc ∫ y, Z₁' y ^ 2 / partition src tgt w' y
      ≤ ∫ y, ∫ φ, Z₁ (y - φ) ^ 2 / partition src tgt w (y - φ) ∂(Measure.pi fun _ : E => κ) :=
        integral_mono (integrable_of_cont hq')
          (integrable_of_cont (continuous_integral (Measure.pi fun _ : E => κ) hjoint)) hle
    _ = ∫ φ, (∫ y, Z₁ (y - φ) ^ 2 / partition src tgt w (y - φ)) ∂(Measure.pi fun _ : E => κ) :=
        integral_integral_swap (integrable_of_cont hjoint)
    _ = ∫ _φ : E → UnitAddCircle, (∫ y, Z₁ y ^ 2 / partition src tgt w y)
          ∂(Measure.pi fun _ : E => κ) := by
        congr 1
        funext φ
        exact integral_sub_right_eq_self (fun y => Z₁ y ^ 2 / partition src tgt w y) φ
    _ = _ := by simp

end BoseGas2D.Planar
