-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinTorus

/-!
# Real waves on the torus

The functions `L^{-|ι|} (cos θ + sin θ)` with `θ = 2π n·X/L` for integer vectors `n`. They are
eigenfunctions of the heat kernel, their derivatives are multiples of the wave with the opposite
frequency, and permutations of the points permute them.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoseGas2D.Gas.Galerkin

open BoseGas2D.Gas.Trotter

variable {ι : Type*} [Fintype ι] {L : ℝ}

/-! ### Phases -/

/-- The frequency `2π n / L` of one particle. -/
def freq (L : ℝ) (m : Fin 2 → ℤ) : Plane := WithLp.toLp 2 fun k => 2 * Real.pi / L * (m k : ℝ)

theorem freq_apply (L : ℝ) (m : Fin 2 → ℤ) (k : Fin 2) :
    freq L m k = 2 * Real.pi / L * (m k : ℝ) := rfl

theorem freq_neg (L : ℝ) (m : Fin 2 → ℤ) : freq L (-m) = -freq L m := by
  ext k
  simp [freq_apply]

/-- The phase `2π n·X / L`. -/
def phase (L : ℝ) (n : ι → Fin 2 → ℤ) : (ι → Plane) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (freq L (n i))).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Plane) i)

theorem phase_apply (L : ℝ) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    phase L n X = ∑ i, ⟪freq L (n i), X i⟫ := by
  simp [phase]

theorem phase_neg (L : ℝ) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    phase L (-n) X = -phase L n X := by
  simp [phase_apply, freq_neg]

theorem inner_freq_period (hL : L ≠ 0) (m u : Fin 2 → ℤ) :
    ⟪freq L m, period L u⟫ = ((∑ k, m k * u k : ℤ) : ℝ) * (2 * Real.pi) := by
  simp only [PiLp.inner_apply, freq_apply, period, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two]
  push_cast
  field_simp

theorem phase_lift (hL : L ≠ 0) (n u : ι → Fin 2 → ℤ) :
    phase L n (lift L u) = ((∑ i, ∑ k, n i k * u i k : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [phase_apply, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => inner_freq_period hL _ _

theorem phase_perm (L : ℝ) (n : ι → Fin 2 → ℤ) (π : Equiv.Perm ι) (X : ι → Plane) :
    phase L (n ∘ π) (X ∘ π) = phase L n X := by
  rw [phase_apply, phase_apply]
  exact Equiv.sum_comp π fun i => ⟪freq L (n i), X i⟫

/-! ### Waves -/

/-- The normalization `L^{-|ι|}`. -/
def norming (ι : Type*) [Fintype ι] (L : ℝ) : ℝ := (L ^ Fintype.card ι)⁻¹

theorem norming_pos (hL : 0 < L) : 0 < norming ι L := by
  unfold norming; positivity

theorem norming_sq (hL : 0 < L) :
    norming ι L ^ 2 * (volume : Measure (ι → Plane)).real (cells ι L) = 1 := by
  have h : L ^ Fintype.card ι ≠ 0 := by positivity
  have h2 : (L ^ 2) ^ Fintype.card ι = (L ^ Fintype.card ι) ^ 2 := by ring
  rw [volume_real_cells hL, norming, h2, ← mul_pow, inv_mul_cancel₀ h, one_pow]

/-- The real wave with the frequency vector `n`. -/
def wave (L : ℝ) (n : ι → Fin 2 → ℤ) (X : ι → Plane) : ℝ :=
  norming ι L * (Real.cos (phase L n X) + Real.sin (phase L n X))

theorem contDiff_wave (L : ℝ) (n : ι → Fin 2 → ℤ) {k : WithTop ℕ∞} : ContDiff ℝ k (wave L n) := by
  unfold wave
  exact contDiff_const.mul ((Real.contDiff_cos.comp (phase L n).contDiff).add
    (Real.contDiff_sin.comp (phase L n).contDiff))

theorem continuous_wave (L : ℝ) (n : ι → Fin 2 → ℤ) : Continuous (wave L n) :=
  (contDiff_wave L n (k := 0)).continuous

theorem measurable_wave (L : ℝ) (n : ι → Fin 2 → ℤ) : Measurable (wave L n) :=
  (continuous_wave L n).measurable

theorem abs_wave_le (hL : 0 < L) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    |wave L n X| ≤ 2 * norming ι L := by
  have h1 := Real.abs_cos_le_one (phase L n X)
  have h2 := Real.abs_sin_le_one (phase L n X)
  have h3 := norming_pos (ι := ι) hL
  rw [wave, abs_mul, abs_of_pos h3]
  have := (abs_add_le (Real.cos (phase L n X)) (Real.sin (phase L n X)))
  nlinarith

theorem wave_periodic (hL : L ≠ 0) (n : ι → Fin 2 → ℤ) : IsPeriodic L (wave L n) := by
  intro X u
  change wave L n (X + lift L u) = _
  unfold wave
  rw [map_add, phase_lift hL, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem wave_perm (L : ℝ) (n : ι → Fin 2 → ℤ) (π : Equiv.Perm ι) (X : ι → Plane) :
    wave L (n ∘ π) (X ∘ π) = wave L n X := by
  unfold wave
  rw [phase_perm]

theorem fderiv_wave (L : ℝ) (n : ι → Fin 2 → ℤ) (X V : ι → Plane) :
    fderiv ℝ (wave L n) X V = phase L n V * wave L (-n) X := by
  have h := (phase L n).hasFDerivAt (x := X)
  have h1 := (h.cos.add h.sin).const_mul (norming ι L)
  have h2 : HasFDerivAt (wave L n) _ X := h1
  rw [h2.fderiv]
  simp only [wave, phase_neg, Real.cos_neg, Real.sin_neg, smul_apply, add_apply, smul_eq_mul]
  ring

theorem phase_single [DecidableEq ι] (L : ℝ) (n : ι → Fin 2 → ℤ) (i : ι) (k : Fin 2) :
    phase L n (Pi.single i (EuclideanSpace.single k 1)) = 2 * Real.pi / L * (n i k : ℝ) := by
  rw [phase_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, EuclideanSpace.inner_single_right]
    simp [freq_apply]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-! ### The heat kernel -/

/-- The eigenvalue of `-Δ`. -/
def eigen (L : ℝ) (n : ι → Fin 2 → ℤ) : ℝ := ∑ i, ∑ k, (2 * Real.pi / L * (n i k : ℝ)) ^ 2

theorem eigen_nonneg (L : ℝ) (n : ι → Fin 2 → ℤ) : 0 ≤ eigen L n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eigen_perm (L : ℝ) (n : ι → Fin 2 → ℤ) (π : Equiv.Perm ι) :
    eigen L (n ∘ π) = eigen L n :=
  Equiv.sum_comp π fun i => ∑ k, (2 * Real.pi / L * (n i k : ℝ)) ^ 2

theorem norm_sq_freq (L : ℝ) (m : Fin 2 → ℤ) :
    ‖freq L m‖ ^ 2 = ∑ k, (2 * Real.pi / L * (m k : ℝ)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The Fourier transform of the heat kernel of one particle. -/
theorem integral_heat_mul_cexp {s : ℝ} (hs : 0 < s) (x w : Plane) :
    ∫ q, (heat s (q - x) : ℂ) * Complex.exp (Complex.I * (⟪w, q⟫ : ℝ)) =
      Complex.exp (-(s * ‖w‖ ^ 2 : ℝ)) * Complex.exp (Complex.I * (⟪w, x⟫ : ℝ)) := by
  have hpi := Real.pi_pos
  have hb : 0 < (((4 * s)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb Complex.I w
  rw [← integral_add_right_eq_self _ x]
  have he : ∀ q : Plane, (heat s (q + x - x) : ℂ) * Complex.exp (Complex.I * (⟪w, q + x⟫ : ℝ)) =
      ((4 * Real.pi * s)⁻¹ : ℝ) * Complex.exp (Complex.I * (⟪w, x⟫ : ℝ)) *
        Complex.exp (-(((4 * s)⁻¹ : ℝ) : ℂ) * ‖q‖ ^ 2 + Complex.I * ⟪w, q⟫) := by
    intro q
    have h1 : heat s (q + x - x) = (4 * Real.pi * s)⁻¹ * Real.exp (-(4 * s)⁻¹ * ‖q‖ ^ 2) := by
      unfold heat
      rw [add_sub_cancel_right]
      congr 2
      field_simp
    rw [h1, inner_add_right, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, h]
  have hf : (Module.finrank ℝ Plane / 2 : ℂ) = 1 := by simp
  rw [hf, Complex.cpow_one]
  have h2 : Complex.I ^ 2 * (‖w‖ : ℂ) ^ 2 / (4 * (((4 * s)⁻¹ : ℝ) : ℂ)) = (-(s * ‖w‖ ^ 2) : ℝ) := by
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Complex.I_sq]
    push_cast
    field_simp
  rw [h2]
  have h3 : ((4 * Real.pi * s)⁻¹ : ℝ) * ((Real.pi : ℂ) / (((4 * s)⁻¹ : ℝ) : ℂ)) = 1 := by
    have h4 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have h5 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast
    field_simp
  calc _ = (((4 * Real.pi * s)⁻¹ : ℝ) * ((Real.pi : ℂ) / (((4 * s)⁻¹ : ℝ) : ℂ))) *
        (Complex.exp ((-(s * ‖w‖ ^ 2) : ℝ)) * Complex.exp (Complex.I * (⟪w, x⟫ : ℝ))) := by ring
    _ = _ := by
        rw [h3, one_mul]
        push_cast
        rfl

theorem integral_freeKernel_mul_cexp {s : ℝ} (hs : 0 < s) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    ∫ Q, (freeKernel s X Q : ℂ) * Complex.exp (Complex.I * (phase L n Q : ℝ)) =
      Complex.exp (-(s * eigen L n : ℝ)) * Complex.exp (Complex.I * (phase L n X : ℝ)) := by
  have h1 : ∀ Q : ι → Plane, (freeKernel s X Q : ℂ) * Complex.exp (Complex.I * (phase L n Q : ℝ)) =
      ∏ i, (heat s (Q i - X i) : ℂ) * Complex.exp (Complex.I * (⟪freq L (n i), Q i⟫ : ℝ)) := by
    intro Q
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, freeKernel, phase_apply, ← Finset.mul_sum]
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : ι) (q : Plane) =>
    (heat s (q - X i) : ℂ) * Complex.exp (Complex.I * (⟪freq L (n i), q⟫ : ℝ)))]
  simp_rw [integral_heat_mul_cexp hs]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum, ← Finset.mul_sum, phase_apply]
  congr 2
  · simp_rw [norm_sq_freq]
    unfold eigen
    push_cast
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  · push_cast
    rfl

/-- The waves are eigenfunctions of the heat kernel. -/
theorem integral_freeKernel_mul_wave {s : ℝ} (hs : 0 < s) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    ∫ Q, freeKernel s X Q * wave L n Q = Real.exp (-eigen L n * s) * wave L n X := by
  have h := integral_freeKernel_mul_cexp (L := L) hs n X
  have hi : Integrable fun Q => (freeKernel s X Q : ℂ) *
      Complex.exp (Complex.I * (phase L n Q : ℝ)) := by
    have hc : Continuous fun Q => Complex.exp (Complex.I * (phase L n Q : ℝ)) := by
      have := (phase L n).continuous
      fun_prop
    refine (integrable_freeKernel hs X).ofReal.mul_bdd (c := 1) hc.aestronglyMeasurable
      (ae_of_all _ fun Q => ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hE : ∀ Y : ι → Plane, Complex.exp (Complex.I * (phase L n Y : ℝ)) =
      (Real.cos (phase L n Y) : ℂ) + (Real.sin (phase L n Y) : ℂ) * Complex.I := by
    intro Y
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re] at hre
  rw [← RCLike.im_eq_complex_im, ← integral_im hi, RCLike.im_eq_complex_im] at him
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp] at hre him
  simp only [hE, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul] at hre him
  have hci : Integrable fun Q => freeKernel s X Q * Real.cos (phase L n Q) := by
    have := hi.re
    simpa [hE, Complex.cos_ofReal_re] using this
  have hsi : Integrable fun Q => freeKernel s X Q * Real.sin (phase L n Q) := by
    have := hi.im
    simpa [hE, Complex.sin_ofReal_re] using this
  have hw : ∀ Q, freeKernel s X Q * wave L n Q = norming ι L *
      (freeKernel s X Q * Real.cos (phase L n Q) + freeKernel s X Q * Real.sin (phase L n Q)) := by
    intro Q
    unfold wave
    ring
  simp_rw [hw]
  rw [integral_const_mul, integral_add hci hsi, hre, him, wave,
    show -eigen L n * s = -(s * eigen L n) by ring]
  ring

/-! ### Sums of products -/

theorem isProductSum_of_fintype {S : Type*} [Fintype S] (g : S → ι → Plane → ℝ)
    (hg : ∀ s i, ContDiff ℝ ⊤ (g s i))
    (hp : ∀ s i (x : Plane) (u : Fin 2 → ℤ), g s i (x + period L u) = g s i x) :
    IsProductSum L fun X => ∑ s, ∏ i, g s i (X i) := by
  refine ⟨Fintype.card S, fun l => g ((Fintype.equivFin S).symm l), fun l i => hg _ i,
    fun l i => hp _ i, ?_⟩
  funext X
  exact ((Fintype.equivFin S).symm.sum_comp fun s => ∏ i, g s i (X i)).symm

/-- The cosine or sine of one particle. -/
def trig [DecidableEq ι] (L : ℝ) (n : ι → Fin 2 → ℤ) (S : Finset ι) (i : ι) (x : Plane) : ℝ :=
  if i ∈ S then Real.cos ⟪freq L (n i), x⟫ else Real.sin ⟪freq L (n i), x⟫

/-- The coefficients in the addition formula. -/
def trigCoeff [DecidableEq ι] (S : Finset ι) : ℝ :=
  ((1 - Complex.I) * Complex.I ^ (Finset.univ \ S).card).re

theorem cos_add_sin_phase [DecidableEq ι] (L : ℝ) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    Real.cos (phase L n X) + Real.sin (phase L n X) =
      ∑ S : Finset ι, trigCoeff S * ∏ i, trig L n S i (X i) := by
  have h1 : Complex.exp ((phase L n X : ℝ) * Complex.I) =
      ∏ i, ((Real.cos ⟪freq L (n i), X i⟫ : ℂ) + Real.sin ⟪freq L (n i), X i⟫ * Complex.I) := by
    rw [phase_apply]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_mul_I]
  have h2 : Real.cos (phase L n X) + Real.sin (phase L n X) =
      ((1 - Complex.I) * Complex.exp ((phase L n X : ℝ) * Complex.I)).re := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [h2, h1, Finset.prod_add, Finset.mul_sum, Complex.re_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h3 : ((∏ i, trig L n S i (X i) : ℝ) : ℂ) =
      (∏ i ∈ S, (Real.cos ⟪freq L (n i), X i⟫ : ℂ)) *
        ∏ i ∈ Finset.univ \ S, (Real.sin ⟪freq L (n i), X i⟫ : ℂ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    push_cast
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [trig, hi]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp [trig, (Finset.mem_sdiff.1 hi).2]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h4 : (1 - Complex.I) * ((∏ i ∈ S, (Real.cos ⟪freq L (n i), X i⟫ : ℂ)) *
      ((∏ i ∈ Finset.univ \ S, (Real.sin ⟪freq L (n i), X i⟫ : ℂ)) *
        Complex.I ^ (Finset.univ \ S).card)) =
      ((∏ i, trig L n S i (X i) : ℝ) : ℂ) *
        ((1 - Complex.I) * Complex.I ^ (Finset.univ \ S).card) := by
    rw [h3]
    ring
  rw [h4, Complex.re_ofReal_mul, mul_comm]
  rfl

/-- Finite combinations of waves are finite sums of products. -/
theorem isProductSum_waves [DecidableEq ι] [Nonempty ι] (hL : L ≠ 0) (s : Finset (ι → Fin 2 → ℤ))
    (d : (ι → Fin 2 → ℤ) → ℝ) : IsProductSum L fun X => ∑ n ∈ s, d n * wave L n X := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let a : s × Finset ι → ℝ := fun q => d q.1 * (norming ι L * trigCoeff q.2)
  have h := isProductSum_of_fintype (L := L) (S := s × Finset ι)
    (fun q i x => (if i = i₀ then a q else 1) * trig L q.1 q.2 i x) (fun q i => ?_) (fun q i x u => ?_)
  · convert h using 2 with X
    rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold wave
    rw [cos_add_sin_phase, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _)]
    ring
  · refine contDiff_const.mul ?_
    have hi : ContDiff ℝ ⊤ fun x : Plane => ⟪freq L ((q.1 : ι → Fin 2 → ℤ) i), x⟫ :=
      contDiff_const.inner ℝ contDiff_id
    unfold trig
    split_ifs
    · exact Real.contDiff_cos.comp hi
    · exact Real.contDiff_sin.comp hi
  · congr 1
    unfold trig
    rw [inner_add_right, inner_freq_period hL, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi]

end BoseGas2D.Gas.Galerkin
