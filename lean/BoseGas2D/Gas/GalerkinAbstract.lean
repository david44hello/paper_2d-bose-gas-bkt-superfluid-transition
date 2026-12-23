-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# The Galerkin approximation in a Hilbert space

Let `w_k` solve `w' = -(A + V) w` in the weak sense, where `V` is bounded and `A ≥ 0` is given on an
increasing sequence of finite-dimensional spaces `W_N` that approximate the vectors `w_k(s)`. If the
sums `∑ exp(-2τ q(φ))` over orthonormal families in the spaces `W_N` are at most `C`, then
`∑_k ‖w_k(τ)‖² ≤ C` for initial vectors with the Bessel bound one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoseGas2D.Gas.Galerkin

/-! ### Two facts on real functions -/

/-- The solution of the linear equation `x' = -(E x + ρ)`. -/
theorem linear_ode {x ρ : ℝ → ℝ} {E τ : ℝ} (hτ : 0 ≤ τ) (hx : ContinuousOn x (Icc 0 τ))
    (hρ : Continuous ρ) (hd : ∀ s ∈ Ioo 0 τ, HasDerivAt x (-(E * x s + ρ s)) s) :
    x τ - Real.exp (-τ * E) * x 0 = -∫ s in (0 : ℝ)..τ, Real.exp (-(τ - s) * E) * ρ s := by
  have hy : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun s => Real.exp (-(τ - s) * E) * x s)
      (-(Real.exp (-(τ - s) * E) * ρ s)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => -(τ - s) * E) E s := by
      have := (((hasDerivAt_id s).const_sub τ).neg).mul_const E
      simpa using this
    refine (h1.exp.mul (hd s hs)).congr_deriv ?_
    ring
  have hc : ContinuousOn (fun s => Real.exp (-(τ - s) * E) * x s) (Icc 0 τ) :=
    ContinuousOn.mul (by fun_prop) hx
  have hi : IntervalIntegrable (fun s => -(Real.exp (-(τ - s) * E) * ρ s)) volume 0 τ := by
    apply Continuous.intervalIntegrable
    fun_prop
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hc hy hi
  rw [intervalIntegral.integral_neg] at this
  rw [this]
  simp

/-- The Cauchy-Schwarz inequality for an integral over an interval. -/
theorem sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) {τ : ℝ} (hτ : 0 < τ) :
    (∫ s in (0 : ℝ)..τ, g s) ^ 2 ≤ τ * ∫ s in (0 : ℝ)..τ, g s ^ 2 := by
  set I := ∫ s in (0 : ℝ)..τ, g s
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..τ, (τ * g s - I) ^ 2 :=
    intervalIntegral.integral_nonneg hτ.le fun s _ => sq_nonneg _
  have h1 : ∫ s in (0 : ℝ)..τ, (τ * g s - I) ^ 2 =
      τ ^ 2 * (∫ s in (0 : ℝ)..τ, g s ^ 2) - 2 * τ * I * I + τ * I ^ 2 := by
    have : ∀ s, (τ * g s - I) ^ 2 = τ ^ 2 * g s ^ 2 - 2 * τ * I * g s + I ^ 2 := fun s => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    · simp [I]
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [h1] at h0
  have h2 : 0 ≤ τ * (τ * (∫ s in (0 : ℝ)..τ, g s ^ 2) - I ^ 2) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h2 hτ]

theorem sq_le_add {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    x ^ 2 ≤ (1 + δ) * y ^ 2 + (1 + δ⁻¹) * (x - y) ^ 2 := by
  have h : (1 + δ) * y ^ 2 + (1 + δ⁻¹) * (x - y) ^ 2 - x ^ 2 = δ⁻¹ * (δ * y - (x - y)) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ δ⁻¹ * (δ * y - (x - y)) ^ 2 := by positivity
  linarith

/-! ### One finite-dimensional space -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem inner_starProjection_of_mem (W : Submodule ℝ H) [FiniteDimensional ℝ W] (x : H) {y : H}
    (hy : y ∈ W) : ⟪W.starProjection x, y⟫ = ⟪x, y⟫ := by
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy]

/-- The compression of `A + V` to `W`. -/
noncomputable def compress (W : Submodule ℝ H) [FiniteDimensional ℝ W] (A : H →ₗ[ℝ] H)
    (V : H →L[ℝ] H) : W →ₗ[ℝ] W :=
  (W.orthogonalProjectionOnto : H →ₗ[ℝ] W) ∘ₗ (A + (V : H →ₗ[ℝ] H)) ∘ₗ W.subtype

theorem coe_compress (W : Submodule ℝ H) [FiniteDimensional ℝ W] (A : H →ₗ[ℝ] H)
    (V : H →L[ℝ] H) (x : W) : (compress W A V x : H) = W.starProjection (A x + V x) := rfl

theorem inner_compress (W : Submodule ℝ H) [FiniteDimensional ℝ W] (A : H →ₗ[ℝ] H)
    (V : H →L[ℝ] H) (x y : W) : ⟪compress W A V x, y⟫ = ⟪A x + V x, (y : H)⟫ := by
  rw [Submodule.coe_inner, coe_compress, inner_starProjection_of_mem W _ y.2]

theorem isSymmetric_compress {W : Submodule ℝ H} [FiniteDimensional ℝ W] {A : H →ₗ[ℝ] H}
    {V : H →L[ℝ] H} (hA : ∀ x ∈ W, ∀ y ∈ W, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) : (compress W A V).IsSymmetric := by
  intro x y
  rw [inner_compress, real_inner_comm (compress W A V y) x, inner_compress, inner_add_left,
    inner_add_left, hA x x.2 y y.2, hV, real_inner_comm (x : H) (A y),
    real_inner_comm (x : H) (V y)]

/-- An orthonormal family of eigenvectors of the compression that spans `W`. -/
theorem exists_eigen_family {W : Submodule ℝ H} [FiniteDimensional ℝ W] {A : H →ₗ[ℝ] H}
    {V : H →L[ℝ] H} (hA : ∀ x ∈ W, ∀ y ∈ W, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) :
    ∃ (r : ℕ) (φ : Fin r → H) (E : Fin r → ℝ), (∀ a, φ a ∈ W) ∧ Orthonormal ℝ φ ∧
      (∀ a, W.starProjection (A (φ a) + V (φ a)) = E a • φ a) ∧
      ∀ x : H, ∑ a, ⟪x, φ a⟫ ^ 2 = ‖W.starProjection x‖ ^ 2 := by
  have hS := isSymmetric_compress hA hV
  refine ⟨Module.finrank ℝ W, fun a => (hS.eigenvectorBasis rfl a : H), hS.eigenvalues rfl,
    fun a => (hS.eigenvectorBasis rfl a).2, ?_, fun a => ?_, fun x => ?_⟩
  · exact (hS.eigenvectorBasis rfl).orthonormal.comp_linearIsometry W.subtypeₗᵢ
  · have := congrArg (Subtype.val) (hS.apply_eigenvectorBasis rfl a)
    rw [coe_compress] at this
    simpa using this
  · have h := (hS.eigenvectorBasis rfl).sum_sq_norm_inner_left (W.orthogonalProjectionOnto x)
    simp only [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
      Real.norm_eq_abs, sq_abs] at h
    rw [show ‖W.starProjection x‖ = ‖W.orthogonalProjectionOnto x‖ from rfl, ← h]
    exact Finset.sum_congr rfl fun a _ => by
      rw [inner_starProjection_of_mem W x (hS.eigenvectorBasis rfl a).2]

/-- Bessel's inequality for a finite orthonormal family. -/
theorem sum_sq_inner_le {r : ℕ} {φ : Fin r → H} (hφ : Orthonormal ℝ φ) (x : H) :
    ∑ a, ⟪x, φ a⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := hφ.sum_inner_products_le x (s := Finset.univ)
  simpa [real_inner_comm] using h

variable {κ : Type*} [Fintype κ]

theorem exp_mul_sq_le {E B τ s ρ : ℝ} (hB0 : 0 ≤ B) (hE : -B ≤ E) (h0 : 0 ≤ s) (h1 : s ≤ τ) :
    (Real.exp (-(τ - s) * E) * ρ) ^ 2 ≤ Real.exp (2 * B * τ) * ρ ^ 2 := by
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ E + B), mul_nonneg h0 hB0]

/-- The estimate for one finite-dimensional space. -/
theorem galerkin_step {W : Submodule ℝ H} [FiniteDimensional ℝ W] {A : H →ₗ[ℝ] H} {V : H →L[ℝ] H}
    (hAW : ∀ x ∈ W, A x ∈ W) (hA : ∀ x ∈ W, ∀ y ∈ W, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hA0 : ∀ x ∈ W, 0 ≤ ⟪A x, x⟫) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {B : ℝ} (hB0 : 0 ≤ B)
    (hVB : ∀ x, ‖V x‖ ≤ B * ‖x‖) {w : κ → ℝ → H} (hw : ∀ k, Continuous (w k)) {τ : ℝ} (hτ : 0 < τ)
    (hode : ∀ k, ∀ x ∈ W, ∀ s ∈ Ioo 0 τ,
      HasDerivAt (fun s => ⟪w k s, x⟫) (-⟪w k s, A x + V x⟫) s)
    (hbes : ∀ x ∈ W, ∑ k, ⟪w k 0, x⟫ ^ 2 ≤ ‖x‖ ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (φ : Fin r → H), (∀ a, φ a ∈ W) ∧ Orthonormal ℝ φ ∧
      ∑ k, ‖W.starProjection (w k τ)‖ ^ 2 ≤
        (1 + δ) * ∑ a, Real.exp (-(2 * τ) * (⟪A (φ a), φ a⟫ + ⟪V (φ a), φ a⟫)) +
        (1 + δ⁻¹) * ∑ k, τ * (Real.exp (2 * B * τ) * B ^ 2 *
          ∫ s in (0 : ℝ)..τ, ‖w k s - W.starProjection (w k s)‖ ^ 2) := by
  obtain ⟨r, φ, E, hφW, hφ, hE, hpars⟩ := exists_eigen_family hA hV
  refine ⟨r, φ, hφW, hφ, ?_⟩
  have hEq : ∀ a, E a = ⟪A (φ a), φ a⟫ + ⟪V (φ a), φ a⟫ := by
    intro a
    rw [← inner_add_left, ← inner_starProjection_of_mem W _ (hφW a), hE, inner_smul_left,
      real_inner_self_eq_norm_sq, hφ.1 a]
    simp
  have hEB : ∀ a, -B ≤ E a := by
    intro a
    have h1 := hA0 _ (hφW a)
    have h2 := (abs_real_inner_le_norm (V (φ a)) (φ a)).trans
      (mul_le_mul_of_nonneg_right (hVB (φ a)) (norm_nonneg _))
    rw [hφ.1 a, mul_one, mul_one] at h2
    rw [hEq]
    linarith [(abs_le.1 h2).1]
  simp_rw [← hEq]
  -- the remainder
  let d : κ → ℝ → H := fun k s => w k s - W.starProjection (w k s)
  have hd : ∀ k, Continuous (d k) := fun k =>
    (hw k).sub (W.starProjection.continuous.comp (hw k))
  let ρ : κ → Fin r → ℝ → ℝ := fun k a s => ⟪V (d k s), φ a⟫
  have hρ : ∀ k a, Continuous (ρ k a) := fun k a =>
    (V.continuous.comp (hd k)).inner continuous_const
  have hsplit : ∀ k a s, ⟪w k s, A (φ a) + V (φ a)⟫ = E a * ⟪w k s, φ a⟫ + ρ k a s := by
    intro k a s
    have h1 : ⟪w k s, W.starProjection (A (φ a) + V (φ a))⟫ = E a * ⟪w k s, φ a⟫ := by
      rw [hE, inner_smul_right]
    have h2 : ⟪d k s, A (φ a)⟫ = 0 := W.starProjection_inner_eq_zero _ _ (hAW _ (hφW a))
    have h3 : ⟪d k s, A (φ a) + V (φ a)⟫ = ρ k a s := by
      rw [inner_add_right, h2, zero_add, ← hV]
    rw [← h1, ← h3, ← Submodule.inner_starProjection_left_eq_right, ← inner_add_left]
    simp [d]
  -- the solution of the equation
  have hsol : ∀ k a, ⟪w k τ, φ a⟫ - Real.exp (-τ * E a) * ⟪w k 0, φ a⟫ =
      -∫ s in (0 : ℝ)..τ, Real.exp (-(τ - s) * E a) * ρ k a s := fun k a =>
    linear_ode (x := fun s => ⟪w k s, φ a⟫) hτ.le
      ((hw k).inner continuous_const).continuousOn (hρ k a) fun s hs => by
        have := hode k (φ a) (hφW a) s hs
        rwa [hsplit] at this
  have hrem : ∀ k, ∑ a, (⟪w k τ, φ a⟫ - Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2 ≤
      τ * (Real.exp (2 * B * τ) * B ^ 2 * ∫ s in (0 : ℝ)..τ, ‖d k s‖ ^ 2) := by
    intro k
    have hc : ∀ a, Continuous fun s => (Real.exp (-(τ - s) * E a) * ρ k a s) ^ 2 := fun a => by
      have := hρ k a
      fun_prop
    calc _ = ∑ a, (∫ s in (0 : ℝ)..τ, Real.exp (-(τ - s) * E a) * ρ k a s) ^ 2 := by
          simp_rw [hsol, neg_sq]
      _ ≤ ∑ a, τ * ∫ s in (0 : ℝ)..τ, (Real.exp (-(τ - s) * E a) * ρ k a s) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => sq_integral_le ?_ hτ
          have := hρ k a
          fun_prop
      _ = τ * ∫ s in (0 : ℝ)..τ, ∑ a, (Real.exp (-(τ - s) * E a) * ρ k a s) ^ 2 := by
          rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum]
          exact fun a _ => (hc a).intervalIntegrable _ _
      _ ≤ τ * ∫ s in (0 : ℝ)..τ, Real.exp (2 * B * τ) * B ^ 2 * ‖d k s‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.le
            ((continuous_finsetSum _ fun a _ => hc a).intervalIntegrable _ _) ?_ ?_) hτ.le
          · exact (((hd k).norm.pow 2).const_mul _).intervalIntegrable _ _
          · intro s hs
            calc _ ≤ ∑ a, Real.exp (2 * B * τ) * ρ k a s ^ 2 :=
                  Finset.sum_le_sum fun a _ => exp_mul_sq_le hB0 (hEB a) hs.1 hs.2
              _ = Real.exp (2 * B * τ) * ∑ a, ρ k a s ^ 2 := by rw [Finset.mul_sum]
              _ ≤ Real.exp (2 * B * τ) * ‖V (d k s)‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left (sum_sq_inner_le hφ _) (Real.exp_pos _).le
              _ ≤ Real.exp (2 * B * τ) * (B * ‖d k s‖) ^ 2 := by
                  gcongr
                  exact hVB _
              _ = _ := by ring
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hmain : ∑ k, ∑ a, (Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2 ≤
      ∑ a, Real.exp (-(2 * τ) * E a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := hbes (φ a) (hφW a)
    rw [hφ.1 a, one_pow] at h1
    calc _ = Real.exp (-(2 * τ) * E a) * ∑ k, ⟪w k 0, φ a⟫ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le h1
  calc _ = ∑ k, ∑ a, ⟪w k τ, φ a⟫ ^ 2 := by simp_rw [hpars]
    _ ≤ ∑ k, ∑ a, ((1 + δ) * (Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2 + (1 + δ⁻¹) *
          (⟪w k τ, φ a⟫ - Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun a _ => sq_le_add hδ _ _
    _ = (1 + δ) * ∑ k, ∑ a, (Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2 + (1 + δ⁻¹) *
          ∑ k, ∑ a, (⟪w k τ, φ a⟫ - Real.exp (-τ * E a) * ⟪w k 0, φ a⟫) ^ 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have := inv_pos.2 hδ
        gcongr with k
        exact hrem k

/-! ### The limit -/

/-- **The Galerkin approximation.** -/
theorem sum_norm_sq_le {W : ℕ → Submodule ℝ H} [∀ N, FiniteDimensional ℝ (W N)]
    {A : ℕ → H →ₗ[ℝ] H} {V : H →L[ℝ] H} (hAW : ∀ N, ∀ x ∈ W N, A N x ∈ W N)
    (hA : ∀ N, ∀ x ∈ W N, ∀ y ∈ W N, ⟪A N x, y⟫ = ⟪x, A N y⟫)
    (hA0 : ∀ N, ∀ x ∈ W N, 0 ≤ ⟪A N x, x⟫) (hV : ∀ x y, ⟪V x, y⟫ = ⟪x, V y⟫) {B : ℝ} (hB0 : 0 ≤ B)
    (hVB : ∀ x, ‖V x‖ ≤ B * ‖x‖) {w : κ → ℝ → H} (hw : ∀ k, Continuous (w k)) {τ : ℝ} (hτ : 0 < τ)
    (hode : ∀ k N, ∀ x ∈ W N, ∀ s ∈ Ioo 0 τ,
      HasDerivAt (fun s => ⟪w k s, x⟫) (-⟪w k s, A N x + V x⟫) s)
    (hbes : ∀ N, ∀ x ∈ W N, ∑ k, ⟪w k 0, x⟫ ^ 2 ≤ ‖x‖ ^ 2)
    (happ : ∀ k s, Tendsto (fun N => (W N).starProjection (w k s)) atTop (𝓝 (w k s))) {C : ℝ}
    (hC : ∀ N (r : ℕ) (φ : Fin r → H), (∀ a, φ a ∈ W N) → Orthonormal ℝ φ →
      ∑ a, Real.exp (-(2 * τ) * (⟪A N (φ a), φ a⟫ + ⟪V (φ a), φ a⟫)) ≤ C) :
    ∑ k, ‖w k τ‖ ^ 2 ≤ C := by
  have hrem : ∀ k, Tendsto (fun N => ∫ s in (0 : ℝ)..τ,
      ‖w k s - (W N).starProjection (w k s)‖ ^ 2) atTop (𝓝 0) := by
    intro k
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := τ) (l := atTop) (f := fun _ => (0 : ℝ))
      (F := fun N s => ‖w k s - (W N).starProjection (w k s)‖ ^ 2) (fun s => (2 * ‖w k s‖) ^ 2)
      (Eventually.of_forall fun N => ?_) (Eventually.of_forall fun N => ?_) ?_ ?_
    · simpa using h
    · exact (((hw k).sub ((W N).starProjection.continuous.comp (hw k))).norm.pow
        2).aestronglyMeasurable
    · refine ae_of_all _ fun s _ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      have h1 := norm_sub_le (w k s) ((W N).starProjection (w k s))
      have h2 := (W N).norm_starProjection_apply_le (w k s)
      linarith
    · exact ((((hw k).norm).const_mul 2).pow 2).intervalIntegrable _ _
    · refine ae_of_all _ fun s _ => ?_
      have h1 := ((tendsto_const_nhds (x := w k s)).sub (happ k s)).norm.pow 2
      simpa using h1
  have hδ : ∀ δ : ℝ, 0 < δ → ∑ k, ‖w k τ‖ ^ 2 ≤ (1 + δ) * C := by
    intro δ hδ
    have hl : Tendsto (fun N => ∑ k, ‖(W N).starProjection (w k τ)‖ ^ 2) atTop
        (𝓝 (∑ k, ‖w k τ‖ ^ 2)) := tendsto_finsetSum _ fun k _ => ((happ k τ).norm.pow 2)
    have hr : Tendsto (fun N => (1 + δ) * C + (1 + δ⁻¹) * ∑ k, τ * (Real.exp (2 * B * τ) * B ^ 2 *
          ∫ s in (0 : ℝ)..τ, ‖w k s - (W N).starProjection (w k s)‖ ^ 2)) atTop
        (𝓝 ((1 + δ) * C + (1 + δ⁻¹) * ∑ _k : κ, τ * (Real.exp (2 * B * τ) * B ^ 2 * 0))) :=
      tendsto_const_nhds.add ((tendsto_finsetSum _ fun k _ =>
        ((hrem k).const_mul _).const_mul _).const_mul _)
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at hr
    refine le_of_tendsto_of_tendsto' hl hr fun N => ?_
    obtain ⟨r, φ, hφW, hφ, hle⟩ := galerkin_step (hAW N) (hA N) (hA0 N) hV hB0 hVB hw hτ
      (fun k => hode k N) (hbes N) hδ
    refine hle.trans ?_
    have h1 : 0 < 1 + δ := by linarith
    have := mul_le_mul_of_nonneg_left (hC N r φ hφW hφ) h1.le
    linarith
  have hlim : Tendsto (fun δ : ℝ => (1 + δ) * C) (𝓝[>] 0) (𝓝 ((1 + 0) * C)) :=
    (((tendsto_const_nhds.add tendsto_id).mul_const C).mono_left nhdsWithin_le_nhds)
  rw [add_zero, one_mul] at hlim
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun δ h => hδ δ h)

end BoseGas2D.Gas.Galerkin
