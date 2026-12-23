-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GasLimitSums
public import BoseGas2D.Gas.GasLimitKernels

/-!
# Traces of dominated kernels with shifted end points

For two maps `P`, `Q` from a finite measure space to bounded configurations, and a kernel `K`
between zero and the free kernel, we look at the integrals of `K(P, Q + L u)` for all shifts `u`. They are
summable over `u`, also with quadratic weights, and they converge when the kernels converge.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Limit

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The integral of the kernel `K` between `P` and the shift of `Q` by `L u`. -/
def shiftTrace (μ : Measure Ω) (P Q : Ω → Fin n → Plane) (L : ℝ)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ) (u : Fin n → Fin 2 → ℤ) : ℝ :=
  ∫ ω, K (P ω) (fun i => Q ω i + period L (u i)) ∂μ

/-- Measurable maps to configurations at distance at most `D`. -/
structure IsFrame (μ : Measure Ω) (P Q : Ω → Fin n → Plane) (D : ℝ) : Prop where
  left : Measurable P
  right : Measurable Q
  dist_le : ∀ᵐ ω ∂μ, ∀ i, ‖Q ω i - P ω i‖ ≤ D

variable {μ : Measure Ω} [IsFiniteMeasure μ] {P Q : Ω → Fin n → Plane} {D L t : ℝ}
  {K : (Fin n → Plane) → (Fin n → Plane) → ℝ}

omit [IsFiniteMeasure μ] in
theorem IsFrame.measurable_kernel (hF : IsFrame μ P Q D) (hK : IsDominated t K) (L : ℝ)
    (u : Fin n → Fin 2 → ℤ) :
    Measurable fun ω => K (P ω) (fun i => Q ω i + period L (u i)) := by
  have hpair : Measurable fun ω => (P ω, fun i => Q ω i + period L (u i)) :=
    hF.left.prodMk (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply i).comp hF.right).add_const _)
  exact hK.measurable.comp hpair

omit [IsFiniteMeasure μ] in
theorem IsFrame.kernel_le (hF : IsFrame μ P Q D) (hK : IsDominated t K) (ht : 0 < t) (L : ℝ)
    (u : Fin n → Fin 2 → ℤ) :
    ∀ᵐ ω ∂μ, ‖K (P ω) (fun i => Q ω i + period L (u i))‖ ≤ shiftBound L t D u := by
  filter_upwards [hF.dist_le] with ω hω
  rw [Real.norm_of_nonneg (hK.nonneg _ _)]
  exact (hK.le _ _).trans (freeKernel_le_shiftBound ht L hω u)

theorem IsFrame.integrable_kernel (hF : IsFrame μ P Q D) (hK : IsDominated t K) (ht : 0 < t)
    (L : ℝ) (u : Fin n → Fin 2 → ℤ) :
    Integrable (fun ω => K (P ω) (fun i => Q ω i + period L (u i))) μ :=
  Integrable.of_bound (hF.measurable_kernel hK L u).aestronglyMeasurable _ (hF.kernel_le hK ht L u)

omit [IsFiniteMeasure μ] in
theorem shiftTrace_nonneg (hK : IsDominated t K) (u : Fin n → Fin 2 → ℤ) :
    0 ≤ shiftTrace μ P Q L K u :=
  integral_nonneg fun _ => hK.nonneg _ _

theorem IsFrame.shiftTrace_le (hF : IsFrame μ P Q D) (hK : IsDominated t K) (ht : 0 < t) (L : ℝ)
    (u : Fin n → Fin 2 → ℤ) :
    shiftTrace μ P Q L K u ≤ shiftBound L t D u * μ.real univ := by
  have h := norm_integral_le_of_norm_le_const (hF.kernel_le hK ht L u)
  exact (le_abs_self _).trans h

/-- The weights of the shifts that occur. -/
def IsWeight (φ : (Fin n → Fin 2 → ℤ) → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |φ u| ≤ C * windFactor u

theorem isWeight_one : IsWeight fun _ : Fin n → Fin 2 → ℤ => (1 : ℝ) :=
  ⟨1, zero_le_one, fun u => by simpa using one_le_windFactor u⟩

theorem isWeight_sq : IsWeight fun u : Fin n → Fin 2 → ℤ => (∑ i, (u i 0 : ℝ)) ^ 2 :=
  ⟨n, Nat.cast_nonneg n, fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]; exact sq_sum_le_windFactor u⟩

theorem IsFrame.norm_weight_mul_le (hF : IsFrame μ P Q D) (hK : IsDominated t K) (ht : 0 < t)
    {φ : (Fin n → Fin 2 → ℤ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hφ : ∀ u, |φ u| ≤ C * windFactor u)
    (u : Fin n → Fin 2 → ℤ) :
    ‖φ u * shiftTrace μ P Q L K u‖ ≤
      C * μ.real univ * (windFactor u * shiftBound L t D u) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (shiftTrace_nonneg hK u)]
  calc |φ u| * shiftTrace μ P Q L K u
      ≤ C * windFactor u * (shiftBound L t D u * μ.real univ) :=
        mul_le_mul (hφ u) (hF.shiftTrace_le hK ht L u) (shiftTrace_nonneg hK u)
          (mul_nonneg hC (windFactor_nonneg u))
    _ = _ := by ring

theorem IsFrame.summable_weight (hF : IsFrame μ P Q D) (hK : IsDominated t K) (hL : 0 < L)
    (ht : 0 < t) {φ : (Fin n → Fin 2 → ℤ) → ℝ} (hφ : IsWeight φ) :
    Summable fun u => φ u * shiftTrace μ P Q L K u := by
  obtain ⟨C, hC, hle⟩ := hφ
  exact Summable.of_norm_bounded
    ((summable_windFactor_mul_shiftBound hL ht D n).mul_left (C * μ.real univ))
    (hF.norm_weight_mul_le hK ht hC hle)

theorem IsFrame.summable_shiftTrace (hF : IsFrame μ P Q D) (hK : IsDominated t K) (hL : 0 < L)
    (ht : 0 < t) : Summable (shiftTrace μ P Q L K) := by
  simpa using hF.summable_weight hK hL ht isWeight_one

theorem IsFrame.summable_moments (hF : IsFrame μ P Q D) (hK : IsDominated t K) (hL : 0 < L)
    (ht : 0 < t) :
    Summable fun u => shiftTrace μ P Q L K u * (1 + (∑ i, (u i 0 : ℝ)) ^ 2) := by
  refine ((hF.summable_weight hK hL ht isWeight_one).add
    (hF.summable_weight hK hL ht isWeight_sq)).congr fun u => ?_
  ring

/-- Dominated convergence for the sums over all shifts. -/
theorem IsFrame.tendsto_tsum (hF : IsFrame μ P Q D) (hL : 0 < L) (ht : 0 < t)
    {φ : (Fin n → Fin 2 → ℤ) → ℝ} (hφ : IsWeight φ)
    {Ks : ℕ → (Fin n → Plane) → (Fin n → Plane) → ℝ} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => ∑' u, φ u * shiftTrace μ P Q L (Ks k) u) atTop
      (𝓝 (∑' u, φ u * shiftTrace μ P Q L K u)) := by
  obtain ⟨C, hC, hle⟩ := hφ
  refine tendsto_tsum_of_dominated_convergence
    ((summable_windFactor_mul_shiftBound hL ht D n).mul_left (C * μ.real univ)) (fun u => ?_)
    (Eventually.of_forall fun k => hF.norm_weight_mul_le (hK k) ht hC hle)
  refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
    (fun _ => shiftBound L t D u) (fun k => (hF.measurable_kernel (hK k) L u).aestronglyMeasurable)
    (integrable_const _) (fun k => hF.kernel_le (hK k) ht L u)
    (Eventually.of_forall fun ω => hlim _ _))

/-- The traces over all shifts in `[0,∞]`. -/
theorem IsFrame.tsum_lintegral (hF : IsFrame μ P Q D) (hK : IsDominated t K) (hL : 0 < L)
    (ht : 0 < t) {φ : (Fin n → Fin 2 → ℤ) → ℝ} (hφ : IsWeight φ) (hφ0 : ∀ u, 0 ≤ φ u) :
    ∑' u : Fin n → Fin 2 → ℤ, (∫⁻ ω, ENNReal.ofReal
        (K (P ω) (fun i => Q ω i + period L (u i))) ∂μ) * ENNReal.ofReal (φ u) =
      ENNReal.ofReal (∑' u, φ u * shiftTrace μ P Q L K u) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun u => mul_nonneg (hφ0 u) (shiftTrace_nonneg hK u))
    (hF.summable_weight hK hL ht hφ)]
  refine tsum_congr fun u => ?_
  rw [ENNReal.ofReal_mul (hφ0 u), mul_comm, shiftTrace,
    ofReal_integral_eq_lintegral_ofReal (hF.integrable_kernel hK ht L u)
      (Eventually.of_forall fun ω => hK.nonneg _ _)]

/-- The integral of the kernel of the torus is a sum over the shifts. -/
theorem IsFrame.integral_gibbsKernel (hF : IsFrame μ P Q D) {v : ℝ → ℝ≥0∞} (hv : Measurable v)
    (hL : 0 < L) (ht : 0 < t) (θ : ℝ) {ψ : (Fin n → Fin 2 → ℤ) → ℝ}
    (hψ : ∀ ω u, (θ * ∑ i, (P ω i - (Q ω i + period L (u i))) 0 / L : ℝ) = ψ u) :
    ∫ ω, gibbsKernel v L t θ (P ω) (Q ω) ∂μ =
      ∑' u, Complex.exp (Complex.I * (ψ u : ℝ)) *
        (shiftTrace μ P Q L (planeKernel v L t) u : ℂ) := by
  have hK : IsDominated t (planeKernel (ι := Fin n) v L t) := isDominated_planeKernel hv L ht
  have hnorm : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  unfold gibbsKernel
  simp_rw [hψ]
  rw [← integral_tsum_of_summable_integral_norm]
  · refine tsum_congr fun u => ?_
    rw [integral_const_mul, shiftTrace, integral_complex_ofReal]
  · exact fun u => (hF.integrable_kernel hK ht L u).ofReal.const_mul _
  · refine (hF.summable_shiftTrace hK hL ht).congr fun u => ?_
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [norm_mul, hnorm, one_mul, Complex.norm_real]
    exact (Real.norm_of_nonneg (hK.nonneg _ _)).symm

end BoseGas2D.Gas.Limit
