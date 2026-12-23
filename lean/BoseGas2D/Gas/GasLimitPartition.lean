-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GasLimitGrid
import BoseGas2D.Gas.GasLimitDeriv

/-!
# The partition function as a sum over permutations and shifts
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Limit

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- The sum of the traces over all permutations and shifts, with the weight `wt` for the shifts. -/
def shiftSum (μ : Measure Ω) (P : Ω → Fin n → Plane)
    (Q : Equiv.Perm (Fin n) → Ω → Fin n → Plane) (L : ℝ) (wt : (Fin n → Fin 2 → ℤ) → ℝ)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ) : ℝ :=
  ∑ π, ∑' u, wt u * shiftTrace μ P (Q π) L K u

section General

variable {μ : Measure Ω} {P : Ω → Fin n → Plane}
  {Q : Equiv.Perm (Fin n) → Ω → Fin n → Plane} {D L t : ℝ}
  {K : (Fin n → Plane) → (Fin n → Plane) → ℝ} {wt : (Fin n → Fin 2 → ℤ) → ℝ}

theorem shiftSum_nonneg (hK : IsDominated t K) (hwt0 : ∀ u, 0 ≤ wt u) :
    0 ≤ shiftSum μ P Q L wt K :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun u => mul_nonneg (hwt0 u) (shiftTrace_nonneg hK u)

variable [IsFiniteMeasure μ]

theorem tendsto_shiftSum (hF : ∀ π, IsFrame μ P (Q π) D) (hL : 0 < L) (ht : 0 < t)
    (hwt : IsWeight wt) {Ks : ℕ → (Fin n → Plane) → (Fin n → Plane) → ℝ}
    (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => shiftSum μ P Q L wt (Ks k)) atTop (𝓝 (shiftSum μ P Q L wt K)) :=
  tendsto_finsetSum _ fun π _ => (hF π).tendsto_tsum hL ht hwt hK hlim

/-- The traces over all permutations and shifts in `[0,∞]`. -/
theorem sum_tsum_lintegral (hF : ∀ π, IsFrame μ P (Q π) D) (hK : IsDominated t K) (hL : 0 < L)
    (ht : 0 < t) (hwt : IsWeight wt) (hwt0 : ∀ u, 0 ≤ wt u) :
    ∑ π, ∑' u : Fin n → Fin 2 → ℤ, (∫⁻ ω, ENNReal.ofReal
        (K (P ω) (fun i => Q π ω i + period L (u i))) ∂μ) * ENNReal.ofReal (wt u) =
      ENNReal.ofReal (shiftSum μ P Q L wt K) := by
  rw [shiftSum, ENNReal.ofReal_sum_of_nonneg fun π _ =>
      tsum_nonneg fun u => mul_nonneg (hwt0 u) (shiftTrace_nonneg hK u)]
  exact Finset.sum_congr rfl fun π _ => (hF π).tsum_lintegral hK hL ht hwt hwt0

end General

theorem inv_factorial_mul_ofReal (n : ℕ) (s : ℝ) :
    ((n ! : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal s = ENNReal.ofReal (((n ! : ℕ) : ℝ)⁻¹ * s) := by
  have hfac : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast n.factorial_pos
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hfac.le), ENNReal.ofReal_inv_of_pos hfac,
    ENNReal.ofReal_natCast]

variable {v : ℝ → ℝ≥0∞} {L t : ℝ}

/-- The sum over permutations and shifts for closed configurations. -/
def closedSum (L : ℝ) (n : ℕ) (wt : (Fin n → Fin 2 → ℤ) → ℝ)
    (K : (Fin n → Plane) → (Fin n → Plane) → ℝ) : ℝ :=
  ((n ! : ℕ) : ℝ)⁻¹ * shiftSum (cellVol L n) (fun X => X) (fun π X => X ∘ π) L wt K

/-- The sum over permutations and shifts for configurations with a free pair of end points. -/
def openSum (L : ℝ) (n : ℕ) (x y : Plane)
    (K : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ) : ℝ :=
  ((n ! : ℕ) : ℝ)⁻¹ * shiftSum (cellVol L n) (fun X => (Fin.cons x X : Fin (n + 1) → Plane))
    (fun π X => (Fin.cons y X : Fin (n + 1) → Plane) ∘ π) L (fun _ => 1) K

theorem closedSum_nonneg {n : ℕ} {wt : (Fin n → Fin 2 → ℤ) → ℝ}
    {K : (Fin n → Plane) → (Fin n → Plane) → ℝ} (hK : IsDominated t K) (hwt0 : ∀ u, 0 ≤ wt u) :
    0 ≤ closedSum L n wt K :=
  mul_nonneg (by positivity) (shiftSum_nonneg hK hwt0)

theorem openSum_nonneg {n : ℕ} {x y : Plane}
    {K : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ} (hK : IsDominated t K) :
    0 ≤ openSum L n x y K :=
  mul_nonneg (by positivity) (shiftSum_nonneg hK fun _ => zero_le_one)

theorem tendsto_closedSum {n : ℕ} (hL : 0 < L) (ht : 0 < t) {wt : (Fin n → Fin 2 → ℤ) → ℝ}
    (hwt : IsWeight wt) {Ks : ℕ → (Fin n → Plane) → (Fin n → Plane) → ℝ}
    {K : (Fin n → Plane) → (Fin n → Plane) → ℝ} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => closedSum L n wt (Ks k)) atTop (𝓝 (closedSum L n wt K)) := by
  have := isFiniteMeasure_cellVol hL n
  exact (tendsto_shiftSum (isFrame_closed hL n) hL ht hwt hK hlim).const_mul _

theorem tendsto_openSum {n : ℕ} (hL : 0 < L) (ht : 0 < t) (x y : Plane)
    {Ks : ℕ → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ}
    {K : (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ} (hK : ∀ k, IsDominated t (Ks k))
    (hlim : ∀ X Y, Tendsto (fun k => Ks k X Y) atTop (𝓝 (K X Y))) :
    Tendsto (fun k => openSum L n x y (Ks k)) atTop (𝓝 (openSum L n x y K)) := by
  have := isFiniteMeasure_cellVol hL n
  exact (tendsto_shiftSum (isFrame_open hL n x y) hL ht isWeight_one hK hlim).const_mul _

theorem phase_closed (hL : 0 < L) (θ : ℝ) (π : Equiv.Perm (Fin n)) (X : Fin n → Plane)
    (u : Fin n → Fin 2 → ℤ) :
    (θ * ∑ i, (X i - ((X ∘ π) i + period L (u i))) 0 / L : ℝ) = -(θ * ∑ i, (u i 0 : ℝ)) := by
  have hterm : ∀ i, (X i - ((X ∘ π) i + period L (u i))) 0 / L =
      X i 0 / L - X (π i) 0 / L - (u i 0 : ℝ) := fun i => by
    simp only [period, Function.comp_apply, PiLp.sub_apply, PiLp.add_apply]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp π fun i => X i 0 / L]
  ring

theorem partitionFunction_eq (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (θ : ℝ) : partitionFunction v L T n θ =
      (((n ! : ℕ) : ℝ)⁻¹ : ℝ) * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
          (shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L
            (planeKernel v L (1 / T)) u : ℂ) := by
  have := isFiniteMeasure_cellVol hL n
  unfold partitionFunction
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have h := (isFrame_closed hL n π).integral_gibbsKernel hv hL (one_div_pos.2 hT) θ
    (ψ := fun u => -(θ * ∑ i, (u i 0 : ℝ))) fun X u => phase_closed hL θ π X u
  push_cast at h
  exact h

theorem re_partitionFunction (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (θ : ℝ) : (partitionFunction v L T n θ).re =
      ((n ! : ℕ) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L (planeKernel v L (1 / T)) u *
          Real.cos (θ * ∑ i, (u i 0 : ℝ)) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated_planeKernel (ι := Fin n) hv L ht
  rw [partitionFunction_eq hv hL hT, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hs : Summable fun u : Fin n → Fin 2 → ℤ =>
      Complex.exp (Complex.I * (-(θ * ∑ i, (u i 0 : ℝ)) : ℝ)) *
        (shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L
          (planeKernel v L (1 / T)) u : ℂ) := by
    refine Summable.of_norm (((isFrame_closed hL n π).summable_shiftTrace hK hL ht).congr
      fun u => ?_)
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (shiftTrace_nonneg hK u)]
  rw [Complex.re_tsum hs]
  refine tsum_congr fun u => ?_
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    mul_comm]

theorem partitionFunction_zero (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    partitionFunction v L T n 0 =
      (closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) : ℂ) := by
  rw [partitionFunction_eq hv hL hT, closedSum, shiftSum, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun u => by simp

/-- The numerator of the one-particle density matrix. -/
theorem densityMatrix_eq (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (x y : Plane) : densityMatrix v L T n x y =
      ((openSum L n x y (planeKernel v L (1 / T)) /
        closedSum L (n + 1) (fun _ => 1) (planeKernel v L (1 / T)) : ℝ) : ℂ) := by
  have := isFiniteMeasure_cellVol hL n
  have hfac : (n + 1 : ℂ) * (((n + 1)! : ℕ) : ℂ)⁻¹ = ((((n ! : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    have h1 : ((n ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hsum : ∀ π : Equiv.Perm (Fin (n + 1)),
      ∫ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
        gibbsKernel v L (1 / T) 0 (Fin.cons x X : Fin (n + 1) → Plane)
          ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) =
      ((∑' u, (1 : ℝ) * shiftTrace (cellVol L n) (fun X => (Fin.cons x X : Fin (n + 1) → Plane))
        (fun X => (Fin.cons y X : Fin (n + 1) → Plane) ∘ π) L (planeKernel v L (1 / T)) u : ℝ) :
          ℂ) := fun π => by
    have h := (isFrame_open hL n x y π).integral_gibbsKernel hv hL (one_div_pos.2 hT) 0
      (ψ := fun _ => 0) fun X u => zero_mul _
    refine h.trans ?_
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun u => by simp
  unfold densityMatrix
  rw [partitionFunction_zero hv hL hT, hfac, Finset.sum_congr rfl fun π _ => hsum π,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  rfl

/-- The superfluid fraction is the second moment of the winding. -/
theorem superfluidFraction_eq (hv : Measurable v) (hL : 0 < L) {T : ℝ} (hT : 0 < T) (n : ℕ)
    (hpos : 0 < closedSum L n (fun _ => 1) (planeKernel v L (1 / T))) :
    superfluidFraction v L T n = L ^ 2 * T / (2 * n) *
      (closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel v L (1 / T)) /
        closedSum L n (fun _ => 1) (planeKernel v L (1 / T))) := by
  have := isFiniteMeasure_cellVol hL n
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hK := isDominated_planeKernel (ι := Fin n) hv L ht
  have hc := fun (π : Equiv.Perm (Fin n)) => shiftTrace_nonneg (μ := cellVol L n)
    (P := fun X => X) (Q := fun X => X ∘ π) (L := L) hK
  have hs := fun (π : Equiv.Perm (Fin n)) => (isFrame_closed hL n π).summable_moments hK hL ht
  have hG0 : (partitionFunction v L T n 0).re =
      closedSum L n (fun _ => 1) (planeKernel v L (1 / T)) := by
    rw [partitionFunction_zero hv hL hT, Complex.ofReal_re]
  have h1 : ∀ θ, HasDerivAt (fun θ => (partitionFunction v L T n θ).re) _ θ := fun θ => by
    simp_rw [re_partitionFunction hv hL hT]
    exact (HasDerivAt.fun_sum fun π _ => hasDerivAt_cosSeries (hc π) (hs π) θ).const_mul _
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun (π : Equiv.Perm (Fin n)) _ =>
    hasDerivAt_sinSeries (hc π) (hs π) 0).const_mul ((n ! : ℕ) : ℝ)⁻¹
  have h := iteratedDeriv_two_log (T := T) h1 h2 (by simp) (by rw [hG0]; exact hpos)
  unfold superfluidFraction
  rw [h, hG0]
  have hsecond : ((n ! : ℕ) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
      -(shiftTrace (cellVol L n) (fun X => X) (fun X => X ∘ π) L (planeKernel v L (1 / T)) u *
        (∑ i, (u i 0 : ℝ)) ^ 2 * Real.cos (0 * ∑ i, (u i 0 : ℝ))) =
      -closedSum L n (fun u => (∑ i, (u i 0 : ℝ)) ^ 2) (planeKernel v L (1 / T)) := by
    rw [closedSum, shiftSum, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← tsum_neg]
    exact tsum_congr fun u => by rw [zero_mul, Real.cos_zero]; ring
  rw [hsecond]
  ring

end BoseGas2D.Gas.Limit
