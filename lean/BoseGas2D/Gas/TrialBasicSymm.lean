-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TrialBasicTensor

/-!
# Symmetrization

The sum of a function `F` over the permutations of the particles. If the permuted functions are equal
to `F` or have disjoint supports, then norm and energy of the sum are multiples of those of `F`.
-/

public section

open MeasureTheory Set Filter Topology

namespace BoseGas2D.Gas.TrialBasic

/-! ### Functions with product zero -/

theorem mul_eq_zero_of_hasDerivAt {φ ψ : ℝ → ℝ} {a b : ℝ} (hφ : HasDerivAt φ a 0)
    (hψ : HasDerivAt ψ b 0) (h : ∀ s, φ s * ψ s = 0) : a * b = 0 := by
  have key : ∀ {φ ψ : ℝ → ℝ} {a b : ℝ}, HasDerivAt φ a 0 → HasDerivAt ψ b 0 →
      (∀ s, φ s * ψ s = 0) → φ 0 ≠ 0 → b = 0 := by
    intro φ ψ a b hφ hψ h h0
    have h1 : ψ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [hφ.continuousAt.eventually_ne h0] with s hs
      exact (mul_eq_zero.1 (h s)).resolve_left hs
    exact hψ.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h1)
  by_cases h1 : φ 0 = 0
  · by_cases h2 : ψ 0 = 0
    · have h3 := (hasDerivAt_iff_tendsto_slope.1 hφ).mul (hasDerivAt_iff_tendsto_slope.1 hψ)
      refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun s => ?_)
      simp only [slope_def_field, h1, h2, sub_zero]
      rw [div_mul_div_comm, h s, zero_div]
    · rw [key hψ hφ (fun s => by rw [mul_comm, h s]) h2, zero_mul]
  · rw [key hφ hψ h h1, mul_zero]

/-- If the product of two differentiable functions is zero, so is the product of the derivatives in
every direction. -/
theorem fderiv_mul_fderiv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (h : ∀ X, f X * g X = 0) (X v : E) :
    fderiv ℝ f X v * fderiv ℝ g X v = 0 :=
  mul_eq_zero_of_hasDerivAt ((hf X).hasFDerivAt.hasLineDerivAt v)
    ((hg X).hasFDerivAt.hasLineDerivAt v) fun _ => h _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ}

/-! ### Sums over permutations -/

theorem sq_sum_perm {H : Finset (Equiv.Perm ι)} {y : Equiv.Perm ι → ℝ}
    (h1 : ∀ π, ∀ σ ∈ H, y (π * σ) = y π) (h0 : ∀ π, ∀ σ ∉ H, y π * y (π * σ) = 0) :
    (∑ π, y π) ^ 2 = H.card * ∑ π, y π ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft π)]
  have h2 : ∀ σ, y π * y (Equiv.mulLeft π σ) = if σ ∈ H then y π ^ 2 else 0 := fun σ => by
    rw [Equiv.coe_mulLeft]
    split_ifs with hσ
    · rw [h1 π σ hσ, sq]
    · exact h0 π σ hσ
  simp_rw [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- The sum over the permutations of the particles. -/
@[expose] def symm (F : (ι → Plane) → ℝ) : (ι → Plane) → ℝ :=
  fun X => ∑ π : Equiv.Perm ι, F fun i => X (π i)

theorem IsNice.symm {F : (ι → Plane) → ℝ} (hF : IsNice L F) : IsNice L (symm F) :=
  IsNice.sum _ fun π _ => hF.comp π

theorem isInvariant_symm (F : (ι → Plane) → ℝ) (G : Subgroup (Equiv.Perm ι)) :
    IsInvariant G (symm F) := fun ρ _ X =>
  Equiv.sum_comp (Equiv.mulLeft ρ) fun π : Equiv.Perm ι => F fun i => X (π i)

/-- The permuted functions are equal to `F` for the permutations in `H`, and the supports are
disjoint for the others. -/
structure IsBlock (H : Finset (Equiv.Perm ι)) (F : (ι → Plane) → ℝ) : Prop where
  inv : ∀ σ ∈ H, ∀ X : ι → Plane, (F fun i => X (σ i)) = F X
  disj : ∀ σ ∉ H, ∀ X : ι → Plane, F X * (F fun i => X (σ i)) = 0

variable {H : Finset (Equiv.Perm ι)} {F : (ι → Plane) → ℝ}

theorem symm_sq (hF : IsBlock H F) (X : ι → Plane) :
    symm F X ^ 2 = H.card * ∑ π : Equiv.Perm ι, (F fun i => X (π i)) ^ 2 :=
  sq_sum_perm (y := fun π => F fun i => X (π i)) (fun π σ hσ => hF.inv σ hσ fun i => X (π i))
    fun π σ hσ => hF.disj σ hσ fun i => X (π i)

/-- The gradient of a permuted function. -/
theorem gradSq_perm (hF : Differentiable ℝ F) (π : Equiv.Perm ι) (X : ι → Plane) :
    gradSq (fun X => F fun i => X (π i)) X = gradSq F fun i => X (π i) := by
  unfold gradSq
  rw [(hasFDerivAt_restr hF π X).fderiv, ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply, restr_single π.injective]

theorem gradSq_symm (hF : IsBlock H F) (hd : Differentiable ℝ F) (X : ι → Plane) :
    gradSq (symm F) X = H.card * ∑ π : Equiv.Perm ι, gradSq F fun i => X (π i) := by
  have hdπ : ∀ π : Equiv.Perm ι, Differentiable ℝ fun X : ι → Plane => F fun i => X (π i) :=
    fun π Y => (hasFDerivAt_restr hd π Y).differentiableAt
  have h1 : fderiv ℝ (symm F) X =
      ∑ π : Equiv.Perm ι, fderiv ℝ (fun X : ι → Plane => F fun i => X (π i)) X :=
    fderiv_fun_sum fun π _ => hdπ π X
  have h2 : ∀ v : ι → Plane, (fderiv ℝ (symm F) X v) ^ 2 =
      H.card * ∑ π : Equiv.Perm ι, (fderiv ℝ (fun X : ι → Plane => F fun i => X (π i)) X v) ^ 2 := by
    intro v
    rw [h1, sum_apply]
    refine sq_sum_perm (fun π σ hσ => ?_) fun π σ hσ => ?_
    · have h3 : (fun X : ι → Plane => F fun i => X ((π * σ) i)) = fun X => F fun i => X (π i) :=
        funext fun Y => hF.inv σ hσ fun i => Y (π i)
      rw [h3]
    · exact fderiv_mul_fderiv_eq_zero (hdπ π) (hdπ (π * σ))
        (fun Y => hF.disj σ hσ fun i => Y (π i)) X v
  simp_rw [← gradSq_perm hd]
  unfold gradSq
  simp_rw [h2, ← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-! ### Norm and energy -/

theorem normSq_symm (hL : 0 < L) (hF : IsBlock H F) (hn : IsNice L F) :
    ∫ X in cells ι L, symm F X ^ 2 =
      (H.card * Fintype.card (Equiv.Perm ι) : ℝ) * ∫ X in cells ι L, F X ^ 2 := by
  have h0 : ∀ π : Equiv.Perm ι, IntegrableOn (fun X : ι → Plane => (F fun i => X (π i)) ^ 2)
      (cells ι L) := fun π => (hn.comp π).sq.integrableOn hL
  simp_rw [symm_sq hF]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => h0 π]
  have h : ∀ π : Equiv.Perm ι, ∫ X in cells ι L, (F fun i => X (π i)) ^ 2 =
      ∫ X in cells ι L, F X ^ 2 := fun π => setIntegral_comp_equiv L (fun X => F X ^ 2) π
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

theorem formEnergy_symm (hL : 0 < L) (hF : IsBlock H F) (hn : IsNice L F) {U : (ι → Plane) → ℝ}
    (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B)
    (hUs : ∀ (π : Equiv.Perm ι) (X : ι → Plane), (U fun i => X (π i)) = U X) :
    formEnergy L U (symm F) =
      (H.card * Fintype.card (Equiv.Perm ι) : ℝ) * formEnergy L U F := by
  have h1 : ∀ X, gradSq (symm F) X + U X * symm F X ^ 2 = H.card * ∑ π : Equiv.Perm ι,
      ((gradSq F fun i => X (π i)) + (U fun i => X (π i)) * (F fun i => X (π i)) ^ 2) := by
    intro X
    rw [gradSq_symm hF hn.differentiable, symm_sq hF, Finset.sum_add_distrib]
    simp_rw [hUs]
    rw [← Finset.mul_sum]
    ring
  have h2 : ∀ π : Equiv.Perm ι, IntegrableOn (fun X : ι → Plane => (gradSq F fun i => X (π i)) +
      (U fun i => X (π i)) * (F fun i => X (π i)) ^ 2) (cells ι L) := fun π => by
    have h3 := (hn.comp π).integrableOn_energy hL hU hB
    simp_rw [gradSq_perm hn.differentiable π] at h3
    simp_rw [hUs]
    exact h3
  unfold formEnergy
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => h2 π]
  have h : ∀ π : Equiv.Perm ι, ∫ X in cells ι L, ((gradSq F fun i => X (π i)) +
      (U fun i => X (π i)) * (F fun i => X (π i)) ^ 2) =
      ∫ X in cells ι L, (gradSq F X + U X * F X ^ 2) :=
    fun π => setIntegral_comp_equiv L (fun X => gradSq F X + U X * F X ^ 2) π
  simp_rw [h]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_assoc]

theorem formEnergy_const_mul (hF : Differentiable ℝ F) (U : (ι → Plane) → ℝ) (c : ℝ) :
    formEnergy L U (fun X => c * F X) = c ^ 2 * formEnergy L U F := by
  unfold formEnergy
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [gradSq, fderiv_const_mul (hF X), smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  ring

/-! ### The normalized sum -/

/-- The factor of the normalized sum. -/
@[expose] noncomputable def symmFactor (H : Finset (Equiv.Perm ι)) : ℝ :=
  (√(H.card * Fintype.card (Equiv.Perm ι) : ℝ))⁻¹

theorem symmFactor_sq (hH : H.Nonempty) :
    symmFactor H ^ 2 * (H.card * Fintype.card (Equiv.Perm ι) : ℝ) = 1 := by
  have h1 : (0 : ℝ) < H.card := Nat.cast_pos.2 hH.card_pos
  have h2 : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.2 Fintype.card_pos
  rw [symmFactor, inv_pow, Real.sq_sqrt (mul_pos h1 h2).le, inv_mul_cancel₀ (mul_pos h1 h2).ne']

theorem normSq_symmFactor (hL : 0 < L) (hH : H.Nonempty) (hF : IsBlock H F) (hn : IsNice L F) :
    ∫ X in cells ι L, (symmFactor H * symm F X) ^ 2 = ∫ X in cells ι L, F X ^ 2 := by
  simp_rw [mul_pow]
  rw [integral_const_mul, normSq_symm hL hF hn, ← mul_assoc, symmFactor_sq hH, one_mul]

theorem formEnergy_symmFactor (hL : 0 < L) (hH : H.Nonempty) (hF : IsBlock H F) (hn : IsNice L F)
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B)
    (hUs : ∀ (π : Equiv.Perm ι) (X : ι → Plane), (U fun i => X (π i)) = U X) :
    formEnergy L U (fun X => symmFactor H * symm F X) = formEnergy L U F := by
  rw [formEnergy_const_mul hn.symm.differentiable, formEnergy_symm hL hF hn hU hB hUs, ← mul_assoc,
    symmFactor_sq hH, one_mul]

/-- Sums of normalized sums whose supports are disjoint. -/
theorem normSq_sum_symm (hL : 0 < L) {α : Type*} [Fintype α] {H : α → Finset (Equiv.Perm ι)}
    {F : α → (ι → Plane) → ℝ} (hH : ∀ a, (H a).Nonempty) (hF : ∀ a, IsBlock (H a) (F a))
    (hn : ∀ a, IsNice L (F a))
    (hd : ∀ a a', a ≠ a' → ∀ (π : Equiv.Perm ι) (X : ι → Plane),
      F a X * (F a' fun i => X (π i)) = 0) :
    ∫ X in cells ι L, (∑ a, symmFactor (H a) * symm (F a) X) ^ 2 =
      ∑ a, ∫ X in cells ι L, F a X ^ 2 := by
  have h1 : ∀ a a', a ≠ a' → ∀ X, symm (F a) X * symm (F a') X = 0 := by
    intro a a' ha X
    unfold symm
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun π _ => Finset.sum_eq_zero fun π' _ => ?_
    have h2 := hd a a' ha (π⁻¹ * π') fun i => X (π i)
    simpa using h2
  have h3 : ∀ X, (∑ a, symmFactor (H a) * symm (F a) X) ^ 2 =
      ∑ a, (symmFactor (H a) * symm (F a) X) ^ 2 := by
    intro X
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a, sq]
    · intro a' _ ha
      rw [mul_mul_mul_comm, h1 a a' ha.symm X, mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  simp_rw [h3]
  rw [integral_finsetSum _ fun a _ => ((hn a).symm.const_mul _).sq.integrableOn hL]
  exact Finset.sum_congr rfl fun a _ => normSq_symmFactor hL (hH a) (hF a) (hn a)

end BoseGas2D.Gas.TrialBasic
