-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinSpace

/-!
# The trace as a sum over the waves

The trace at the time `2τ` is the integral of the square of the kernel at the time `τ`, averaged over
the group. By Parseval's identity it is the sum of the squared norms of the averaged paths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoseGas2D.Gas.Galerkin

variable {ι : Type*} [Fintype ι] {L : ℝ} {U : (ι → Plane) → ℝ} {B : ℝ}

/-- The scalar product of two rows of the kernel. -/
def rows (U : (ι → Plane) → ℝ) (L τ : ℝ) (σ π : Equiv.Perm ι) (X : ι → Plane) : ℝ :=
  ∫ Q in cells ι L, torusKernel U L τ (X ∘ σ) Q * torusKernel U L τ (X ∘ π) Q

theorem measurable_torusKernel_perm (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) (σ : Equiv.Perm ι) :
    Measurable fun p : (ι → Plane) × (ι → Plane) => torusKernel U L τ (p.1 ∘ σ) p.2 := by
  have h1 : Measurable fun p : (ι → Plane) × (ι → Plane) => p.1 ∘ σ :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (σ i)).comp measurable_fst
  exact (measurable_torusKernel hL hU hB hτ).comp (h1.prodMk measurable_snd)

theorem integrable_row_mul (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) (Y Z : ι → Plane) :
    Integrable (fun Q => torusKernel U L τ Y Q * torusKernel U L τ Z Q)
      (volume.restrict (cells ι L)) := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB hτ
  have hm : ∀ Y : ι → Plane, Measurable fun Q => torusKernel U L τ Y Q := fun Y =>
    (measurable_torusKernel hL hU hB hτ).comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound (C := c * c) ((hm Y).mul (hm Z)).aestronglyMeasurable
    (ae_of_all _ fun Q => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc _ _) (hc _ _) (norm_nonneg _) hc0

theorem integrable_rows (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) (σ π : Equiv.Perm ι) :
    Integrable (rows U L τ σ π) (volume.restrict (cells ι L)) := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB hτ
  have hm : Measurable fun p : (ι → Plane) × (ι → Plane) =>
      torusKernel U L τ (p.1 ∘ σ) p.2 * torusKernel U L τ (p.1 ∘ π) p.2 :=
    (measurable_torusKernel_perm hL hU hB hτ σ).mul (measurable_torusKernel_perm hL hU hB hτ π)
  have hr : Measurable (rows U L τ σ π) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (cells ι L))).measurable
  refine Integrable.of_bound (C := c * c * (volume.restrict (cells ι L)).real univ)
    hr.aestronglyMeasurable (ae_of_all _ fun X => ?_)
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun Q => ?_)
  rw [norm_mul]
  exact mul_le_mul (hc _ _) (hc _ _) (norm_nonneg _) hc0

/-- The trace in terms of the rows of the kernel at half the time. -/
theorem symTrace_eq_rows (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) {τ : ℝ} (hτ : 0 < τ) :
    symTrace L G U (2 * τ) =
      (Fintype.card G : ℝ)⁻¹ * ∑ π : G, ∫ X in cells ι L, rows U L τ 1 π X := by
  unfold symTrace
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1 with X
  exact torusKernel_two_mul hL hU hB hUp hτ X (X ∘ (π : Equiv.Perm ι))

theorem integral_rows (L τ : ℝ) (U : (ι → Plane) → ℝ) (σ π : Equiv.Perm ι) :
    ∫ X in cells ι L, rows U L τ σ π X = ∫ X in cells ι L, rows U L τ 1 (σ⁻¹ * π) X := by
  rw [← setIntegral_cells_perm L σ (rows U L τ 1 (σ⁻¹ * π))]
  congr 1 with X
  unfold rows
  have h1 : (X ∘ σ) ∘ (1 : Equiv.Perm ι) = X ∘ σ := rfl
  have h2 : (X ∘ σ) ∘ (σ⁻¹ * π : Equiv.Perm ι) = X ∘ π := by
    funext i
    simp
  rw [h1, h2]

/-- The kernel averaged over the group. -/
def symKernel (G : Subgroup (Equiv.Perm ι)) [Fintype G] (U : (ι → Plane) → ℝ) (L τ : ℝ)
    (X Q : ι → Plane) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ π : G, torusKernel U L τ (X ∘ (π : Equiv.Perm ι)) Q

variable {G : Subgroup (Equiv.Perm ι)} [Fintype G]

theorem integral_sq_symKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) (X : ι → Plane) :
    ∫ Q in cells ι L, symKernel G U L τ X Q ^ 2 =
      ((Fintype.card G : ℝ)⁻¹) ^ 2 * ∑ σ : G, ∑ π : G, rows U L τ σ π X := by
  have h1 : ∀ Q, symKernel G U L τ X Q ^ 2 = ((Fintype.card G : ℝ)⁻¹) ^ 2 * ∑ σ : G, ∑ π : G,
      torusKernel U L τ (X ∘ (σ : Equiv.Perm ι)) Q *
        torusKernel U L τ (X ∘ (π : Equiv.Perm ι)) Q := by
    intro Q
    rw [symKernel, mul_pow, sq (∑ π : G, _), Finset.sum_mul_sum]
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun π _ =>
    integrable_row_mul hL hU hB hτ _ _]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_finsetSum _ fun π _ => integrable_row_mul hL hU hB hτ _ _]
  rfl

theorem integrable_sq_symKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) : Integrable (fun X => ∫ Q in cells ι L, symKernel G U L τ X Q ^ 2)
      (volume.restrict (cells ι L)) := by
  simp_rw [integral_sq_symKernel hL hU hB hτ]
  exact (integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun π _ =>
    integrable_rows hL hU hB hτ _ _).const_mul _

/-- The trace is the square integral of the averaged kernel. -/
theorem symTrace_eq_integral (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) {τ : ℝ} (hτ : 0 < τ) :
    symTrace L G U (2 * τ) =
      ∫ X in cells ι L, ∫ Q in cells ι L, symKernel G U L τ X Q ^ 2 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp_rw [integral_sq_symKernel hL hU hB hτ]
  rw [symTrace_eq_rows hL G hU hB hUp hτ, integral_const_mul,
    integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun π _ =>
      integrable_rows hL hU hB hτ _ _]
  have h1 : ∀ σ : G, ∫ X in cells ι L, ∑ π : G, rows U L τ σ π X =
      ∑ π : G, ∫ X in cells ι L, rows U L τ 1 π X := by
    intro σ
    rw [integral_finsetSum _ fun π _ => integrable_rows hL hU hB hτ _ _]
    simp_rw [fun π : G => integral_rows L τ U σ π]
    exact Equiv.sum_comp (Equiv.mulLeft (σ⁻¹ : G)) fun π : G =>
      ∫ X in cells ι L, rows U L τ 1 π X
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem measurable_symKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) (X : ι → Plane) : Measurable (symKernel G U L τ X) := by
  unfold symKernel
  exact (Finset.measurable_sum _ fun π _ =>
    (measurable_torusKernel hL hU hB hτ).comp (measurable_const.prodMk measurable_id)).const_mul _

theorem exists_symKernel_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {τ : ℝ}
    (hτ : 0 < τ) : ∃ c : ℝ, ∀ X Q : ι → Plane, |symKernel G U L τ X Q| ≤ c := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB hτ
  refine ⟨c, fun X Q => ?_⟩
  have hc' : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [symKernel, abs_mul, abs_of_pos (inv_pos.2 hc'), inv_mul_le_iff₀ hc']
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => hc _ _).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The coefficients of the averaged kernel are the averaged paths. -/
theorem integral_wave_mul_symKernel (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUG : IsInvariant G U) {τ : ℝ} (hτ : 0 < τ) (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    ∫ Q in cells ι L, wave L n Q * symKernel G U L τ X Q = symFun G U L n τ X := by
  obtain ⟨c, hc0, hc⟩ := exists_torusKernel_le (ι := ι) hL hU hB hτ
  have hi : ∀ Y : ι → Plane, Integrable (fun Q => torusKernel U L τ Y Q * wave L n Q)
      (volume.restrict (cells ι L)) := fun Y => by
    have hm : Measurable fun Q => torusKernel U L τ Y Q :=
      (measurable_torusKernel hL hU hB hτ).comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (C := c * (2 * norming ι L))
      (hm.mul (measurable_wave L n)).aestronglyMeasurable (ae_of_all _ fun Q => ?_)
    rw [norm_mul]
    exact mul_le_mul (hc _ _) (abs_wave_le hL n Q) (norm_nonneg _) hc0
  have h1 : ∀ Q, wave L n Q * symKernel G U L τ X Q = (Fintype.card G : ℝ)⁻¹ *
      ∑ π : G, torusKernel U L τ (X ∘ (π : Equiv.Perm ι)) Q * wave L n Q := by
    intro Q
    rw [symKernel, ← Finset.sum_mul]
    ring
  have h2 : ∀ π : G, ∫ Q in cells ι L, torusKernel U L τ (X ∘ (π : Equiv.Perm ι)) Q * wave L n Q =
      path U L (n ∘ ((π⁻¹ : G) : Equiv.Perm ι)) τ X := by
    intro π
    rw [← evolve_eq_setIntegral hL hU hB hτ (measurable_wave L n) (abs_wave_le hL n)
      (wave_periodic hL.ne' n), path_of_pos hL hU hB _ hτ, evolve_perm (hUG π π.2)]
    congr 1
    funext Y
    rw [← wave_perm L (n ∘ ((π⁻¹ : G) : Equiv.Perm ι)) (π : Equiv.Perm ι) Y]
    congr 1
    funext i
    simp
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => hi _]
  simp_rw [h2]
  unfold symFun average
  rw [smul_eq_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.inv G) fun π : G => path U L (n ∘ (π : Equiv.Perm ι)) τ X

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_sq_symPath (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) :
    ‖symPath G hL hU hB n s‖ ^ 2 = ∫ X in cells ι L, symFun G U L n s X ^ 2 := by
  rw [symPath_eq, ← real_inner_self_eq_norm_sq, inner_toLp]
  simp_rw [sq]

/-- If the sums of the squared norms over all boxes are at most `C`, so is the trace. -/
theorem symTrace_le_of_sum_le (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) (hUG : IsInvariant G U) {τ : ℝ} (hτ : 0 < τ) {C : ℝ}
    (hC : ∀ N, ∑ n ∈ box ι N, ‖symPath G hL hU hB n τ‖ ^ 2 ≤ C) :
    symTrace L G U (2 * τ) ≤ C := by
  obtain ⟨c, hc⟩ := exists_symKernel_le (G := G) hL hU hB hτ
  have hsum : ∀ X, HasSum (fun n => symFun G U L n τ X ^ 2)
      (∫ Q in cells ι L, symKernel G U L τ X Q ^ 2) := by
    intro X
    have h := hasSum_sq_wave hL (measurable_symKernel (G := G) hL hU hB hτ X) (hc X)
    simp_rw [integral_wave_mul_symKernel hL hU hB hUG hτ] at h
    exact h
  have hm : ∀ n, Measurable fun X => symFun G U L n τ X ^ 2 := fun n =>
    (measurable_symFun hL hU hB n τ).pow_const 2
  have hlim : Tendsto (fun N => ∫ X in cells ι L, ∑ n ∈ box ι N, symFun G U L n τ X ^ 2) atTop
      (𝓝 (∫ X in cells ι L, ∫ Q in cells ι L, symKernel G U L τ X Q ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun X => ∫ Q in cells ι L, symKernel G U L τ X Q ^ 2)
      (fun N => (Finset.measurable_sum _ fun n _ => hm n).aestronglyMeasurable)
      (integrable_sq_symKernel hL hU hB hτ) (fun N => ae_of_all _ fun X => ?_)
      (ae_of_all _ fun X => (hsum X).comp tendsto_box)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) (hsum X)
  rw [symTrace_eq_integral hL hU hB hUp hτ]
  refine le_of_tendsto' hlim fun N => ?_
  have hi : ∀ n, Integrable (fun X => symFun G U L n τ X ^ 2) (volume.restrict (cells ι L)) :=
    fun n => (memLp_cells (L := L) (measurable_symFun (G := G) hL hU hB n τ)
      (abs_symFun_le hL hU hB n τ)).integrable_sq
  rw [integral_finsetSum _ fun n _ => hi n]
  simp_rw [← norm_sq_symPath hL hU hB]
  exact hC N

end BoseGas2D.Gas.Galerkin
