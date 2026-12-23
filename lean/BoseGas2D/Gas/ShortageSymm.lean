-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageFiber
public import BoseGas2D.Gas.TrialBasicRegions

/-!
# Shortage: symmetrization of Lipschitz functions

The square root of the mean of the squares of the permuted functions is symmetric. It has the same norm,
and its kinetic energy is not larger. Functions with disjoint supports are added up.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

variable {ι : Type*} [Fintype ι] {L : ℝ}

/-! ### Permutations of the particles -/

/-- The permutation of the positions as a linear map. -/
def permL (π : Equiv.Perm ι) : (ι → Plane) ≃L[ℝ] (ι → Plane) :=
  (LinearEquiv.funCongrLeft ℝ Plane π).toContinuousLinearEquiv

theorem permL_apply (π : Equiv.Perm ι) (X : ι → Plane) : permL π X = X ∘ π := rfl

theorem fderiv_perm (F : (ι → Plane) → ℝ) (π : Equiv.Perm ι) (X v : ι → Plane) :
    fderiv ℝ (fun X => F (X ∘ π)) X v = fderiv ℝ F (X ∘ π) (v ∘ π) := by
  have h := (permL π).comp_right_fderiv (f := F) (x := X)
  have h2 : F ∘ permL π = fun X => F (X ∘ π) := rfl
  rw [h2] at h
  rw [h]
  rfl

theorem dist_perm (π : Equiv.Perm ι) (X Y : ι → Plane) : dist (X ∘ π) (Y ∘ π) ≤ dist X Y :=
  (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist X Y (π i)

theorem lipschitz_perm (π : Equiv.Perm ι) : LipschitzWith 1 fun X : ι → Plane => X ∘ π :=
  LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul]; exact dist_perm π X Y

theorem IsTame.perm {F : (ι → Plane) → ℝ} (hF : IsTame F) (π : Equiv.Perm ι) :
    IsTame fun X => F (X ∘ π) := hF.comp ⟨1, lipschitz_perm π⟩

variable [DecidableEq ι]

theorem gradSq_perm (F : (ι → Plane) → ℝ) (π : Equiv.Perm ι) (X : ι → Plane) :
    gradSq (fun X => F (X ∘ π)) X = gradSq F (X ∘ π) := by
  unfold gradSq
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_perm]
  congr 2
  exact TrialBasic.restr_single (j := π) π.injective a (EuclideanSpace.single j 1)

omit [DecidableEq ι] in
theorem ae_differentiableAt_perm {F : (ι → Plane) → ℝ} (hF : IsTame F) :
    ∀ᵐ X : ι → Plane, ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun X => F (X ∘ π)) X := by
  refine ae_all_iff.2 fun π => ?_
  obtain ⟨C, hC⟩ := (hF.perm π).1
  exact hC.ae_differentiableAt

/-! ### The root of the mean square -/

/-- The root of the mean square of the permuted functions. -/
def rms (ψ : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  √((Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, ψ (X ∘ π) ^ 2)

theorem card_perm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm ι) := Nat.cast_pos.2 Fintype.card_pos

theorem rms_sq (ψ : (ι → Plane) → ℝ) (X : ι → Plane) : rms ψ X ^ 2 =
    (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, ψ (X ∘ π) ^ 2 :=
  Real.sq_sqrt (mul_nonneg (inv_nonneg.2 card_perm_pos.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem rms_nonneg (ψ : (ι → Plane) → ℝ) (X : ι → Plane) : 0 ≤ rms ψ X := Real.sqrt_nonneg _

theorem rms_perm (ψ : (ι → Plane) → ℝ) (σ : Equiv.Perm ι) (X : ι → Plane) :
    rms ψ (X ∘ σ) = rms ψ X := by
  unfold rms
  congr 2
  exact Equiv.sum_comp (Equiv.mulLeft σ) fun π => ψ (X ∘ π) ^ 2

theorem rms_periodic {ψ : (ι → Plane) → ℝ} (hψ : IsPeriodic L ψ) : IsPeriodic L (rms ψ) := by
  intro X u
  unfold rms
  congr 2
  exact Finset.sum_congr rfl fun π _ => congrArg (· ^ 2) (hψ (X ∘ π) (u ∘ π))

theorem exists_of_rms_ne_zero {ψ : (ι → Plane) → ℝ} {X : ι → Plane} (h : rms ψ X ≠ 0) :
    ∃ π : Equiv.Perm ι, ψ (X ∘ π) ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (by simp [rms, hne])

theorem rms_tame {ψ : (ι → Plane) → ℝ} (hψ : IsTame ψ) : IsTame (rms ψ) := by
  obtain ⟨⟨C, hC⟩, B, hB⟩ := hψ
  have hc := card_perm_pos (ι := ι)
  set c := (Fintype.card (Equiv.Perm ι) : ℝ)
  let w : (ι → Plane) → EuclideanSpace ℝ (Equiv.Perm ι) := fun X =>
    WithLp.toLp 2 fun π => ψ (X ∘ π)
  have hw : ∀ X, rms ψ X = √c⁻¹ * ‖w X‖ := fun X => by
    rw [rms, Real.sqrt_mul (inv_nonneg.2 hc.le), EuclideanSpace.norm_eq]
    simp [w]
  have hdist : ∀ X Y, ‖w X - w Y‖ ≤ √c * (C * dist X Y) := fun X Y => by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hc.le]
    refine (Finset.sum_le_card_nsmul _ _ ((C * dist X Y) ^ 2) fun π _ => ?_).trans (le_of_eq ?_)
    · refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h := hC.dist_le_mul (X ∘ π) (Y ∘ π)
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (dist_perm π X Y) C.2)
    · rw [nsmul_eq_mul, Finset.card_univ]
  have h1 : √c⁻¹ * √c = 1 := by
    rw [← Real.sqrt_mul (inv_nonneg.2 hc.le), inv_mul_cancel₀ hc.ne', Real.sqrt_one]
  refine ⟨⟨C, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩, |B|, fun X => ?_⟩
  · rw [Real.dist_eq, hw, hw, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc _ ≤ √c⁻¹ * (√c * (C * dist X Y)) :=
          mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le _ _).trans (hdist X Y))
            (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  · rw [abs_of_nonneg (rms_nonneg ψ X)]
    refine Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [inv_mul_le_iff₀ hc]
    refine (Finset.sum_le_card_nsmul _ _ (|B| ^ 2) fun π _ => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hB _).trans (le_abs_self B)) 2
    · rw [nsmul_eq_mul, Finset.card_univ]

omit [DecidableEq ι] in
theorem setIntegral_perm (L : ℝ) (F : (ι → Plane) → ℝ) (π : Equiv.Perm ι) :
    ∫ X in cells ι L, F (X ∘ π) = ∫ X in cells ι L, F X :=
  TrialBasic.setIntegral_comp_equiv L F π

theorem integral_mean_perm (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : IsBdd F) :
    ∫ X in cells ι L, (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, F (X ∘ π) =
      ∫ X in cells ι L, F X := by
  have hi := fun π : Equiv.Perm ι =>
    (hF.comp (h := fun X : ι → Plane => X ∘ π) (by fun_prop)).integrableOn_cells hL
  rw [integral_const_mul, integral_finsetSum _ fun π _ => hi π]
  simp_rw [setIntegral_perm L F]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← mul_assoc,
    inv_mul_cancel₀ card_perm_pos.ne', one_mul]

theorem integral_rms_sq (hL : 0 < L) {ψ : (ι → Plane) → ℝ} (hψ : IsTame ψ) :
    ∫ X in cells ι L, rms ψ X ^ 2 = ∫ X in cells ι L, ψ X ^ 2 := by
  simp_rw [rms_sq]
  exact integral_mean_perm hL hψ.isBdd.sq

/-- The kinetic energy of the root of the mean square, point by point. -/
theorem gradSq_rms_le {ψ : (ι → Plane) → ℝ} {X : ι → Plane} (hd : DifferentiableAt ℝ (rms ψ) X)
    (hdπ : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun X => ψ (X ∘ π)) X) :
    gradSq (rms ψ) X ≤
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, gradSq ψ (X ∘ π) := by
  have hc := card_perm_pos (ι := ι)
  have key : ∀ v, fderiv ℝ (rms ψ) X v ^ 2 ≤ (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm ι, fderiv ℝ (fun X => ψ (X ∘ π)) X v ^ 2 := by
    intro v
    have h0 : 0 ≤ (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm ι, fderiv ℝ (fun X => ψ (X ∘ π)) X v ^ 2 :=
      mul_nonneg (inv_nonneg.2 hc.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rcases (rms_nonneg ψ X).eq_or_lt with hz | hz
    · have hmin : IsLocalMin (rms ψ) X := Eventually.of_forall fun Y => by
        rw [← hz]; exact rms_nonneg ψ Y
      rw [hmin.fderiv_eq_zero]
      simpa using h0
    · have h1 := hd.hasFDerivAt.pow 2
      have h2 : HasFDerivAt (fun X => (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm ι, ψ (X ∘ π) ^ 2) _ X :=
        (HasFDerivAt.fun_sum fun π (_ : π ∈ Finset.univ) =>
          (hdπ π).hasFDerivAt.pow 2).const_mul (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹
      have h3 : (fun X => rms ψ X ^ 2) = fun X => (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm ι, ψ (X ∘ π) ^ 2 := funext fun X => rms_sq ψ X
      have h1' : HasFDerivAt (fun X => rms ψ X ^ 2) _ X := h1
      rw [h3] at h1'
      have h4 := congrArg (fun T : (ι → Plane) →L[ℝ] ℝ => T v) (h1'.unique h2)
      simp only [FunLike.coe_smul, Pi.smul_apply, sum_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h4
      have h5 := rms_sq ψ X
      have h6 : ∑ π : Equiv.Perm ι, 2 * ψ (X ∘ π) * fderiv ℝ (fun X => ψ (X ∘ π)) X v =
          2 * ∑ π : Equiv.Perm ι, ψ (X ∘ π) * fderiv ℝ (fun X => ψ (X ∘ π)) X v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun π _ => by ring
      have h7 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun π : Equiv.Perm ι => ψ (X ∘ π))
        fun π => fderiv ℝ (fun X => ψ (X ∘ π)) X v
      rw [h6] at h4
      set c := (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹
      set S := ∑ π : Equiv.Perm ι, ψ (X ∘ π) * fderiv ℝ (fun X => ψ (X ∘ π)) X v
      set P := ∑ π : Equiv.Perm ι, ψ (X ∘ π) ^ 2
      set Q := ∑ π : Equiv.Perm ι, fderiv ℝ (fun X => ψ (X ∘ π)) X v ^ 2
      set r := rms ψ X
      set d := fderiv ℝ (rms ψ) X v
      have hc0 : 0 < c := inv_pos.2 hc
      have h8 : r * d = c * S := by linarith
      refine le_of_mul_le_mul_left ?_ (pow_pos hz 2)
      calc r ^ 2 * d ^ 2 = c ^ 2 * S ^ 2 := by rw [← mul_pow, h8, mul_pow]
        _ ≤ c ^ 2 * (P * Q) := by gcongr
        _ = r ^ 2 * (c * Q) := by rw [h5]; ring
  calc gradSq (rms ψ) X ≤ ∑ i, ∑ j : Fin 2, (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm ι, fderiv ℝ (fun X => ψ (X ∘ π)) X
          (Pi.single i (EuclideanSpace.single j 1)) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key _
    _ = _ := by
        simp_rw [← gradSq_perm, ← Finset.mul_sum]
        congr 1
        unfold gradSq
        symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem integral_gradSq_rms_le (hL : 0 < L) {ψ : (ι → Plane) → ℝ} (hψ : IsTame ψ) :
    ∫ X in cells ι L, gradSq (rms ψ) X ≤ ∫ X in cells ι L, gradSq ψ X := by
  have hr := rms_tame hψ
  obtain ⟨C, hC⟩ := hr.1
  have hb := hψ.isBdd_gradSq
  rw [← integral_mean_perm hL hb]
  have hb2 : IsBdd fun X : ι → Plane => (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm ι, gradSq ψ (X ∘ π) :=
    (isBdd_const _).mul (isBdd_sum _ fun π _ => hb.comp (by fun_prop))
  refine integral_mono_ae (hr.isBdd_gradSq.integrableOn_cells hL) (hb2.integrableOn_cells hL)
    (ae_restrict_of_ae ?_)
  filter_upwards [hC.ae_differentiableAt, ae_differentiableAt_perm hψ] with X h1 h2
  exact gradSq_rms_le h1 h2

/-! ### Sums of functions with disjoint supports -/

open TrialBasic (symm symmFactor IsBlock symm_sq symmFactor_sq)

variable {H : Finset (Equiv.Perm ι)} {F : (ι → Plane) → ℝ}

theorem symm_tame (hF : IsTame F) : IsTame (symm F) := isTame_sum _ fun π _ => hF.perm π

theorem symm_periodic (hF : IsPeriodic L F) : IsPeriodic L (symm F) := fun X u =>
  Finset.sum_congr rfl fun π _ => hF (X ∘ π) (u ∘ π)

theorem gradSq_symm (hF : IsBlock H F) {X : ι → Plane}
    (hd : ∀ π : Equiv.Perm ι, DifferentiableAt ℝ (fun X => F (X ∘ π)) X) :
    gradSq (symm F) X = H.card * ∑ π : Equiv.Perm ι, gradSq F (X ∘ π) := by
  have h1 : fderiv ℝ (symm F) X =
      ∑ π : Equiv.Perm ι, fderiv ℝ (fun X : ι → Plane => F (X ∘ π)) X :=
    fderiv_fun_sum fun π _ => hd π
  have h2 : ∀ v : ι → Plane, (fderiv ℝ (symm F) X v) ^ 2 =
      H.card * ∑ π : Equiv.Perm ι, (fderiv ℝ (fun X : ι → Plane => F (X ∘ π)) X v) ^ 2 := by
    intro v
    rw [h1, sum_apply]
    refine TrialBasic.sq_sum_perm (fun π σ hσ => ?_) fun π σ hσ => ?_
    · have h3 : (fun X : ι → Plane => F (X ∘ (π * σ))) = fun X => F (X ∘ π) :=
        funext fun Y => hF.inv σ hσ fun i => Y (π i)
      rw [h3]
    · exact TrialBasic.mul_eq_zero_of_hasDerivAt ((hd π).hasFDerivAt.hasLineDerivAt v)
        ((hd (π * σ)).hasFDerivAt.hasLineDerivAt v) fun s =>
          hF.disj σ hσ fun i => (X + s • v) (π i)
  simp_rw [← gradSq_perm]
  unfold gradSq
  simp_rw [h2, ← Finset.mul_sum]
  congr 1
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem normSq_symmFactor (hL : 0 < L) (hH : H.Nonempty) (hF : IsBlock H F) (hb : IsBdd F) :
    ∫ X in cells ι L, (symmFactor H * symm F X) ^ 2 = ∫ X in cells ι L, F X ^ 2 := by
  have h1 : ∀ X, (symmFactor H * symm F X) ^ 2 =
      (Fintype.card (Equiv.Perm ι) : ℝ)⁻¹ * ∑ π : Equiv.Perm ι, F (X ∘ π) ^ 2 := fun X => by
    have h2 : symm F X ^ 2 = H.card * ∑ π : Equiv.Perm ι, F (X ∘ π) ^ 2 := symm_sq hF X
    have h3 := symmFactor_sq hH
    have hc := card_perm_pos (ι := ι)
    rw [mul_pow, h2, eq_inv_mul_iff_mul_eq₀ hc.ne']
    linear_combination (∑ π : Equiv.Perm ι, F (X ∘ π) ^ 2) * h3
  simp_rw [h1]
  exact integral_mean_perm hL hb.sq

theorem formEnergy_symmFactor (hL : 0 < L) (hH : H.Nonempty) (hF : IsBlock H F) (ht : IsTame F)
    {U : (ι → Plane) → ℝ} (hU : IsBdd U) (hUs : ∀ (π : Equiv.Perm ι) X, U (X ∘ π) = U X) :
    formEnergy L U (fun X => symmFactor H * symm F X) = formEnergy L U F := by
  have hb : IsBdd fun X => gradSq F X + U X * F X ^ 2 := ht.isBdd_gradSq.add (hU.mul ht.isBdd.sq)
  unfold formEnergy
  rw [← integral_mean_perm hL hb]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_differentiableAt_perm ht] with X hX
  have h2 : symm F X ^ 2 = H.card * ∑ π : Equiv.Perm ι, F (X ∘ π) ^ 2 := symm_sq hF X
  have h3 := symmFactor_sq hH
  have hc := card_perm_pos (ι := ι)
  have hd : DifferentiableAt ℝ (symm F) X := DifferentiableAt.fun_sum fun π _ => hX π
  have h4 : gradSq (fun X => symmFactor H * symm F X) X = symmFactor H ^ 2 * gradSq (symm F) X := by
    simp only [gradSq, fderiv_const_mul hd, smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h4, gradSq_symm hF hX, mul_pow, h2, Finset.sum_add_distrib]
  simp_rw [hUs]
  rw [← Finset.mul_sum, eq_inv_mul_iff_mul_eq₀ hc.ne']
  linear_combination ((∑ π : Equiv.Perm ι, gradSq F (X ∘ π)) +
    U X * ∑ π : Equiv.Perm ι, F (X ∘ π) ^ 2) * h3

end BoseGas2D.Gas.Shortage
