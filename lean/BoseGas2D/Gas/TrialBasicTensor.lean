-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TrialBasicTrace

/-!
# Product states of two groups of particles

Norm, energy and Bessel bound of the functions `f(X₁) g(X₂)`, where `X₁` and `X₂` are the positions
of two groups of particles.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TrialBasic

variable {ι κ μ : Type*} {L : ℝ}

/-- The product of functions of two groups of particles. -/
@[expose] def tensor (e : κ ⊕ μ ≃ ι) (f : (κ → Plane) → ℝ) (g : (μ → Plane) → ℝ) :
    (ι → Plane) → ℝ :=
  fun X => f (fun a => X (e (.inl a))) * g (fun b => X (e (.inr b)))

/-- The restriction to some of the particles. -/
@[expose] noncomputable def restr (j : κ → ι) : (ι → Plane) →L[ℝ] (κ → Plane) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (j a)

theorem restr_apply (j : κ → ι) (X : ι → Plane) (a : κ) : restr j X a = X (j a) := rfl

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem IsNice.tensor (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ}
    (hf : IsNice L f) (hg : IsNice L g) : IsNice L (tensor e f g) :=
  (hf.comp fun a => e (.inl a)).mul (hg.comp fun b => e (.inr b))

theorem setIntegral_mul_split (e : κ ⊕ μ ≃ ι) (f : (κ → Plane) → ℝ) (g : (μ → Plane) → ℝ) :
    ∫ X in cells ι L, f (fun a => X (e (.inl a))) * g (fun b => X (e (.inr b))) =
      (∫ X in cells κ L, f X) * ∫ X in cells μ L, g X :=
  (setIntegral_split L (fun p => f p.1 * g p.2) e).trans (setIntegral_prod_mul f g _ _)

theorem integrableOn_split (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ}
    (hf : IntegrableOn f (cells κ L)) (hg : IntegrableOn g (cells μ L)) :
    IntegrableOn (fun X : ι → Plane => f (fun a => X (e (.inl a))) * g fun b => X (e (.inr b)))
      (cells ι L) := by
  have h0 : Integrable (fun p : (κ → Plane) × (μ → Plane) => f p.1 * g p.2)
      ((volume.restrict (cells κ L)).prod (volume.restrict (cells μ L))) := Integrable.mul_prod hf hg
  rw [Measure.prod_restrict] at h0
  have h1 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ μ => Plane)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) e).symm
  have h2 := (h1.integrableOn_comp_preimage ((MeasurableEquiv.measurableEmbedding _).comp
    (MeasurableEquiv.measurableEmbedding _))).2 h0
  have h3 : (MeasurableEquiv.sumPiEquivProdPi (fun _ : κ ⊕ μ => Plane) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) e).symm) ⁻¹' (cells κ L ×ˢ cells μ L) =
      cells ι L := by
    ext X
    refine Iff.trans ?_ (e.forall_congr_right (q := fun i => X i ∈ cell L))
    exact (Sum.forall (p := fun s => X (e s) ∈ cell L)).symm
  rw [h3] at h2
  exact h2

theorem normSq_tensor (e : κ ⊕ μ ≃ ι) (f : (κ → Plane) → ℝ) (g : (μ → Plane) → ℝ) :
    ∫ X in cells ι L, tensor e f g X ^ 2 =
      (∫ X in cells κ L, f X ^ 2) * ∫ X in cells μ L, g X ^ 2 := by
  simp only [tensor, mul_pow]
  exact setIntegral_mul_split e (fun X => f X ^ 2) fun X => g X ^ 2

/-! ### The Bessel bound -/

omit [Fintype ι] in
theorem isBessel_prod (hL : 0 < L) {α β : Type*} [Fintype α] [Fintype β]
    {ξ : α → (κ → Plane) → ℝ} {η : β → (μ → Plane) → ℝ} (hξ : ∀ a, IsNice L (ξ a))
    (hη : ∀ b, IsNice L (η b)) (hbξ : IsBessel L ξ) (hbη : IsBessel L η) (c : α → β → ℝ) :
    ∫ p in cells κ L ×ˢ cells μ L, (∑ a, ∑ b, c a b * (ξ a p.1 * η b p.2)) ^ 2 ≤
      ∑ a, ∑ b, c a b ^ 2 := by
  set F : (κ → Plane) × (μ → Plane) → ℝ :=
    fun p => (∑ a, ∑ b, c a b * (ξ a p.1 * η b p.2)) ^ 2 with hF
  have hc : Continuous F := by
    have h1 := fun a => (hξ a).continuous
    have h2 := fun b => (hη b).continuous
    fun_prop
  have hi : Integrable F ((volume.restrict (cells κ L)).prod (volume.restrict (cells μ L))) := by
    rw [Measure.prod_restrict]
    refine (hc.continuousOn.integrableOn_compact ((isBounded_cells (ι := κ) hL).isCompact_closure.prod
      (isBounded_cells (ι := μ) hL).isCompact_closure)).mono_set ?_
    exact prod_mono subset_closure subset_closure
  have hn : ∀ a, IsNice L fun Y => ∑ b, c a b * η b Y := fun a =>
    IsNice.sum _ fun b _ => (hη b).const_mul _
  calc ∫ p in cells κ L ×ˢ cells μ L, F p
      = ∫ Y in cells μ L, ∫ X in cells κ L, F (X, Y) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact integral_prod_symm F hi
    _ ≤ ∫ Y in cells μ L, ∑ a, (∑ b, c a b * η b Y) ^ 2 := by
        refine integral_mono hi.integral_prod_right
          (integrable_finsetSum _ fun a _ => (hn a).sq.integrableOn hL) fun Y => ?_
        refine le_trans (le_of_eq ?_) (hbξ fun a => ∑ b, c a b * η b Y)
        refine integral_congr_ae (ae_of_all _ fun X => ?_)
        simp only [hF, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, ∫ Y in cells μ L, (∑ b, c a b * η b Y) ^ 2 :=
        integral_finsetSum _ fun a _ => (hn a).sq.integrableOn hL
    _ ≤ ∑ a, ∑ b, c a b ^ 2 := Finset.sum_le_sum fun a _ => hbη (c a)

/-- The Bessel bound of the products of two families. -/
theorem isBessel_tensor (hL : 0 < L) (e : κ ⊕ μ ≃ ι) {α β : Type*} [Fintype α] [Fintype β]
    {ξ : α → (κ → Plane) → ℝ} {η : β → (μ → Plane) → ℝ} (hξ : ∀ a, IsNice L (ξ a))
    (hη : ∀ b, IsNice L (η b)) (hbξ : IsBessel L ξ) (hbη : IsBessel L η) (c : α → β → ℝ) :
    ∫ X in cells ι L, (∑ a, ∑ b, c a b * tensor e (ξ a) (η b) X) ^ 2 ≤ ∑ a, ∑ b, c a b ^ 2 :=
  (setIntegral_split L (fun p => (∑ a, ∑ b, c a b * (ξ a p.1 * η b p.2)) ^ 2) e).trans_le
    (isBessel_prod hL hξ hη hbξ hbη c)

/-! ### The gradient -/

theorem hasFDerivAt_restr {f : (κ → Plane) → ℝ} (hf : Differentiable ℝ f) (j : κ → ι)
    (X : ι → Plane) :
    HasFDerivAt (fun X : ι → Plane => f fun a => X (j a))
      ((fderiv ℝ f fun a => X (j a)).comp (restr j)) X :=
  (hf (restr j X)).hasFDerivAt.comp X (restr j).hasFDerivAt

omit [Fintype ι] [Fintype κ] in
theorem restr_single [DecidableEq ι] [DecidableEq κ] {j : κ → ι} (hj : Function.Injective j)
    (a : κ) (v : Plane) : restr j (Pi.single (j a) v) = Pi.single a v := by
  funext a'
  rw [restr_apply]
  by_cases h : a' = a
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (hj h')]

omit [Fintype ι] [Fintype κ] in
theorem restr_single_of_ne [DecidableEq ι] {j : κ → ι} {i : ι} (hj : ∀ a, j a ≠ i) (v : Plane) :
    restr j (Pi.single i v) = 0 := by
  funext a'
  rw [restr_apply, Pi.single_eq_of_ne (hj a')]
  rfl

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

theorem gradSq_tensor (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (X : ι → Plane) :
    gradSq (tensor e f g) X =
      gradSq f (fun a => X (e (.inl a))) * g (fun b => X (e (.inr b))) ^ 2 +
        f (fun a => X (e (.inl a))) ^ 2 * gradSq g (fun b => X (e (.inr b))) := by
  have h := ((hasFDerivAt_restr hf (fun a => e (.inl a)) X).mul
    (hasFDerivAt_restr hg (fun b => e (.inr b)) X)).fderiv
  have h' : fderiv ℝ (tensor e f g) X = _ := h
  unfold gradSq
  rw [h', ← e.sum_comp, Fintype.sum_sum_type, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := restr_single (j := fun a : κ => e (.inl a))
      (e.injective.comp Sum.inl_injective) a (EuclideanSpace.single k 1)
    have h2 := restr_single_of_ne (j := fun b : μ => e (.inr b)) (i := e (.inl a))
      (fun b hb => Sum.inr_ne_inl (e.injective hb)) (EuclideanSpace.single k 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, h1, h2, map_zero, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := restr_single (j := fun b : μ => e (.inr b))
      (e.injective.comp Sum.inr_injective) b (EuclideanSpace.single k 1)
    have h2 := restr_single_of_ne (j := fun a : κ => e (.inl a)) (i := e (.inr b))
      (fun a ha => Sum.inl_ne_inr (e.injective ha)) (EuclideanSpace.single k 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, h1, h2, map_zero, smul_eq_mul]
    ring

/-! ### The energy -/

theorem formEnergy_tensor_le (hL : 0 < L) (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ}
    {g : (μ → Plane) → ℝ} (hf : IsNice L f) (hg : IsNice L g) {U : (ι → Plane) → ℝ}
    {U₁ : (κ → Plane) → ℝ} {U₂ : (μ → Plane) → ℝ} (hU : Measurable U) (hU₁ : Measurable U₁)
    (hU₂ : Measurable U₂) {B B₁ B₂ : ℝ} (hB : ∀ X, |U X| ≤ B) (hB₁ : ∀ X, |U₁ X| ≤ B₁)
    (hB₂ : ∀ X, |U₂ X| ≤ B₂)
    (h : ∀ X : ι → Plane, f (fun a => X (e (.inl a))) ≠ 0 → g (fun b => X (e (.inr b))) ≠ 0 →
      U X ≤ U₁ (fun a => X (e (.inl a))) + U₂ fun b => X (e (.inr b))) :
    formEnergy L U (tensor e f g) ≤ formEnergy L U₁ f * (∫ X in cells μ L, g X ^ 2) +
      (∫ X in cells κ L, f X ^ 2) * formEnergy L U₂ g := by
  have hm : formEnergy L U (tensor e f g) ≤ formEnergy L
      (fun X => U₁ (fun a => X (e (.inl a))) + U₂ fun b => X (e (.inr b))) (tensor e f g) := by
    refine formEnergy_mono hL (hf.tensor e hg) hU hB (by fun_prop) (B' := B₁ + B₂)
      (fun X => (abs_add_le _ _).trans (add_le_add (hB₁ _) (hB₂ _))) fun X hX => ?_
    exact h X (left_ne_zero_of_mul hX) (right_ne_zero_of_mul hX)
  have hi₁ := integrableOn_split e (hf.integrableOn_energy hL hU₁ hB₁) (hg.sq.integrableOn hL)
  have hi₂ := integrableOn_split e (hf.sq.integrableOn hL) (hg.integrableOn_energy hL hU₂ hB₂)
  refine hm.trans_eq ?_
  unfold formEnergy
  rw [← setIntegral_mul_split e, ← setIntegral_mul_split e, ← integral_add hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [gradSq_tensor e hf.differentiable hg.differentiable, tensor]
  ring

/-- The Peierls term of a product is at least the product of the Peierls terms. -/
theorem peierlsTerm_mul_le {t : ℝ} (ht : 0 < t) {U₁ f : (κ → Plane) → ℝ} {U₂ g : (μ → Plane) → ℝ}
    {U ζ : (ι → Plane) → ℝ}
    (hn : ∫ X in cells ι L, ζ X ^ 2 = (∫ X in cells κ L, f X ^ 2) * ∫ X in cells μ L, g X ^ 2)
    (he : formEnergy L U ζ ≤ formEnergy L U₁ f * (∫ X in cells μ L, g X ^ 2) +
      (∫ X in cells κ L, f X ^ 2) * formEnergy L U₂ g) :
    peierlsTerm L U₁ t f * peierlsTerm L U₂ t g ≤ peierlsTerm L U t ζ := by
  unfold peierlsTerm
  rw [hn]
  have ha := normSq_nonneg L f
  have hb := normSq_nonneg L g
  generalize (∫ X in cells κ L, f X ^ 2) = na at ha he ⊢
  generalize (∫ X in cells μ L, g X ^ 2) = nb at hb he ⊢
  rcases ha.eq_or_lt with ha | ha
  · simp [← ha]
  rcases hb.eq_or_lt with hb | hb
  · simp [← hb]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_pos ha hb).le
  have h1 : formEnergy L U ζ / (na * nb) ≤ formEnergy L U₁ f / na + formEnergy L U₂ g / nb := by
    rw [div_add_div _ _ ha.ne' hb.ne']
    exact div_le_div_of_nonneg_right he (mul_pos ha hb).le
  nlinarith

end BoseGas2D.Gas.TrialBasic
