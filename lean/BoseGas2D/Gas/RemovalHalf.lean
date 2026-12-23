-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
public import BoseGas2D.Gas.ColouringForms
public import BoseGas2D.Gas.ColouringAlgebra
public import BoseGas2D.Gas.ColouringTensor

/-!
# Products of two groups of particles with half of a kinetic energy

For two groups of particles, whose energies add up, a Peierls sum is at most the product of the partition
functions of the groups. Here the second group has half of its kinetic energy only.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Colouring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The product of the gradients in the positions of the second group. -/
def gdotR (f g : (ι ⊕ κ → Plane) → ℝ) (X : ι ⊕ κ → Plane) : ℝ :=
  ∑ i : κ, ∑ k, pd (Sum.inr i) k f X * pd (Sum.inr i) k g X

/-- The kinetic energy of the second group. -/
def kinR (L : ℝ) (f g : (ι ⊕ κ → Plane) → ℝ) : ℝ := ∫ X in cells (ι ⊕ κ) L, gdotR f g X

theorem continuous_gdotR {f g : (ι ⊕ κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (gdotR f g) := by
  unfold gdotR
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (continuous_pd _ k hf).mul (continuous_pd _ k hg)

omit [Fintype ι] in
theorem gdotR_comm (f g : (ι ⊕ κ → Plane) → ℝ) (X : ι ⊕ κ → Plane) :
    gdotR f g X = gdotR g f X := by
  simp only [gdotR, mul_comm]

theorem kinR_comm (L : ℝ) (f g : (ι ⊕ κ → Plane) → ℝ) : kinR L f g = kinR L g f := by
  simp only [kinR, gdotR_comm f g]

theorem kinR_add {L : ℝ} (hL : 0 < L) {f f' g : (ι ⊕ κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) :
    kinR L (f + f') g = kinR L f g + kinR L f' g := by
  unfold kinR
  rw [← integral_add (integrableOn_cells hL (continuous_gdotR hf hg))
    (integrableOn_cells hL (continuous_gdotR hf' hg))]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [gdotR, pd_add _ _ hf hf', add_mul, Finset.sum_add_distrib]

theorem kinR_smul (L c : ℝ) {f g : (ι ⊕ κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    kinR L (c • f) g = c * kinR L f g := by
  unfold kinR
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [gdotR, pd_smul _ _ c hf, mul_assoc, Finset.mul_sum]

variable (ι κ) in
/-- The kinetic energy of the second group as a bilinear form. -/
def kinRL {L : ℝ} (hL : 0 < L) : smooth (ι ⊕ κ) →ₗ[ℝ] smooth (ι ⊕ κ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => kinR L (f : (ι ⊕ κ → Plane) → ℝ) g)
    (fun f f' g => kinR_add hL f.2 f'.2 g.2) (fun c f g => kinR_smul L c f.2)
    (fun f g g' => by
      rw [kinR_comm, kinR_comm L (f : (ι ⊕ κ → Plane) → ℝ), kinR_comm L (f : (ι ⊕ κ → Plane) → ℝ)]
      exact kinR_add hL g.2 g'.2 f.2)
    (fun c f g => by
      rw [kinR_comm, kinR_comm L (f : (ι ⊕ κ → Plane) → ℝ)]
      exact kinR_smul L c g.2)

@[simp] theorem kinRL_apply {L : ℝ} (hL : 0 < L) (f g : smooth (ι ⊕ κ)) :
    kinRL ι κ hL f g = kinR L (f : (ι ⊕ κ → Plane) → ℝ) g := rfl

theorem kinR_tens {L : ℝ} {f f' : (ι → Plane) → ℝ} {g g' : (κ → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) (hg' : ContDiff ℝ 1 g') :
    kinR L (tens f g) (tens f' g') = ip L f f' * en L (fun _ => 0) g g' := by
  unfold kinR ip en
  rw [← integral_cells_sum]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [gdotR, pd_tens_inr hf hg, pd_tens_inr hf' hg', gdot, zero_mul, add_zero,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem exists_bound_zero : ∃ B : ℝ, ∀ X : κ → Plane, |(fun _ : κ → Plane => (0 : ℝ)) X| ≤ B :=
  ⟨0, fun _ => by simp⟩

/-- **Products of two groups**, the second one with half of its kinetic energy. -/
theorem sum_pterm_half_le {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι))
    (H : Subgroup (Equiv.Perm κ)) {D₁ : ι → Set Plane} {D₂ : κ → Set Plane}
    (hD₁ : ∀ π ∈ G, ∀ i, D₁ (π i) = D₁ i) (hD₂ : ∀ π ∈ H, ∀ i, D₂ (π i) = D₂ i)
    {U₁ : (ι → Plane) → ℝ} (hU₁ : Measurable U₁) (hB₁ : ∃ B, ∀ X, |U₁ X| ≤ B)
    {t : ℝ} {α : Type*} [Fintype α] (ξ : α → (ι ⊕ κ → Plane) → ℝ)
    (hξ : ∀ a, ξ a ∈ trialSpan L (Sum.elim D₁ D₂)) (hb : IsBessel L ξ)
    (hinv : ∀ a, ∀ π₁ ∈ G, ∀ π₂ ∈ H, ∀ X, ξ a (X ∘ Equiv.sumCongr π₁ π₂) = ξ a X) :
    ENNReal.ofReal (∑ a, pterm t (ip L (ξ a) (ξ a))
      (en L (fun X => U₁ (X ∘ Sum.inl)) (ξ a) (ξ a) - 2⁻¹ * kinR L (ξ a) (ξ a))) ≤
      regionTrace L G D₁ U₁ t * regionTrace L H D₂ (fun _ => 0) (t / 2) := by
  have hsm : ∀ a, ξ a ∈ smooth (ι ⊕ κ) := fun a => trialSpan_le_smooth L _ (hξ a)
  let ξ' : α → smooth (ι ⊕ κ) := fun a => ⟨ξ a, hsm a⟩
  let U' : (ι ⊕ κ → Plane) → ℝ := fun X => U₁ (X ∘ Sum.inl)
  have hU' : Measurable U' := hU₁.comp (resL Sum.inl).continuous.measurable
  have hB' : ∃ B, ∀ X, |U' X| ≤ B := hB₁.imp fun B hB X => hB _
  have h0m : Measurable fun _ : κ → Plane => (0 : ℝ) := measurable_const
  have h0B := exists_bound_zero (κ := κ)
  -- the finite dimensional spaces of factors
  choose r ψ χ hψ hχ hdec using fun a => exists_tens_symm hD₁ hD₂ (hξ a) (hinv a)
  have hsψ : ∀ a l, ψ a l ∈ smooth ι := fun a l => trialSpan_le_smooth L _ (hψ a l).1
  have hsχ : ∀ a l, χ a l ∈ smooth κ := fun a l => trialSpan_le_smooth L _ (hχ a l).1
  let V₁ : Submodule ℝ (smooth ι) :=
    Submodule.span ℝ (range fun p : Σ a, Fin (r a) => (⟨ψ p.1 p.2, hsψ _ _⟩ : smooth ι))
  let V₂ : Submodule ℝ (smooth κ) :=
    Submodule.span ℝ (range fun p : Σ a, Fin (r a) => (⟨χ p.1 p.2, hsχ _ _⟩ : smooth κ))
  have : FiniteDimensional ℝ V₁ := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have : FiniteDimensional ℝ V₂ := FiniteDimensional.span_of_finite ℝ (finite_range _)
  have hV₁ : ∀ f ∈ V₁, (f : (ι → Plane) → ℝ) ∈ symSpan L G D₁ := by
    have : V₁ ≤ (symSpan L G D₁).comap (smooth ι).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hψ p.1 p.2
    exact fun f hf => this hf
  have hV₂ : ∀ f ∈ V₂, (f : (κ → Plane) → ℝ) ∈ symSpan L H D₂ := by
    have : V₂ ≤ (symSpan L H D₂).comap (smooth κ).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, rfl⟩
      exact hχ p.1 p.2
    exact fun f hf => this hf
  obtain ⟨m₁, m₂, e₁, e₂, ho₁, ho₂, hmain⟩ := exists_families_of_tensor V₁ V₂ (tensL ι κ)
    (ipL ι hL) (enL hL hU₁ hB₁) (ipL κ hL) ((2⁻¹ : ℝ) • enL hL h0m h0B) (ipL (ι ⊕ κ) hL)
    (enL hL hU' hB' - (2⁻¹ : ℝ) • kinRL ι κ hL)
    (fun x y => ip_comm L _ _) (fun x y => en_comm L _ _ _) (fun x => ip_self_nonneg L _)
    (fun x hx h => Subtype.ext (eq_zero_of_integral_sq hL (contDiff_of_mem x.2).continuous
      (isPeriodic_of_mem (hV₁ x hx).1) h))
    (fun x y => ip_comm L _ _)
    (fun x y => by
      simp only [LinearMap.smul_apply, enL_apply]
      rw [en_comm L])
    (fun x => ip_self_nonneg L _)
    (fun x hx h => Subtype.ext (eq_zero_of_integral_sq hL (contDiff_of_mem x.2).continuous
      (isPeriodic_of_mem (hV₂ x hx).1) h))
    (fun x x' y y' => ip_tens L _ _ _ _)
    (fun x x' y y' => by
      have h1 := en_tens hL hU₁ hB₁ h0m h0B x.2 x'.2 y.2 y'.2
      have h2 := kinR_tens (L := L) x.2 x'.2 y.2 y'.2
      simp only [add_zero] at h1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, enL_apply, kinRL_apply, ipL_apply,
        tensL_apply, smul_eq_mul, U', h1, h2]
      ring) ξ'
    (fun a => ⟨r a, fun l => ⟨⟨ψ a l, hsψ a l⟩, Submodule.subset_span ⟨⟨a, l⟩, rfl⟩⟩,
      fun l => ⟨⟨χ a l, hsχ a l⟩, Submodule.subset_span ⟨⟨a, l⟩, rfl⟩⟩,
      Subtype.ext (funext fun X => by
        rw [show ((ξ' a : (ι ⊕ κ → Plane) → ℝ)) X = ξ a X from rfl, hdec a X]
        simp [Finset.sum_apply, tens])⟩)
    ((isBessel_iff hL ξ').1 hb) t
  have h1 : ∀ i, Real.exp (-t * ((2⁻¹ : ℝ) • enL hL h0m h0B) (e₂ i : smooth κ) (e₂ i)) =
      Real.exp (-(t / 2) * en L (fun _ => 0) ((e₂ i : smooth κ) : (κ → Plane) → ℝ)
        ((e₂ i : smooth κ) : (κ → Plane) → ℝ)) := fun i => by
    congr 1
    simp only [LinearMap.smul_apply, enL_apply, smul_eq_mul]
    ring
  simp only [h1] at hmain
  refine (ENNReal.ofReal_le_ofReal hmain).trans ?_
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  exact mul_le_mul'
    (sum_exp_le_regionTrace hL G D₁ U₁ t _ (fun i => hV₁ _ (e₁ i).2) ho₁)
    (sum_exp_le_regionTrace hL H D₂ _ (t / 2) _ (fun i => hV₂ _ (e₂ i).2) ho₂)

end BoseGas2D.Gas.Removal
