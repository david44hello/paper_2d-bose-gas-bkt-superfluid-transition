-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopChainTools

/-!
# The weight of one permutation with an open chain
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.LoopChain

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ)
  (μ₁ : Measure S) (ψ : S → ℝ≥0∞)

/-- The links of a permutation, where the link into the marked point is replaced by `ψ`. -/
def cutLinks {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (π : Equiv.Perm ι) (w : ι → S) :
    ℝ≥0∞ := ∏ i, if π i = a then ψ (w i) else M (w i) (w (π i))

/-- The weight of one permutation. The marked point has the law `μ₁`. -/
def chainWeight (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι) (π : Equiv.Perm ι) : ℝ≥0∞ :=
  ∫⁻ w : ι → S, cutLinks M ψ a π w * boltz E w ∂Measure.pi (mark μ₁ ν a)

/-- The weight of an open chain through all points. -/
def chainLinks (k : ℕ) (w : Fin (k + 1) → S) : ℝ≥0∞ :=
  (∏ i : Fin k, M (w i.castSucc) (w i.succ)) * ψ (w (Fin.last k))

variable {ν M E μ₁ ψ}

theorem measurable_cutLinks (hM : Measurable (Function.uncurry M)) (hψ : Measurable ψ) {ι : Type}
    [Fintype ι] [DecidableEq ι] (a : ι) (π : Equiv.Perm ι) : Measurable (cutLinks M ψ a π) := by
  unfold cutLinks
  refine Finset.measurable_prod _ fun i _ => ?_
  split_ifs
  · exact hψ.comp (measurable_pi_apply i)
  · exact measurable_link hM i (π i)

theorem measurable_chainLinks (hM : Measurable (Function.uncurry M)) (hψ : Measurable ψ) (k : ℕ) :
    Measurable (chainLinks M ψ k) := by
  unfold chainLinks
  exact (Finset.measurable_prod _ fun i _ => measurable_link hM _ _).mul
    (hψ.comp (measurable_pi_apply _))

theorem chainWeight_relabel [SigmaFinite ν] [SigmaFinite μ₁] (ι κ : Type) [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (a : ι) (π : Equiv.Perm ι) :
    chainWeight ν M E μ₁ ψ κ (e a) (e.permCongr π) = chainWeight ν M E μ₁ ψ ι a π := by
  unfold chainWeight
  rw [lintegral_relabel (mark μ₁ ν (e a)) e]
  have hm : (fun i => mark μ₁ ν (e a) (e i)) = mark μ₁ ν a := by
    funext i; simp [mark, e.injective.eq_iff]
  rw [hm]
  refine lintegral_congr fun w => ?_
  rw [boltz_relabel, cutLinks, cutLinks, ← e.prod_comp]
  simp only [permCongr_apply_apply, e.injective.eq_iff, Equiv.symm_apply_apply]

/-- In a rotation the link into the point `0` starts at the last point. -/
theorem cutLinks_finRotate (k : ℕ) (w : Fin (k + 1) → S) :
    cutLinks M ψ 0 (finRotate (k + 1)) w = chainLinks M ψ k w := by
  rw [cutLinks, chainLinks, Fin.prod_univ_castSucc]
  simp [finRotate_castSucc, Fin.succ_ne_zero]

theorem cutLinks_sumCongr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι) (ρ : Equiv.Perm ι) (σ : Equiv.Perm κ) (w : ι ⊕ κ → S) :
    cutLinks M ψ (Sum.inl a) (Equiv.sumCongr ρ σ) w =
      cutLinks M ψ a ρ (fun i => w (Sum.inl i)) * links M σ fun j => w (Sum.inr j) := by
  rw [cutLinks, cutLinks, links, Fintype.prod_sum_type]
  simp

theorem openChain_eq [SigmaFinite ν] [SigmaFinite μ₁] (hM : Measurable (Function.uncurry M))
    (hψ : Measurable ψ) (k : ℕ) :
    openChain ν M μ₁ ψ k = ∫⁻ w, chainLinks M ψ k w ∂Measure.pi (mark μ₁ ν 0) :=
  lintegral_cons μ₁ ν k (measurable_chainLinks hM hψ k)

/-- Without the interaction of the chain, the chain factors out. -/
theorem chainWeight_le [SigmaFinite ν] [SigmaFinite μ₁] (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w') (hψ : Measurable ψ)
    (k m : ℕ) (σ : Equiv.Perm (Fin m)) :
    chainWeight ν M E μ₁ ψ (Fin (k + 1) ⊕ Fin m) (Sum.inl 0)
        (Equiv.sumCongr (finRotate (k + 1)) σ) ≤
      openChain ν M μ₁ ψ k * ∫⁻ w, links M σ w * boltz E w ∂(Measure.pi fun _ => ν) := by
  have hl : (fun i : Fin (k + 1) => mark μ₁ ν (Sum.inl 0 : Fin (k + 1) ⊕ Fin m) (Sum.inl i)) =
      mark μ₁ ν 0 := by funext i; simp [mark]
  have hr : (fun j : Fin m => mark μ₁ ν (Sum.inl 0 : Fin (k + 1) ⊕ Fin m) (Sum.inr j)) =
      fun _ => ν := by funext j; simp [mark]
  have h := lintegral_sum_mul (mark μ₁ ν (Sum.inl 0 : Fin (k + 1) ⊕ Fin m))
    (measurable_chainLinks hM hψ k) ((measurable_links hM σ).mul (measurable_boltz hE))
  rw [hl, hr, ← openChain_eq hM hψ] at h
  refine le_trans (lintegral_mono fun w => ?_) h.le
  rw [cutLinks_sumCongr, cutLinks_finRotate, mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (boltz_le_inr hE0 w) _) _

end BoseGas2D.Gas.LoopChain
