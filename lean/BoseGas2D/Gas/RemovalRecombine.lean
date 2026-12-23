-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.LegsBasic

/-!
# Two regions at a distance beyond the range

The particles in two regions at a distance that is larger than the range of the interaction form states of
the whole system.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold

theorem torusNorm_zero_le (L : ℝ) : torusNorm L 0 ≤ 0 := by
  have h : BddBelow (range fun u : Fin 2 → ℤ => ‖(0 : Plane) + period L u‖) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine (ciInf_le h 0).trans (le_of_eq ?_)
  simp [period_zero]

section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Without interaction between the groups the energies add up. -/
theorem energy_elim {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L : ℝ) (m : ℕ)
    {X : ι → Plane} {Y : κ → Plane} (h : ∀ a b, R < torusNorm L (Y b - X a)) :
    energy v L m (Sum.elim X Y) = energy v L m X + energy v L m Y := by
  have h1 : ∀ a b, v (torusNorm L (Y b - X a)) = 0 := fun a b => hR _ (h a b)
  have h2 : ∀ a b, v (torusNorm L (X a - Y b)) = 0 := fun a b => by
    rw [← neg_sub, torusNorm_neg]
    exact h1 a b
  unfold energy
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ite_false, h1, h2, zero_le, inf_of_le_left, ENNReal.toReal_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  ring

end

/-- **Inside and outside together.** -/
theorem recombine_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ r, R < r → v r = 0) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (q : ℝ) {m n k : ℕ}
    (N : Finset (Fin 2 → ZMod k)) {D₁ D₂ : Set Plane} (hm₁ : MeasurableSet D₁)
    (hm₂ : MeasurableSet D₂) (hsep : ∀ x ∈ D₁, ∀ y ∈ D₂, R < torusNorm L (y - x)) :
    ∑ i ∈ Finset.range (n + 1), boseRegion L i D₁ (fun X => energy v L m X - q * boxCount L k N X) t *
        boseRegion L (n - i) D₂ (fun X => energy v L m X - q * boxCount L k N X) t ≤
      ENNReal.ofReal (boseTrace L n (fun X => energy v L m X - q * boxCount L k N X) t) := by
  have hP : ∀ i, IsPotential L fun X : Fin i → Plane => energy v L m X - q * boxCount L k N X :=
    fun i => isPotential_sub (isPotential_energy hv L m i)
      (isPotential_const_mul (isPotential_boxCount hL k N i) q)
  refine sum_region_mul_region_le hL (hP n) ht ?_ hm₁ hm₂
    (fun i X => energy v L m X - q * boxCount L k N X)
    (fun i X => energy v L m X - q * boxCount L k N X) hP hP ?_
  · rw [Set.disjoint_left]
    intro x h1 h2
    have h3 := hsep x h1 x h2
    rw [sub_self] at h3
    linarith [torusNorm_zero_le L]
  · intro i j hij X Y hX hY
    set σ : Fin i ⊕ Fin j ≃ Fin n := finSumFinEquiv.trans (finCongr hij)
    set V : Fin n → Plane := fun a => (Fin.append X Y : Fin (i + j) → Plane) (Fin.cast hij.symm a)
    have hV : V ∘ σ = Sum.elim X Y := by
      funext a
      rcases a with a | a
      · simp [V, σ]
      · simp [V, σ]
    have h1 : energy v L m V = energy v L m X + energy v L m Y := by
      rw [← energy_comp_equiv v L m σ V, hV]
      exact energy_elim hR L m fun a b => hsep _ (hX a) _ (hY b)
    have h2 : (boxCount L k N V : ℝ) = boxCount L k N X + boxCount L k N Y := by
      have h : ∀ {n : ℕ} (Y : Fin n → Plane),
          (boxCount L k N Y : ℝ) = ∑ i, if boxOf L k (Y i) ∈ N then (1 : ℝ) else 0 := fun Y => by
        unfold boxCount
        rw [Finset.sum_boole]
      rw [h, h, h, ← σ.sum_comp, Fintype.sum_sum_type]
      have h3 : ∀ a, V (σ a) = Sum.elim X Y a := fun a => congrFun hV a
      simp only [h3, Sum.elim_inl, Sum.elim_inr]
    simp only [h1, h2]
    linarith

end BoseGas2D.Gas.Removal
