-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PieceBoundsSplit
import BoseGas2D.Gas.PieceBoundsMask

/-!
# The variance of a piece

At given spectators the choice lemma bounds the variance of the free points. The spectators change
the function of the unlabelled positions only.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex condVariance)

variable {τ : Type} {m n N K M₁ : ℕ} {P : Piece (Fin n) N} {s r₀ ν lam : ℝ}
  {a : Fin n → Fin 2 → ℤ}

/-- If there are no free points, all vertices are flagged. -/
theorem density_mul_eq_zero (hP : IsPiece K M₁ s r₀ ν lam a P) (hM₁ : 1 ≤ M₁)
    (hf : ¬P.free.Nonempty) {c : Finset (Vertex N) → ℝ≥0∞} [NeZero N] (hc : c Finset.univ = 0)
    (L ρ : ℝ) (y : Fin n → Plane) : P.density L ρ y * c (P.flag y) = 0 := by
  by_cases hy : P.weight y = 0
  · simp [Piece.density, hy]
  · have hF : P.flag y = Finset.univ := by
      refine Finset.eq_univ_of_forall fun v => ?_
      by_contra hv
      obtain ⟨I, hI, hcard, _⟩ := hP.supply y hy v hv
      rw [Finset.not_nonempty_iff_eq_empty.1 hf, Finset.subset_empty] at hI
      rw [hI, Finset.card_empty] at hcard
      omega
    rw [hF, hc, mul_zero]

theorem sum_mass_eq_zero [NeZero N] (hP : IsPiece K M₁ s r₀ ν lam a P) (hM₁ : 1 ≤ M₁)
    (hf : ¬P.free.Nonempty) (L ρ p : ℝ) {f : Mask N → ℝ} (h0 : ∀ k, 0 ≤ f k)
    (h1 : f (fun _ => true) = 0) :
    ∑ F, P.mass L ρ F * ENNReal.ofReal (worstMean p F f) = 0 := by
  rw [sum_mass_mul hP L ρ fun F => ENNReal.ofReal (worstMean p F f)]
  have hc : ENNReal.ofReal (worstMean p Finset.univ f) = 0 :=
    ENNReal.ofReal_eq_zero.2 (worstMean_univ_le p h0 h1)
  simp only [density_mul_eq_zero (c := fun F => ENNReal.ofReal (worstMean p F f)) hP hM₁ hf hc,
    lintegral_zero]

/-- Relabelling and shifting the free points. -/
theorem glue_perm {κ ι : Type} (e : κ ⊕ τ ≃ ι) (L : ℝ) (x : κ → Plane) (η : τ → Plane)
    (σ : Equiv.Perm κ) (u : κ → Fin 2 → ℤ) (i : ι) :
    glue e (fun j => x (σ j) + period L (u j)) η i =
      glue e x η (e.permCongr (Equiv.sumCongr σ (Equiv.refl τ)) i) +
        period L ((Sum.elim u 0 : κ ⊕ τ → Fin 2 → ℤ) (e.symm i)) := by
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · simp [Equiv.permCongr_apply]
  · have h : period L 0 = 0 := by ext l; simp [period]
    simp [Equiv.permCongr_apply, h]

/-- The variance at given spectators with the weight `w`. The function `g'` is the function of the
unlabelled positions, less the part of the spectators. -/
theorem variance_at {κ : Type} [Fintype κ] {E : (κ → Plane) → ℝ≥0∞} (hE : Measurable E)
    {G G' : (κ → Plane) → ℝ} (hG : Measurable G') (hGG : ∀ x, G x = G' x) (w : ℝ≥0∞) {c c' : ℝ}
    (hc : c ≤ c')
    (h : ENNReal.ofReal c' * ∫⁻ x, E x ≤ ∫⁻ x, E x * ENNReal.ofReal (G' x ^ 2)) :
    ∫⁻ x, w * E x * ENNReal.ofReal c ≤ ∫⁻ x, w * E x * ENNReal.ofReal (G x ^ 2) := by
  have hm : Measurable fun x => E x * ENNReal.ofReal (G' x ^ 2) :=
    hE.mul (hG.pow_const 2).ennreal_ofReal
  calc ∫⁻ x, w * E x * ENNReal.ofReal c = w * (ENNReal.ofReal c * ∫⁻ x, E x) := by
        rw [lintegral_mul_const _ (hE.const_mul _), lintegral_const_mul _ hE]
        ring
    _ ≤ w * ∫⁻ x, E x * ENNReal.ofReal (G' x ^ 2) := by
        gcongr
        refine le_trans ?_ h
        gcongr
    _ = _ := by
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun x => ?_
        rw [hGG x, mul_assoc]

/-- The function of the unlabelled positions at given spectators. -/
theorem glue_invariant {κ : Type} [Fintype κ] [Fintype τ] (e : κ ⊕ τ ≃ Fin n) (L : ℝ)
    {g : (Fin n → Plane) → ℝ} (hgi : ∀ y (σ : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
      g (fun i => y (σ i) + period L (u i)) = g y) (η : τ → Plane) (x : κ → Plane)
    (σ : Equiv.Perm κ) (u : κ → Fin 2 → ℤ) :
    g (glue e (fun j => x (σ j) + period L (u j)) η) = g (glue e x η) := by
  rw [← hgi (glue e x η) (e.permCongr (Equiv.sumCongr σ (Equiv.refl τ)))
    fun i => (Sum.elim u 0 : κ ⊕ τ → Fin 2 → ℤ) (e.symm i)]
  exact congrArg g (funext fun i => glue_perm e L x η σ u i)

theorem sum_glue {κ : Type} [Fintype κ] [Fintype τ] (e : κ ⊕ τ ≃ Fin n) (L : ℝ) (x : κ → Plane)
    (η : τ → Plane) :
    ∑ i, glue e x η i 0 / L = ∑ j, x j 0 / L + ∑ j, η j 0 / L := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [glue_inl, glue_inr]

theorem measurable_sum_coord {κ : Type} [Fintype κ] (L : ℝ) :
    Measurable fun y : κ → Plane => ∑ i, y i 0 / L :=
  Finset.measurable_fun_sum _ fun i _ => by fun_prop

/-- The variance of a piece with free points. -/
theorem IsSplit.variance [Fintype τ] [NeZero N] {e : Fin (m + 1) ⊕ τ ≃ Fin n} (hsp : IsSplit P e)
    (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ p : ℝ) {f : Mask N → ℝ} (h0 : ∀ k, 0 ≤ f k)
    (hA : ∀ η, specWeight P e η ≠ 0 → ∃ μ : Measure (Mask N), IsFlagLaw p (specFlag P e η) μ ∧
      ∀ g : (Fin (m + 1) → Plane) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (m + 1)))
        (u : Fin (m + 1) → Fin 2 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) →
          ENNReal.ofReal (∫ k, f k ∂μ) * ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y ≤
            ∫⁻ y, exclusionDensity L ρ (specLaw P e η) y *
              ENNReal.ofReal ((∑ i, y i 0 / L - g y) ^ 2))
    {g : (Fin n → Plane) → ℝ} (hg : Measurable g) (hgi : ∀ y (σ : Equiv.Perm (Fin n))
      (u : Fin n → Fin 2 → ℤ), g (fun i => y (σ i) + period L (u i)) = g y) :
    ∑ F, P.mass L ρ F * ENNReal.ofReal (worstMean p F f) ≤
      ∫⁻ y, P.density L ρ y * ENNReal.ofReal ((∑ i, y i 0 / L - g y) ^ 2) := by
  have hD := measurable_density hP L ρ
  have hm1 : Measurable fun y => P.density L ρ y * ENNReal.ofReal (worstMean p (P.flag y) f) :=
    hD.mul (measurable_flag_comp hP fun F => ENNReal.ofReal (worstMean p F f))
  have hm2 : Measurable fun y : Fin n → Plane =>
      P.density L ρ y * ENNReal.ofReal ((∑ i, y i 0 / L - g y) ^ 2) :=
    hD.mul (((measurable_sum_coord L).sub hg).pow_const 2).ennreal_ofReal
  rw [sum_mass_mul hP L ρ fun F => ENNReal.ofReal (worstMean p F f), lintegral_glue e hm1,
    lintegral_glue e hm2]
  refine lintegral_mono fun η => ?_
  simp only [hsp.density_glue hP, (hsp.outside hP _ η).2.2]
  by_cases hη : specWeight P e η = 0
  · simp only [hη, zero_mul, le_refl]
  obtain ⟨μ, hμ, hvar⟩ := hA η hη
  have hE : Measurable (exclusionDensity L ρ (specLaw P e η)) :=
    measurable_exclusionDensity_at L ρ (measurable_specLaw_at hP e η)
  have hgm : Measurable fun x : Fin (m + 1) → Plane => g (glue e x η) - ∑ j, η j 0 / L :=
    (hg.comp (measurable_glue e measurable_id measurable_const)).sub_const _
  refine variance_at (G := fun x => ∑ i, glue e x η i 0 / L - g (glue e x η))
    (G' := fun x => ∑ j, x j 0 / L - (g (glue e x η) - ∑ j, η j 0 / L)) hE
    ((measurable_sum_coord L).sub hgm) (fun x => ?_) _ (worstMean_le h0 hμ)
    (hvar (fun x => g (glue e x η) - ∑ j, η j 0 / L) hgm fun x σ u => ?_)
  · rw [sum_glue]
    ring
  · rw [glue_invariant e L hgi]

end BoseGas2D.Gas.PieceBounds
