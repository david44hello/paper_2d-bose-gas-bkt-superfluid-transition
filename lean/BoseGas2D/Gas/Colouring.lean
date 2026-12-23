-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
import BoseGas2D.Gas.ColouringCount

/-!
# Localization by colouring

Three functions with `p₀² + p₁² + p₂² = 1` split every state into states in which each particle has
one of three colours and lives in the support of its colour. The kinetic energy changes by the field
`∑_c |∇p_c|²` only.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Products of regions.** For trial functions of two groups of particles whose energies add up, a
Peierls sum is at most the product of the two region partition functions. The functions need the
symmetry within each group only. -/
theorem sum_peierlsTerm_prod_le {L : ℝ} (hL : 0 < L) {i j : ℕ} {D₁ D₂ : Set Plane}
    {U : (Fin i ⊕ Fin j → Plane) → ℝ} {U₁ : (Fin i → Plane) → ℝ} {U₂ : (Fin j → Plane) → ℝ}
    (hUm : Measurable U) (hUb : ∃ B, ∀ X, |U X| ≤ B) (h₁ : IsPotential L U₁) (h₂ : IsPotential L U₂)
    (hsum : ∀ X : Fin i ⊕ Fin j → Plane, (∀ a, X (Sum.inl a) ∈ D₁) → (∀ a, X (Sum.inr a) ∈ D₂) →
      U₁ (X ∘ Sum.inl) + U₂ (X ∘ Sum.inr) ≤ U X)
    {t : ℝ} (ht : 0 < t) {r : ℕ} (ξ : Fin r → (Fin i ⊕ Fin j → Plane) → ℝ)
    (hξ : ∀ a, IsTrial L (Sum.elim (fun _ => D₁) fun _ => D₂) (ξ a)) (hb : IsBessel L ξ)
    (hinv : ∀ a (π₁ : Equiv.Perm (Fin i)) (π₂ : Equiv.Perm (Fin j)) X,
      ξ a (X ∘ Equiv.sumCongr π₁ π₂) = ξ a X) :
    ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤ boseRegion L i D₁ U₁ t * boseRegion L j D₂ U₂ t :=
  Colouring.sum_peierlsTerm_le_mul hL ⊤ ⊤ (fun _ _ _ => rfl) (fun _ _ _ => rfl) hUm hUb h₁.measurable
    h₁.bounded h₂.measurable h₂.bounded hsum ht.le ξ (fun a => Colouring.isTrial_mem (hξ a)) hb
    fun a π₁ _ π₂ _ X => hinv a π₁ π₂ X

/-- **Colouring.** `e` bounds the field `∑_c |∇p_c|²`, and the energy of a coloured configuration is
at least the sum of the energies `U_c` of the three colours. -/
theorem boseTrace_le_sum_colour {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) (p : Fin 3 → Plane → ℝ)
    (hp : ∀ c, ContDiff ℝ 1 (p c)) (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x)
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) {e : Plane → ℝ}
    (he : ∀ x, ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 ≤ e x) (Uc : Fin 3 → ∀ i, (Fin i → Plane) → ℝ)
    (hUc : ∀ c i, IsPotential L (Uc c i))
    (hsum : ∀ (n₀ n₁ n₂ : ℕ) (σ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ ≃ Fin n) (X : Fin n → Plane),
      (∀ a, p 0 (X (σ (Sum.inl a))) ≠ 0) → (∀ a, p 1 (X (σ (Sum.inr (Sum.inl a)))) ≠ 0) →
      (∀ a, p 2 (X (σ (Sum.inr (Sum.inr a)))) ≠ 0) →
        Uc 0 n₀ (fun a => X (σ (Sum.inl a))) + Uc 1 n₁ (fun a => X (σ (Sum.inr (Sum.inl a)))) +
          Uc 2 n₂ (fun a => X (σ (Sum.inr (Sum.inr a)))) ≤ U X - ∑ i, e (X i)) :
    ENNReal.ofReal (boseTrace L n U t) ≤
      ∑ k ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun k => k.1 + k.2 ≤ n,
        boseRegion L k.1 {x | p 0 x ≠ 0} (Uc 0 k.1) t * boseRegion L k.2 {x | p 1 x ≠ 0} (Uc 1 k.2) t *
          boseRegion L (n - k.1 - k.2) {x | p 2 x ≠ 0} (Uc 2 (n - k.1 - k.2)) t := by
  classical
  set K := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun k => k.1 + k.2 ≤ n with hK
  set R : ℝ≥0∞ := ∑ k ∈ K, boseRegion L k.1 {x | p 0 x ≠ 0} (Uc 0 k.1) t *
    boseRegion L k.2 {x | p 1 x ≠ 0} (Uc 1 k.2) t *
      boseRegion L (n - k.1 - k.2) {x | p 2 x ≠ 0} (Uc 2 (n - k.1 - k.2)) t with hR
  rcases eq_or_ne R ⊤ with hRt | hRt
  · rw [hRt]; exact le_top
  obtain ⟨B, hB⟩ := hU.bounded
  rw [ENNReal.ofReal_le_iff_le_toReal hRt]
  refine symTrace_le_of_forall_family hL _ hU.measurable hB hU.periodic
    (fun π _ X => hU.symm π X) ht fun r φ hφ _ hφs ho => ?_
  rw [← ENNReal.ofReal_le_iff_le_toReal hRt]
  -- the potential, lowered by the field
  let V : (Fin n → Plane) → ℝ := fun X => U X - Colouring.fieldSum p X
  have hV : Measurable V := hU.measurable.sub (Colouring.measurable_fieldSum hp)
  have hVB : ∃ B, ∀ X, |V X| ≤ B := by
    obtain ⟨B₂, h₂⟩ := Colouring.exists_abs_fieldSum_le (ι := Fin n) hL hp hpp
    exact ⟨B + B₂, fun X => (abs_sub _ _).trans (add_le_add (hB X) (h₂ X))⟩
  have hVs : ∀ (π : Equiv.Perm (Fin n)) X, V (X ∘ π) = V X := fun π X => by
    change U (X ∘ π) - ∑ i, Colouring.field p (X (π i)) = U X - ∑ i, Colouring.field p (X i)
    rw [hU.symm π X, Equiv.sum_comp π fun i => Colouring.field p (X i)]
  -- the family
  have hmem : ∀ a, φ a ∈ Colouring.trialSpan L fun _ => univ := fun a => by
    obtain ⟨r', g, h1, h2, h3⟩ := hφ a
    exact Colouring.isTrial_mem ⟨r', g, fun l i => (h1 l i).of_le le_top, h2,
      fun l i x hx => absurd (mem_univ x) hx, h3⟩
  have hφc : ∀ a, ContDiff ℝ 1 (φ a) := fun a => Colouring.trialSpan_le_smooth L _ (hmem a)
  have hφs' : ∀ a (π : Equiv.Perm (Fin n)) X, φ a (X ∘ π) = φ a X := fun a π X =>
    hφs a π (Subgroup.mem_top π) X
  have hb : IsBessel L φ := by
    refine (Colouring.isBessel_iff hL fun a => (⟨φ a, hφc a⟩ : Colouring.smooth (Fin n))).2
      fun d => le_of_eq ?_
    rw [Colouring.form_expand (Colouring.ipL (Fin n) hL) _ (fun _ => 1) fun a a' => ho a a']
    simp
  -- Jensen's inequality over the colourings
  have hJ : ∀ a, Real.exp (-t * formEnergy L U (φ a)) ≤
      ∑ s : Fin n → Fin 3, peierlsTerm L V t (Colouring.col p s (φ a)) := by
    intro a
    have h1 : Colouring.ip L (φ a) (φ a) = 1 := by simpa [Colouring.ip] using ho a a
    have h2 : Real.exp (-t * formEnergy L U (φ a)) =
        Colouring.pterm t (Colouring.ip L (φ a) (φ a)) (Colouring.en L U (φ a) (φ a)) := by
      rw [h1, Colouring.en_self]
      simp [Colouring.pterm]
    rw [h2, ← Colouring.sum_ip_col hL hp hp1 (hφc a),
      ← Colouring.sum_en_col hL hp hpp hp1 hU.measurable hU.bounded (hφc a)]
    simp only [Colouring.peierlsTerm_eq]
    refine Colouring.pterm_sum_le _ _ _ (fun s _ => Colouring.ip_self_nonneg L _) fun s _ hs => ?_
    have h3 : Colouring.col p s (φ a) = 0 := Colouring.eq_zero_of_integral_sq hL
      (Colouring.contDiff_col hp s (hφc a)).continuous
      (Colouring.isPeriodic_of_mem (Colouring.col_mem hp hpp s (hmem a))) hs
    rw [h3]
    simpa using Colouring.en_smul L 0 (fun X => U X - Colouring.fieldSum p X)
      (f := (0 : (Fin n → Plane) → ℝ)) (g := 0) contDiff_const
  -- the colourings are sorted by the numbers of the colours
  have hcount : ∀ s : Fin n → Fin 3, Colouring.counts s ∈ K := fun s => by
    have := Colouring.card_add_card_add_card s
    rw [hK, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    unfold Colouring.counts
    simp only
    omega
  have hsplit : ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤
      ∑ k ∈ K, ∑ a, ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 3 => Colouring.counts s = k),
        peierlsTerm L V t (Colouring.col p s (φ a)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun a _ => (hJ a).trans (le_of_eq ?_)
    exact (Finset.sum_fiberwise_of_maps_to (fun s _ => hcount s) _).symm
  refine (ENNReal.ofReal_le_ofReal hsplit).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun s _ => by
      rw [Colouring.peierlsTerm_eq]
      exact Colouring.pterm_nonneg _ (Colouring.ip_self_nonneg L _)]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkn : k.1 + k.2 ≤ n := (Finset.mem_filter.1 hk).2
  have hkn' : k.1 + k.2 + (n - k.1 - k.2) = n := by omega
  have τ : Fin k.1 ⊕ Fin k.2 ⊕ Fin (n - k.1 - k.2) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine Colouring.sum_fibre_le hL ht.le p hp hpp hp1 hV hVB hVs (hUc 0 _) (hUc 1 _) (hUc 2 _) τ
    (fun Y hY => ?_) _ (fun s hs => Colouring.exists_equiv_of_counts (Finset.mem_filter.1 hs).2 hkn')
    φ hmem hφs' hb
  have h1 := hsum k.1 k.2 (n - k.1 - k.2) τ (Y ∘ τ.symm)
    (fun a => by simpa [Colouring.col3] using hY (Sum.inl a))
    (fun a => by simpa [Colouring.col3] using hY (Sum.inr (Sum.inl a)))
    (fun a => by simpa [Colouring.col3] using hY (Sum.inr (Sum.inr a)))
  have h2 : Colouring.fieldSum p (Y ∘ τ.symm) ≤ ∑ i, e ((Y ∘ τ.symm) i) :=
    Finset.sum_le_sum fun i _ => (Colouring.field_le p _).trans (he _)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
  change Uc 0 k.1 (fun a => Y (Sum.inl a)) + (Uc 1 k.2 (fun a => Y (Sum.inr (Sum.inl a))) +
    Uc 2 (n - k.1 - k.2) fun a => Y (Sum.inr (Sum.inr a))) ≤
      U (Y ∘ τ.symm) - Colouring.fieldSum p (Y ∘ τ.symm)
  rw [← add_assoc]
  exact h1.trans (sub_le_sub_left h2 _)

end BoseGas2D.Gas
