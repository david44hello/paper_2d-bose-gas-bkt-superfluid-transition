-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ColouringSplit

/-!
# Colourings with given numbers of particles

All colourings with `n₀`, `n₁`, `n₂` particles of the three colours give, for a symmetric function, the
same part up to the names of the particles. Together they give one state of three groups of particles,
and its Peierls sum is at most the product of three region partition functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Colouring

/-! ### Three groups -/

section Groups

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (ι κ) in
/-- The permutations that keep each of the two groups of particles. -/
def pairGroup : Subgroup (Equiv.Perm (ι ⊕ κ)) := (Equiv.Perm.sumCongrHom ι κ).range

/-- The partition function of two groups of particles whose energies add up. -/
theorem regionTrace_pair_le {L : ℝ} (hL : 0 < L) (D₁ D₂ : Set Plane) {U₁ : (ι → Plane) → ℝ}
    {U₂ : (κ → Plane) → ℝ} (hU₁ : Measurable U₁) (hB₁ : ∃ B, ∀ X, |U₁ X| ≤ B) (hU₂ : Measurable U₂)
    (hB₂ : ∃ B, ∀ X, |U₂ X| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    regionTrace L (pairGroup ι κ) (Sum.elim (fun _ => D₁) fun _ => D₂)
        (fun X => U₁ (X ∘ Sum.inl) + U₂ (X ∘ Sum.inr)) t ≤
      regionTrace L (⊤ : Subgroup (Equiv.Perm ι)) (fun _ => D₁) U₁ t *
        regionTrace L (⊤ : Subgroup (Equiv.Perm κ)) (fun _ => D₂) U₂ t := by
  refine iSup_le fun r => iSup_le fun ξ => iSup_le fun h => iSup_le fun hb => ?_
  refine sum_peierlsTerm_le_mul hL ⊤ ⊤ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    ((hU₁.comp (resL Sum.inl).continuous.measurable).add
      (hU₂.comp (resL Sum.inr).continuous.measurable)) ?_ hU₁ hB₁ hU₂ hB₂
    (fun X _ _ => le_rfl) ht ξ (fun a => isTrial_mem (h a).1) hb
    fun a π₁ _ π₂ _ X => (h a).2 _ ⟨(π₁, π₂), rfl⟩ X
  obtain ⟨B₁, h₁⟩ := hB₁
  obtain ⟨B₂, h₂⟩ := hB₂
  exact ⟨B₁ + B₂, fun X => (abs_add_le _ _).trans (add_le_add (h₁ _) (h₂ _))⟩

end Groups

/-! ### Colourings with given numbers -/

/-- Three groups of particles, one for each colour. -/
abbrev Three (n₀ n₁ n₂ : ℕ) : Type := Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂

/-- The colour of each particle in the three groups. -/
def col3 (n₀ n₁ n₂ : ℕ) : Three n₀ n₁ n₂ → Fin 3 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 2)

/-- The numbers of particles of the first two colours. -/
def counts {n : ℕ} (s : Fin n → Fin 3) : ℕ × ℕ :=
  ((Finset.univ.filter fun i => s i = 0).card, (Finset.univ.filter fun i => s i = 1).card)

theorem card_add_card_add_card {n : ℕ} (s : Fin n → Fin 3) :
    (Finset.univ.filter fun i => s i = 0).card + (Finset.univ.filter fun i => s i = 1).card +
      (Finset.univ.filter fun i => s i = 2).card = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
    (f := s) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

theorem card_col3 (n₀ n₁ n₂ : ℕ) (c : Fin 3) :
    Fintype.card {a // col3 n₀ n₁ n₂ a = c} = ![n₀, n₁, n₂] c := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  fin_cases c <;> simp [col3]

/-- Colourings with the same numbers differ by the names of the particles. -/
theorem exists_equiv_of_counts {n : ℕ} {s : Fin n → Fin 3} {n₀ n₁ n₂ : ℕ} (hs : counts s = (n₀, n₁))
    (hn : n₀ + n₁ + n₂ = n) : ∃ σ : Three n₀ n₁ n₂ ≃ Fin n, ∀ a, s (σ a) = col3 n₀ n₁ n₂ a := by
  have h := card_add_card_add_card s
  simp only [counts, Prod.mk.injEq] at hs
  have hc : ∀ c, Fintype.card {a // col3 n₀ n₁ n₂ a = c} = Fintype.card {i // s i = c} := by
    intro c
    rw [card_col3, Fintype.card_subtype]
    fin_cases c
    · exact hs.1.symm
    · exact hs.2.symm
    · change n₂ = (Finset.univ.filter fun i => s i = 2).card
      omega
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c), fun a => Equiv.ofFiberEquiv_map _ a⟩

theorem peierlsTerm_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (L : ℝ) (σ : κ ≃ ι) (U : (κ → Plane) → ℝ) (t : ℝ) {f : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    peierlsTerm L (fun X => U (X ∘ σ)) t (fun X => f (X ∘ σ)) = peierlsTerm L U t f := by
  rw [peierlsTerm_eq, peierlsTerm_eq, ip_equiv, en_equiv L σ U hf hf]

theorem peierlsTerm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℝ) (U : (ι → Plane) → ℝ)
    (t c : ℝ) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    peierlsTerm L U t (c • f) = c ^ 2 * peierlsTerm L U t f := by
  rw [peierlsTerm_eq, peierlsTerm_eq, en_smul_smul L c U hf, ip_smul_smul, ← sq, pterm_mul]

section Fibre

variable {L : ℝ} {n n₀ n₁ n₂ : ℕ}

/-- A symmetric function as a function of the positions in the three groups. -/
def lift3 (τ : Three n₀ n₁ n₂ ≃ Fin n) (f : (Fin n → Plane) → ℝ) (Y : Three n₀ n₁ n₂ → Plane) : ℝ :=
  f (Y ∘ τ.symm)

theorem lift3_comp (τ σ : Three n₀ n₁ n₂ ≃ Fin n) {f : (Fin n → Plane) → ℝ}
    (hf : ∀ (π : Equiv.Perm (Fin n)) X, f (X ∘ π) = f X) (X : Fin n → Plane) :
    lift3 τ f (X ∘ σ) = f X :=
  hf (τ.symm.trans σ) X

/-- The part of a symmetric function for any colouring is the part of the three groups. -/
theorem col_eq_lift3 (p : Fin 3 → Plane → ℝ) (τ σ : Three n₀ n₁ n₂ ≃ Fin n) {s : Fin n → Fin 3}
    (h : ∀ a, s (σ a) = col3 n₀ n₁ n₂ a) {f : (Fin n → Plane) → ℝ}
    (hf : ∀ (π : Equiv.Perm (Fin n)) X, f (X ∘ π) = f X) :
    col p s f = fun X => col p (col3 n₀ n₁ n₂) (lift3 τ f) (X ∘ σ) := by
  funext X
  rw [← col_equiv p σ h]
  simp only [col, lift3_comp τ σ hf]

/-- The colourings of one kind contribute at most the product of three region partition functions. -/
theorem sum_fibre_le (hL : 0 < L) {t : ℝ} (ht : 0 ≤ t) (p : Fin 3 → Plane → ℝ)
    (hp : ∀ c, ContDiff ℝ 1 (p c)) (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x)
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) {V : (Fin n → Plane) → ℝ} (hV : Measurable V)
    (hB : ∃ B, ∀ X, |V X| ≤ B) (hVs : ∀ (π : Equiv.Perm (Fin n)) X, V (X ∘ π) = V X)
    {U₀ : (Fin n₀ → Plane) → ℝ} {U₁ : (Fin n₁ → Plane) → ℝ} {U₂ : (Fin n₂ → Plane) → ℝ}
    (h₀ : IsPotential L U₀) (h₁ : IsPotential L U₁) (h₂ : IsPotential L U₂)
    (τ : Three n₀ n₁ n₂ ≃ Fin n)
    (hsum : ∀ Y : Three n₀ n₁ n₂ → Plane, (∀ a, p (col3 n₀ n₁ n₂ a) (Y a) ≠ 0) →
      U₀ (Y ∘ Sum.inl) + (U₁ ((Y ∘ Sum.inr) ∘ Sum.inl) + U₂ ((Y ∘ Sum.inr) ∘ Sum.inr)) ≤ lift3 τ V Y)
    (S : Finset (Fin n → Fin 3))
    (hS : ∀ s ∈ S, ∃ σ : Three n₀ n₁ n₂ ≃ Fin n, ∀ a, s (σ a) = col3 n₀ n₁ n₂ a)
    {r : ℕ} (φ : Fin r → (Fin n → Plane) → ℝ) (hφ : ∀ a, φ a ∈ trialSpan L fun _ => univ)
    (hφs : ∀ a (π : Equiv.Perm (Fin n)) X, φ a (X ∘ π) = φ a X) (hb : IsBessel L φ) :
    ENNReal.ofReal (∑ a, ∑ s ∈ S, peierlsTerm L V t (col p s (φ a))) ≤
      boseRegion L n₀ {x | p 0 x ≠ 0} U₀ t * boseRegion L n₁ {x | p 1 x ≠ 0} U₁ t *
        boseRegion L n₂ {x | p 2 x ≠ 0} U₂ t := by
  classical
  -- the part of the three groups
  let T : ((Fin n → Plane) → ℝ) → (Three n₀ n₁ n₂ → Plane) → ℝ := fun f =>
    col p (col3 n₀ n₁ n₂) (lift3 τ f)
  have hlift : ∀ f ∈ trialSpan L (fun _ : Fin n => univ),
      lift3 τ f ∈ trialSpan L fun _ : Three n₀ n₁ n₂ => univ := fun f hf => comp_equiv_mem τ hf
  have hTm : ∀ f ∈ trialSpan L (fun _ : Fin n => univ),
      T f ∈ trialSpan L fun a => {x | p (col3 n₀ n₁ n₂ a) x ≠ 0} := fun f hf =>
    col_mem hp hpp _ (hlift f hf)
  have hTc : ∀ f ∈ trialSpan L (fun _ : Fin n => univ), ContDiff ℝ 1 (T f) := fun f hf =>
    trialSpan_le_smooth L _ (hTm f hf)
  have hD : (fun a => {x | p (col3 n₀ n₁ n₂ a) x ≠ 0}) =
      Sum.elim (fun _ => {x | p 0 x ≠ 0})
        (Sum.elim (fun _ => {x | p 1 x ≠ 0}) fun _ => {x | p 2 x ≠ 0}) := by
    funext a
    rcases a with a | a | a <;> rfl
  -- all colourings of the kind give the same term
  have hterm : ∀ a, ∑ s ∈ S, peierlsTerm L V t (col p s (φ a)) =
      peierlsTerm L (lift3 τ V) t (√(S.card : ℝ) • T (φ a)) := by
    intro a
    rw [peierlsTerm_smul L _ t _ (hTc _ (hφ a)), Real.sq_sqrt (Nat.cast_nonneg _), ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨σ, hσ⟩ := hS s hs
    rw [col_eq_lift3 p τ σ hσ (hφs a), ← peierlsTerm_equiv L σ (lift3 τ V) t (hTc _ (hφ a))]
    congr 1
    funext X
    exact (lift3_comp τ σ hVs X).symm
  simp only [hterm]
  -- the Bessel bound
  have hbess : IsBessel L fun a => √(S.card : ℝ) • T (φ a) := by
    intro d
    let f : (Fin n → Plane) → ℝ := ∑ a, d a • φ a
    have hf : f ∈ trialSpan L fun _ => univ :=
      Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hφ a)
    have hfX : ∀ X, f X = ∑ a, d a * φ a X := fun X => by simp [f, Finset.sum_apply]
    have hfs : ∀ (π : Equiv.Perm (Fin n)) X, f (X ∘ π) = f X := fun π X => by
      simp only [hfX, hφs]
    have hfc : ContDiff ℝ 1 f := trialSpan_le_smooth L _ hf
    have h1 : ∀ Y, ∑ a, d a * (√(S.card : ℝ) • T (φ a)) Y = (√(S.card : ℝ) • T f) Y := fun Y => by
      simp only [T, Pi.smul_apply, smul_eq_mul, col, lift3, hfX, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [h1]
    rw [← ip_self, ip_smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg _), ← nsmul_eq_mul,
      ← Finset.sum_const]
    calc ∑ _s ∈ S, ip L (T f) (T f) = ∑ s ∈ S, ip L (col p s f) (col p s f) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          obtain ⟨σ, hσ⟩ := hS s hs
          rw [col_eq_lift3 p τ σ hσ hfs, ip_equiv L σ (T f) (T f)]
      _ ≤ ∑ s, ip L (col p s f) (col p s f) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ => ip_self_nonneg L _
      _ = ip L f f := sum_ip_col hL hp hp1 hfc
      _ ≤ ∑ a, d a ^ 2 := by
          rw [ip_self]
          simpa only [hfX] using hb d
  -- products of regions, twice
  have hU₁₂ : Measurable fun Y : Fin n₁ ⊕ Fin n₂ → Plane => U₁ (Y ∘ Sum.inl) + U₂ (Y ∘ Sum.inr) :=
    (h₁.measurable.comp (resL Sum.inl).continuous.measurable).add
      (h₂.measurable.comp (resL Sum.inr).continuous.measurable)
  have hB₁₂ : ∃ B, ∀ Y : Fin n₁ ⊕ Fin n₂ → Plane, |U₁ (Y ∘ Sum.inl) + U₂ (Y ∘ Sum.inr)| ≤ B := by
    obtain ⟨B₁, hB₁⟩ := h₁.bounded
    obtain ⟨B₂, hB₂⟩ := h₂.bounded
    exact ⟨B₁ + B₂, fun X => (abs_add_le _ _).trans (add_le_add (hB₁ _) (hB₂ _))⟩
  have hkey := sum_peierlsTerm_le_mul hL (⊤ : Subgroup (Equiv.Perm (Fin n₀)))
    (pairGroup (Fin n₁) (Fin n₂)) (D₁ := fun _ => {x | p 0 x ≠ 0})
    (D₂ := Sum.elim (fun _ => {x | p 1 x ≠ 0}) fun _ => {x | p 2 x ≠ 0}) (fun _ _ _ => rfl)
    (by
      rintro _ ⟨⟨π₁, π₂⟩, rfl⟩ i
      rcases i with i | i <;> rfl)
    (U := lift3 τ V) (hV.comp (resL τ.symm).continuous.measurable) (hB.imp fun B hB Y => hB _)
    h₀.measurable h₀.bounded hU₁₂ hB₁₂
    (fun X hX₀ hX₁ => hsum X fun a => by
      rcases a with a | a | a
      · exact hX₀ a
      · exact hX₁ (Sum.inl a)
      · exact hX₁ (Sum.inr a)) ht
    (fun a => √(S.card : ℝ) • T (φ a))
    (fun a => by
      rw [← hD]
      exact Submodule.smul_mem _ _ (hTm _ (hφ a))) hbess
    (by
      rintro a π₁ - _ ⟨⟨π₂, π₃⟩, rfl⟩ X
      simp only [Pi.smul_apply]
      congr 1
      let ρ : Equiv.Perm (Three n₀ n₁ n₂) := Equiv.sumCongr π₁ (Equiv.sumCongr π₂ π₃)
      have h3 : ∀ b, col3 n₀ n₁ n₂ (ρ b) = col3 n₀ n₁ n₂ b := by
        rintro (b | b | b) <;> rfl
      have h4 : lift3 τ (φ a) (X ∘ ρ) = lift3 τ (φ a) X := by
        have := hφs a ((τ.symm.trans ρ).trans τ) (X ∘ τ.symm)
        rw [lift3, lift3, ← this]
        congr 1
        funext i
        simp
      change col p _ (lift3 τ (φ a)) (X ∘ ρ) = col p _ (lift3 τ (φ a)) X
      rw [← col_equiv p ρ h3]
      simp only [col]
      rw [h4])
  refine hkey.trans ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (regionTrace_pair_le hL _ _ h₁.measurable h₁.bounded h₂.measurable
    h₂.bounded ht)

end Fibre

end BoseGas2D.Gas.Colouring
