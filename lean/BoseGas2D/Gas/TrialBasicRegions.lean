-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TrialBasicSymm

/-!
# Families of product states in two disjoint regions

The symmetrized products of trial functions in two disjoint regions, for all numbers of particles in
the first region, form one family with the Bessel bound one.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TrialBasic

section Blocks

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutations that keep the two groups of particles. -/
@[expose] def block (e : κ ⊕ μ ≃ ι) : Finset (Equiv.Perm ι) :=
  Finset.univ.filter fun σ => ∀ k, (e.symm (σ k)).isLeft = (e.symm k).isLeft

theorem mem_block {e : κ ⊕ μ ≃ ι} {σ : Equiv.Perm ι} :
    σ ∈ block e ↔ ∀ k, (e.symm (σ k)).isLeft = (e.symm k).isLeft := by
  simp [block]

theorem block_nonempty (e : κ ⊕ μ ≃ ι) : (block e).Nonempty := ⟨1, mem_block.2 fun _ => rfl⟩

theorem exists_perm_of_mem_block [Finite κ] [Finite μ] {e : κ ⊕ μ ≃ ι} {σ : Equiv.Perm ι}
    (hσ : σ ∈ block e) : ∃ (σ₁ : Equiv.Perm κ) (σ₂ : Equiv.Perm μ),
      (∀ a, σ (e (.inl a)) = e (.inl (σ₁ a))) ∧ ∀ b, σ (e (.inr b)) = e (.inr (σ₂ b)) := by
  rw [mem_block] at hσ
  set τ : Equiv.Perm (κ ⊕ μ) := (e.trans σ).trans e.symm with hτ
  have hm : Set.MapsTo τ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨a, rfl⟩
    have h := hσ (e (.inl a))
    rw [e.symm_apply_apply, Sum.isLeft_inl, Sum.isLeft_iff] at h
    obtain ⟨a', ha'⟩ := h
    exact ⟨a', ha'.symm⟩
  obtain ⟨⟨σ₁, σ₂⟩, h⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  refine ⟨σ₁, σ₂, fun a => ?_, fun b => ?_⟩
  · have h1 := DFunLike.congr_fun h (.inl a)
    exact (e.symm_apply_eq.1 h1.symm)
  · have h1 := DFunLike.congr_fun h (.inr b)
    exact (e.symm_apply_eq.1 h1.symm)

/-- The particles in `D` are exactly the first group, where `F` is not zero, and `F` does not change
under the permutations that keep the two groups. -/
structure IsGood (e : κ ⊕ μ ≃ ι) (D : Set Plane) (F : (ι → Plane) → ℝ) : Prop where
  inv : ∀ σ ∈ block e, ∀ X : ι → Plane, (F fun i => X (σ i)) = F X
  supp : ∀ X, F X ≠ 0 → ∀ k, X k ∈ D ↔ (e.symm k).isLeft = true

theorem IsGood.isBlock {e : κ ⊕ μ ≃ ι} {D : Set Plane} {F : (ι → Plane) → ℝ} (hF : IsGood e D F) :
    IsBlock (block e) F where
  inv := hF.inv
  disj σ hσ X := by
    by_contra h
    refine hσ (mem_block.2 fun k => ?_)
    have h1 := hF.supp X (left_ne_zero_of_mul h) (σ k)
    have h2 := hF.supp (fun i => X (σ i)) (right_ne_zero_of_mul h) k
    exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

theorem IsGood.sum {e : κ ⊕ μ ≃ ι} {D : Set Plane} {γ : Type*} [Fintype γ]
    {F : γ → (ι → Plane) → ℝ} (hF : ∀ p, IsGood e D (F p)) (c : γ → ℝ) :
    IsGood e D fun X => ∑ p, c p * F p X where
  inv σ hσ X := Finset.sum_congr rfl fun p _ => by rw [(hF p).inv σ hσ X]
  supp X hX := by
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX
    exact (hF p).supp X (right_ne_zero_of_mul hp)

theorem isGood_tensor [Finite κ] [Finite μ] (e : κ ⊕ μ ≃ ι) {D₁ D₂ : Set Plane}
    (hD : Disjoint D₁ D₂) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ}
    (hf : ∀ (σ : Equiv.Perm κ) X, f (X ∘ σ) = f X) (hg : ∀ (σ : Equiv.Perm μ) X, g (X ∘ σ) = g X)
    (hf0 : ∀ X, f X ≠ 0 → ∀ a, X a ∈ D₁) (hg0 : ∀ X, g X ≠ 0 → ∀ b, X b ∈ D₂) :
    IsGood e D₁ (tensor e f g) where
  inv σ hσ X := by
    obtain ⟨σ₁, σ₂, h1, h2⟩ := exists_perm_of_mem_block hσ
    simp only [tensor, h1, h2]
    exact congrArg₂ (· * ·) (hf σ₁ fun a => X (e (.inl a))) (hg σ₂ fun b => X (e (.inr b)))
  supp X hX k := by
    obtain ⟨s, rfl⟩ := e.surjective k
    rw [e.symm_apply_apply]
    rcases s with a | b
    · exact iff_of_true (hf0 _ (left_ne_zero_of_mul hX) a) rfl
    · refine iff_of_false (fun h => ?_) (by simp)
      exact Set.disjoint_left.1 hD h (hg0 _ (right_ne_zero_of_mul hX) b)

omit [DecidableEq ι] in
theorem sum_isLeft [Fintype κ] [Fintype μ] (e : κ ⊕ μ ≃ ι) :
    ∑ k, (if (e.symm k).isLeft = true then 1 else 0) = Fintype.card κ := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [e.symm_apply_apply, Sum.isLeft_inl, Sum.isLeft_inr, ite_true, Bool.false_eq_true,
    ite_false, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one]

/-- Different numbers of particles in `D` give disjoint supports. -/
theorem IsGood.mul_eq_zero {κ' μ' : Type*} [Fintype κ] [Fintype μ] [Fintype κ'] [Fintype μ']
    {e : κ ⊕ μ ≃ ι} {e' : κ' ⊕ μ' ≃ ι} {D : Set Plane} {F F' : (ι → Plane) → ℝ}
    (hF : IsGood e D F) (hF' : IsGood e' D F') (hc : Fintype.card κ ≠ Fintype.card κ')
    (π : Equiv.Perm ι) (X : ι → Plane) : F X * (F' fun i => X (π i)) = 0 := by
  by_contra h
  refine hc ?_
  rw [← sum_isLeft e, ← sum_isLeft e', ← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := hF.supp X (left_ne_zero_of_mul h) (π k)
  have h2 := hF'.supp (fun i => X (π i)) (right_ne_zero_of_mul h) k
  exact if_congr (h1.symm.trans h2) rfl rfl

end Blocks

/-! ### The family of all products -/

section Family

variable {L t : ℝ} {n : ℕ} {U : (Fin n → Plane) → ℝ} {D₁ D₂ : Set Plane} {I : Type*} [Fintype I]
  {k l r s : I → ℕ} (e : ∀ i, Fin (k i) ⊕ Fin (l i) ≃ Fin n)
  {U₁ : ∀ i, (Fin (k i) → Plane) → ℝ} {U₂ : ∀ i, (Fin (l i) → Plane) → ℝ}
  {ξ : ∀ i, Fin (r i) → (Fin (k i) → Plane) → ℝ} {η : ∀ i, Fin (s i) → (Fin (l i) → Plane) → ℝ}

/-- The symmetrized products. -/
@[expose] noncomputable def productState (ξ : ∀ i, Fin (r i) → (Fin (k i) → Plane) → ℝ)
    (η : ∀ i, Fin (s i) → (Fin (l i) → Plane) → ℝ) (x : Σ i, Fin (r i) × Fin (s i)) :
    (Fin n → Plane) → ℝ :=
  fun X => symmFactor (block (e x.1)) * symm (tensor (e x.1) (ξ x.1 x.2.1) (η x.1 x.2.2)) X

omit [Fintype I] in
theorem isGood_trial (hD : Disjoint D₁ D₂)
    (hξ : ∀ i a, IsTrial L (fun _ => D₁) (ξ i a) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (k i)))) (ξ i a))
    (hη : ∀ i b, IsTrial L (fun _ => D₂) (η i b) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (l i)))) (η i b)) (i : I) (a : Fin (r i))
    (b : Fin (s i)) : IsGood (e i) D₁ (tensor (e i) (ξ i a) (η i b)) := by
  refine isGood_tensor (e i) hD (fun σ => (hξ i a).2 σ (Subgroup.mem_top σ))
    (fun σ => (hη i b).2 σ (Subgroup.mem_top σ)) (fun X hX j => ?_) fun X hX j => ?_
  · by_contra hj
    exact hX (isTrial_eq_zero (hξ i a).1 hj)
  · by_contra hj
    exact hX (isTrial_eq_zero (hη i b).1 hj)

theorem isBessel_productState (hL : 0 < L) (hk : Function.Injective k) (hD : Disjoint D₁ D₂)
    (hξ : ∀ i a, IsTrial L (fun _ => D₁) (ξ i a) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (k i)))) (ξ i a))
    (hη : ∀ i b, IsTrial L (fun _ => D₂) (η i b) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (l i)))) (η i b))
    (hbξ : ∀ i, IsBessel L (ξ i)) (hbη : ∀ i, IsBessel L (η i)) :
    IsBessel L (productState e ξ η) := by
  intro c
  have hnξ := fun i a => isNice_of_isTrial (hξ i a).1
  have hnη := fun i b => isNice_of_isTrial (hη i b).1
  have hg := isGood_trial e hD hξ hη
  set T : ∀ i, (Fin n → Plane) → ℝ := fun i X =>
    ∑ p : Fin (r i) × Fin (s i), c ⟨i, p⟩ * tensor (e i) (ξ i p.1) (η i p.2) X with hT
  have hgT : ∀ i, IsGood (e i) D₁ (T i) := fun i =>
    IsGood.sum (fun p : Fin (r i) × Fin (s i) => hg i p.1 p.2) fun p => c ⟨i, p⟩
  have hnT : ∀ i, IsNice L (T i) := fun i =>
    IsNice.sum _ fun p _ => ((hnξ i p.1).tensor (e i) (hnη i p.2)).const_mul _
  have h1 : ∀ X, ∑ x, c x * productState e ξ η x X =
      ∑ i, symmFactor (block (e i)) * symm (T i) X := by
    intro X
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [symm, hT, productState]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum]
    ring
  simp_rw [h1]
  rw [normSq_sum_symm hL (fun i => block_nonempty (e i)) (fun i => (hgT i).isBlock) hnT
    fun i i' hi => (hgT i).mul_eq_zero (hgT i') (by simpa using hk.ne hi), Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := isBessel_tensor hL (e i) (hnξ i) (hnη i) (hbξ i) (hbη i) fun a b => c ⟨i, a, b⟩
  simp only [hT, Fintype.sum_prod_type]
  exact h2

/-- The products of the Peierls sums in two disjoint regions, summed over the number of particles in
the first region, are at most the trace. -/
theorem sum_families_le (hL : 0 < L) (hU : IsPotential L U) (ht : 0 < t) (hD : Disjoint D₁ D₂)
    (hk : Function.Injective k) (h₁ : ∀ i, IsPotential L (U₁ i)) (h₂ : ∀ i, IsPotential L (U₂ i))
    (hsum : ∀ i (X : Fin n → Plane), (∀ a, X (e i (.inl a)) ∈ D₁) → (∀ b, X (e i (.inr b)) ∈ D₂) →
      U X ≤ U₁ i (fun a => X (e i (.inl a))) + U₂ i fun b => X (e i (.inr b)))
    (hξ : ∀ i a, IsTrial L (fun _ => D₁) (ξ i a) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (k i)))) (ξ i a))
    (hη : ∀ i b, IsTrial L (fun _ => D₂) (η i b) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin (l i)))) (η i b))
    (hbξ : ∀ i, IsBessel L (ξ i)) (hbη : ∀ i, IsBessel L (η i)) :
    ∑ i, (∑ a, peierlsTerm L (U₁ i) t (ξ i a)) * ∑ b, peierlsTerm L (U₂ i) t (η i b) ≤
      boseTrace L n U t := by
  have hnξ := fun i a => isNice_of_isTrial (hξ i a).1
  have hnη := fun i b => isNice_of_isTrial (hη i b).1
  have hnT := fun i a b => (hnξ i a).tensor (e i) (hnη i b)
  have hg := isGood_trial e hD hξ hη
  refine le_trans ?_ (sum_peierlsTerm_le hL hU ht (ξ := productState e ξ η)
    (fun x => (hnT x.1 x.2.1 x.2.2).symm.const_mul _)
    (fun x π hπ X => congrArg (fun y => symmFactor (block (e x.1)) * y)
      (isInvariant_symm (tensor (e x.1) (ξ x.1 x.2.1) (η x.1 x.2.2)) ⊤ π hπ X))
    (isBessel_productState e hL hk hD hξ hη hbξ hbη))
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  obtain ⟨B, hB⟩ := hU.bounded
  obtain ⟨B₁, hB₁⟩ := (h₁ i).bounded
  obtain ⟨B₂, hB₂⟩ := (h₂ i).bounded
  refine peierlsTerm_mul_le ht ?_ ?_
  · exact (normSq_symmFactor hL (block_nonempty (e i)) (hg i a b).isBlock (hnT i a b)).trans
      (normSq_tensor (e i) _ _)
  · refine (formEnergy_symmFactor hL (block_nonempty (e i)) (hg i a b).isBlock (hnT i a b)
      hU.measurable hB fun π X => hU.symm π X).trans_le ?_
    refine formEnergy_tensor_le hL (e i) (hnξ i a) (hnη i b) hU.measurable (h₁ i).measurable
      (h₂ i).measurable hB hB₁ hB₂ fun X hX hY => hsum i X (fun j => ?_) fun j => ?_
    · by_contra hj
      exact hX (isTrial_eq_zero (hξ i a).1 hj)
    · by_contra hj
      exact hY (isTrial_eq_zero (hη i b).1 hj)

end Family

/-! ### Sums of suprema -/

theorem sum_iSup_add_le {I : Type*} [DecidableEq I] {R : I → Type*} [∀ i, Nonempty (R i)]
    {F : ∀ i, R i → ℝ≥0∞} {Z : ℝ≥0∞} (S : Finset I) : ∀ c : ℝ≥0∞,
      (∀ x : ∀ i, R i, ∑ i ∈ S, F i (x i) + c ≤ Z) → ∑ i ∈ S, (⨆ y, F i y) + c ≤ Z := by
  induction S using Finset.induction_on with
  | empty =>
    intro c h
    simpa using h fun i => Classical.arbitrary (R i)
  | insert j S hj ih =>
    intro c h
    rw [Finset.sum_insert hj, add_assoc, ENNReal.iSup_add]
    refine iSup_le fun y => ?_
    rw [add_left_comm]
    refine ih (F j y + c) fun x => ?_
    refine le_trans (le_of_eq ?_) (h (Function.update x j y))
    rw [Finset.sum_insert hj, Function.update_self, add_left_comm, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

theorem sum_iSup_mul_iSup_le {I : Type*} [Fintype I] {P Q : I → Type*} [∀ i, Nonempty (P i)]
    [∀ i, Nonempty (Q i)] {f : ∀ i, P i → ℝ≥0∞} {g : ∀ i, Q i → ℝ≥0∞} {Z : ℝ≥0∞}
    (h : ∀ (p : ∀ i, P i) (q : ∀ i, Q i), ∑ i, f i (p i) * g i (q i) ≤ Z) :
    ∑ i, (⨆ p, f i p) * ⨆ q, g i q ≤ Z := by
  classical
  have h1 : ∀ i, (⨆ p, f i p) * ⨆ q, g i q = ⨆ y : P i × Q i, f i y.1 * g i y.2 := fun i => by
    rw [ENNReal.iSup_mul, iSup_prod]
    simp_rw [ENNReal.mul_iSup]
  simp_rw [h1]
  have h2 := sum_iSup_add_le (F := fun i (y : P i × Q i) => f i y.1 * g i y.2) (Z := Z)
    Finset.univ 0 fun x => by simpa using h (fun i => (x i).1) fun i => (x i).2
  simpa using h2

/-- The families that enter the partition function of a region. -/
@[expose] def Family (L : ℝ) (n : ℕ) (D : Set Plane) : Type :=
  {p : Σ r : ℕ, Fin r → (Fin n → Plane) → ℝ //
    (∀ a, IsTrial L (fun _ => D) (p.2 a) ∧
      IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (p.2 a)) ∧ IsBessel L p.2}

instance (L : ℝ) (n : ℕ) (D : Set Plane) : Nonempty (Family L n D) :=
  ⟨⟨⟨0, fun a => a.elim0⟩, fun a => a.elim0, fun c => by simp⟩⟩

theorem boseRegion_le_iSup (L : ℝ) (n : ℕ) (D : Set Plane) (U : (Fin n → Plane) → ℝ) (t : ℝ) :
    boseRegion L n D U t ≤
      ⨆ p : Family L n D, ENNReal.ofReal (∑ a, peierlsTerm L U t (p.1.2 a)) :=
  regionTrace_le fun r ξ h hb => le_iSup_of_le (⟨⟨r, ξ⟩, h, hb⟩ : Family L n D) le_rfl

/-- Two disjoint regions, for a family of numbers of particles. -/
theorem sum_boseRegion_mul_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {D₁ D₂ : Set Plane} (hD : Disjoint D₁ D₂) {I : Type*} [Fintype I]
    {k l : I → ℕ} (hk : Function.Injective k) (e : ∀ i, Fin (k i) ⊕ Fin (l i) ≃ Fin n)
    {U₁ : ∀ i, (Fin (k i) → Plane) → ℝ} {U₂ : ∀ i, (Fin (l i) → Plane) → ℝ}
    (h₁ : ∀ i, IsPotential L (U₁ i)) (h₂ : ∀ i, IsPotential L (U₂ i))
    (hsum : ∀ i (X : Fin n → Plane), (∀ a, X (e i (.inl a)) ∈ D₁) → (∀ b, X (e i (.inr b)) ∈ D₂) →
      U X ≤ U₁ i (fun a => X (e i (.inl a))) + U₂ i fun b => X (e i (.inr b))) :
    ∑ i, boseRegion L (k i) D₁ (U₁ i) t * boseRegion L (l i) D₂ (U₂ i) t ≤
      ENNReal.ofReal (boseTrace L n U t) := by
  refine (Finset.sum_le_sum fun i _ => mul_le_mul' (boseRegion_le_iSup L (k i) D₁ (U₁ i) t)
    (boseRegion_le_iSup L (l i) D₂ (U₂ i) t)).trans (sum_iSup_mul_iSup_le fun p q => ?_)
  have h0 : ∀ i, 0 ≤ ∑ a, peierlsTerm L (U₁ i) t ((p i).1.2 a) := fun i =>
    Finset.sum_nonneg fun a _ => peierlsTerm_nonneg L _ t _
  have h0' : ∀ i, 0 ≤ ∑ b, peierlsTerm L (U₂ i) t ((q i).1.2 b) := fun i =>
    Finset.sum_nonneg fun a _ => peierlsTerm_nonneg L _ t _
  simp_rw [← ENNReal.ofReal_mul (h0 _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h0 i) (h0' i)]
  exact ENNReal.ofReal_le_ofReal (sum_families_le e hL hU ht hD hk h₁ h₂ hsum
    (ξ := fun i => (p i).1.2) (η := fun i => (q i).1.2) (fun i => (p i).2.1) (fun i => (q i).2.1)
    (fun i => (p i).2.2) fun i => (q i).2.2)

end BoseGas2D.Gas.TrialBasic
