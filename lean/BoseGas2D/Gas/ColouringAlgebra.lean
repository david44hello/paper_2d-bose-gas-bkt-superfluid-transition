-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Peierls sums in tensor products of quadratic spaces

Jensen's inequality for the terms `N exp(-t E/N)`, the simultaneous diagonalization of two quadratic
forms, and the bound of a Peierls sum in a tensor product by the product of two Peierls sums.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Gas.Colouring

/-! ### The terms of a Peierls sum -/

/-- The term `N exp(-t E/N)`. -/
def pterm (t N E : ℝ) : ℝ := N * Real.exp (-t * (E / N))

theorem pterm_nonneg {t N : ℝ} (E : ℝ) (hN : 0 ≤ N) : 0 ≤ pterm t N E := by
  unfold pterm; positivity

theorem pterm_anti {t N E E' : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) (h : E ≤ E') :
    pterm t N E' ≤ pterm t N E := by
  unfold pterm
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hN
  have := div_le_div_of_nonneg_right h hN
  nlinarith

theorem pterm_mul (t N E c : ℝ) : pterm t (c * N) (c * E) = c * pterm t N E := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [pterm]
  · unfold pterm
    rw [mul_div_mul_left _ _ hc, mul_assoc]

/-- **Jensen's inequality** for the terms of a Peierls sum. -/
theorem pterm_sum_le {α : Type*} (s : Finset α) {t : ℝ} (N E : α → ℝ) (hN : ∀ i ∈ s, 0 ≤ N i)
    (h0 : ∀ i ∈ s, N i = 0 → E i = 0) :
    pterm t (∑ i ∈ s, N i) (∑ i ∈ s, E i) ≤ ∑ i ∈ s, pterm t (N i) (E i) := by
  rcases (Finset.sum_nonneg hN).eq_or_lt with hS | hS
  · rw [← hS]
    simpa [pterm] using Finset.sum_nonneg fun i hi => pterm_nonneg (t := t) (E i) (hN i hi)
  set S := ∑ i ∈ s, N i with hSdef
  have h1 : ∑ i ∈ s, N i / S = 1 := by rw [← Finset.sum_div, div_self hS.ne']
  have hJ := convexOn_exp.map_sum_le (t := s) (w := fun i => N i / S)
    (p := fun i => -t * (E i / N i)) (fun i hi => div_nonneg (hN i hi) hS.le) h1
    (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hJ
  have h2 : ∑ i ∈ s, N i / S * (-t * (E i / N i)) = -t * ((∑ i ∈ s, E i) / S) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases eq_or_ne (N i) 0 with h | h
    · simp [h, h0 i hi h]
    · field_simp
  rw [h2] at hJ
  have h3 := mul_le_mul_of_nonneg_left hJ hS.le
  refine h3.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pterm
  rw [← mul_assoc, mul_div_cancel₀ _ hS.ne']

/-! ### Diagonalization -/

/-- Two symmetric forms on a real vector space of finite dimension, the first one positive definite,
have a common orthogonal basis. -/
theorem exists_diag {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x) (hQ : ∀ x y, Q x y = Q y x)
    (hpos : ∀ x, 0 ≤ B x x) (hdef : ∀ x, B x x = 0 → x = 0) :
    ∃ (m : ℕ) (e : Fin m → V), (∀ i j, B (e i) (e j) = if i = j then 1 else 0) ∧
      (∀ i j, i ≠ j → Q (e i) (e j) = 0) ∧ ∀ x, x = ∑ i, B (e i) x • e i := by
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hB y x
      re_inner_nonneg := fun x => by simpa using hpos x
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => hdef x hx }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hin : ∀ x y : V, inner ℝ x y = B x y := fun _ _ => rfl
  let b := stdOrthonormalBasis ℝ V
  let T : V →ₗ[ℝ] V := ∑ i, (Q.flip (b i)).smulRight (b i)
  have hT : ∀ x y, inner ℝ (T x) y = Q x y := by
    intro x y
    have h1 : T x = ∑ i, Q x (b i) • b i := by simp [T]
    conv_rhs => rw [← b.sum_repr y]
    rw [h1, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, map_smul, smul_eq_mul, b.repr_apply_apply, mul_comm]
  have hsym : T.IsSymmetric := fun x y => by
    rw [hT, hQ, ← hT, real_inner_comm]
  let e := hsym.eigenvectorBasis rfl
  refine ⟨_, e, fun i j => ?_, fun i j hij => ?_, fun x => ?_⟩
  · rw [← hin]
    exact orthonormal_iff_ite.1 e.orthonormal i j
  · rw [← hT, hsym.apply_eigenvectorBasis rfl i]
    rw [real_inner_smul_left, orthonormal_iff_ite.1 e.orthonormal i j]
    simp [hij]
  · conv_lhs => rw [← e.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply, hin]

/-! ### Expansions in an orthogonal family -/

section Expand

variable {P β : Type*} [AddCommGroup P] [Module ℝ P] [Fintype β] [DecidableEq β]

theorem form_expand (Q : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (E : β → P) (Λ : β → ℝ)
    (h : ∀ p q, Q (E p) (E q) = if p = q then Λ p else 0) (c : β → ℝ) :
    Q (∑ p, c p • E p) (∑ p, c p • E p) = ∑ p, c p ^ 2 * Λ p := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, h]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- A Peierls sum of a family with the Bessel bound one, in an orthogonal basis. -/
theorem sum_pterm_le_basis (B Q : P →ₗ[ℝ] P →ₗ[ℝ] ℝ) (E : β → P) (Λ : β → ℝ)
    (hB : ∀ p q, B (E p) (E q) = if p = q then 1 else 0)
    (hQ : ∀ p q, Q (E p) (E q) = if p = q then Λ p else 0)
    {α : Type*} [Fintype α] (ξ : α → P) (c : α → β → ℝ) (hc : ∀ a, ξ a = ∑ p, c a p • E p)
    (hb : ∀ d : α → ℝ, B (∑ a, d a • ξ a) (∑ a, d a • ξ a) ≤ ∑ a, d a ^ 2) (t : ℝ) :
    ∑ a, pterm t (B (ξ a) (ξ a)) (Q (ξ a) (ξ a)) ≤ ∑ p, Real.exp (-t * Λ p) := by
  have hone : ∀ p, ∑ a, c a p ^ 2 ≤ 1 := by
    intro p
    have h1 := hb fun a => c a p
    have h2 : ∑ a, c a p • ξ a = ∑ q, (∑ a, c a p * c a q) • E q := by
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h2, form_expand B E (fun _ => 1) hB] at h1
    simp only [mul_one] at h1
    have h3 : (∑ a, c a p ^ 2) ^ 2 ≤ ∑ q, (∑ a, c a p * c a q) ^ 2 := by
      have := Finset.single_le_sum (f := fun q => (∑ a, c a p * c a q) ^ 2)
        (fun q _ => sq_nonneg _) (Finset.mem_univ p)
      simpa only [← sq] using this
    nlinarith [h3.trans h1]
  calc ∑ a, pterm t (B (ξ a) (ξ a)) (Q (ξ a) (ξ a))
      ≤ ∑ a, ∑ p, c a p ^ 2 * Real.exp (-t * Λ p) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hc a, form_expand B E (fun _ => 1) hB, form_expand Q E Λ hQ]
        simp only [mul_one]
        refine (pterm_sum_le _ _ _ (fun _ _ => sq_nonneg _) fun p _ h => by simp [h]).trans
          (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        have := pterm_mul t 1 (Λ p) (c a p ^ 2)
        rw [mul_one] at this
        rw [this]
        simp [pterm]
    _ = ∑ p, (∑ a, c a p ^ 2) * Real.exp (-t * Λ p) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ p, Real.exp (-t * Λ p) := Finset.sum_le_sum fun p _ =>
        mul_le_of_le_one_left (Real.exp_pos _).le (hone p)

end Expand

/-! ### Tensor products -/

/-- A Peierls sum in a tensor product, for the sum of two energies, is at most the product of two
Peierls sums of orthonormal families of the factors. -/
theorem exists_families_of_tensor {A₁ A₂ P : Type*} [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂]
    [Module ℝ A₂] [AddCommGroup P] [Module ℝ P] (V₁ : Submodule ℝ A₁) (V₂ : Submodule ℝ A₂)
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (τ : A₁ →ₗ[ℝ] A₂ →ₗ[ℝ] P)
    (B₁ Q₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] ℝ) (B₂ Q₂ : A₂ →ₗ[ℝ] A₂ →ₗ[ℝ] ℝ) (B Q : P →ₗ[ℝ] P →ₗ[ℝ] ℝ)
    (hB₁ : ∀ x y, B₁ x y = B₁ y x) (hQ₁ : ∀ x y, Q₁ x y = Q₁ y x) (hp₁ : ∀ x, 0 ≤ B₁ x x)
    (hd₁ : ∀ x ∈ V₁, B₁ x x = 0 → x = 0)
    (hB₂ : ∀ x y, B₂ x y = B₂ y x) (hQ₂ : ∀ x y, Q₂ x y = Q₂ y x) (hp₂ : ∀ x, 0 ≤ B₂ x x)
    (hd₂ : ∀ x ∈ V₂, B₂ x x = 0 → x = 0)
    (hB : ∀ x x' y y', B (τ x y) (τ x' y') = B₁ x x' * B₂ y y')
    (hQ : ∀ x x' y y', Q (τ x y) (τ x' y') = Q₁ x x' * B₂ y y' + B₁ x x' * Q₂ y y')
    {α : Type*} [Fintype α] (ξ : α → P)
    (hξ : ∀ a, ∃ (r : ℕ) (ψ : Fin r → V₁) (χ : Fin r → V₂), ξ a = ∑ l, τ (ψ l) (χ l))
    (hb : ∀ d : α → ℝ, B (∑ a, d a • ξ a) (∑ a, d a • ξ a) ≤ ∑ a, d a ^ 2) (t : ℝ) :
    ∃ (m₁ m₂ : ℕ) (e₁ : Fin m₁ → V₁) (e₂ : Fin m₂ → V₂),
      (∀ i j, B₁ (e₁ i) (e₁ j) = if i = j then 1 else 0) ∧
      (∀ i j, B₂ (e₂ i) (e₂ j) = if i = j then 1 else 0) ∧
      ∑ a, pterm t (B (ξ a) (ξ a)) (Q (ξ a) (ξ a)) ≤
        (∑ i, Real.exp (-t * Q₁ (e₁ i) (e₁ i))) * ∑ i, Real.exp (-t * Q₂ (e₂ i) (e₂ i)) := by
  obtain ⟨m₁, e₁, ho₁, hq₁, hx₁⟩ := exists_diag (B₁.domRestrict₁₂ V₁ V₁) (Q₁.domRestrict₁₂ V₁ V₁)
    (fun x y => hB₁ x y) (fun x y => hQ₁ x y) (fun x => hp₁ x)
    (fun x hx => Subtype.ext (hd₁ x x.2 hx))
  obtain ⟨m₂, e₂, ho₂, hq₂, hx₂⟩ := exists_diag (B₂.domRestrict₁₂ V₂ V₂) (Q₂.domRestrict₁₂ V₂ V₂)
    (fun x y => hB₂ x y) (fun x y => hQ₂ x y) (fun x => hp₂ x)
    (fun x hx => Subtype.ext (hd₂ x x.2 hx))
  simp only [LinearMap.domRestrict₁₂_apply] at ho₁ hq₁ hx₁ ho₂ hq₂ hx₂
  refine ⟨m₁, m₂, e₁, e₂, ho₁, ho₂, ?_⟩
  have hc : ∀ a, ∃ c : Fin m₁ × Fin m₂ → ℝ, ξ a = ∑ p, c p • τ (e₁ p.1) (e₂ p.2) := by
    intro a
    obtain ⟨r, ψ, χ, h⟩ := hξ a
    refine ⟨fun p => ∑ l, B₁ (e₁ p.1) (ψ l) * B₂ (e₂ p.2) (χ l), ?_⟩
    rw [h]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (ψ l : A₁) = ∑ i, B₁ (e₁ i) (ψ l) • (e₁ i : A₁) := by
      have := congrArg (Submodule.subtype V₁) (hx₁ (ψ l))
      simpa using this
    have h2 : (χ l : A₂) = ∑ i, B₂ (e₂ i) (χ l) • (e₂ i : A₂) := by
      have := congrArg (Submodule.subtype V₂) (hx₂ (χ l))
      simpa using this
    conv_lhs => rw [h1, h2]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
  choose c hc using hc
  have hmain := sum_pterm_le_basis B Q (fun p : Fin m₁ × Fin m₂ => τ (e₁ p.1) (e₂ p.2))
    (fun p => Q₁ (e₁ p.1) (e₁ p.1) + Q₂ (e₂ p.2) (e₂ p.2)) ?_ ?_ ξ c hc hb t
  · refine hmain.trans (le_of_eq ?_)
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_add, mul_add]
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [hB, ho₁, ho₂, Prod.mk.injEq]
    by_cases h1 : i = i' <;> by_cases h2 : j = j' <;> simp [h1, h2]
  · rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [hQ, ho₁, ho₂, Prod.mk.injEq]
    by_cases h1 : i = i'
    · subst h1
      by_cases h2 : j = j'
      · subst h2; simp
      · simp [h2, hq₂ j j' h2]
    · simp [h1, hq₁ i i' h1]

end BoseGas2D.Gas.Colouring
