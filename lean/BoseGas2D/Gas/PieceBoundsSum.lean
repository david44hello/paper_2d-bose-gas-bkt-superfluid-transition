-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PieceBoundsSplit

/-!
# The unlabelled density of a piece as a sum over the places of the spectators

The sum over all permutations is sorted by the places of the spectators. The sum over the places of
the free points is their density on the torus without labels. The terms with a free point at the
first position bound the overlap of two unlabelled densities from below.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.PieceBounds

variable {ι κ τ : Type}

/-! ### Square roots -/

theorem rpow_half_mul_self (c : ℝ≥0∞) : (c * c) ^ (1 / 2 : ℝ) = c := by
  rw [← pow_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem rpow_half_mul_mul (c x y : ℝ≥0∞) :
    (c * x * (c * y)) ^ (1 / 2 : ℝ) = c * (x * y) ^ (1 / 2 : ℝ) := by
  rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), rpow_half_mul_self]

/-- The inequality of Cauchy and Schwarz for sums. -/
theorem tsum_rpow_half_le {α : Type*} (f g : α → ℝ≥0∞) :
    ∑' i, (f i * g i) ^ (1 / 2 : ℝ) ≤ ((∑' i, f i) * ∑' i, g i) ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have h := ENNReal.inner_le_Lp_mul_Lq S (fun i => f i ^ (1 / 2 : ℝ)) (fun i => g i ^ (1 / 2 : ℝ))
    Real.HolderConjugate.two_two
  have h2 : ∀ c : ℝ≥0∞, (c ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = c := fun c => by
    rw [← ENNReal.rpow_mul]; norm_num
  simp only [h2] at h
  calc ∑ i ∈ S, (f i * g i) ^ (1 / 2 : ℝ)
      = ∑ i ∈ S, f i ^ (1 / 2 : ℝ) * g i ^ (1 / 2 : ℝ) :=
        Finset.sum_congr rfl fun i _ => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    _ ≤ (∑ i ∈ S, f i) ^ (1 / 2 : ℝ) * (∑ i ∈ S, g i) ^ (1 / 2 : ℝ) := h
    _ = ((∑ i ∈ S, f i) * ∑ i ∈ S, g i) ^ (1 / 2 : ℝ) :=
        (ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)).symm
    _ ≤ _ := by
        gcongr <;> exact ENNReal.sum_le_tsum S

/-! ### The sum over the places of the free points -/

/-- The density without labels does not see a permutation of the points. -/
theorem foldedDensity_perm [Fintype κ] [DecidableEq κ] (L ρ : ℝ) (h : κ → Plane → ℝ≥0∞)
    (π : Equiv.Perm κ) (Y : κ → Plane) :
    foldedDensity L ρ h (fun j => Y (π j)) = foldedDensity L ρ h Y :=
  Equiv.sum_comp (Equiv.mulLeft π) fun σ : Equiv.Perm κ => ∑' u : κ → Fin 2 → ℤ,
    exclusionDensity L ρ h fun i => Y (σ i) + period L (u i)

/-- The sum over all shifts of the spectators, with the free points at the positions `ψ (inl j)` and
the spectators at the positions `ψ (inr j)`. -/
def placed [Fintype κ] [DecidableEq κ] (L ρ : ℝ) (W : (τ → Plane) → ℝ≥0∞)
    (h : (τ → Plane) → κ → Plane → ℝ≥0∞) (Y : ι → Plane) (ψ : κ ⊕ τ ≃ ι) : ℝ≥0∞ :=
  ∑' u : τ → Fin 2 → ℤ, W (fun j => Y (ψ (.inr j)) + period L (u j)) *
    foldedDensity L ρ (h fun j => Y (ψ (.inr j)) + period L (u j)) fun j => Y (ψ (.inl j))

/-- Relabelling of the free points. -/
def relabel (π : Equiv.Perm κ) (ψ : κ ⊕ τ ≃ ι) : κ ⊕ τ ≃ ι :=
  (Equiv.sumCongr π (Equiv.refl τ)).trans ψ

theorem placed_relabel [Fintype κ] [DecidableEq κ] (L ρ : ℝ) (W : (τ → Plane) → ℝ≥0∞)
    (h : (τ → Plane) → κ → Plane → ℝ≥0∞) (Y : ι → Plane) (ψ : κ ⊕ τ ≃ ι) (π : Equiv.Perm κ) :
    placed L ρ W h Y (relabel π ψ) = placed L ρ W h Y ψ := by
  unfold placed relabel
  refine tsum_congr fun u => ?_
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rw [foldedDensity_perm L ρ _ π fun j => Y (ψ (.inl j))]

/-- A term of the sum over all permutations and shifts. -/
def termAt (L : ℝ) (e : κ ⊕ τ ≃ ι) (D : (ι → Plane) → ℝ≥0∞) (Y : ι → Plane) (ψ : κ ⊕ τ ≃ ι) :
    ℝ≥0∞ :=
  ∑' u : κ ⊕ τ → Fin 2 → ℤ, D (glue e (fun j => Y (ψ (.inl j)) + period L (u (.inl j)))
    fun j => Y (ψ (.inr j)) + period L (u (.inr j)))

theorem unlabelled_eq_sum_termAt {n : ℕ} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (L : ℝ) (e : κ ⊕ τ ≃ Fin n) (D : (Fin n → Plane) → ℝ≥0∞) (Y : Fin n → Plane) :
    unlabelled L D Y = ∑ ψ : κ ⊕ τ ≃ Fin n, termAt L e D Y ψ := by
  unfold unlabelled termAt
  refine (Fintype.sum_equiv ⟨fun ψ => e.symm.trans ψ, fun σ => e.trans σ,
    fun ψ => by ext s; simp, fun σ => by ext s; simp⟩ _ _ fun ψ => ?_).symm
  rw [← (Equiv.arrowCongr e (Equiv.refl (Fin 2 → ℤ))).tsum_eq]
  refine tsum_congr fun u => congrArg D (funext fun i => ?_)
  obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

/-- The sum over the places of the free points. -/
theorem sum_termAt_relabel [Fintype κ] [Fintype τ] [DecidableEq κ] (L ρ : ℝ) (e : κ ⊕ τ ≃ ι)
    {D : (ι → Plane) → ℝ≥0∞} {W : (τ → Plane) → ℝ≥0∞} {h : (τ → Plane) → κ → Plane → ℝ≥0∞}
    (hD : ∀ x η, D (glue e x η) = W η * exclusionDensity L ρ (h η) x) (Y : ι → Plane)
    (ψ : κ ⊕ τ ≃ ι) :
    ∑ π : Equiv.Perm κ, termAt L e D Y (relabel π ψ) = placed L ρ W h Y ψ := by
  unfold termAt placed foldedDensity relabel
  simp only [hD, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply]
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← (Equiv.sumArrowEquivProdArrow κ τ (Fin 2 → ℤ)).symm.tsum_eq, ENNReal.tsum_prod',
    ENNReal.tsum_comm]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  rfl

theorem factorial_mul_unlabelled {n : ℕ} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (L ρ : ℝ) (e : κ ⊕ τ ≃ Fin n) {D : (Fin n → Plane) → ℝ≥0∞} {W : (τ → Plane) → ℝ≥0∞}
    {h : (τ → Plane) → κ → Plane → ℝ≥0∞}
    (hD : ∀ x η, D (glue e x η) = W η * exclusionDensity L ρ (h η) x) (Y : Fin n → Plane) :
    ((Fintype.card κ)! : ℝ≥0∞) * unlabelled L D Y =
      ∑ ψ : κ ⊕ τ ≃ Fin n, placed L ρ W h Y ψ := by
  have h1 : ∀ π : Equiv.Perm κ, ∑ ψ : κ ⊕ τ ≃ Fin n, termAt L e D Y (relabel π ψ) =
      unlabelled L D Y := by
    intro π
    rw [unlabelled_eq_sum_termAt L e]
    refine Fintype.sum_equiv ⟨relabel π, relabel π⁻¹, fun ψ => ?_, fun ψ => ?_⟩ _ _ fun ψ => rfl
    · ext s; cases s <;> simp [relabel]
    · ext s; cases s <;> simp [relabel]
  simp_rw [← sum_termAt_relabel L ρ e hD Y]
  rw [Finset.sum_comm]
  simp_rw [h1]
  simp [Fintype.card_perm]

/-! ### A free point at the first position -/

variable {m n : ℕ}

/-- The first free point is at the first position. -/
def extend (χ : Fin m ⊕ τ ≃ Fin n) : Fin (m + 1) ⊕ τ ≃ Fin (n + 1) where
  toFun := Sum.elim (Fin.cases 0 fun j => (χ (.inl j)).succ) fun j => (χ (.inr j)).succ
  invFun := Fin.cases (.inl 0) fun i => Sum.map Fin.succ id (χ.symm i)
  left_inv s := by
    rcases s with j | j
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp
    · simp
  right_inv i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · obtain ⟨j | j, rfl⟩ := χ.surjective i <;> simp

@[simp] theorem extend_inl_zero (χ : Fin m ⊕ τ ≃ Fin n) : extend χ (.inl 0) = 0 := rfl

@[simp] theorem extend_inl_succ (χ : Fin m ⊕ τ ≃ Fin n) (j : Fin m) :
    extend χ (.inl j.succ) = (χ (.inl j)).succ := rfl

@[simp] theorem extend_inr (χ : Fin m ⊕ τ ≃ Fin n) (j : τ) :
    extend χ (.inr j) = (χ (.inr j)).succ := rfl

theorem relabel_extend_injective : Function.Injective
    fun q : Fin (m + 1) × (Fin m ⊕ τ ≃ Fin n) => relabel (Equiv.swap 0 q.1) (extend q.2) := by
  rintro ⟨i, χ⟩ ⟨i', χ'⟩ h
  have h0 : ∀ (j : Fin (m + 1)) (ξ : Fin m ⊕ τ ≃ Fin n),
      relabel (Equiv.swap 0 j) (extend ξ) (.inl j) = 0 := by
    intro j ξ
    simp [relabel]
  have hi : i = i' := by
    have h1 := (h0 i χ).trans (h0 i' χ').symm
    simp only at h
    rw [h] at h1
    simpa using (relabel (Equiv.swap 0 i') (extend χ')).injective h1
  subst hi
  refine Prod.ext rfl ?_
  have h2 : ∀ s, extend χ s = extend χ' s := by
    intro s
    have h3 := congrArg (fun ψ : Fin (m + 1) ⊕ τ ≃ Fin (n + 1) =>
      ψ (Equiv.sumCongr (Equiv.swap 0 i) (Equiv.refl τ) s)) h
    rcases s with j | j <;> simpa [relabel] using h3
  ext s
  rcases s with j | j
  · simpa using congrArg Fin.val (h2 (.inl j.succ))
  · simpa using congrArg Fin.val (h2 (.inr j))

/-- The terms with a free point at the first position. -/
theorem sum_placed_extend_le [Fintype τ] [DecidableEq τ] (L ρ : ℝ)
    (e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)) {D : (Fin (n + 1) → Plane) → ℝ≥0∞}
    {W : (τ → Plane) → ℝ≥0∞} {h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞}
    (hD : ∀ x η, D (glue e x η) = W η * exclusionDensity L ρ (h η) x) (Y : Fin (n + 1) → Plane) :
    ∑ χ : Fin m ⊕ τ ≃ Fin n, placed L ρ W h Y (extend χ) ≤ (m ! : ℝ≥0∞) * unlabelled L D Y := by
  have h1 : ((m + 1 : ℕ) : ℝ≥0∞) * ∑ χ : Fin m ⊕ τ ≃ Fin n, placed L ρ W h Y (extend χ) ≤
      ((m + 1 : ℕ) : ℝ≥0∞) * ((m ! : ℝ≥0∞) * unlabelled L D Y) := by
    calc _ = ∑ q : Fin (m + 1) × (Fin m ⊕ τ ≃ Fin n),
          placed L ρ W h Y (relabel (Equiv.swap 0 q.1) (extend q.2)) := by
          simp_rw [placed_relabel]
          rw [Fintype.sum_prod_type]
          simp
      _ ≤ ∑ ψ : Fin (m + 1) ⊕ τ ≃ Fin (n + 1), placed L ρ W h Y ψ := by
          rw [← tsum_fintype (L := .unconditional _), ← tsum_fintype (L := .unconditional _)]
          exact ENNReal.tsum_comp_le_tsum_of_injective relabel_extend_injective _
      _ = _ := by
          rw [← factorial_mul_unlabelled L ρ e hD Y, Fintype.card_fin, Nat.factorial_succ,
            Nat.cast_mul, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right (by simp) (ENNReal.natCast_ne_top _)).1 h1

/-- The integrand of the choice lemma at given spectators, times their weight. -/
def pairAt (L ρ : ℝ) (W : (τ → Plane) → ℝ≥0∞) (h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞)
    (x x' : Plane) (Q : Fin m → Plane) (η : τ → Plane) : ℝ≥0∞ :=
  W η * (foldedDensity L ρ (h η) (Fin.cons x Q : Fin (m + 1) → Plane) *
    foldedDensity L ρ (h η) (Fin.cons x' Q : Fin (m + 1) → Plane)) ^ (1 / 2 : ℝ)

theorem placed_extend_cons (L ρ : ℝ) (W : (τ → Plane) → ℝ≥0∞)
    (h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞) (χ : Fin m ⊕ τ ≃ Fin n) (x : Plane)
    (Y : Fin n → Plane) :
    placed L ρ W h (Fin.cons x Y : Fin (n + 1) → Plane) (extend χ) =
      ∑' u : τ → Fin 2 → ℤ, W (fun j => Y (χ (.inr j)) + period L (u j)) *
        foldedDensity L ρ (h fun j => Y (χ (.inr j)) + period L (u j))
          (Fin.cons x (fun j => Y (χ (.inl j))) : Fin (m + 1) → Plane) := by
  have hc : (fun j => (Fin.cons x Y : Fin (n + 1) → Plane) (extend χ (.inl j))) =
      (Fin.cons x (fun j => Y (χ (.inl j))) : Fin (m + 1) → Plane) := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  unfold placed
  rw [hc]
  simp only [extend_inr, Fin.cons_succ]

/-- The overlap of two unlabelled densities. -/
theorem sum_pairAt_le [Fintype τ] [DecidableEq τ] (L ρ : ℝ)
    (e : Fin (m + 1) ⊕ τ ≃ Fin (n + 1)) {D : (Fin (n + 1) → Plane) → ℝ≥0∞}
    {W : (τ → Plane) → ℝ≥0∞} {h : (τ → Plane) → Fin (m + 1) → Plane → ℝ≥0∞}
    (hD : ∀ x η, D (glue e x η) = W η * exclusionDensity L ρ (h η) x) (x x' : Plane)
    (Y : Fin n → Plane) :
    ∑ χ : Fin m ⊕ τ ≃ Fin n, ∑' u : τ → Fin 2 → ℤ, pairAt L ρ W h x x' (fun j => Y (χ (.inl j)))
        (fun j => Y (χ (.inr j)) + period L (u j)) ≤
      (m ! : ℝ≥0∞) * (unlabelled L D (Fin.cons x Y : Fin (n + 1) → Plane) *
        unlabelled L D (Fin.cons x' Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ) := by
  set A : Plane → (Fin m ⊕ τ ≃ Fin n) × (τ → Fin 2 → ℤ) → ℝ≥0∞ := fun x q =>
    W (fun j => Y (q.1 (.inr j)) + period L (q.2 j)) *
      foldedDensity L ρ (h fun j => Y (q.1 (.inr j)) + period L (q.2 j))
        (Fin.cons x (fun j => Y (q.1 (.inl j))) : Fin (m + 1) → Plane) with hA
  have h1 : ∀ x, ∑' q, A x q ≤ (m ! : ℝ≥0∞) *
      unlabelled L D (Fin.cons x Y : Fin (n + 1) → Plane) := by
    intro x
    refine le_trans (le_of_eq ?_) (sum_placed_extend_le L ρ e hD _)
    rw [ENNReal.tsum_prod', tsum_fintype]
    exact Finset.sum_congr rfl fun χ _ => (placed_extend_cons L ρ W h χ x Y).symm
  calc _ = ∑' q, (A x q * A x' q) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.tsum_prod', tsum_fintype]
        refine Finset.sum_congr rfl fun χ _ => tsum_congr fun u => ?_
        simp only [hA, pairAt]
        rw [rpow_half_mul_mul]
    _ ≤ ((∑' q, A x q) * ∑' q, A x' q) ^ (1 / 2 : ℝ) := tsum_rpow_half_le _ _
    _ ≤ _ := by
        rw [← rpow_half_mul_mul]
        gcongr <;> exact h1 _

end BoseGas2D.Gas.PieceBounds
