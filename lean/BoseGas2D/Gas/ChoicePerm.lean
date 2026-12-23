-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceCoins
public import BoseGas2D.Gas.ChoiceDefs

/-!
# The cells chosen by the coins

The number of coins that choose a cell depends on the divergence only. Two outcomes with the same
divergence differ by a permutation of the coins.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

/-! ### Permutations -/

theorem exists_perm {U V : Type*} [Fintype U] [DecidableEq V] (α α' : U → V)
    (h : ∀ v, (Finset.univ.filter fun k => α k = v).card =
      (Finset.univ.filter fun k => α' k = v).card) :
    ∃ π : Equiv.Perm U, ∀ k, α (π k) = α' k := by
  have e : ∀ v, Nonempty ({k // α' k = v} ≃ {k // α k = v}) := fun v => by
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype, h v]
  exact ⟨Equiv.ofFiberEquiv fun v => (e v).some, fun k => Equiv.ofFiberEquiv_map _ k⟩

theorem card_update {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] (α : U → V) (j : U)
    (b' v : V) : ((Finset.univ.filter fun k => Function.update α j b' k = v).card : ℤ) =
      (Finset.univ.filter fun k => α k = v).card - (if α j = v then 1 else 0) +
        if b' = v then 1 else 0 := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun k => if α k = v then (1 : ℤ) else 0) (Finset.mem_univ j)]
  have : ∑ k ∈ Finset.univ.erase j, (if Function.update α j b' k = v then (1 : ℤ) else 0) =
      ∑ k ∈ Finset.univ.erase j, if α k = v then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

/-! ### Cells of the coins -/

variable {N M : ℕ}

/-- The coins of the edges that are not erased. -/
abbrev Kept (m : Mask N) (M : ℕ) : Type := {k : Edge N × Fin M // m k.1 = false}

/-- The end of an edge that is chosen by a coin. -/
def endOf (e : Edge N) (c : Bool) : Vertex N := if c then target e else e.1

/-- The cell that is chosen by a coin. -/
def cellOf {m : Mask N} (c : Coins N M) (k : Kept m M) : Vertex N :=
  endOf k.1.1 (c k.1.1 k.1.2)

variable [NeZero N]

theorem sum_kept {A : Type*} [AddCommMonoid A] (m : Mask N) (F : Edge N → Fin M → A) :
    ∑ k : Kept m M, F k.1.1 k.1.2 = ∑ e, if m e then 0 else ∑ j, F e j := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : Edge N × Fin M => m k.1 = false) (by simp)
    fun k => F k.1 k.2, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : m e = true <;> simp [h]

/-- The number of coins that choose a cell. -/
theorem card_cellOf (m : Mask N) (c : Coins N M) (v : Vertex N) :
    ((Finset.univ.filter fun k : Kept m M => cellOf c k = v).card : ℤ) =
      (∑ e : Edge N, if m e then 0 else if e.1 = v then (M : ℤ) else 0) -
        divergence (current m c) v := by
  rw [Finset.natCast_card_filter, divergence, ← Finset.sum_sub_distrib]
  refine (sum_kept m fun e j => if endOf e (c e j) = v then (1 : ℤ) else 0).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [current]
  cases m e
  · simp only [Bool.false_eq_true, if_false]
    have h1 : ∀ j, (if endOf e (c e j) = v then (1 : ℤ) else 0) = (if e.1 = v then 1 else 0) -
        ((if e.1 = v then (if c e j then 1 else 0) else 0) -
          if target e = v then (if c e j then 1 else 0) else 0) := fun j => by
      unfold endOf
      cases c e j <;> simp
    simp only [h1, Finset.sum_sub_distrib]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  · simp

/-- Two outcomes with the same divergence. -/
theorem exists_perm_of_divergence_eq {m : Mask N} {c c' : Coins N M}
    (h : divergence (current m c') = divergence (current m c)) :
    ∃ π : Equiv.Perm (Kept m M), ∀ k, cellOf c (π k) = cellOf c' k := by
  refine exists_perm _ _ fun v => ?_
  have h1 := card_cellOf m c v
  have h2 := card_cellOf m c' v
  rw [h] at h2
  exact_mod_cast h1.trans h2.symm

/-- Two outcomes with divergences that differ by a unit at two cells. -/
theorem exists_perm_of_divergence_add {m : Mask N} {c c' : Coins N M} {b b' : Vertex N}
    (hb : b ≠ b') (h : divergence (current m c') = divergence (current m c) + Pi.single b 1 -
      Pi.single b' 1) :
    ∃ j : Kept m M, cellOf c j = b ∧
      ∃ π : Equiv.Perm (Kept m M), ∀ k, Function.update (cellOf c) j b' (π k) = cellOf c' k := by
  have h1 := fun v => card_cellOf m c v
  have h2 := fun v => card_cellOf m c' v
  have h3 : ∀ v, divergence (current m c') v = divergence (current m c) v +
      (if b = v then 1 else 0) - if b' = v then 1 else 0 := fun v => by
    rw [h]; simp [Pi.single_apply, eq_comm]
  obtain ⟨j, hj⟩ : ∃ j : Kept m M, cellOf c j = b := by
    by_contra hc
    push Not at hc
    have h4 : (Finset.univ.filter fun k : Kept m M => cellOf c k = b).card = 0 := by
      simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, hc]
    have h5 := h1 b
    have h6 := h2 b
    rw [h3 b, if_pos rfl, if_neg hb.symm] at h6
    rw [h4] at h5
    push_cast at h5
    have := Int.natCast_nonneg (Finset.univ.filter fun k : Kept m M => cellOf c' k = b).card
    omega
  refine ⟨j, hj, exists_perm _ _ fun v => ?_⟩
  have h4 := card_update (cellOf c) j b' v
  have h5 := h1 v
  have h6 := h2 v
  rw [h3 v] at h6
  rw [hj] at h4
  zify
  rw [h4, h5, h6]
  ring

/-! ### The transport -/

omit [NeZero N] in
theorem cellStep_zero (e : Edge N) (c : Bool) :
    ((cellStep e.2 c 0 : ℤ) : ℝ) / N = twist N e * if c then 1 else 0 := by
  unfold cellStep twist
  cases c <;> cases e.2 <;> simp

theorem transport_eq (m : Mask N) (c : Coins N M) :
    currentTransport (current m c) =
      ∑ k : Kept m M, ((cellStep k.1.1.2 (c k.1.1 k.1.2) 0 : ℤ) : ℝ) / N := by
  rw [sum_kept m fun e j => ((cellStep e.2 (c e j) 0 : ℤ) : ℝ) / N, currentTransport]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cellStep_zero, ← Finset.mul_sum, current]
  cases m e <;> simp

/-! ### Classes of cells -/

/-- The vertex of the grid of a cell of the plane. -/
def boxClass (N : ℕ) (q : Fin 2 → ℤ) : Vertex N := ((q 0 : ZMod N), (q 1 : ZMod N))

omit [NeZero N] in
theorem boxClass_eq_iff {q : Fin 2 → ℤ} {v : Vertex N} :
    boxClass N q = v ↔ (fun l => (q l : ZMod N)) = vertexBox v := by
  constructor
  · rintro rfl
    funext l
    fin_cases l <;> rfl
  · intro h
    exact Prod.ext (congrFun h 0) (congrFun h 1)

omit [NeZero N] in
theorem boxClass_add_cellStep {q : Fin 2 → ℤ} {e : Edge N} (h : boxClass N q = e.1) (c : Bool) :
    boxClass N (q + cellStep e.2 c) = endOf e c := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  simp only [boxClass, Prod.mk.injEq] at h
  cases c <;> cases d <;> simp [boxClass, cellStep, endOf, target, h.1, h.2]

omit [NeZero N] in
/-- Cells of the same class differ by a period. -/
theorem exists_eq_add_mul {q q' : Fin 2 → ℤ} (h : boxClass N q = boxClass N q') :
    ∃ u : Fin 2 → ℤ, ∀ l, q' l = q l + N * u l := by
  simp only [boxClass, Prod.mk.injEq] at h
  have h' : ∀ l, ((q l : ℤ) : ZMod N) = q' l := fun l => by
    fin_cases l
    exacts [h.1, h.2]
  have : ∀ l, ∃ u : ℤ, q' l = q l + N * u := fun l => by
    obtain ⟨u, hu⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h' l)
    exact ⟨u, by omega⟩
  choose u hu using this
  exact ⟨u, hu⟩

end BoseGas2D.Gas.Choice
