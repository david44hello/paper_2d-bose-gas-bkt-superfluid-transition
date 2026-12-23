-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ReserveSums

/-!
# Candidates and visitors

The candidates are the legs that begin in a given box, with two short arms and with isolated points at
the three cuts. The visitors are the arms that come near this box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Choice

/-! ### Arms with their ends -/

theorem withEnd_castSucc {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) (k : Fin (j + 1)) :
    withEnd w z k.castSucc = w k := by
  unfold withEnd
  exact Fin.snoc_castSucc (α := fun _ => Plane) z w k

theorem withEnd_zero {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) : withEnd w z 0 = w 0 :=
  withEnd_castSucc w z 0

theorem withEnd_last {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) :
    withEnd w z (Fin.last (j + 1)) = z := by
  unfold withEnd
  exact Fin.snoc_last (α := fun _ => Plane) z w

theorem norm_le_of_not_isLong {j : ℕ} {d : ℝ} {l : Fin (j + 1) → Plane} (h : ¬IsLong d l)
    (k k' : Fin (j + 1)) : ‖l k - l k'‖ ≤ d := by
  by_contra h1
  exact h ⟨k, k', not_le.1 h1⟩

/-- Points at a short distance lie in neighbouring boxes. -/
theorem mem_boxNear_of_norm {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {r r' : ℕ} {x : Fin 2 → ZMod k}
    {y y' : Plane} (h : boxOf L k y' ∈ boxNear r {x}) (hy : torusNorm L (y - y') < r' * (L / k)) :
    boxOf L k y ∈ boxNear (r' + r) {x} := by
  refine Removal.boxNear_boxNear r' r {x} ?_
  have h1 := boxOf_mem_boxNear_of_lt hL r' hy
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    exists_eq_left] at h1 h ⊢
  exact ⟨_, h, h1⟩

theorem self_mem_boxNear {k : ℕ} [NeZero k] (r : ℕ) (x : Fin 2 → ZMod k) : x ∈ boxNear r {x} :=
  Removal.subset_boxNear r {x} (Finset.mem_singleton_self x)

/-- The conditions on a candidate. -/
structure IsCandidate (L r d : ℝ) {k : ℕ} {n j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Plane)
    (b : Fin n → Plane) (x : Fin 2 → ZMod k) (i : Fin n) : Prop where
  box : boxOf L k (P i 0) = x
  short_first : ¬IsLong d (withEnd (P i) (Q i 0))
  short_second : ¬IsLong d (withEnd (Q i) (b i))
  isolated_first : ∀ i', i' ≠ i → r < torusNorm L (P i 0 - P i' 0)
  isolated_middle : ∀ i', i' ≠ i → r < torusNorm L (Q i 0 - Q i' 0)
  isolated_last : ∀ i', i' ≠ i → r < torusNorm L (b i - b i')

section Candidate

variable {L r d : ℝ} {k n j' : ℕ} {P Q : Fin n → Fin (j' + 1) → Plane} {b : Fin n → Plane}
  {x : Fin 2 → ZMod k} {i : Fin n}

theorem IsCandidate.first (h : IsCandidate L r d P Q b x i) (k' : Fin (j' + 1)) :
    ‖P i k' - P i 0‖ ≤ d := by
  have h1 := norm_le_of_not_isLong h.short_first k'.castSucc 0
  rwa [withEnd_castSucc, withEnd_zero] at h1

theorem IsCandidate.second (h : IsCandidate L r d P Q b x i) (k' : Fin (j' + 1)) :
    ‖Q i k' - Q i 0‖ ≤ d := by
  have h1 := norm_le_of_not_isLong h.short_second k'.castSucc 0
  rwa [withEnd_castSucc, withEnd_zero] at h1

theorem IsCandidate.middle (h : IsCandidate L r d P Q b x i) : ‖Q i 0 - P i 0‖ ≤ d := by
  have h1 := norm_le_of_not_isLong h.short_first (Fin.last _) 0
  rwa [withEnd_last, withEnd_zero] at h1

theorem IsCandidate.last (h : IsCandidate L r d P Q b x i) : ‖b i - Q i 0‖ ≤ d := by
  have h1 := norm_le_of_not_isLong h.short_second (Fin.last _) 0
  rwa [withEnd_last, withEnd_zero] at h1

end Candidate

/-! ### Counting -/

section Counting

variable {L : ℝ} {k n : ℕ} [NeZero k]

open Classical in
/-- The points in a set of boxes, counted box by box. -/
theorem card_boxes_le (X : Fin n → Plane) (p : Fin n → Prop) (S : Finset (Fin 2 → ZMod k)) {M : ℝ}
    (h : ∀ y ∈ S, ((Finset.univ.filter fun i => boxOf L k (X i) = y ∧ p i).card : ℝ) ≤ M) :
    ((Finset.univ.filter fun i => boxOf L k (X i) ∈ S ∧ p i).card : ℝ) ≤ S.card * M := by
  have h1 : (Finset.univ.filter fun i => boxOf L k (X i) ∈ S ∧ p i) ⊆
      S.biUnion fun y => Finset.univ.filter fun i => boxOf L k (X i) = y ∧ p i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi ⊢
    exact ⟨_, hi.1, rfl, hi.2⟩
  calc ((Finset.univ.filter fun i => boxOf L k (X i) ∈ S ∧ p i).card : ℝ)
      ≤ ∑ y ∈ S, ((Finset.univ.filter fun i => boxOf L k (X i) = y ∧ p i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ y ∈ S, M := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_boxNear_singleton (r : ℕ) (x : Fin 2 → ZMod k) :
    ((boxNear r {x}).card : ℝ) ≤ (2 * r + 1) ^ 2 := by
  have h := Removal.card_boxNear_le r ({x} : Finset (Fin 2 → ZMod k))
  rw [Finset.card_singleton, one_mul] at h
  exact_mod_cast h

open Classical in
theorem card_near_le (X : Fin n → Plane) (p : Fin n → Prop) (r : ℕ) (x : Fin 2 → ZMod k) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ y ∈ boxNear r {x}, ((Finset.univ.filter fun i => boxOf L k (X i) = y ∧ p i).card : ℝ) ≤ M) :
    ((Finset.univ.filter fun i => boxOf L k (X i) ∈ boxNear r {x} ∧ p i).card : ℝ) ≤
      (2 * r + 1) ^ 2 * M :=
  (card_boxes_le X p _ h).trans (by gcongr; exact card_boxNear_singleton r x)

open Classical in
/-- **Visitors.** Long visitors are rare, the others start nearby. -/
theorem card_visitors_le (hL : 0 < L) {j' : ℕ} (P : Fin n → Fin (j' + 1) → Plane) (z : Fin n → Plane)
    (x : Fin 2 → ZMod k) {d A M : ℝ} (hd : d < L / k) (hM : 0 ≤ M)
    (hcount : ∀ y ∈ boxNear 200 {x}, ((Finset.univ.filter fun i => boxOf L k (P i 0) = y).card : ℝ) ≤ M)
    (hlong : ((Finset.univ.filter fun i => IsLong d (withEnd (P i) (z i)) ∧
      Visits L 150 x (withEnd (P i) (z i))).card : ℝ) ≤ A) :
    ((Finset.univ.filter fun i => Visits L 150 x (withEnd (P i) (z i))).card : ℝ) ≤ 91809 * M + A := by
  have h1 : (Finset.univ.filter fun i => Visits L 150 x (withEnd (P i) (z i))) ⊆
      (Finset.univ.filter fun i => boxOf L k (P i 0) ∈ boxNear 151 {x} ∧ True) ∪
        Finset.univ.filter fun i => IsLong d (withEnd (P i) (z i)) ∧
          Visits L 150 x (withEnd (P i) (z i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, and_true] at hi ⊢
    by_cases h2 : IsLong d (withEnd (P i) (z i))
    · exact Or.inr ⟨h2, hi⟩
    · left
      obtain ⟨k', hk'⟩ := hi
      have h3 := norm_le_of_not_isLong h2 0 k'
      rw [withEnd_zero] at h3
      have h4 := mem_boxNear_of_norm hL (r' := 1) hk'
        (((torusNorm_le_norm L _).trans h3).trans_lt (by push_cast; linarith))
      exact h4
  have h2 := card_near_le (L := L) (fun i => P i 0) (fun _ => True) 151 x hM fun y hy => by
    simpa using hcount y (Removal.boxNear_mono (by norm_num) _ hy)
  have h3 : ((Finset.univ.filter fun i => Visits L 150 x (withEnd (P i) (z i))).card : ℝ) ≤
      ((Finset.univ.filter fun i => boxOf L k (P i 0) ∈ boxNear 151 {x} ∧ True).card : ℝ) +
        (Finset.univ.filter fun i => IsLong d (withEnd (P i) (z i)) ∧
          Visits L 150 x (withEnd (P i) (z i))).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h4 : ((2 * (151 : ℕ) + 1) ^ 2 * M : ℝ) = 91809 * M := by norm_num
  rw [h4] at h2
  refine h3.trans (add_le_add ?_ hlong)
  convert! h2

open Classical in
/-- **Candidates.** -/
theorem card_candidates_ge (hL : 0 < L) {j' : ℕ} (P Q : Fin n → Fin (j' + 1) → Plane) (b : Fin n → Plane)
    (x : Fin 2 → ZMod k) {d A r : ℝ} (hd : 2 * d < L / k) (hd0 : 0 ≤ d) (hA : 0 ≤ A)
    (hiso : ∀ X ∈ ({fun i => P i 0, fun i => Q i 0, b} : Set (Fin n → Plane)), ∀ y ∈ boxNear 200 {x},
      ((Finset.univ.filter fun i => boxOf L k (X i) = y ∧
        ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r).card : ℝ) ≤ A)
    (hlong : ((Finset.univ.filter fun i => IsLong d (withEnd (P i) (Q i 0)) ∧
      Visits L 150 x (withEnd (P i) (Q i 0))).card : ℝ) ≤ A)
    (hlong' : ((Finset.univ.filter fun i => IsLong d (withEnd (Q i) (b i)) ∧
      Visits L 150 x (withEnd (Q i) (b i))).card : ℝ) ≤ A) :
    ((Finset.univ.filter fun i => boxOf L k (P i 0) = x).card : ℝ) - 21 * A ≤
      (Finset.univ.filter fun i => IsCandidate L r d P Q b x i).card := by
  have hs : d < L / k := by linarith
  have hx : x ∈ boxNear 0 {x} := self_mem_boxNear 0 x
  have hP := hiso (fun i => P i 0) (by simp) x (self_mem_boxNear 200 x)
  have hQ := card_near_le (L := L) (fun i => Q i 0)
    (fun i => ∃ i', i' ≠ i ∧ torusNorm L (Q i 0 - Q i' 0) ≤ r) 1 x hA fun y hy => by
      convert! hiso (fun i => Q i 0) (by simp) y (Removal.boxNear_mono (by norm_num) _ hy)
  have hb := card_near_le (L := L) b (fun i => ∃ i', i' ≠ i ∧ torusNorm L (b i - b i') ≤ r) 1 x hA
    fun y hy => by convert! hiso b (by simp) y (Removal.boxNear_mono (by norm_num) _ hy)
  set S₀ := Finset.univ.filter fun i => boxOf L k (P i 0) = x
  set S := Finset.univ.filter fun i => IsCandidate L r d P Q b x i
  set S₁ := Finset.univ.filter fun i => IsLong d (withEnd (P i) (Q i 0)) ∧
      Visits L 150 x (withEnd (P i) (Q i 0))
  set S₂ := Finset.univ.filter fun i => IsLong d (withEnd (Q i) (b i)) ∧
      Visits L 150 x (withEnd (Q i) (b i))
  set S₃ := Finset.univ.filter fun i => boxOf L k (P i 0) = x ∧
        ∃ i', i' ≠ i ∧ torusNorm L (P i 0 - P i' 0) ≤ r
  set S₄ := Finset.univ.filter fun i => boxOf L k (Q i 0) ∈ boxNear 1 {x} ∧
        ∃ i', i' ≠ i ∧ torusNorm L (Q i 0 - Q i' 0) ≤ r
  set S₅ := Finset.univ.filter fun i => boxOf L k (b i) ∈ boxNear 1 {x} ∧
        ∃ i', i' ≠ i ∧ torusNorm L (b i - b i') ≤ r
  have h1 : S₀ ⊆ S ∪ (S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅)))) := by
    intro i hi
    simp only [S₀, S, S₁, S₂, S₃, S₄, S₅, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union] at hi ⊢
    have h150 : ∀ (r' : ℕ), r' ≤ 150 → ∀ y : Fin 2 → ZMod k, y ∈ boxNear r' {x} → y ∈ boxNear 150 {x} :=
      fun r' hr' y hy => Removal.boxNear_mono hr' _ hy
    by_cases l1 : IsLong d (withEnd (P i) (Q i 0))
    · refine Or.inr (Or.inl ⟨l1, 0, ?_⟩)
      rw [withEnd_zero, hi]
      exact self_mem_boxNear 150 x
    have m1 : ‖Q i 0 - P i 0‖ ≤ d := by
      have := norm_le_of_not_isLong l1 (Fin.last _) 0
      rwa [withEnd_last, withEnd_zero] at this
    have m2 : boxOf L k (Q i 0) ∈ boxNear 1 {x} := by
      have := mem_boxNear_of_norm hL (r := 0) (r' := 1) (y := Q i 0) (y' := P i 0) (x := x)
        (by rw [hi]; exact hx) (((torusNorm_le_norm L _).trans m1).trans_lt (by push_cast; linarith))
      simpa using this
    by_cases l2 : IsLong d (withEnd (Q i) (b i))
    · refine Or.inr (Or.inr (Or.inl ⟨l2, 0, ?_⟩))
      rw [withEnd_zero]
      exact h150 1 (by norm_num) _ m2
    have m3 : ‖b i - Q i 0‖ ≤ d := by
      have := norm_le_of_not_isLong l2 (Fin.last _) 0
      rwa [withEnd_last, withEnd_zero] at this
    have m4 : ‖b i - P i 0‖ ≤ 2 * d := by
      calc ‖b i - P i 0‖ = ‖(b i - Q i 0) + (Q i 0 - P i 0)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    have m5 : boxOf L k (b i) ∈ boxNear 1 {x} := by
      have := mem_boxNear_of_norm hL (r := 0) (r' := 1) (y := b i) (y' := P i 0) (x := x)
        (by rw [hi]; exact hx) (((torusNorm_le_norm L _).trans m4).trans_lt (by push_cast; linarith))
      simpa using this
    by_cases l3 : ∃ i', i' ≠ i ∧ torusNorm L (P i 0 - P i' 0) ≤ r
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, l3⟩)))
    by_cases l4 : ∃ i', i' ≠ i ∧ torusNorm L (Q i 0 - Q i' 0) ≤ r
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m2, l4⟩))))
    by_cases l5 : ∃ i', i' ≠ i ∧ torusNorm L (b i - b i') ≤ r
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m5, l5⟩))))
    push Not at l3 l4 l5
    exact Or.inl ⟨hi, l1, l2, l3, l4, l5⟩
  have h2 : (S₀.card : ℝ) ≤ S.card + (S₁.card + (S₂.card + (S₃.card + (S₄.card + S₅.card)))) := by
    have h3 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h4 := Finset.card_union_le S₁ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅)))
    have h5 := Finset.card_union_le S₂ (S₃ ∪ (S₄ ∪ S₅))
    have h6 := Finset.card_union_le S₃ (S₄ ∪ S₅)
    have h7 := Finset.card_union_le S₄ S₅
    have h8 : S₀.card ≤ S.card + (S₁.card + (S₂.card + (S₃.card + (S₄.card + S₅.card)))) := by omega
    exact_mod_cast h8
  norm_num at hQ hb
  linarith

end Counting

end BoseGas2D.Gas.Reserve
