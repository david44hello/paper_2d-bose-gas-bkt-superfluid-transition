-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.ChoiceTorus
import BoseGas2D.Gas.SlabMean

/-!
# Close pairs at two times

A particle with a neighbour within the distance `r` at the time zero has a neighbour within `2r` at a
later time, unless a long path is involved. At most four particles are charged to one long path.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.IsolationBound

/-! ### Packing -/

theorem abs_sub_lt_of_same_sign {a b R : ℝ} (ha : |a| < R) (hb : |b| < R)
    (h : 0 ≤ a ↔ 0 ≤ b) : |a - b| < R := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  obtain ⟨h3, h4⟩ := abs_lt.1 hb
  rw [abs_lt]
  rcases le_or_gt 0 a with h5 | h5
  · have h6 := h.1 h5
    constructor <;> linarith
  · have h6 : b < 0 := not_le.1 fun h7 => absurd (h.2 h7) (not_le.2 h5)
    constructor <;> linarith

theorem norm_sub_lt_of_same_sign {y z : Plane} {r : ℝ} (hr : 0 < r) (hy : ‖y‖ < 7 / 5 * r)
    (hz : ‖z‖ < 7 / 5 * r) (h : ∀ l, 0 ≤ y l ↔ 0 ≤ z l) : ‖y - z‖ < 2 * r := by
  have h1 : ∀ l, |(y - z) l| < 7 / 5 * r := fun l => by
    have h2 := PiLp.norm_apply_le y l
    have h3 := PiLp.norm_apply_le z l
    rw [Real.norm_eq_abs] at h2 h3
    exact abs_sub_lt_of_same_sign (h2.trans_lt hy) (h3.trans_lt hz) (h l)
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h4 : ∀ l, (y - z) l ^ 2 ≤ (7 / 5 * r) ^ 2 := fun l => sq_le_sq' (abs_lt.1 (h1 l)).1.le
    (abs_lt.1 (h1 l)).2.le
  nlinarith [h4 0, h4 1, pow_pos hr 2]

/-- At most four points of a disk of radius `7r/5` have pairwise distances at least `2r`. -/
theorem card_le_four {ι : Type*} (S : Finset ι) (y : ι → Plane) {r : ℝ} (hr : 0 < r)
    (hy : ∀ i ∈ S, ‖y i‖ < 7 / 5 * r)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 2 * r ≤ ‖y i - y i'‖) : S.card ≤ 4 := by
  classical
  have h := Finset.card_le_card_of_injOn (s := S) (t := (Finset.univ : Finset (Bool × Bool)))
    (fun i => (decide (0 ≤ y i 0), decide (0 ≤ y i 1))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    fun i hi i' hi' he => by
      by_contra hne
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      refine absurd (hsep i hi i' hi' hne) (not_le.2 ?_)
      exact norm_sub_lt_of_same_sign hr (hy i hi) (hy i' hi') (Fin.forall_fin_two.2 he)
  simpa using h

/-- The same on the torus. -/
theorem card_torus_le_four {ι : Type*} (S : Finset ι) (L : ℝ) (x : ι → Plane) (z : Plane) {r : ℝ}
    (hr : 0 < r) (hx : ∀ i ∈ S, torusNorm L (x i - z) < 7 / 5 * r)
    (hsep : ∀ i ∈ S, ∀ i' ∈ S, i ≠ i' → 2 * r < torusNorm L (x i - x i')) : S.card ≤ 4 := by
  choose! u hu using fun i hi => Choice.exists_norm_lt (hx i hi)
  refine card_le_four S (fun i => x i - z + period L (u i)) hr hu fun i hi i' hi' hne => ?_
  refine (hsep i hi i' hi' hne).le.trans ?_
  have h := Choice.torusNorm_le L (x i - x i') (u i - u i')
  rw [Unfold.period_sub] at h
  refine h.trans (le_of_eq (congrArg _ ?_))
  abel

/-! ### Two times -/

theorem dist_le_of_not_isLong {d : ℝ} {j : ℕ} {l : Fin (j + 1) → Plane} (h : ¬IsLong d l)
    (k k' : Fin (j + 1)) : ‖l k - l k'‖ ≤ d :=
  not_lt.1 fun h1 => h ⟨k, k', h1⟩

section Compare

variable {L r d : ℝ} {k n j : ℕ} [NeZero k]

/-- Paths that are not long keep their distance up to `2 d`. -/
theorem torusNorm_later_le {x y : Fin (j + 1) → Plane} (hx : ¬IsLong d x) (hy : ¬IsLong d y)
    (a : Fin (j + 1)) : torusNorm L (x a - y a) ≤ torusNorm L (x 0 - y 0) + 2 * d := by
  have h1 := Choice.torusNorm_triangle L (x 0 - y 0) ((x a - x 0) - (y a - y 0))
  rw [show x 0 - y 0 + ((x a - x 0) - (y a - y 0)) = x a - y a by abel] at h1
  have h2 := norm_sub_le (x a - x 0) (y a - y 0)
  linarith [dist_le_of_not_isLong hx a 0, dist_le_of_not_isLong hy a 0]

theorem torusNorm_start_le {x : Fin (j + 1) → Plane} (hx : ¬IsLong d x) (z : Plane)
    (a : Fin (j + 1)) : torusNorm L (x a - z) ≤ torusNorm L (x 0 - z) + d := by
  have h1 := Choice.torusNorm_triangle L (x 0 - z) (x a - x 0)
  rw [show x 0 - z + (x a - x 0) = x a - z by abel] at h1
  linarith [dist_le_of_not_isLong hx a 0]

theorem visits_start (hL : 0 < L) {x : Fin (j + 1) → Plane} {y : Plane} {b : Fin 2 → ZMod k}
    (hy : boxOf L k y = b) (h : torusNorm L (x 0 - y) < L / k) : Visits L 1 b x :=
  ⟨0, FieldBound.boxOf_mem_boxNear hL (Finset.mem_singleton.2 hy) h⟩

theorem torusNorm_zero_lt (hr : 0 < r) (hL : 0 < L) (hrk : r < L / k) (x : Plane) :
    torusNorm L (x - x) < L / k := by
  have h := Choice.torusNorm_le L (x - x) 0
  rw [sub_self, Unfold.period_zero, add_zero, norm_zero] at h
  rw [sub_self]
  linarith

open Classical in
/-- **Comparison of two times.** -/
theorem nearCount_compare (hL : 0 < L) (hr : 0 < r) (hrk : r < L / k) (hd : d ≤ r / 4)
    (U : Finset (Fin 2 → ZMod k)) (w : Fin n → Fin (j + 1) → Plane) (a : Fin (j + 1)) :
    nearCount L r k U (fun i => w i 0) ≤ nearCount L (2 * r) k (boxNear 1 U) (fun i => w i a) +
      5 * ∑ i, (U.filter fun c => IsLong d (w i) ∧ Visits L 1 c (w i)).card := by
  set A := Finset.univ.filter fun i => boxOf L k (w i 0) ∈ U ∧
    ∃ i', i' ≠ i ∧ torusNorm L (w i 0 - w i' 0) ≤ r with hA
  set B := Finset.univ.filter fun i => boxOf L k (w i a) ∈ boxNear 1 U ∧
    ∃ i', i' ≠ i ∧ torusNorm L (w i a - w i' a) ≤ 2 * r with hB
  set N := Finset.univ.filter fun i => IsLong d (w i) ∧ ∃ c ∈ U, Visits L 1 c (w i) with hN
  have hself : ∀ i ∈ A, IsLong d (w i) → i ∈ N := fun i hi hl => by
    have h1 := (Finset.mem_filter.1 hi).2.1
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, _, h1,
      visits_start hL rfl (torusNorm_zero_lt hr hL hrk _)⟩
  have hbox : ∀ i ∈ A, ¬IsLong d (w i) → boxOf L k (w i a) ∈ boxNear 1 U := fun i hi hl => by
    refine FieldBound.boxOf_mem_boxNear hL (Finset.mem_filter.1 hi).2.1 ?_
    have h1 := torusNorm_start_le (L := L) hl (w i 0) a
    have h2 := Choice.torusNorm_le L (w i 0 - w i 0) 0
    rw [sub_self, Unfold.period_zero, add_zero, norm_zero] at h2
    rw [sub_self] at h1
    linarith
  -- the particles charged to a long path
  set R : Fin n → Finset (Fin n) := fun i' => A.filter fun i => i ∉ B ∧ ¬IsLong d (w i) ∧
    torusNorm L (w i 0 - w i' 0) ≤ r with hR
  have hcover : A ⊆ B ∪ (N ∪ N.biUnion R) := fun i hi => by
    by_cases hl : IsLong d (w i)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hself i hi hl))
    by_cases hiB : i ∈ B
    · exact Finset.mem_union_left _ hiB
    obtain ⟨hiU, i', hne, hdist⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i', ?_,
      Finset.mem_filter.2 ⟨hi, hiB, hl, hdist⟩⟩))
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, _, hiU, visits_start hL rfl ?_⟩
    · by_contra hl'
      refine hiB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbox i hi hl, i', hne, ?_⟩)
      have h1 := torusNorm_later_le (L := L) hl hl' a
      linarith
    · rw [Choice.torusNorm_sub_comm]
      exact hdist.trans_lt hrk
  have hfour : ∀ i' ∈ N, (R i').card ≤ 4 := fun i' _ => by
    refine card_torus_le_four (R i') L (fun i => w i a) (w i' 0) hr (fun i hi => ?_)
      fun i₁ h₁ i₂ h₂ hne => ?_
    · obtain ⟨-, -, hl, hdist⟩ := Finset.mem_filter.1 hi
      have h1 := torusNorm_start_le (L := L) hl (w i' 0) a
      linarith
    · obtain ⟨hA₁, hB₁, hl₁, -⟩ := Finset.mem_filter.1 h₁
      refine not_le.1 fun h => hB₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbox i₁ hA₁ hl₁, i₂,
        hne.symm, h⟩)
  have hcount : N.card ≤ ∑ i, (U.filter fun c => IsLong d (w i) ∧ Visits L 1 c (w i)).card := by
    rw [Finset.card_eq_sum_ones]
    refine (Finset.sum_le_sum fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ N))
    obtain ⟨-, hl, c, hc, hv⟩ := Finset.mem_filter.1 hi
    exact Finset.card_pos.2 ⟨c, Finset.mem_filter.2 ⟨hc, hl, hv⟩⟩
  have h1 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h2 : (N.biUnion R).card ≤ N.card * 4 := Finset.card_biUnion_le_card_mul _ _ _ hfour
  have h3 : A.card ≤ B.card +
      5 * ∑ i, (U.filter fun c => IsLong d (w i) ∧ Visits L 1 c (w i)).card := by omega
  unfold nearCount
  convert h3

end Compare

/-! ### Sums over boxes -/

/-- The number of close pairs in a set of boxes is the sum over the boxes. -/
theorem sum_nearCount (L r : ℝ) {k n : ℕ} (U : Finset (Fin 2 → ZMod k)) (X : Fin n → Plane) :
    ∑ b ∈ U, nearCount L r k {b} X = nearCount L r k U X := by
  classical
  unfold nearCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨b, hb, h1, h2⟩ => ⟨h1 ▸ hb, h2⟩, fun ⟨h1, h2⟩ => ⟨_, h1, rfl, h2⟩⟩
  · intro b _ b' _ hne
    refine Finset.disjoint_left.2 fun i hi hi' => hne ?_
    rw [← Finset.mem_singleton.1 (Finset.mem_filter.1 hi).2.1,
      Finset.mem_singleton.1 (Finset.mem_filter.1 hi').2.1]

/-- If all boxes of `U` have more than `A` close pairs, then `U` has at least `A |U|`. -/
theorem card_mul_le_nearCount {L r A : ℝ} {k n : ℕ} {U : Finset (Fin 2 → ZMod k)}
    {X : Fin n → Plane} (h : ∀ b ∈ U, A < nearCount L r k {b} X) :
    A * U.card ≤ nearCount L r k U X := by
  rw [← sum_nearCount L r U X, Nat.cast_sum, mul_comm, ← nsmul_eq_mul]
  exact Finset.card_nsmul_le_sum _ _ _ fun b hb => (h b hb).le

end BoseGas2D.Gas.IsolationBound
