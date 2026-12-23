-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.State

/-!
# Counting

Sizes of balls on the torus, existence of nets, and the number of net faces in a ball.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-- The number of residues within distance `s` of zero. -/
def arc (n : ℕ) [NeZero n] (s : ℕ) : ℕ := (Finset.univ.filter fun t : ZMod n => circ t ≤ s).card

lemma arc_le (s : ℕ) : arc n s ≤ 2 * s + 1 := by
  have h : (Finset.univ.filter fun t : ZMod n => circ t ≤ s).card ≤ (Finset.Icc (-(s : ℤ)) s).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.valMinAbs) (fun t ht => ?_)
      (ZMod.injective_valMinAbs.injOn)
    have ht' : circ t ≤ s := by simpa using ht
    unfold circ at ht'
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor <;> omega
  refine h.trans ?_
  rw [Int.card_Icc]; omega

lemma arc_le_n (s : ℕ) : arc n s ≤ n := by
  refine (Finset.card_le_univ _).trans ?_
  rw [ZMod.card]

lemma le_arc (s : ℕ) : min n (s + 1) ≤ arc n s := by
  have h : (Finset.range (min n (s + 1))).card ≤
      (Finset.univ.filter fun t : ZMod n => circ t ≤ s).card := by
    refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) : ZMod n)) (fun i hi => ?_) ?_
    · simp only [Finset.coe_range, Set.mem_Iio, lt_min_iff] at hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      have := circ_intCast_le (n := n) (i : ℤ)
      simp only [Int.cast_natCast, Int.natAbs_natCast] at this
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_range, Set.mem_Iio, lt_min_iff] at hi hj
      have := (ZMod.natCast_eq_natCast_iff' i j n).1 hij
      rwa [Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at this
  rwa [Finset.card_range] at h

lemma card_ball (x : Vertex n) (s : ℕ) : (ball x s).card = arc n s ^ 2 := by
  have h : ball x s = ((Finset.univ.filter fun t : ZMod n => circ (t - x.1) ≤ s) ×ˢ
      (Finset.univ.filter fun t : ZMod n => circ (t - x.2) ≤ s)) := by
    ext y; simp [ball, supDist_def]
  have tr : ∀ c : ZMod n, (Finset.univ.filter fun t : ZMod n => circ (t - c) ≤ s).card = arc n s := by
    intro c
    refine Finset.card_bij (fun t _ => t - c) (fun t ht => by simpa using ht)
      (fun t _ t' _ h => sub_left_injective h) fun t ht => ⟨t + c, by simpa using ht, by simp⟩
  rw [h, Finset.card_product, tr, tr, sq]

lemma card_ball_le (x : Vertex n) (s : ℕ) : (ball x s).card ≤ (2 * s + 1) ^ 2 := by
  rw [card_ball]; exact Nat.pow_le_pow_left (arc_le s) 2

lemma card_edgeBall_le (x : Vertex n) (s : ℕ) :
    (Finset.univ.filter fun e : Edge n => supDist e.1 x ≤ s).card ≤ 2 * (2 * s + 1) ^ 2 := by
  have h : (Finset.univ.filter fun e : Edge n => supDist e.1 x ≤ s) =
      ball x s ×ˢ (Finset.univ : Finset Dir) := by
    ext e; simp [ball]
  rw [h, Finset.card_product, show (Finset.univ : Finset Dir).card = 2 from rfl, mul_comm]
  exact Nat.mul_le_mul_left 2 (card_ball_le x s)

/-- A maximal set of faces at pairwise distance greater than `r` is a net. -/
theorem exists_isNet (n : ℕ) [NeZero n] (r : ℕ) : ∃ G : Finset (Vertex n), IsNet r G := by
  classical
  set P : Finset (Vertex n) → Prop := fun G => ∀ x ∈ G, ∀ y ∈ G, x ≠ y → r < supDist x y with hP
  obtain ⟨G, hG, hmax⟩ := (Finset.univ.filter P).exists_max_image Finset.card
    ⟨∅, by simp [hP]⟩
  rw [Finset.mem_filter] at hG
  refine ⟨G, hG.2, fun x => ?_⟩
  by_contra hc
  push Not at hc
  have hx : x ∉ G := fun h => by have := hc x h; simp at this
  have hins : P (insert x G) := by
    intro y hy z hz hyz
    rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact absurd rfl hyz
    · rw [supDist_comm]; exact hc z hz'
    · exact hc y hy'
    · exact hG.2 y hy' z hz' hyz
  have := hmax (insert x G) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hins⟩)
  rw [Finset.card_insert_of_notMem hx] at this
  omega

/-- The number of net faces within distance `s` of a face is at most `(4 s / r + 2)²`. -/
theorem card_net_le {r : ℕ} (hr : 1 ≤ r) {G : Finset (Vertex n)} (hG : IsNet r G) (z : Vertex n)
    (s : ℕ) : ((G.filter fun x => supDist x z ≤ s).card : ℝ) ≤ (4 * (s / r : ℝ) + 2) ^ 2 := by
  classical
  set ρ := r / 2 with hρ
  set F := G.filter fun x => supDist x z ≤ s with hF
  have hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (ball x ρ) (ball y ρ) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_ball] at hu hu'
    have h₁ := hG.separated x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1 hxy
    have h₂ := supDist_triangle x u y
    rw [supDist_comm x u] at h₂
    omega
  have hsub : F.biUnion (fun x => ball x ρ) ⊆ ball z (s + ρ) := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := Finset.mem_biUnion.1 hu
    rw [mem_ball] at hux ⊢
    have h₁ := (Finset.mem_filter.1 hx).2
    have h₂ := supDist_triangle u x z
    omega
  have hcard : F.card * arc n ρ ^ 2 ≤ arc n (s + ρ) ^ 2 := by
    have := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, card_ball] at this
    simpa [card_ball] using this
  -- compare the two arcs
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hρr : (r : ℝ) ≤ 2 * (ρ + 1) := by
    have : r ≤ 2 * (ρ + 1) := by omega
    exact_mod_cast this
  have hA : (arc n (s + ρ) : ℝ) ≤ (4 * (s / r : ℝ) + 2) * arc n ρ := by
    have h₁ : (arc n (s + ρ) : ℝ) ≤ 2 * (s + ρ) + 1 := by exact_mod_cast arc_le (n := n) (s + ρ)
    have h₂ : (arc n (s + ρ) : ℝ) ≤ n := by exact_mod_cast arc_le_n (n := n) (s + ρ)
    have h₃ : (min n (ρ + 1) : ℕ) ≤ (arc n ρ : ℝ) := by exact_mod_cast le_arc (n := n) ρ
    have h₄ : (0 : ℝ) ≤ s / r := by positivity
    rcases le_total n (ρ + 1) with h | h
    · rw [min_eq_left h] at h₃
      have h₅ : (0 : ℝ) ≤ arc n ρ := Nat.cast_nonneg _
      nlinarith
    · rw [min_eq_right h] at h₃
      push_cast at h₃
      have h₅ : 2 * (s : ℝ) ≤ 4 * (s / r) * (ρ + 1) := by
        have : 2 * (s : ℝ) = 2 * (s / r) * r := by field_simp
        rw [this]
        nlinarith
      nlinarith
  have hpos : (0 : ℝ) < arc n ρ := by
    have h₁ := le_arc (n := n) ρ
    have h₂ := Nat.pos_of_ne_zero (NeZero.ne n)
    have : 0 < arc n ρ := lt_of_lt_of_le (lt_min h₂ (Nat.succ_pos _)) h₁
    exact_mod_cast this
  have h₆ : (F.card : ℝ) * arc n ρ ^ 2 ≤ (4 * (s / r : ℝ) + 2) ^ 2 * arc n ρ ^ 2 := by
    calc (F.card : ℝ) * arc n ρ ^ 2 ≤ (arc n (s + ρ) : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ ((4 * (s / r : ℝ) + 2) * arc n ρ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2
      _ = _ := by ring
  exact le_of_mul_le_mul_right h₆ (by positivity)

/-- The number of faces in `G_z(b)`. -/
lemma card_netBall_le {r : ℕ} (hr : 1 ≤ r) {G : Finset (Vertex n)} (hG : IsNet r G) (z : Vertex n)
    (b : ℕ) : ((netBall G r z b).card : ℝ) ≤ (4 * b + 2) ^ 2 := by
  have h := card_net_le hr hG z (b * r)
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rwa [Nat.cast_mul, mul_div_assoc, div_self hrpos, mul_one] at h

end BoseGas2D.Planar
