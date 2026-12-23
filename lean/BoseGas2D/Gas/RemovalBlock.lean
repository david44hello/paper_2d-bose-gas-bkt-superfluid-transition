-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalBoxes

/-!
# One box as a block of finer boxes

A box is divided into `s²` boxes of a finer grid. The neighbours of this block are a frame with a number of
boxes of the order `s` only.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

/-- Squares of boxes, as images of squares of integers. -/
@[expose] def square (k : ℕ) (a b : ℤ) : Finset (Fin 2 → ZMod k) :=
  (Fintype.piFinset fun _ : Fin 2 => Finset.Ico a b).image fun z i => (z i : ZMod k)

/-- The box zero of the grid with `k²` boxes, in the grid with `(k s)²` boxes. -/
@[expose] def block (k s : ℕ) : Finset (Fin 2 → ZMod (k * s)) := square (k * s) 0 s

theorem mem_square {k : ℕ} {a b : ℤ} {c : Fin 2 → ZMod k} :
    c ∈ square k a b ↔ ∀ i, ∃ z : ℤ, a ≤ z ∧ z < b ∧ (z : ZMod k) = c i := by
  classical
  unfold square
  simp only [Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Ico]
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    exact ⟨z i, (hz i).1, (hz i).2, rfl⟩
  · intro h
    choose z h1 h2 h3 using h
    exact ⟨z, fun i => ⟨h1 i, h2 i⟩, funext h3⟩

theorem boxOf_mem_block (L : ℝ) {k s : ℕ} (hs : 0 < s) (x : Plane) :
    boxOf L (k * s) x ∈ block k s ↔ boxOf L k x = 0 := by
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  unfold block
  rw [mem_square, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [boxOf, floor_div k hs, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set F := ⌊x i * (k * s : ℕ) / L⌋
  constructor
  · rintro ⟨z, hz0, hz1, hz⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hz
    obtain ⟨d, hd⟩ := hz
    refine ⟨d, ?_⟩
    have h1 : F = z + s * (k * d) := by push_cast at hd; linear_combination hd
    rw [h1, Int.add_mul_ediv_left _ _ hs'.ne', Int.ediv_eq_zero_of_lt hz0 hz1, zero_add]
  · rintro ⟨d, hd⟩
    refine ⟨F % s, Int.emod_nonneg _ hs'.ne', Int.emod_lt_of_pos _ hs', ?_⟩
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨d, ?_⟩
    have h1 := Int.emod_add_mul_ediv F s
    push_cast
    linear_combination -h1 + (s : ℤ) * hd

theorem boxCount_block (L : ℝ) {k s : ℕ} (hs : 0 < s) {n : ℕ} (X : Fin n → Plane) :
    boxCount L (k * s) (block k s) X = boxCount L k {0} X := by
  unfold boxCount
  simp only [boxOf_mem_block L hs, Finset.mem_singleton]

theorem block_nonempty {k s : ℕ} (hs : 0 < s) : (block k s).Nonempty :=
  ⟨0, mem_square.2 fun _ => ⟨0, le_rfl, by exact_mod_cast hs, by simp⟩⟩

theorem card_square_le (k : ℕ) (a b : ℤ) : (square k a b).card ≤ (b - a).toNat ^ 2 := by
  classical
  unfold square
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  simp

theorem card_block_le (k s : ℕ) : (block k s).card ≤ s ^ 2 := by
  refine (card_square_le _ _ _).trans (le_of_eq ?_)
  simp

/-! ### Neighbours -/

theorem boxNear_mono {k : ℕ} [NeZero k] {r r' : ℕ} (h : r ≤ r') (B : Finset (Fin 2 → ZMod k)) :
    boxNear r B ⊆ boxNear r' B := by
  intro c hc
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨c', h1, h2⟩ := hc
  exact ⟨c', h1, fun i => (h2 i).trans h⟩

theorem boxNear_boxNear {k : ℕ} [NeZero k] (r r' : ℕ) (B : Finset (Fin 2 → ZMod k)) :
    boxNear r (boxNear r' B) ⊆ boxNear (r + r') B := by
  intro c hc
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨c', ⟨c'', h1, h2⟩, h3⟩ := hc
  refine ⟨c'', h1, fun i => ?_⟩
  have h4 := ZMod.natAbs_valMinAbs_add_le (c i - c' i) (c' i - c'' i)
  rw [sub_add_sub_cancel] at h4
  exact h4.trans ((Int.natAbs_add_le _ _).trans (add_le_add (h3 i) (h2 i)))

theorem boxNear_square {k : ℕ} [NeZero k] (r : ℕ) (a b : ℤ) :
    boxNear r (square k a b) ⊆ square k (a - r) (b + r) := by
  intro c hc
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  obtain ⟨c', h1, h2⟩ := hc
  rw [mem_square] at h1 ⊢
  intro i
  obtain ⟨z, h3, h4, h5⟩ := h1 i
  have h6 := h2 i
  refine ⟨z + (c i - c' i).valMinAbs, by omega, by omega, ?_⟩
  push_cast
  rw [h5]
  simp

/-- **The frame.** -/
theorem card_frame_le {k s : ℕ} [NeZero (k * s)] (hs : 0 < s) (r : ℕ) :
    (boxNear r (block k s) \ block k s).card ≤ (4 * r + 4 * r ^ 2) * s := by
  classical
  have h1 : boxNear r (block k s) \ block k s ⊆
      ((Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 - r : ℤ) (s + r)) \
        Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 : ℤ) s).image
          fun z i => (z i : ZMod (k * s)) := by
    intro c hc
    rw [Finset.mem_sdiff] at hc
    have h2 := boxNear_square r 0 s hc.1
    unfold square at h2
    obtain ⟨z, h3, rfl⟩ := Finset.mem_image.1 h2
    refine Finset.mem_image.2 ⟨z, Finset.mem_sdiff.2 ⟨h3, fun h4 => hc.2 ?_⟩, rfl⟩
    exact Finset.mem_image.2 ⟨z, h4, rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_sdiff_of_subset]
  · rw [Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e1 : ((s : ℤ) + r - (0 - r)).toNat = s + 2 * r := by omega
    have e2 : ((s : ℤ) - 0).toNat = s := by omega
    rw [e1, e2, Nat.sub_le_iff_le_add]
    nlinarith [Nat.mul_le_mul_left (4 * r ^ 2) (Nat.succ_le_of_lt hs)]
  · refine Fintype.piFinset_subset _ _ fun _ => Finset.Ico_subset_Ico (by omega) (by omega)

/-- Points in boxes that are not close have at least the distance of a box. -/
theorem le_torusNorm {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)}
    {x y : Plane} (hx : boxOf L k x ∈ boxNear 2 B) (hy : boxOf L k y ∉ boxNear 5 B) :
    L / k ≤ torusNorm L (y - x) := by
  by_contra h
  push Not at h
  exact hy (boxNear_mono (by norm_num) B (boxNear_boxNear 1 2 B (boxOf_mem_boxNear hL hx h)))

end BoseGas2D.Gas.Removal
