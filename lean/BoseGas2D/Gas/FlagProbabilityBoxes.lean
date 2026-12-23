-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.RemovalBoxes

/-!
# Boxes near a leg

The first anchor of a strongly good leg lies in its box, the second one at a distance of at most six
sides. So all legs that are counted in the cap of this leg begin or end in the neighbourhood of the box.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FlagProbability

open Planar (Vertex)

/-! ### Vertices and boxes -/

theorem vertexBox_injective (k : ℕ) : Function.Injective (vertexBox : Vertex k → Fin 2 → ZMod k) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [vertexBox, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

theorem mem_boxNear_singleton {k : ℕ} [NeZero k] {r : ℕ} {c c' : Fin 2 → ZMod k} :
    c ∈ boxNear r {c'} ↔ ∀ i, (c i - c' i).valMinAbs.natAbs ≤ r := by
  simp [boxNear]

theorem mem_boxNear_comm {k : ℕ} [NeZero k] {r : ℕ} {c c' : Fin 2 → ZMod k} :
    c ∈ boxNear r {c'} ↔ c' ∈ boxNear r {c} := by
  rw [mem_boxNear_singleton, mem_boxNear_singleton]
  refine forall_congr' fun i => ?_
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]

open Classical in
/-- A box is in the neighbourhood of at most `121²` boxes. -/
theorem card_filter_boxNear_le {k : ℕ} [NeZero k] (V : Finset (Vertex k)) (c : Fin 2 → ZMod k) :
    (V.filter fun x => c ∈ boxNear 60 {vertexBox x}).card ≤ 121 ^ 2 := by
  have h1 : (V.filter fun x => c ∈ boxNear 60 {vertexBox x}).card ≤ (boxNear 60 {c}).card := by
    refine Finset.card_le_card_of_injOn vertexBox (fun x hx => ?_) (vertexBox_injective k).injOn
    exact mem_boxNear_comm.1 (Finset.mem_filter.1 hx).2
  refine h1.trans ((Removal.card_boxNear_le 60 {c}).trans ?_)
  simp

/-! ### Distances -/

/-- Points at a distance of less than `r` sides lie in boxes at a distance of at most `r`. -/
theorem boxOf_mem_boxNear {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {r : ℕ} {x y : Plane}
    (h : torusNorm L (x - y) < r * (L / k)) : boxOf L k x ∈ boxNear r {boxOf L k y} := by
  obtain ⟨u, hu⟩ := Removal.exists_floor_shift hL (NeZero.pos k) h
  rw [mem_boxNear_singleton]
  intro i
  have h1 := hu i
  set s := x i * k / L
  set t := y i * k / L
  have h2 : boxOf L k x i - boxOf L k y i = ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ZMod k) := by
    rw [Int.floor_sub_intCast]
    simp only [boxOf]
    push_cast
    simp [s, t]
  rw [h2]
  refine (Removal.natAbs_valMinAbs_intCast_le k _).trans ?_
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  have h5 := Int.floor_le (t - (u i * k : ℤ))
  have h6 := Int.lt_floor_add_one (t - (u i * k : ℤ))
  obtain ⟨h7, h8⟩ := abs_lt.1 h1
  have h9 : ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) < r + 1 := by push_cast at *; linarith
  have h10 : (-(r + 1) : ℝ) < ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) := by push_cast at *; linarith
  have h11 : ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ < r + 1 := by exact_mod_cast h9
  have h12 : -((r : ℤ) + 1) < ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ := by exact_mod_cast h10
  omega

theorem torusNorm_add_le (L : ℝ) (x y : Plane) : torusNorm L (x + y) ≤ torusNorm L x + ‖y‖ := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (torusNorm L x) hε)
  calc torusNorm L (x + y) ≤ ‖x + y + period L u‖ :=
        ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u
    _ = ‖(x + period L u) + y‖ := by congr 1; abel
    _ ≤ ‖x + period L u‖ + ‖y‖ := norm_add_le _ _
    _ < _ := by linarith

theorem torusNorm_sub_comm (L : ℝ) (x y : Plane) : torusNorm L (x - y) = torusNorm L (y - x) := by
  rw [← neg_sub y x]
  unfold torusNorm
  rw [← (Equiv.neg (Fin 2 → ℤ)).iInf_comp]
  refine iInf_congr fun u => ?_
  have h : period L (-u) = -period L u := by ext i; simp [period]
  rw [Equiv.neg_apply, h, ← neg_add, norm_neg]

/-- The points of the square of `x` have the box of `x`. -/
theorem boxOf_eq_of_mem_planeBox {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {x z : Plane}
    (h : z ∈ planeBox (L / k) (squareOf (L / k) x)) : boxOf L k z = boxOf L k x := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := div_pos hL hk
  funext l
  have h1 := h l
  have e : ∀ y : Plane, y l * k / L = y l / (L / k) := fun y => by field_simp
  simp only [boxOf]
  rw [e, e]
  congr 1
  rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
  simp only [squareOf, mem_Ico] at h1
  exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-! ### Strongly good legs -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ} {v : ℝ → ℝ≥0∞} {h s r₀ ν ν' : ℝ} {m : ℕ}
  {P Q : ι → Fin (j + 1) → Plane} {b : ι → Plane} {i : ι}

theorem isStrong_mono {L : ℝ} (hν : ν' ≤ ν) (hi : IsStrong v L h m s r₀ ν' P Q b i) :
    IsStrong v L h m s r₀ ν P Q b i where
  confined := hi.confined
  separated := hi.separated
  passes := hi.passes
  supply d e := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hi.supply d e)
    have := sq_nonneg s
    nlinarith

/-- In the square of the first anchor there is a possible middle point. -/
theorem exists_middle {L : ℝ} (hs : 0 < s) (hν : ν < 1) (hi : IsStrong v L h m s r₀ ν P Q b i) :
    ∃ z ∈ planeBox s (squareOf s (P i 0)), ‖b i - z‖ ≤ 6 * s := by
  have h1 := hi.supply .east false
  have h2 : 0 < ENNReal.ofReal ((1 - ν) * s ^ 2) :=
    ENNReal.ofReal_pos.2 (mul_pos (by linarith) (by positivity))
  obtain ⟨z, hz, hz'⟩ := nonempty_of_measure_ne_zero (h2.trans_le h1).ne'
  simp only [cellStep, Bool.false_eq_true, ite_false, add_zero] at hz
  exact ⟨z, hz, hz'.near_end⟩

/-- The legs that begin at a distance of at most `50 s`. -/
theorem first_mem_boxNear {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {a a' : Plane}
    (h : torusNorm L (a - a') ≤ 50 * (L / k)) : boxOf L k a' ∈ boxNear 60 {boxOf L k a} := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  refine boxOf_mem_boxNear hL ?_
  rw [torusNorm_sub_comm]
  push_cast
  linarith

/-- The legs that end at a distance of at most `50 s` from the end of a strongly good leg. -/
theorem second_mem_boxNear {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (hν : ν < 1)
    (hi : IsStrong v L h m (L / k) r₀ ν P Q b i) {b' : Plane}
    (hb : torusNorm L (b i - b') ≤ 50 * (L / k)) :
    boxOf L k b' ∈ boxNear 60 {boxOf L k (P i 0)} := by
  have hs : 0 < L / k := div_pos hL (by exact_mod_cast NeZero.pos k)
  obtain ⟨z, hz, hz'⟩ := exists_middle hs hν hi
  rw [← boxOf_eq_of_mem_planeBox hL hz]
  refine boxOf_mem_boxNear hL ?_
  have h1 : b' - z = (b' - b i) + (b i - z) := by abel
  rw [torusNorm_sub_comm] at hb
  rw [h1]
  refine (torusNorm_add_le L _ _).trans_lt ?_
  push_cast
  linarith

end BoseGas2D.Gas.FlagProbability
