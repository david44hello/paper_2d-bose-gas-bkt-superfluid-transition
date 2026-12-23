-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# Boxes visited by a path

A path of diameter `d` visits the neighbourhoods of at most `C (1 + d²/s²)` boxes of side `s`, and all
points near it lie near each of these boxes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.VisitBound

variable {k : ℕ} [NeZero k]

theorem mem_boxNear {r : ℕ} {B : Finset (Fin 2 → ZMod k)} {c : Fin 2 → ZMod k} :
    c ∈ boxNear r B ↔ ∃ c' ∈ B, ∀ i, (c i - c' i).valMinAbs.natAbs ≤ r := by
  simp [boxNear]

theorem boxNear_mono {r r' : ℕ} (h : r ≤ r') (B : Finset (Fin 2 → ZMod k)) :
    boxNear r B ⊆ boxNear r' B := by
  intro c hc
  obtain ⟨c', hc', h1⟩ := mem_boxNear.1 hc
  exact mem_boxNear.2 ⟨c', hc', fun i => (h1 i).trans h⟩

theorem mem_boxNear_trans {a b : ℕ} {B : Finset (Fin 2 → ZMod k)} {c c' : Fin 2 → ZMod k}
    (h : c ∈ boxNear a {c'}) (h' : c' ∈ boxNear b B) : c ∈ boxNear (b + a) B := by
  obtain ⟨c₁, hc₁, h1⟩ := mem_boxNear.1 h
  obtain ⟨c₂, hc₂, h2⟩ := mem_boxNear.1 h'
  rw [Finset.mem_singleton] at hc₁
  subst hc₁
  refine mem_boxNear.2 ⟨c₂, hc₂, fun i => ?_⟩
  have h3 : c i - c₂ i = (c i - c₁ i) + (c₁ i - c₂ i) := by ring
  rw [h3]
  refine (ZMod.natAbs_valMinAbs_add_le _ _).trans ((Int.natAbs_add_le _ _).trans ?_)
  have := h1 i
  have := h2 i
  omega

theorem mem_boxNear_symm {a : ℕ} {c c' : Fin 2 → ZMod k} (h : c ∈ boxNear a {c'}) :
    c' ∈ boxNear a {c} := by
  obtain ⟨c₁, hc₁, h1⟩ := mem_boxNear.1 h
  rw [Finset.mem_singleton] at hc₁
  subst hc₁
  refine mem_boxNear.2 ⟨c, Finset.mem_singleton_self _, fun i => ?_⟩
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  exact h1 i

theorem mem_boxNear_self {B : Finset (Fin 2 → ZMod k)} (hB : B.Nonempty) (c : Fin 2 → ZMod k) :
    c ∈ boxNear k B := by
  obtain ⟨c', hc'⟩ := hB
  exact mem_boxNear.2 ⟨c', hc', fun i => (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)⟩

/-- Points at a distance of at most `R` sides lie in boxes that are `R`-neighbours. -/
theorem boxOf_mem_of_norm_le {L : ℝ} (hL : 0 < L) {R : ℕ} {x y : Plane}
    (h : ‖x - y‖ ≤ R * (L / k)) : boxOf L k x ∈ boxNear R {boxOf L k y} := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  refine mem_boxNear.2 ⟨_, Finset.mem_singleton_self _, fun i => ?_⟩
  have h1 : |x i * k / L - y i * k / L| ≤ R := by
    have h2 : x i * k / L - y i * k / L = (x - y) i * (k / L) := by
      rw [PiLp.sub_apply]; ring
    rw [h2, abs_mul, abs_of_pos (div_pos hk hL)]
    have h3 := PiLp.norm_apply_le (x - y) i
    rw [Real.norm_eq_abs] at h3
    calc _ ≤ R * (L / k) * (k / L) := by gcongr; exact h3.trans h
      _ = R := by field_simp
  set s := x i * k / L
  set t := y i * k / L
  have h2 : boxOf L k x i - boxOf L k y i = ((⌊s⌋ - ⌊t⌋ : ℤ) : ZMod k) := by
    simp only [boxOf]
    push_cast
    simp [s, t]
  rw [h2]
  refine (FieldBound.natAbs_valMinAbs_intCast_le k _).trans ?_
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  have h5 := Int.floor_le t
  have h6 := Int.lt_floor_add_one t
  obtain ⟨h7, h8⟩ := abs_le.1 h1
  have h9 : ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) < ((R + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h10 : ((-(R + 1) : ℤ) : ℝ) < ((⌊s⌋ - ⌊t⌋ : ℤ) : ℝ) := by push_cast; linarith
  have h11 : ⌊s⌋ - ⌊t⌋ < (R + 1 : ℤ) := by exact_mod_cast h9
  have h12 : -(R + 1 : ℤ) < ⌊s⌋ - ⌊t⌋ := by exact_mod_cast h10
  omega

theorem boxOf_mem_ceil {L : ℝ} (hL : 0 < L) {d : ℝ} {x y : Plane} (h : ‖x - y‖ ≤ d) :
    boxOf L k x ∈ boxNear ⌈d / (L / k)⌉₊ {boxOf L k y} := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  refine boxOf_mem_of_norm_le hL (h.trans ?_)
  calc d = d / (L / k) * (L / k) := by field_simp
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

/-- A point near a path that visits the neighbourhood of a box of `U`. -/
theorem boxOf_mem_of_visits {L : ℝ} (hL : 0 < L) {A : ℕ} {U : Finset (Fin 2 → ZMod k)}
    {c : Fin 2 → ZMod k} (hc : c ∈ U) {r : ℕ} {w : Fin (r + 1) → Plane} (hw : Visits L A c w)
    {d e : ℝ} (hd : ∀ i i', ‖w i - w i'‖ ≤ d) {x : Plane} {i : Fin (r + 1)} (hx : ‖x - w i‖ ≤ e) :
    boxOf L k x ∈ boxNear (A + ⌈(e + d) / (L / k)⌉₊) U := by
  obtain ⟨i', hi'⟩ := hw
  have h1 : boxOf L k (w i') ∈ boxNear A U := by
    obtain ⟨c', hc', h2⟩ := mem_boxNear.1 hi'
    rw [Finset.mem_singleton] at hc'
    exact mem_boxNear.2 ⟨c', hc' ▸ hc, h2⟩
  refine mem_boxNear_trans (boxOf_mem_ceil hL ?_) h1
  calc ‖x - w i'‖ = ‖(x - w i) + (w i - w i')‖ := by congr 1; abel
    _ ≤ ‖x - w i‖ + ‖w i - w i'‖ := norm_add_le _ _
    _ ≤ e + d := add_le_add hx (hd i i')

open Classical in
/-- The number of boxes whose neighbourhood is visited by a path of diameter at most `d`. -/
theorem card_visits_le {L : ℝ} (hL : 0 < L) (A : ℕ) (U : Finset (Fin 2 → ZMod k)) {r : ℕ}
    {w : Fin (r + 1) → Plane} {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ i i', ‖w i - w i'‖ ≤ d) :
    ((U.filter fun c => Visits L A c w).card : ℝ) ≤
      2 * (2 * A + 3) ^ 2 + 8 * (d / (L / k)) ^ 2 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h1 : (U.filter fun c => Visits L A c w) ⊆
      boxNear (⌈d / (L / k)⌉₊ + A) {boxOf L k (w 0)} := by
    intro c hc
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hc).2
    exact mem_boxNear_trans (mem_boxNear_symm hi) (boxOf_mem_ceil hL (hd i 0))
  have h2 := (Finset.card_le_card h1).trans (FieldBound.card_boxNear_le _ _)
  rw [Finset.card_singleton, one_mul] at h2
  have h3 : ((U.filter fun c => Visits L A c w).card : ℝ) ≤
      (2 * (⌈d / (L / k)⌉₊ + A) + 1) ^ 2 := by exact_mod_cast h2
  have h4 : 0 ≤ d / (L / k) := by positivity
  have h5 := Nat.ceil_lt_add_one h4
  have h6 : (2 * ((⌈d / (L / k)⌉₊ : ℝ) + A) + 1) ^ 2 ≤ ((2 * A + 3) + 2 * (d / (L / k))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [sq_nonneg ((2 * (A : ℝ) + 3) - 2 * (d / (L / k)))]

/-- The first of the neighbourhoods of `U` that contains two given points. -/
theorem exists_colour (L : ℝ) {U : Finset (Fin 2 → ZMod k)} (hU : U.Nonempty) (x x' : Plane) :
    ∃ M : ℕ, M ≤ k ∧ boxOf L k x ∈ boxNear M U ∧ boxOf L k x' ∈ boxNear M U ∧
      ∀ n, boxOf L k x ∈ boxNear n U → boxOf L k x' ∈ boxNear n U → M ≤ n := by
  classical
  have h : ∃ n, boxOf L k x ∈ boxNear n U ∧ boxOf L k x' ∈ boxNear n U :=
    ⟨k, mem_boxNear_self hU _, mem_boxNear_self hU _⟩
  exact ⟨Nat.find h, Nat.find_min' h ⟨mem_boxNear_self hU _, mem_boxNear_self hU _⟩,
    (Nat.find_spec h).1, (Nat.find_spec h).2, fun n h1 h2 => Nat.find_min' h ⟨h1, h2⟩⟩

theorem measurableSet_visits (L : ℝ) (A : ℕ) (c : Fin 2 → ZMod k) (r : ℕ) :
    MeasurableSet {w : Fin (r + 1) → Plane | Visits L A c w} := by
  have h : {w : Fin (r + 1) → Plane | Visits L A c w} =
      ⋃ i, (fun w => w i) ⁻¹' {x | boxOf L k x ∈ (boxNear A {c} : Set (Fin 2 → ZMod k))} := by
    ext w; simp [Visits]
  rw [h]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i (FieldBound.measurableSet_boxOf L k _)

theorem visits_add_period {L : ℝ} (hL : 0 < L) (A : ℕ) (c : Fin 2 → ZMod k) {r : ℕ}
    (w : Fin (r + 1) → Plane) (u : Fin 2 → ℤ) :
    Visits L A c (fun i => w i + period L u) ↔ Visits L A c w := by
  simp only [Visits, FieldBound.boxOf_add_period hL]

end BoseGas2D.Gas.VisitBound
