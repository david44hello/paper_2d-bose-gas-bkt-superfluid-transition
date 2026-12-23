-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs

/-!
# Distances and short integer paths on the torus

Metric facts for the sup distance, midpoints, and for two faces `x`, `y` an integer edge field with
curl `δ_x - δ_y`, carried by a neighbourhood of a shortest path.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-- The distance of a residue class to zero. -/
def circ (t : ZMod n) : ℕ := t.valMinAbs.natAbs

omit [NeZero n] in
lemma supDist_def (x y : Vertex n) : supDist x y = max (circ (x.1 - y.1)) (circ (x.2 - y.2)) := rfl

omit [NeZero n] in
lemma circ_zero : circ (0 : ZMod n) = 0 := by simp [circ]

omit [NeZero n] in
lemma circ_neg (t : ZMod n) : circ (-t) = circ t := ZMod.natAbs_valMinAbs_neg t

omit [NeZero n] in
lemma circ_eq_zero {t : ZMod n} (h : circ t = 0) : t = 0 := by
  rwa [circ, Int.natAbs_eq_zero, ZMod.valMinAbs_eq_zero] at h

lemma circ_intCast_le (z : ℤ) : circ (z : ZMod n) ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two n _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

lemma circ_add_le (s t : ZMod n) : circ (s + t) ≤ circ s + circ t :=
  (ZMod.natAbs_valMinAbs_add_le s t).trans (Int.natAbs_add_le _ _)

lemma circ_one_le : circ (1 : ZMod n) ≤ 1 := by simpa using circ_intCast_le (n := n) 1

/-- One step towards zero. -/
lemma exists_step {t : ZMod n} {d : ℕ} (h : circ t ≤ d + 1) :
    ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ circ (t - (s : ZMod n)) ≤ d := by
  have ht : ((t.valMinAbs : ℤ) : ZMod n) = t := ZMod.coe_valMinAbs t
  have key : ∀ s : ℤ, circ (t - (s : ZMod n)) ≤ (t.valMinAbs - s).natAbs := fun s => by
    have := circ_intCast_le (n := n) (t.valMinAbs - s)
    rwa [Int.cast_sub, ht] at this
  unfold circ at h
  rcases lt_trichotomy t.valMinAbs 0 with h0 | h0 | h0
  · exact ⟨-1, by simp, (key _).trans (by omega)⟩
  · exact ⟨0, by simp, (key _).trans (by omega)⟩
  · exact ⟨1, by simp, (key _).trans (by omega)⟩

/-- A midpoint. -/
lemma exists_half {t : ZMod n} {d : ℕ} (h : circ t ≤ d) :
    ∃ s : ZMod n, circ s ≤ (d + 1) / 2 ∧ circ (t - s) ≤ (d + 1) / 2 := by
  have ht : ((t.valMinAbs : ℤ) : ZMod n) = t := ZMod.coe_valMinAbs t
  refine ⟨((t.valMinAbs / 2 : ℤ) : ZMod n), (circ_intCast_le _).trans ?_, ?_⟩
  · unfold circ at h; omega
  · have := circ_intCast_le (n := n) (t.valMinAbs - t.valMinAbs / 2)
    rw [Int.cast_sub, ht] at this
    refine this.trans ?_
    unfold circ at h; omega

omit [NeZero n] in
@[simp] lemma supDist_self (x : Vertex n) : supDist x x = 0 := by simp [supDist]

omit [NeZero n] in
lemma supDist_comm (x y : Vertex n) : supDist x y = supDist y x := by
  rw [supDist_def, supDist_def, ← circ_neg (x.1 - y.1), ← circ_neg (x.2 - y.2), neg_sub, neg_sub]

lemma supDist_triangle (x y z : Vertex n) : supDist x z ≤ supDist x y + supDist y z := by
  have h₁ := circ_add_le (x.1 - y.1) (y.1 - z.1)
  have h₂ := circ_add_le (x.2 - y.2) (y.2 - z.2)
  rw [sub_add_sub_cancel] at h₁ h₂
  simp only [supDist_def]
  omega

omit [NeZero n] in
lemma eq_of_supDist_eq_zero {x y : Vertex n} (h : supDist x y = 0) : x = y := by
  rw [supDist_def] at h
  exact Prod.ext (sub_eq_zero.1 (circ_eq_zero (by omega))) (sub_eq_zero.1 (circ_eq_zero (by omega)))

lemma exists_midpoint {x y : Vertex n} {d : ℕ} (h : supDist x y ≤ d) :
    ∃ w : Vertex n, supDist x w ≤ (d + 1) / 2 ∧ supDist w y ≤ (d + 1) / 2 := by
  rw [supDist_def] at h
  obtain ⟨s, hs, hs'⟩ := exists_half (t := x.1 - y.1) (d := d) (by omega)
  obtain ⟨t, ht, ht'⟩ := exists_half (t := x.2 - y.2) (d := d) (by omega)
  refine ⟨(x.1 - s, x.2 - t), ?_, ?_⟩
  · simp only [supDist_def, sub_sub_cancel]; omega
  · have e₁ : x.1 - s - y.1 = x.1 - y.1 - s := by ring
    have e₂ : x.2 - t - y.2 = x.2 - y.2 - t := by ring
    simp only [supDist_def, e₁, e₂]; omega

lemma supDist_target (e : Edge n) : supDist (target e) e.1 ≤ 1 := by
  obtain ⟨x, _ | _⟩ := e <;> simp [target, supDist_def, circ_zero, circ_one_le]

lemma supDist_east (x : Vertex n) : supDist (x.1 + 1, x.2) x ≤ 1 := by
  simp [supDist_def, circ_zero, circ_one_le]

lemma supDist_north (x : Vertex n) : supDist (x.1, x.2 + 1) x ≤ 1 := by
  simp [supDist_def, circ_zero, circ_one_le]

lemma supDist_west (x : Vertex n) : supDist (x.1 - 1, x.2) x ≤ 1 := by
  simp [supDist_def, circ_zero, circ_neg, circ_one_le]

lemma supDist_south (x : Vertex n) : supDist (x.1, x.2 - 1) x ≤ 1 := by
  simp [supDist_def, circ_zero, circ_neg, circ_one_le]

/-! ### Curl -/

section Curl

variable {A : Type*} [AddCommGroup A]

omit [NeZero n] in
lemma curl_add (E F : Edge n → A) : curl (E + F) = curl E + curl F := by
  funext x; simp only [curl, Pi.add_apply]; abel

omit [NeZero n] in
lemma curl_sub (E F : Edge n → A) : curl (E - F) = curl E - curl F := by
  funext x; simp only [curl, Pi.sub_apply]; abel

omit [NeZero n] in
lemma curl_neg (E : Edge n → A) : curl (-E) = -curl E := by
  funext x; simp only [curl, Pi.neg_apply]; abel

omit [NeZero n] in
lemma curl_zero : curl (0 : Edge n → A) = 0 := by
  funext x; simp [curl]

omit [NeZero n] in
lemma curl_sum {ι : Type*} (s : Finset ι) (E : ι → Edge n → A) :
    curl (∑ i ∈ s, E i) = ∑ i ∈ s, curl (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curl_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, curl_add, ih, Finset.sum_insert ha]

omit [NeZero n] in
lemma curl_map {B : Type*} [AddCommGroup B] (φ : A →+ B) (E : Edge n → A) (x : Vertex n) :
    curl (fun e => φ (E e)) x = φ (curl E x) := by
  simp [curl]

omit [NeZero n] in
lemma curl_grad (θ : Vertex n → A) : curl (grad θ) = 0 := by
  funext x; simp only [curl, grad, target, Pi.zero_apply]; abel

end Curl

omit [NeZero n] in
lemma curl_const_mul (c : ℤ) (E : Edge n → ℤ) : curl (fun e => c * E e) = fun x => c * curl E x := by
  funext x; simp only [curl]; ring

/-! ### Short integer paths -/

/-- The unit charge at a face. -/
def unit (x : Vertex n) : Vertex n → ℤ := fun y => if y = x then 1 else 0

private lemma sum_abs_single (e₀ : Edge n) (c : ℤ) :
    ∑ e, |(if e = e₀ then c else 0 : ℤ)| = |c| := by
  rw [Finset.sum_eq_single e₀] <;> simp +contextual

private lemma step_fst (x : Vertex n) {s : ℤ} (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    ∃ T : Edge n → ℤ, curl T = unit x - unit (x.1 - (s : ZMod n), x.2) ∧
      (∀ e, T e ≠ 0 → supDist e.1 x ≤ 1) ∧ ∑ e, |T e| ≤ 1 := by
  rcases hs with rfl | rfl | rfl
  · refine ⟨fun e => if e = ((x.1 + 1, x.2), .north) then 1 else 0, ?_, ?_, ?_⟩
    · funext y
      simp [curl, unit, Prod.ext_iff]
    · intro e he
      have : e = ((x.1 + 1, x.2), .north) := by by_contra h; simp [h] at he
      rw [this]; exact supDist_east x
    · rw [sum_abs_single]; simp
  · exact ⟨0, by simp [curl_zero], by simp, by simp⟩
  · refine ⟨fun e => if e = (x, .north) then -1 else 0, ?_, ?_, ?_⟩
    · funext y
      simp only [curl, unit, Pi.sub_apply, Prod.ext_iff]
      simp [eq_sub_iff_add_eq]
      split_ifs <;> simp
    · intro e he
      have : e = (x, .north) := by by_contra h; simp [h] at he
      rw [this]; simp
    · rw [sum_abs_single]; simp

private lemma step_snd (x : Vertex n) {s : ℤ} (hs : s = -1 ∨ s = 0 ∨ s = 1) :
    ∃ T : Edge n → ℤ, curl T = unit x - unit (x.1, x.2 - (s : ZMod n)) ∧
      (∀ e, T e ≠ 0 → supDist e.1 x ≤ 1) ∧ ∑ e, |T e| ≤ 1 := by
  rcases hs with rfl | rfl | rfl
  · refine ⟨fun e => if e = ((x.1, x.2 + 1), .east) then -1 else 0, ?_, ?_, ?_⟩
    · funext y
      simp only [curl, unit, Pi.sub_apply, Prod.ext_iff]
      simp
      split_ifs <;> simp
    · intro e he
      have : e = ((x.1, x.2 + 1), .east) := by by_contra h; simp [h] at he
      rw [this]; exact supDist_north x
    · rw [sum_abs_single]; simp
  · exact ⟨0, by simp [curl_zero], by simp, by simp⟩
  · refine ⟨fun e => if e = (x, .east) then 1 else 0, ?_, ?_, ?_⟩
    · funext y
      simp only [curl, unit, Pi.sub_apply, Prod.ext_iff]
      simp [eq_sub_iff_add_eq]
    · intro e he
      have : e = (x, .east) := by by_contra h; simp [h] at he
      rw [this]; simp
    · rw [sum_abs_single]; simp

lemma exists_path_aux (y : Vertex n) : ∀ (d : ℕ) (x : Vertex n), supDist x y ≤ d →
    ∃ T : Edge n → ℤ, curl T = unit x - unit y ∧ (∀ e, T e ≠ 0 → supDist e.1 y ≤ d + 1) ∧
      ∑ e, |T e| ≤ 2 * d := by
  intro d
  induction d with
  | zero =>
    intro x hx
    obtain rfl := eq_of_supDist_eq_zero (Nat.le_zero.1 hx)
    exact ⟨0, by simp [curl_zero], by simp, by simp⟩
  | succ d ih =>
    intro x hx
    have hx' := hx
    rw [supDist_def] at hx
    obtain ⟨s, hs, hs'⟩ := exists_step (t := x.1 - y.1) (d := d) (by omega)
    obtain ⟨t, ht, ht'⟩ := exists_step (t := x.2 - y.2) (d := d) (by omega)
    obtain ⟨T₁, c₁, l₁, m₁⟩ := step_fst x hs
    obtain ⟨T₂, c₂, l₂, m₂⟩ := step_snd (x.1 - (s : ZMod n), x.2) ht
    obtain ⟨T₃, c₃, l₃, m₃⟩ := ih (x.1 - (s : ZMod n), x.2 - (t : ZMod n)) (by
      have e₁ : x.1 - (s : ZMod n) - y.1 = x.1 - y.1 - s := by ring
      have e₂ : x.2 - (t : ZMod n) - y.2 = x.2 - y.2 - t := by ring
      simp only [supDist_def, e₁, e₂]; omega)
    have hmid : supDist (x.1 - (s : ZMod n), x.2) y ≤ d + 1 := by
      have e₁ : x.1 - (s : ZMod n) - y.1 = x.1 - y.1 - s := by ring
      simp only [supDist_def, e₁]; omega
    refine ⟨T₁ + T₂ + T₃, ?_, ?_, ?_⟩
    · rw [curl_add, curl_add, c₁, c₂, c₃]; simp only; abel
    · intro e he
      have : T₁ e ≠ 0 ∨ T₂ e ≠ 0 ∨ T₃ e ≠ 0 := by
        by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2] at he
      rcases this with h | h | h
      · have := supDist_triangle e.1 x y; have := l₁ e h; omega
      · have := supDist_triangle e.1 (x.1 - (s : ZMod n), x.2) y; have := l₂ e h; omega
      · have := l₃ e h; omega
    · calc ∑ e, |(T₁ + T₂ + T₃) e| ≤ ∑ e, (|T₁ e| + |T₂ e| + |T₃ e|) :=
            Finset.sum_le_sum fun e _ => by
              simp only [Pi.add_apply]
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ 2 * ((d + 1 : ℕ) : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; push_cast; linarith

/-- An integer edge field that moves a unit charge from the face `x` to the face `y`. -/
def path (x y : Vertex n) : Edge n → ℤ := (exists_path_aux y (supDist x y) x le_rfl).choose

lemma curl_path (x y : Vertex n) : curl (path x y) = unit x - unit y :=
  (exists_path_aux y (supDist x y) x le_rfl).choose_spec.1

lemma path_support {x y : Vertex n} {e : Edge n} (h : path x y e ≠ 0) :
    supDist e.1 y ≤ supDist x y + 1 :=
  (exists_path_aux y (supDist x y) x le_rfl).choose_spec.2.1 e h

lemma sum_abs_path (x y : Vertex n) : ∑ e, |path x y e| ≤ 2 * supDist x y :=
  (exists_path_aux y (supDist x y) x le_rfl).choose_spec.2.2

end BoseGas2D.Planar
