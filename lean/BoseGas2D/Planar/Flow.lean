-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Laws
public import BoseGas2D.Planar.FlowLink

/-!
# A spread flow between two sites

Section 5.2: an integer flow `j` and a real flow `g` from `a` to `b`, both of unit strength, whose
difference is the transposed curl of a face function, with `g` decaying like the inverse distance to
the two sites.
-/

@[expose] public section
noncomputable section

namespace BoseGas2D.Planar

variable {n : ℕ}

/-- An edge field given by its values on eastward and northward edges, in coordinates relative to
the site `a`. -/
def edgeField {A : Type*} (a : Vertex n) (F G : ZMod n → ZMod n → A) (e : Edge n) : A :=
  match e.2 with
  | .east => F (e.1.1 - a.1) (e.1.2 - a.2)
  | .north => G (e.1.1 - a.1) (e.1.2 - a.2)

/-- The path that follows `p₁` in the row of `a` and then `p₂` in the column of `b`. -/
def barePath (a b : Vertex n) (p₁ p₂ : ZMod n → ℤ) : Edge n → ℤ :=
  edgeField a (fun s t => p₁ s * pt 0 t) fun s t => pt (b.1 - a.1) s * p₂ t

lemma supDist_eq_shift (x a b : Vertex n) : supDist x b =
    max (circ (x.1 - a.1 - (b.1 - a.1))) (circ (x.2 - a.2 - (b.2 - a.2))) := by
  rw [supDist_def, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

lemma circ_le_of_pt {v x : ZMod n} (h : pt v x ≠ 0) : circ x ≤ circ v := by
  have : x = v := by by_contra h'; simp [pt, h'] at h
  rw [this]

variable [NeZero n]

lemma sum_barePath {a b : Vertex n} {p₁ p₂ : ZMod n → ℤ}
    (h₁ : ∀ x, p₁ x - p₁ (x - 1) = pt 0 x - pt (b.1 - a.1) x)
    (h₂ : ∀ x, p₂ x - p₂ (x - 1) = pt 0 x - pt (b.2 - a.2) x) (φ : Vertex n → UnitAddCircle) :
    ∑ e, barePath a b p₁ p₂ e • grad φ e = φ b - φ a := by
  have e₁ : ∑ x : Vertex n, barePath a b p₁ p₂ (x, .east) • grad φ (x, .east) =
      φ (b.1, a.2) - φ a := by
    have := sum_link_smul h₁ a.1 fun s => φ (s, a.2)
    rw [add_sub_cancel] at this
    rw [Fintype.sum_prod_type, ← this]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single a.2]
    · simp [barePath, edgeField, grad, target, pt]
    · intro t _ ht; simp [barePath, edgeField, pt, sub_eq_zero, ht]
    · simp
  have e₂ : ∑ x : Vertex n, barePath a b p₁ p₂ (x, .north) • grad φ (x, .north) =
      φ b - φ (b.1, a.2) := by
    have := sum_link_smul h₂ a.2 fun t => φ (b.1, t)
    rw [add_sub_cancel] at this
    rw [Fintype.sum_prod_type_right, ← this]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single b.1]
    · simp [barePath, edgeField, grad, target, pt]
    · intro s _ hs; simp [barePath, edgeField, pt, hs]
    · simp
  rw [sum_edge, e₁, e₂]
  abel

omit [NeZero n] in
lemma supDist_le_of_barePath{a b : Vertex n} {p₁ p₂ : ZMod n → ℤ}
    (h₁ : ∀ x, p₁ x ≠ 0 → circ x ≤ circ (b.1 - a.1))
    (h₂ : ∀ x, p₂ x ≠ 0 → circ x ≤ circ (b.2 - a.2)) {e : Edge n}
    (h : barePath a b p₁ p₂ e ≠ 0) :
    supDist e.1 a ≤ max (circ (b.1 - a.1)) (circ (b.2 - a.2)) := by
  obtain ⟨x, _ | _⟩ := e
  · have a₁ := h₁ _ (left_ne_zero_of_mul h)
    have a₂ := circ_le_of_pt (right_ne_zero_of_mul h)
    rw [circ_zero] at a₂
    simp only [supDist_def] at a₁ a₂ ⊢; omega
  · have a₁ := circ_le_of_pt (left_ne_zero_of_mul h)
    have a₂ := h₂ _ (right_ne_zero_of_mul h)
    simp only [supDist_def] at a₁ a₂ ⊢; omega

/-- There is an absolute constant `C` such that on every torus, for all sites `a`, `b`, there are
an integer flow `j` and a real flow `g` from `a` to `b` with `j - g = d^* f`. All three fields vanish
beyond distance `C (1 + dist(a,b))` of `a`, and `|g_e| ≤ C / (1 + dist(e,{a,b}))`. -/
theorem exists_spread_flow : ∃ C : ℕ, 1 ≤ C ∧ ∀ (n : ℕ) [NeZero n] (a b : Vertex n),
    ∃ (j : Edge n → ℤ) (g : Edge n → ℝ) (f : Vertex n → ℝ),
      (∀ φ : Vertex n → UnitAddCircle, ∑ e, j e • grad φ e = φ b - φ a) ∧
      (∀ e, (j e : ℝ) - g e = cocurl f e) ∧
      (∀ e, |g e| ≤ C / (1 + min (supDist e.1 a) (supDist e.1 b) : ℕ)) ∧
      (∀ e, j e ≠ 0 ∨ g e ≠ 0 → supDist e.1 a ≤ C * (1 + supDist a b)) ∧
      ∀ x, f x ≠ 0 → supDist x a ≤ C * (1 + supDist a b) := by
  refine ⟨16, by norm_num, fun n _ a b => ?_⟩
  obtain ⟨p₁, d₁, b₁, s₁, t₁⟩ := exists_link (b.1 - a.1)
  obtain ⟨p₂, d₂, b₂, s₂, t₂⟩ := exists_link (b.2 - a.2)
  have hab : supDist a b = max (circ (b.1 - a.1)) (circ (b.2 - a.2)) := by
    rw [supDist_comm, supDist_def]
  have hDn : supDist a b + 1 ≤ n := by
    have h₁ := circ_le_half (b.1 - a.1)
    have h₂ := circ_le_half (b.2 - a.2)
    have := NeZero.pos n
    omega
  set N := Nat.log 2 (supDist a b + 1) with hNdef
  have hN : 2 ^ N ≤ supDist a b + 1 := Nat.pow_log_le_self 2 (by omega)
  have hN' : max (circ (b.1 - a.1)) (circ (b.2 - a.2)) < 2 ^ (N + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (supDist a b + 1)
    rw [← hNdef, Nat.succ_eq_add_one] at this
    omega
  refine ⟨barePath a b p₁ p₂,
    edgeField a (linkFlowE N p₁ (b.1 - a.1) (b.2 - a.2)) (linkFlowN N p₂ (b.1 - a.1) (b.2 - a.2)),
    fun x => linkPot N p₁ p₂ (b.1 - a.1) (b.2 - a.2) (x.1 - a.1) (x.2 - a.2),
    sum_barePath d₁ d₂, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, _ | _⟩
    · have := linkPot_east N p₁ p₂ (b.1 - a.1) (b.2 - a.2) (x.1 - a.1) (x.2 - a.2) d₂
      simp only [cocurl, barePath, edgeField, Int.cast_mul]
      rw [this, sub_right_comm x.2 1 a.2]
    · have := linkPot_north N p₁ p₂ (b.1 - a.1) (b.2 - a.2) (x.1 - a.1) (x.2 - a.2) d₁
      simp only [cocurl, barePath, edgeField, Int.cast_mul]
      rw [this, sub_right_comm x.1 1 a.1]
  · rintro ⟨x, _ | _⟩
    · rw [supDist_eq_shift x a b, supDist_def x a]
      exact_mod_cast linkFlowE_decay b₁ s₁ t₁ (hN.trans hDn) hN' (x.1 - a.1) (x.2 - a.2)
    · rw [supDist_eq_shift x a b, supDist_def x a]
      exact_mod_cast linkFlowN_decay b₂ s₂ t₂ (hN.trans hDn) hN' (x.1 - a.1) (x.2 - a.2)
  · rintro e (h | h)
    · have := supDist_le_of_barePath s₁ s₂ h
      omega
    · obtain ⟨x, _ | _⟩ := e
      · have : max (circ (x.1 - a.1)) (circ (x.2 - a.2)) ≤ _ :=
          circ_le_of_linkFlowE (v₂ := b.2 - a.2) s₁ t₁ h
        simp only [supDist_def x a]; omega
      · have : max (circ (x.1 - a.1)) (circ (x.2 - a.2)) ≤ _ :=
          circ_le_of_linkFlowN (v₁ := b.1 - a.1) s₂ t₂ h
        simp only [supDist_def x a]; omega
  · intro x h
    have := circ_le_of_linkPot s₁ s₂ t₂ h
    rw [supDist_def x a]; omega

end BoseGas2D.Planar
