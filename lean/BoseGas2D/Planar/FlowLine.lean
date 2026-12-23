-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Torus

/-!
# Unit flows on the cycle

One-dimensional building blocks for the spread flow. The segment `seg m` is the unit flow from `0`
to `m` in `m` steps on `ℤ/nℤ`. Its averages `prof k` over the end points `0, ..., 2^k - 1` are unit
flows from `0` to the uniform law `unif k`. The increments of `prof` are bounded by one and live
within distance `2^(k+1)` of the origin.
-/

@[expose] public section
noncomputable section

open Finset

namespace BoseGas2D.Planar

variable {n : ℕ}

/-- The unit flow from `0` to `m` in `m` steps to the right. -/
def seg (m : ℕ) (x : ZMod n) : ℤ := ∑ t ∈ range m, if x = (t : ZMod n) then 1 else 0

/-- The uniform law on `0, ..., 2^k - 1`. -/
def unif (k : ℕ) (x : ZMod n) : ℝ := (seg (2 ^ k) x : ℝ) / 2 ^ k

/-- The average of the flows from `0` to the points `0, ..., 2^k - 1`. -/
def prof (k : ℕ) (x : ZMod n) : ℝ := (∑ s ∈ range (2 ^ k), (seg s x : ℝ)) / 2 ^ k

/-- The unit mass at `v`. -/
def pt (v x : ZMod n) : ℤ := if x = v then 1 else 0

lemma seg_zero (x : ZMod n) : seg 0 x = 0 := by simp [seg]

lemma seg_succ (m : ℕ) (x : ZMod n) : seg (m + 1) x = seg m x + pt (m : ZMod n) x := by
  simp only [seg, pt, sum_range_succ]

lemma seg_add (m l : ℕ) (x : ZMod n) : seg (m + l) x = seg m x + seg l (x - (m : ZMod n)) := by
  simp only [seg, sum_range_add, Nat.cast_add, sub_eq_iff_eq_add']

lemma pt_sub (v w x : ZMod n) : pt v (x - w) = pt (v + w) x := by
  simp only [pt, sub_eq_iff_eq_add]

lemma seg_diff (m : ℕ) (x : ZMod n) :
    seg m x - seg m (x - 1) = pt 0 x - pt (m : ZMod n) x := by
  induction m with
  | zero => simp [seg_zero]
  | succ m ih =>
    rw [seg_succ, seg_succ, pt_sub, Nat.cast_add, Nat.cast_one]
    linarith

lemma seg_nonneg (m : ℕ) (x : ZMod n) : 0 ≤ seg m x :=
  sum_nonneg fun t _ => by split_ifs <;> simp

lemma seg_le_one {m : ℕ} (hm : m ≤ n) (x : ZMod n) : seg m x ≤ 1 := by
  rw [seg, sum_boole]
  have : #{t ∈ range m | x = ((t : ℕ) : ZMod n)} ≤ 1 := by
    refine card_le_one.2 fun s hs t ht => ?_
    simp only [mem_filter, mem_range] at hs ht
    have h := (ZMod.natCast_eq_natCast_iff' s t n).1 (hs.2.symm.trans ht.2)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact_mod_cast this

lemma exists_of_seg_ne_zero {m : ℕ} {x : ZMod n} (h : seg m x ≠ 0) :
    ∃ t < m, x = (t : ZMod n) := by
  obtain ⟨t, ht, h'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨t, mem_range.1 ht, by by_contra hx; simp [hx] at h'⟩

variable [NeZero n]

lemma circ_natCast_le (t : ℕ) : circ (t : ZMod n) ≤ t := by
  simpa using circ_intCast_le (n := n) t

lemma circ_sub_le (s t : ZMod n) : circ (s - t) ≤ circ s + circ t := by
  have := circ_add_le s (-t)
  rwa [circ_neg, ← sub_eq_add_neg] at this

lemma circ_le_half (t : ZMod n) : circ t ≤ n / 2 := ZMod.natAbs_valMinAbs_le t

lemma circ_le_of_seg {m : ℕ} {x : ZMod n} (h : seg m x ≠ 0) : circ x ≤ m := by
  obtain ⟨t, ht, rfl⟩ := exists_of_seg_ne_zero h
  exact (circ_natCast_le t).trans ht.le

/-! ### The uniform laws -/

omit [NeZero n] in
lemma unif_nonneg (k : ℕ) (x : ZMod n) : 0 ≤ unif k x := by
  have : (0 : ℝ) ≤ seg (2 ^ k) x := by exact_mod_cast seg_nonneg _ x
  unfold unif; positivity

omit [NeZero n] in
lemma unif_le {k : ℕ} (hk : 2 ^ k ≤ n) (x : ZMod n) : unif k x ≤ 1 / 2 ^ k := by
  have : (seg (2 ^ k) x : ℝ) ≤ 1 := by exact_mod_cast seg_le_one hk x
  unfold unif; gcongr

lemma circ_le_of_unif {k : ℕ} {x : ZMod n} (h : unif k x ≠ 0) : circ x ≤ 2 ^ k :=
  circ_le_of_seg fun h' => h (by simp [unif, h'])

/-! ### The averaged flows -/

omit [NeZero n] in
lemma prof_zero (x : ZMod n) : prof 0 x = 0 := by simp [prof, seg_zero]

omit [NeZero n] in
lemma prof_diff (k : ℕ) (x : ZMod n) : prof k x - prof k (x - 1) = pt 0 x - unif k x := by
  have h : ∑ s ∈ range (2 ^ k), ((seg s x : ℝ) - seg s (x - 1)) =
      2 ^ k * (pt 0 x : ℝ) - seg (2 ^ k) x := by
    have h' : ∀ s ∈ range (2 ^ k), ((seg s x : ℝ) - seg s (x - 1)) =
        pt 0 x - pt (s : ZMod n) x := fun s _ => by exact_mod_cast seg_diff s x
    rw [sum_congr rfl h', sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    simp [seg, pt]
  rw [sum_sub_distrib] at h
  unfold prof unif
  rw [← sub_div, h]
  field_simp

lemma circ_le_of_prof {k : ℕ} {x : ZMod n} (h : prof k x ≠ 0) : circ x ≤ 2 ^ k := by
  have h' : ∑ s ∈ range (2 ^ k), (seg s x : ℝ) ≠ 0 := fun h' => h (by simp [prof, h'])
  obtain ⟨s, hs, hs'⟩ := exists_ne_zero_of_sum_ne_zero h'
  exact (circ_le_of_seg (Int.cast_ne_zero.1 hs')).trans (mem_range.1 hs).le

omit [NeZero n] in
/-- Doubling the box moves half of the mass by `2^k`. -/
lemma prof_step (k : ℕ) (x : ZMod n) : prof (k + 1) x - prof k x =
    (∑ s ∈ range (2 ^ k), (seg (2 ^ k) (x - (s : ZMod n)) : ℝ)) / 2 ^ (k + 1) := by
  have h : ∑ s ∈ range (2 ^ (k + 1)), (seg s x : ℝ) =
      2 * ∑ s ∈ range (2 ^ k), (seg s x : ℝ) + ∑ s ∈ range (2 ^ k), (seg (2 ^ k) (x - (s : ZMod n)) : ℝ) := by
    have h' : ∑ s ∈ range (2 ^ k), (seg (2 ^ k + s) x : ℝ) =
        ∑ s ∈ range (2 ^ k), (seg s x : ℝ) +
          ∑ s ∈ range (2 ^ k), (seg (2 ^ k) (x - (s : ZMod n)) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [add_comm (2 ^ k) s, seg_add, Int.cast_add]
    rw [pow_succ, mul_two, sum_range_add, h']
    ring
  unfold prof
  rw [h, pow_succ]
  field_simp
  ring

omit [NeZero n] in
lemma prof_step_nonneg (k : ℕ) (x : ZMod n) : 0 ≤ prof (k + 1) x - prof k x := by
  rw [prof_step]
  have : ∀ s ∈ range (2 ^ k), (0 : ℝ) ≤ seg (2 ^ k) (x - (s : ZMod n)) := fun s _ => by
    exact_mod_cast seg_nonneg _ _
  have := sum_nonneg this
  positivity

omit [NeZero n] in
lemma prof_step_le {k : ℕ} (hk : 2 ^ k ≤ n) (x : ZMod n) : prof (k + 1) x - prof k x ≤ 1 := by
  rw [prof_step, div_le_one (by positivity)]
  have : ∀ s ∈ range (2 ^ k), (seg (2 ^ k) (x - (s : ZMod n)) : ℝ) ≤ 1 := fun s _ => by
    exact_mod_cast seg_le_one hk _
  refine (sum_le_sum this).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma circ_le_of_prof_step {k : ℕ} {x : ZMod n} (h : prof (k + 1) x - prof k x ≠ 0) :
    circ x ≤ 2 ^ (k + 1) := by
  by_contra hc
  have h₁ : prof (k + 1) x = 0 := by by_contra h'; exact hc (circ_le_of_prof h')
  have h₂ : prof k x = 0 := by
    by_contra h'
    exact hc ((circ_le_of_prof h').trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact h (by rw [h₁, h₂, sub_zero])

/-! ### Links between two points -/

/-- A shortest unit flow from `0` to `v`. The last property says that going to `v` and then `s`
steps to the right is the same as going `s` steps to the right and then along the shifted link. -/
lemma exists_link (v : ZMod n) : ∃ p : ZMod n → ℤ,
    (∀ x, p x - p (x - 1) = pt 0 x - pt v x) ∧ (∀ x, |p x| ≤ 1) ∧
    (∀ x, p x ≠ 0 → circ x ≤ circ v) ∧
    ∀ (s : ℕ) x, p x - seg s x + seg s (x - v) = p (x - (s : ZMod n)) := by
  have hv : ((v.valMinAbs : ℤ) : ZMod n) = v := ZMod.coe_valMinAbs v
  have hm : circ v ≤ n := (circ_le_half v).trans (Nat.div_le_self _ _)
  rcases le_total 0 v.valMinAbs with h | h
  · have hv' : ((circ v : ℕ) : ZMod n) = v := by
      rw [← Int.cast_natCast, circ, Int.natAbs_of_nonneg h, hv]
    refine ⟨seg (circ v), fun x => ?_, fun x => ?_, fun x => circ_le_of_seg, fun s x => ?_⟩
    · rw [seg_diff, hv']
    · rw [abs_of_nonneg (seg_nonneg _ x)]; exact seg_le_one hm x
    · have h₁ := seg_add (circ v) s x
      have h₂ := seg_add s (circ v) x
      rw [add_comm s, h₁, hv'] at h₂
      linarith
  · have hv' : ((circ v : ℕ) : ZMod n) = -v := by
      rw [← Int.cast_natCast, circ, Int.ofNat_natAbs_of_nonpos h, Int.cast_neg, hv]
    refine ⟨fun x => -seg (circ v) (x - v), fun x => ?_, fun x => ?_, fun x hx => ?_, fun s x => ?_⟩
    · have := seg_diff (circ v) (x - v)
      rw [hv', pt_sub, pt_sub, zero_add, neg_add_cancel] at this
      simp only [sub_right_comm x 1 v]
      linarith
    · rw [abs_neg, abs_of_nonneg (seg_nonneg _ _)]; exact seg_le_one hm _
    · obtain ⟨t, ht, hx'⟩ := exists_of_seg_ne_zero (neg_ne_zero.1 hx)
      have : x = (((t : ℤ) - (circ v : ℤ) : ℤ) : ZMod n) := by
        push_cast
        rw [← hx', hv']; ring
      rw [this]
      exact (circ_intCast_le _).trans (by omega)
    · have h₁ := seg_add (circ v) s (x - v)
      have h₂ := seg_add s (circ v) (x - v)
      rw [add_comm s, h₁, hv', sub_neg_eq_add, sub_add_cancel] at h₂
      simp only [sub_right_comm x (s : ZMod n) v]
      linarith

omit [NeZero n] in
/-- Averages of shifted links are unit flows between uniform laws. -/
lemma link_average {p : ZMod n → ℤ} {v : ZMod n}
    (hp : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v) = p (x - (s : ZMod n))) (N : ℕ) (x : ZMod n) :
    p x - prof N x + prof N (x - v) = (∑ s ∈ range (2 ^ N), (p (x - (s : ZMod n)) : ℝ)) / 2 ^ N := by
  have h : ∑ s ∈ range (2 ^ N), (p (x - (s : ZMod n)) : ℝ) = 2 ^ N * (p x : ℝ) -
      ∑ s ∈ range (2 ^ N), (seg s x : ℝ) + ∑ s ∈ range (2 ^ N), (seg s (x - v) : ℝ) := by
    simp only [← hp, Int.cast_add, Int.cast_sub, sum_add_distrib, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h]
  unfold prof
  field_simp

omit [NeZero n] in
lemma link_average_abs_le{p : ZMod n → ℤ} {v : ZMod n} (h₁ : ∀ x, |p x| ≤ 1)
    (hp : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v) = p (x - (s : ZMod n))) (N : ℕ) (x : ZMod n) :
    |(p x : ℝ) - prof N x + prof N (x - v)| ≤ 1 := by
  rw [link_average hp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ N),
    div_le_one (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ s ∈ range (2 ^ N), |(p (x - (s : ZMod n)) : ℝ)| ≤ 1 := fun s _ => by exact_mod_cast h₁ _
  refine (sum_le_sum this).trans ?_
  simp

lemma circ_le_of_link_average {p : ZMod n → ℤ} {v : ZMod n} (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v)
    (hp : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v) = p (x - (s : ZMod n))) {N : ℕ} {x : ZMod n}
    (h : (p x : ℝ) - prof N x + prof N (x - v) ≠ 0) : circ x ≤ circ v + 2 ^ N := by
  rw [link_average hp] at h
  have h' : ∑ s ∈ range (2 ^ N), (p (x - (s : ZMod n)) : ℝ) ≠ 0 := fun h' => h (by simp [h'])
  obtain ⟨s, hs, hs'⟩ := exists_ne_zero_of_sum_ne_zero h'
  have a₁ := h₂ _ (Int.cast_ne_zero.1 hs')
  have a₂ := circ_add_le (x - (s : ZMod n)) (s : ZMod n)
  rw [sub_add_cancel] at a₂
  have a₃ := circ_natCast_le (n := n) s
  have a₄ := mem_range.1 hs
  omega

/-- Summation by parts along the cycle. -/
lemma sum_link_smul {A : Type*} [AddCommGroup A] {p : ZMod n → ℤ} {v : ZMod n}
    (hp : ∀ x, p x - p (x - 1) = pt 0 x - pt v x) (a : ZMod n) (ψ : ZMod n → A) :
    ∑ x, p (x - a) • (ψ (x + 1) - ψ x) = ψ (a + v) - ψ a := by
  have h₁ : ∑ x, p (x - a) • ψ (x + 1) = ∑ x, p (x - a - 1) • ψ x :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x => by
      simp only [Equiv.coe_addRight]; congr 2; ring
  have h₂ : ∀ x, p (x - a - 1) • ψ x - p (x - a) • ψ x =
      (if x = a + v then ψ x else 0) - if x = a then ψ x else 0 := fun x => by
    have h := hp (x - a)
    rw [pt_sub, pt_sub, zero_add, add_comm v] at h
    have h' : p (x - a - 1) - p (x - a) = pt (a + v) x - pt a x := by linarith
    rw [← sub_smul, h', sub_smul]
    simp only [pt, ite_smul, one_smul, zero_smul]
  simp only [smul_sub, sum_sub_distrib]
  rw [h₁, ← sum_sub_distrib, sum_congr rfl fun x _ => h₂ x, sum_sub_distrib]
  simp

end BoseGas2D.Planar
