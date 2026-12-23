-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.FlowPlane

/-!
# The spread flow in relative coordinates

The spread flow from the origin to `(v₁, v₂)`: the dyadic flow away from the origin, then the
averaged link between the two boxes of side `2^N`, then the reversed dyadic flow. Its difference to
the bare path (first horizontal along `p₁`, then vertical along `p₂`) is the transposed curl of
`linkPot`.
-/

@[expose] public section
noncomputable section

open Finset

namespace BoseGas2D.Planar

variable {n : ℕ}

/-- The spread flow on eastward edges. -/
def linkFlowE (N : ℕ) (p₁ : ZMod n → ℤ) (v₁ v₂ s t : ZMod n) : ℝ :=
  spreadE N s t + ((p₁ s : ℝ) - prof N s + prof N (s - v₁)) * unif N t -
    spreadE N (s - v₁) (t - v₂)

/-- The spread flow on northward edges. -/
def linkFlowN (N : ℕ) (p₂ : ZMod n → ℤ) (v₁ v₂ s t : ZMod n) : ℝ :=
  spreadN N s t + unif N (s - v₁) * ((p₂ t : ℝ) - prof N t + prof N (t - v₂)) -
    spreadN N (s - v₁) (t - v₂)

/-- The potential of the difference between the bare path and the spread flow. -/
def linkPot (N : ℕ) (p₁ p₂ : ZMod n → ℤ) (v₁ v₂ s t : ZMod n) : ℝ :=
  p₁ s * prof N t - prof N (s - v₁) * ((p₂ t : ℝ) - prof N t + prof N (t - v₂)) -
    spreadPot N s t + spreadPot N (s - v₁) (t - v₂)

lemma linkPot_east (N : ℕ) (p₁ p₂ : ZMod n → ℤ) (v₁ v₂ s t : ZMod n)
    (h : ∀ x, p₂ x - p₂ (x - 1) = pt 0 x - pt v₂ x) :
    (p₁ s : ℝ) * pt 0 t - linkFlowE N p₁ v₁ v₂ s t =
      linkPot N p₁ p₂ v₁ v₂ s t - linkPot N p₁ p₂ v₁ v₂ s (t - 1) := by
  have h₁ := prof_diff N t
  have h₂ := prof_diff N (t - v₂)
  have h₃ : (p₂ t : ℝ) - p₂ (t - 1) = pt 0 t - pt v₂ t := by exact_mod_cast h t
  have e₁ := spreadPot_east N s t
  have e₂ := spreadPot_east N (s - v₁) (t - v₂)
  rw [sub_right_comm, pt_sub, zero_add] at h₂
  rw [sub_right_comm t v₂ 1] at e₂
  unfold linkFlowE linkPot
  linear_combination -(p₁ s * h₁ - prof N (s - v₁) * (h₃ - h₁ + h₂) - e₁ + e₂)

lemma linkPot_north (N : ℕ) (p₁ p₂ : ZMod n → ℤ) (v₁ v₂ s t : ZMod n)
    (h : ∀ x, p₁ x - p₁ (x - 1) = pt 0 x - pt v₁ x) :
    (pt v₁ s : ℝ) * p₂ t - linkFlowN N p₂ v₁ v₂ s t =
      linkPot N p₁ p₂ v₁ v₂ (s - 1) t - linkPot N p₁ p₂ v₁ v₂ s t := by
  have h₂ := prof_diff N (s - v₁)
  have h₃ : (p₁ s : ℝ) - p₁ (s - 1) = pt 0 s - pt v₁ s := by exact_mod_cast h s
  have e₁ := spreadPot_north N s t
  have e₂ := spreadPot_north N (s - v₁) (t - v₂)
  rw [sub_right_comm, pt_sub, zero_add] at h₂
  rw [sub_right_comm s v₁ 1, pt_sub, zero_add] at e₂
  unfold linkFlowN linkPot
  linear_combination -(-prof N t * h₃ + ((p₂ t : ℝ) - prof N t + prof N (t - v₂)) * h₂ - e₁ + e₂)

/-! ### Decay -/

private lemma three_terms {A M B : ℝ} {d d' : ℕ} (hA : |A| * (1 + d) ≤ 6) (hM : |M| * (1 + d) ≤ 4)
    (hB : |B| * (1 + d') ≤ 6) : |A + M - B| ≤ 16 / ((1 + min d d' : ℕ) : ℝ) := by
  have hm : ((1 + min d d' : ℕ) : ℝ) ≤ 1 + d := by exact_mod_cast (by omega : 1 + min d d' ≤ 1 + d)
  have hm' : ((1 + min d d' : ℕ) : ℝ) ≤ 1 + d' := by
    exact_mod_cast (by omega : 1 + min d d' ≤ 1 + d')
  have hpos : (0 : ℝ) < ((1 + min d d' : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 1 + min d d')
  rw [le_div_iff₀ hpos]
  have h₁ : |A + M - B| ≤ |A| + |M| + |B| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have a₁ := mul_le_mul_of_nonneg_left hm (abs_nonneg A)
  have a₂ := mul_le_mul_of_nonneg_left hm (abs_nonneg M)
  have a₃ := mul_le_mul_of_nonneg_left hm' (abs_nonneg B)
  have a₄ := mul_le_mul_of_nonneg_right h₁ hpos.le
  linarith

private lemma middle_term {N d : ℕ} {r q : ℝ} (hr : |r| ≤ 1) (hq : |q| ≤ 1 / 2 ^ N)
    (h : r * q ≠ 0 → 1 + d ≤ 4 * 2 ^ N) : |r * q| * (1 + d) ≤ 4 := by
  by_cases h0 : r * q = 0
  · simp [h0]
  · have hd : (1 : ℝ) + d ≤ 4 * 2 ^ N := by exact_mod_cast h h0
    have hrq : |r * q| ≤ 1 / 2 ^ N := by
      rw [abs_mul]
      calc |r| * |q| ≤ 1 * (1 / 2 ^ N) := mul_le_mul hr hq (abs_nonneg _) zero_le_one
        _ = 1 / 2 ^ N := one_mul _
    calc |r * q| * (1 + d) ≤ 1 / 2 ^ N * (4 * 2 ^ N) :=
          mul_le_mul hrq hd (by positivity) (by positivity)
      _ = 4 := by field_simp

variable [NeZero n] {N : ℕ} {p : ZMod n → ℤ} {v₁ v₂ : ZMod n}

private lemma circ_le_of_middle {v w s t : ZMod n} (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v)
    (h₃ : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v) = p (x - (s : ZMod n)))
    (h : ((p s : ℝ) - prof N s + prof N (s - v)) * unif N (t - w) ≠ 0) :
    max (circ s) (circ t) ≤ max (circ v) (circ w) + 2 ^ N := by
  have a₁ := circ_le_of_link_average h₂ h₃ (left_ne_zero_of_mul h)
  have a₂ := circ_le_of_unif (right_ne_zero_of_mul h)
  have a₃ := circ_add_le (t - w) w
  rw [sub_add_cancel] at a₃
  omega

omit [NeZero n] in
private lemma abs_unif_le' (hN : 2 ^ N ≤ n) (x : ZMod n) : |unif N x| ≤ 1 / 2 ^ N := by
  rw [abs_of_nonneg (unif_nonneg N x)]; exact unif_le hN x

theorem linkFlowE_decay (h₁ : ∀ x, |p x| ≤ 1) (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v₁)
    (h₃ : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v₁) = p (x - (s : ZMod n)))
    (hN : 2 ^ N ≤ n) (hD : max (circ v₁) (circ v₂) < 2 ^ (N + 1)) (s t : ZMod n) :
    |linkFlowE N p v₁ v₂ s t| ≤ 16 / ((1 + min (max (circ s) (circ t))
      (max (circ (s - v₁)) (circ (t - v₂))) : ℕ) : ℝ) := by
  refine three_terms (spreadE_decay hN _ _) ?_ (spreadE_decay hN _ _)
  refine middle_term (link_average_abs_le h₁ h₃ N s) (abs_unif_le' hN t) fun h => ?_
  have := circ_le_of_middle (w := 0) h₂ h₃ (by rwa [sub_zero])
  rw [circ_zero] at this
  rw [pow_succ] at hD
  omega

theorem linkFlowN_decay (h₁ : ∀ x, |p x| ≤ 1) (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v₂)
    (h₃ : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v₂) = p (x - (s : ZMod n)))
    (hN : 2 ^ N ≤ n) (hD : max (circ v₁) (circ v₂) < 2 ^ (N + 1)) (s t : ZMod n) :
    |linkFlowN N p v₁ v₂ s t| ≤ 16 / ((1 + min (max (circ s) (circ t))
      (max (circ (s - v₁)) (circ (t - v₂))) : ℕ) : ℝ) := by
  refine three_terms (spreadN_decay hN _ _) ?_ (spreadN_decay hN _ _)
  rw [mul_comm (unif N (s - v₁))]
  refine middle_term (link_average_abs_le h₁ h₃ N t) (abs_unif_le' hN _) fun h => ?_
  have := circ_le_of_middle h₂ h₃ h
  rw [pow_succ] at hD
  omega

/-! ### Supports -/

private lemma circ_le_of_shift {s t : ZMod n} {R : ℕ}
    (h : max (circ (s - v₁)) (circ (t - v₂)) ≤ R) :
    max (circ s) (circ t) ≤ max (circ v₁) (circ v₂) + R := by
  have a₁ := circ_add_le (s - v₁) v₁
  have a₂ := circ_add_le (t - v₂) v₂
  rw [sub_add_cancel] at a₁ a₂
  omega

theorem circ_le_of_linkFlowE (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v₁)
    (h₃ : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v₁) = p (x - (s : ZMod n))) {s t : ZMod n}
    (h : linkFlowE N p v₁ v₂ s t ≠ 0) :
    max (circ s) (circ t) ≤ max (circ v₁) (circ v₂) + 2 ^ N := by
  by_contra hc
  have a₁ : spreadE N s t = 0 := by
    by_contra h'; have := circ_le_of_spreadE h'; omega
  have a₂ : ((p s : ℝ) - prof N s + prof N (s - v₁)) * unif N t = 0 := by
    by_contra h'
    have := circ_le_of_middle (w := 0) h₂ h₃ (by rwa [sub_zero])
    rw [circ_zero] at this
    omega
  have a₃ : spreadE N (s - v₁) (t - v₂) = 0 := by
    by_contra h'; exact hc (circ_le_of_shift (circ_le_of_spreadE h'))
  exact h (by rw [linkFlowE, a₁, a₂, a₃]; simp)

theorem circ_le_of_linkFlowN (h₂ : ∀ x, p x ≠ 0 → circ x ≤ circ v₂)
    (h₃ : ∀ (s : ℕ) x, p x - seg s x + seg s (x - v₂) = p (x - (s : ZMod n))) {s t : ZMod n}
    (h : linkFlowN N p v₁ v₂ s t ≠ 0) :
    max (circ s) (circ t) ≤ max (circ v₁) (circ v₂) + 2 ^ N := by
  by_contra hc
  have a₁ : spreadN N s t = 0 := by
    by_contra h'; have := circ_le_of_spreadN h'; omega
  have a₂ : unif N (s - v₁) * ((p t : ℝ) - prof N t + prof N (t - v₂)) = 0 := by
    by_contra h'
    rw [mul_comm] at h'
    have := circ_le_of_middle h₂ h₃ h'
    omega
  have a₃ : spreadN N (s - v₁) (t - v₂) = 0 := by
    by_contra h'; exact hc (circ_le_of_shift (circ_le_of_spreadN h'))
  exact h (by rw [linkFlowN, a₁, a₂, a₃]; simp)

theorem circ_le_of_linkPot {q : ZMod n → ℤ} (h₁ : ∀ x, p x ≠ 0 → circ x ≤ circ v₁)
    (h₂ : ∀ x, q x ≠ 0 → circ x ≤ circ v₂)
    (h₃ : ∀ (s : ℕ) x, q x - seg s x + seg s (x - v₂) = q (x - (s : ZMod n))) {s t : ZMod n}
    (h : linkPot N p q v₁ v₂ s t ≠ 0) :
    max (circ s) (circ t) ≤ max (circ v₁) (circ v₂) + 2 ^ N := by
  by_contra hc
  have a₁ : (p s : ℝ) * prof N t = 0 := by
    by_contra h'
    have b₁ := h₁ s (Int.cast_ne_zero.1 (left_ne_zero_of_mul h'))
    have b₂ := circ_le_of_prof (right_ne_zero_of_mul h')
    omega
  have a₂ : prof N (s - v₁) * ((q t : ℝ) - prof N t + prof N (t - v₂)) = 0 := by
    by_contra h'
    have b₁ := circ_le_of_prof (left_ne_zero_of_mul h')
    have b₂ := circ_le_of_link_average h₂ h₃ (right_ne_zero_of_mul h')
    have b₃ := circ_add_le (s - v₁) v₁
    rw [sub_add_cancel] at b₃
    omega
  have a₃ : spreadPot N s t = 0 := by
    by_contra h'; have := circ_le_of_spreadPot h'; omega
  have a₄ : spreadPot N (s - v₁) (t - v₂) = 0 := by
    by_contra h'; exact hc (circ_le_of_shift (circ_le_of_spreadPot h'))
  exact h (by rw [linkPot, a₁, a₂, a₃, a₄]; simp)

end BoseGas2D.Planar
