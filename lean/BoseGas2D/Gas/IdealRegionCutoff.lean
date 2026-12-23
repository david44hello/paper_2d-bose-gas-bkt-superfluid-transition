-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs

/-!
# A partition of unity on the grid, and smooth cutoffs

The function `bump` is one at the origin and vanishes at distance one from it, and its integer
translates add up to one. A cutoff interpolates the values `0` and `1` given at the corners of the
boxes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.IdealRegion

/-- A smooth function with support in `[-1,1]` whose integer translates add up to one. -/
def bump (s : ℝ) : ℝ := Real.smoothTransition (1 + s) - Real.smoothTransition s

theorem contDiff_bump : ContDiff ℝ 1 bump := by
  have h : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  unfold bump
  exact (h.comp (contDiff_const.add contDiff_id)).sub h

theorem bump_nonneg (s : ℝ) : 0 ≤ bump s :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem bump_le_one (s : ℝ) : bump s ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (1 + s)
  have h2 := Real.smoothTransition.nonneg s
  unfold bump; linarith

theorem bump_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : bump s = 0 := by
  unfold bump
  rcases le_abs'.1 hs with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le h, sub_self]

theorem bump_add_bump {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : bump s + bump (s - 1) = 1 := by
  unfold bump
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 1 + s),
    Real.smoothTransition.zero_of_nonpos (by linarith : s - 1 ≤ 0),
    show 1 + (s - 1) = s by ring]
  ring

theorem exists_lipschitz_bump : ∃ K : NNReal, LipschitzWith K bump := by
  refine contDiff_bump.lipschitzWith_of_hasCompactSupport (n := 1) ?_ one_ne_zero
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_
  intro s hs
  by_contra h
  refine hs (bump_eq_zero ?_)
  rw [mem_Icc, ← abs_le] at h
  exact (not_le.1 h).le

/-- The interpolation of values given at the points of `ℤ²`. -/
def interp (g : ℤ × ℤ → ℝ) (y : ℝ × ℝ) : ℝ :=
  ∑' m : ℤ × ℤ, g m * (bump (y.1 - m.1) * bump (y.2 - m.2))

theorem bump_sub_floor {s : ℝ} {m : ℤ} (hm : m ∉ ({⌊s⌋, ⌊s⌋ + 1} : Finset ℤ)) :
    bump (s - m) = 0 := by
  refine bump_eq_zero ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  rcases lt_or_gt_of_ne hm.1 with h | h
  · have h3 : (m : ℝ) + 1 ≤ ⌊s⌋ := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))
  · have h4 : ⌊s⌋ + 2 ≤ m := by omega
    have h3 : (⌊s⌋ : ℝ) + 2 ≤ m := by exact_mod_cast h4
    exact le_abs.2 (Or.inr (by linarith))

/-- At each point only four terms count. -/
theorem interp_eq (g : ℤ × ℤ → ℝ) (y : ℝ × ℝ) :
    interp g y = ∑ m ∈ ({⌊y.1⌋, ⌊y.1⌋ + 1} : Finset ℤ) ×ˢ ({⌊y.2⌋, ⌊y.2⌋ + 1} : Finset ℤ),
      g m * (bump (y.1 - m.1) * bump (y.2 - m.2)) := by
  refine tsum_eq_sum fun m hm => ?_
  rw [Finset.mem_product, not_and_or] at hm
  rcases hm with hm | hm <;> rw [bump_sub_floor hm] <;> simp

theorem sum_bump (s : ℝ) : ∑ m ∈ ({⌊s⌋, ⌊s⌋ + 1} : Finset ℤ), bump (s - m) = 1 := by
  rw [Finset.sum_pair (by omega)]
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  have := bump_add_bump (s := s - ⌊s⌋) (by linarith) (by linarith)
  rw [← this]
  push_cast
  congr 2
  ring

theorem sum_bump_mul_bump (y : ℝ × ℝ) :
    ∑ m ∈ ({⌊y.1⌋, ⌊y.1⌋ + 1} : Finset ℤ) ×ˢ ({⌊y.2⌋, ⌊y.2⌋ + 1} : Finset ℤ),
      bump (y.1 - m.1) * bump (y.2 - m.2) = 1 := by
  rw [Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_bump, sum_bump, one_mul]

theorem interp_nonneg {g : ℤ × ℤ → ℝ} (h0 : ∀ m, 0 ≤ g m) (y : ℝ × ℝ) : 0 ≤ interp g y :=
  tsum_nonneg fun m => mul_nonneg (h0 m) (mul_nonneg (bump_nonneg _) (bump_nonneg _))

theorem interp_le_one {g : ℤ × ℤ → ℝ} (h1 : ∀ m, g m ≤ 1) (y : ℝ × ℝ) : interp g y ≤ 1 := by
  rw [interp_eq, ← sum_bump_mul_bump y]
  exact Finset.sum_le_sum fun m _ =>
    mul_le_of_le_one_left (mul_nonneg (bump_nonneg _) (bump_nonneg _)) (h1 m)

theorem interp_eq_const {g : ℤ × ℤ → ℝ} {c : ℝ} {y : ℝ × ℝ}
    (h : ∀ m : ℤ × ℤ, (m.1 = ⌊y.1⌋ ∨ m.1 = ⌊y.1⌋ + 1) → (m.2 = ⌊y.2⌋ ∨ m.2 = ⌊y.2⌋ + 1) → g m = c) :
    interp g y = c := by
  rw [interp_eq]
  calc _ = ∑ m ∈ ({⌊y.1⌋, ⌊y.1⌋ + 1} : Finset ℤ) ×ˢ ({⌊y.2⌋, ⌊y.2⌋ + 1} : Finset ℤ),
        c * (bump (y.1 - m.1) * bump (y.2 - m.2)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hm
        rw [h m hm.1 hm.2]
    _ = c := by rw [← Finset.mul_sum, sum_bump_mul_bump, mul_one]

/-- The window of the terms that count near a point. -/
def window (y : ℝ × ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc (⌊y.1⌋ - 2) (⌊y.1⌋ + 3) ×ˢ Finset.Icc (⌊y.2⌋ - 2) (⌊y.2⌋ + 3)

theorem card_window (y : ℝ × ℝ) : (window y).card = 36 := by
  unfold window
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc,
    show ⌊y.1⌋ + 3 + 1 - (⌊y.1⌋ - 2) = 6 by ring, show ⌊y.2⌋ + 3 + 1 - (⌊y.2⌋ - 2) = 6 by ring]
  rfl

theorem bump_sub_window {s s' : ℝ} (h : |s' - s| < 1) {m : ℤ}
    (hm : m ∉ Finset.Icc (⌊s⌋ - 2) (⌊s⌋ + 3)) : bump (s' - m) = 0 := by
  refine bump_eq_zero ?_
  have h1 := Int.floor_le s
  have h2 := Int.lt_floor_add_one s
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rcases hm with hm | hm
  · have h5 : m + 3 ≤ ⌊s⌋ := by omega
    have h6 : (m : ℝ) + 3 ≤ ⌊s⌋ := by exact_mod_cast h5
    exact le_abs.2 (Or.inl (by linarith))
  · have h5 : ⌊s⌋ + 4 ≤ m := by omega
    have h6 : (⌊s⌋ : ℝ) + 4 ≤ m := by exact_mod_cast h5
    exact le_abs.2 (Or.inr (by linarith))

theorem interp_eq_window (g : ℤ × ℤ → ℝ) {y y' : ℝ × ℝ} (h1 : |y'.1 - y.1| < 1)
    (h2 : |y'.2 - y.2| < 1) :
    interp g y' = ∑ m ∈ window y, g m * (bump (y'.1 - m.1) * bump (y'.2 - m.2)) := by
  refine tsum_eq_sum fun m hm => ?_
  rw [window, Finset.mem_product, not_and_or] at hm
  rcases hm with hm | hm
  · rw [bump_sub_window h1 hm]; simp
  · rw [bump_sub_window h2 hm]; simp

theorem eventually_window (y : ℝ × ℝ) : ∀ᶠ y' in 𝓝 y, |y'.1 - y.1| < 1 ∧ |y'.2 - y.2| < 1 := by
  have h1 : Continuous fun y' : ℝ × ℝ => |y'.1 - y.1| := by fun_prop
  have h2 : Continuous fun y' : ℝ × ℝ => |y'.2 - y.2| := by fun_prop
  exact (h1.continuousAt.eventually_lt_const (by simp)).and
    (h2.continuousAt.eventually_lt_const (by simp))

theorem contDiff_interp (g : ℤ × ℤ → ℝ) : ContDiff ℝ 1 (interp g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have h : ContDiff ℝ 1 fun y' : ℝ × ℝ =>
      ∑ m ∈ window y, g m * (bump (y'.1 - m.1) * bump (y'.2 - m.2)) := by
    refine ContDiff.sum fun m _ => contDiff_const.mul (ContDiff.mul ?_ ?_)
    · exact contDiff_bump.comp (contDiff_fst.sub contDiff_const)
    · exact contDiff_bump.comp (contDiff_snd.sub contDiff_const)
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_window y] with y' hy'
  exact interp_eq_window g hy'.1 hy'.2

/-- The interpolation is Lipschitz near every point, with a constant that does not depend on the
values between `0` and `1`. -/
theorem interp_sub_le {K : NNReal} (hK : LipschitzWith K bump) {g : ℤ × ℤ → ℝ} (h0 : ∀ m, 0 ≤ g m)
    (h1 : ∀ m, g m ≤ 1) {y y' : ℝ × ℝ} (hy1 : |y'.1 - y.1| < 1) (hy2 : |y'.2 - y.2| < 1) :
    |interp g y' - interp g y| ≤ 36 * (K * |y'.1 - y.1| + K * |y'.2 - y.2|) := by
  rw [interp_eq_window g hy1 hy2, interp_eq_window g (y := y) (y' := y) (by simp) (by simp),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ s, |bump s| ≤ 1 := fun s => abs_le.2 ⟨by linarith [bump_nonneg s], bump_le_one s⟩
  have hL : ∀ s s' (m : ℤ), |bump (s' - m) - bump (s - m)| ≤ K * |s' - s| := by
    intro s s' m
    have := hK.dist_le_mul (s' - m) (s - m)
    rwa [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] at this
  have key : ∀ m ∈ window y, |g m * (bump (y'.1 - m.1) * bump (y'.2 - m.2)) -
      g m * (bump (y.1 - m.1) * bump (y.2 - m.2))| ≤ K * |y'.1 - y.1| + K * |y'.2 - y.2| := by
    intro m _
    have e : g m * (bump (y'.1 - m.1) * bump (y'.2 - m.2)) -
        g m * (bump (y.1 - m.1) * bump (y.2 - m.2)) =
        g m * ((bump (y'.1 - m.1) - bump (y.1 - m.1)) * bump (y'.2 - m.2) +
          bump (y.1 - m.1) * (bump (y'.2 - m.2) - bump (y.2 - m.2))) := by ring
    rw [e, abs_mul, abs_of_nonneg (h0 m)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (h1 m)).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (hL _ _ _)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hL _ _ _)
  refine (Finset.sum_le_card_nsmul _ _ _ key).trans ?_
  rw [card_window, nsmul_eq_mul]
  norm_num

/-! ### Boxes -/

theorem natAbs_valMinAbs_one_le (k : ℕ) [NeZero k] : (1 : ZMod k).valMinAbs.natAbs ≤ 1 := by
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  rcases Nat.lt_or_ge 1 k with h | h
  · haveI : Fact (1 < k) := ⟨h⟩
    rw [ZMod.val_one]
  · exact ((ZMod.val_lt (1 : ZMod k)).trans_le h).le

theorem natAbs_valMinAbs_int_le (k : ℕ) [NeZero k] {n m : ℤ} (h : m = n ∨ m = n + 1) :
    (((m : ZMod k) - n).valMinAbs).natAbs ≤ 1 := by
  rcases h with rfl | rfl
  · simp
  · have : (((n + 1 : ℤ) : ZMod k) - n) = 1 := by push_cast; ring
    rw [this]
    exact natAbs_valMinAbs_one_le k

theorem natAbs_valMinAbs_triangle {k : ℕ} (a b c : ZMod k) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

/-- The box with the lower left corner `m`. -/
def corner (k : ℕ) (m : ℤ × ℤ) : Fin 2 → ZMod k := ![(m.1 : ZMod k), (m.2 : ZMod k)]

theorem corner_floor (L : ℝ) (k : ℕ) (x : Plane) :
    corner k (⌊x 0 * k / L⌋, ⌊x 1 * k / L⌋) = boxOf L k x := by
  funext i
  fin_cases i <;> rfl

open Classical in
/-- The values at the corners: one at the corners of the set of boxes. -/
def cornerValue {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) (m : ℤ × ℤ) : ℝ :=
  if corner k m ∈ boxNear 1 B then 1 else 0

theorem cornerValue_nonneg {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) (m : ℤ × ℤ) :
    0 ≤ cornerValue B m := by unfold cornerValue; split_ifs <;> norm_num

theorem cornerValue_le_one {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) (m : ℤ × ℤ) :
    cornerValue B m ≤ 1 := by unfold cornerValue; split_ifs <;> norm_num

/-- The cutoff of a set of boxes. -/
def cutoff (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) (x : Plane) : ℝ :=
  interp (cornerValue B) (x 0 * k / L, x 1 * k / L)

theorem cutoff_period {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k))
    (x : Plane) (u : Fin 2 → ℤ) : cutoff L B (x + period L u) = cutoff L B x := by
  unfold cutoff interp
  have h : ∀ i, (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
    intro i
    simp only [period, PiLp.add_apply]
    push_cast
    field_simp
  rw [h, h, ← (Equiv.addRight ((u 0 * k, u 1 * k) : ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]
  congr 1
  · unfold cornerValue corner
    simp
  · push_cast
    congr 2 <;> ring

theorem contDiff_cutoff (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) :
    ContDiff ℝ 1 (cutoff L B) := by
  refine (contDiff_interp _).comp (ContDiff.prodMk ?_ ?_) <;> fun_prop

theorem cutoff_eq_one (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) {x : Plane}
    (hx : boxOf L k x ∈ B) : cutoff L B x = 1 := by
  refine interp_eq_const fun m h1 h2 => ?_
  unfold cornerValue
  refine ite_eq_left ?_
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, boxOf L k x, hx, fun i => ?_⟩
  fin_cases i
  · exact natAbs_valMinAbs_int_le k h1
  · exact natAbs_valMinAbs_int_le k h2

theorem cutoff_eq_zero (L : ℝ) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) {x : Plane}
    (hx : boxOf L k x ∉ boxNear 2 B) : cutoff L B x = 0 := by
  refine interp_eq_const fun m h1 h2 => ?_
  unfold cornerValue
  refine ite_eq_right fun hm => hx ?_
  obtain ⟨-, c, hc, h⟩ := Finset.mem_filter.1 hm
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, fun i => ?_⟩
  have key : (boxOf L k x i - corner k m i).valMinAbs.natAbs ≤ 1 := by
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    fin_cases i
    · exact natAbs_valMinAbs_int_le k h1
    · exact natAbs_valMinAbs_int_le k h2
  have := (natAbs_valMinAbs_triangle _ (corner k m i) (c i)).trans (Nat.add_le_add key (h i))
  exact this

theorem norm_fderiv_cutoff_le {K : NNReal} (hK : LipschitzWith K bump) {L : ℝ} (hL : 0 < L) {k : ℕ}
    [NeZero k] (B : Finset (Fin 2 → ZMod k)) (x : Plane) :
    ‖fderiv ℝ (cutoff L B) x‖ ≤ (72 * K + 1) * k / L := by
  refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
  have hc : Continuous fun x' : Plane => ((x' 0 * k / L, x' 1 * k / L) : ℝ × ℝ) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_window _)] with x' hx'
  have h := interp_sub_le hK (cornerValue_nonneg B) (cornerValue_le_one B)
    (y := (x 0 * k / L, x 1 * k / L)) (y' := (x' 0 * k / L, x' 1 * k / L)) hx'.1 hx'.2
  have hi : ∀ i, |x' i * k / L - x i * k / L| ≤ k / L * ‖x' - x‖ := by
    intro i
    have h1 : x' i * k / L - x i * k / L = k / L * (x' - x) i := by
      simp only [PiLp.sub_apply]; ring
    rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact PiLp.norm_apply_le (x' - x) i
  rw [Real.norm_eq_abs]
  refine h.trans ?_
  calc 36 * (K * |x' 0 * k / L - x 0 * k / L| + K * |x' 1 * k / L - x 1 * k / L|)
      ≤ 36 * (K * (k / L * ‖x' - x‖) + K * (k / L * ‖x' - x‖)) := by
        gcongr
        · exact hi 0
        · exact hi 1
    _ = 72 * K * (k / L * ‖x' - x‖) := by ring
    _ ≤ (72 * K + 1) * (k / L * ‖x' - x‖) := by gcongr; linarith
    _ = _ := by ring

theorem exists_box_cutoff_aux : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 2 → ZMod k)), 0 < L → ∃ θ : Plane → ℝ, ContDiff ℝ 1 θ ∧
      (∀ x (u : Fin 2 → ℤ), θ (x + period L u) = θ x) ∧ (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x, boxOf L k x ∈ B → θ x = 1) ∧ (∀ x, boxOf L k x ∉ boxNear 2 B → θ x = 0) ∧
      ∀ x, ‖fderiv ℝ θ x‖ ≤ C * k / L := by
  obtain ⟨K, hK⟩ := exists_lipschitz_bump
  refine ⟨72 * K + 1, by positivity, fun L k _ B hL => ⟨cutoff L B, contDiff_cutoff L B,
    cutoff_period hL B, fun x => ⟨interp_nonneg (cornerValue_nonneg B) _,
      interp_le_one (cornerValue_le_one B) _⟩, fun x => cutoff_eq_one L B,
    fun x => cutoff_eq_zero L B, norm_fderiv_cutoff_le hK hL B⟩⟩

end BoseGas2D.Gas.IdealRegion
