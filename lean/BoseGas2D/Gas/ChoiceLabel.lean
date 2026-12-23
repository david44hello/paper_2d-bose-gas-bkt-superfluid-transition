-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceThin
public import BoseGas2D.Gas.ChoiceGood

/-!
# The pieces of the density

For fixed labels the density is a piece: `M` points are placed for every edge that is not erased.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

variable {n N : ℕ} [NeZero N]

namespace IsSetup

variable {M K M₁ : ℕ} {s r₀ ν lam lam' τ η : ℝ} {h : Fin (n + 1) → Plane → ℝ≥0∞}
  {a : Fin (n + 1) → Fin 2 → ℤ} {J : Edge N → Finset (Fin (n + 1))}
  (H : IsSetup M K M₁ s r₀ ν lam lam' τ η h a J)

include H

theorem isSparse : IsSparse N K s h := H.data.local_finite

theorem range_le' : r₀ ≤ s := by have := H.range; have := H.range_le; linarith

/-- The two cells of an index do not meet. -/
theorem spot_ne {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) :
    boxClass N (spot a J i false) ≠ boxClass N (spot a J i true) := by
  rw [H.boxClass_spot hi, H.boxClass_spot hi]
  have hN := H.four_le
  have h1 : (1 : ZMod N) ≠ 0 := by
    intro h
    have : ((1 : ℕ) : ZMod N) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd one_pos this) (by omega)
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d <;> simp [endOf, target, h1]

theorem base_le (i : Fin (n + 1)) (x : Plane) : base s r₀ lam lam' h a J i x ≤ h i x := by
  classical
  unfold base
  split_ifs with hi
  swap
  · exact zero_le
  obtain ⟨e, hi⟩ := hi
  have hval : ∀ c, x - corner s (spot a J i c) ∈ good s r₀ lam h a J i c →
      ENNReal.ofReal (lam' / s ^ 2) ≤ h i x := fun c hx => by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (le_of_le_of_eq hx.2 (by rw [sub_add_cancel]))
    have := H.lam_le
    gcongr
  have hnot : ¬(x - corner s (spot a J i false) ∈ good s r₀ lam h a J i false ∧
      x - corner s (spot a J i true) ∈ good s r₀ lam h a J i true) := by
    rintro ⟨h1, h2⟩
    have h3 := lt_torusNorm_of_boxClass_ne (N := N) H.side H.range
      (fun h => H.spot_ne hi (Prod.ext (congrFun h 0) (congrFun h 1))) h1.1 h2.1
    have h4 : torusNorm (N * s) (x - x) ≤ 0 := by
      refine (torusNorm_le _ _ 0).trans ?_
      simp [LoopBounds.period_zero]
    have := H.range
    linarith
  unfold two
  rw [Fintype.sum_bool]
  by_cases h1 : x - corner s (spot a J i true) ∈ good s r₀ lam h a J i true
  · have h2 : x - corner s (spot a J i false) ∉ good s r₀ lam h a J i false := fun h2 => hnot ⟨h2, h1⟩
    rw [indicator_of_mem h1, indicator_of_notMem h2, mul_zero, add_zero, Pi.one_apply, mul_one]
    exact hval true h1
  · rw [indicator_of_notMem h1, mul_zero, zero_add]
    by_cases h2 : x - corner s (spot a J i false) ∈ good s r₀ lam h a J i false
    · rw [indicator_of_mem h2, Pi.one_apply, mul_one]
      exact hval false h2
    · rw [indicator_of_notMem h2, mul_zero]; exact zero_le

theorem measurable_base (i : Fin (n + 1)) : Measurable (base s r₀ lam lam' h a J i) := by
  classical
  by_cases hi : ∃ e, i ∈ J e
  · have : base s r₀ lam lam' h a J i = two lam' s (spot a J i) (good s r₀ lam h a J i) :=
      funext fun x => if_pos hi
    rw [this]
    exact measurable_two (H.measurableSet_good i)
  · have : base s r₀ lam lam' h a J i = fun _ => 0 := funext fun x => if_neg hi
    rw [this]
    exact measurable_const

theorem measurable_first (i : Fin (n + 1)) (t : Bool) :
    Measurable (first s r₀ lam lam' h a J i t) := by
  cases t
  · have : first s r₀ lam lam' h a J i false = fun x => h i x - base s r₀ lam lam' h a J i x :=
      funext fun x => by simp [first]
    rw [this]
    exact (H.data.measurable i).sub (H.measurable_base i)
  · have : first s r₀ lam lam' h a J i true = base s r₀ lam lam' h a J i :=
      funext fun x => by simp [first]
    rw [this]
    exact H.measurable_base i

theorem first_add (i : Fin (n + 1)) (x : Plane) :
    ∑ t : Bool, first s r₀ lam lam' h a J i t x = h i x := by
  rw [Fintype.sum_bool]
  simp only [first, if_true, Bool.false_eq_true, if_false]
  exact add_tsub_cancel_of_le (H.base_le i x)

theorem first_le (i : Fin (n + 1)) (t : Bool) (x : Plane) :
    first s r₀ lam lam' h a J i t x ≤ h i x := by
  rw [← H.first_add i x]
  exact Finset.single_le_sum (f := fun t => first s r₀ lam lam' h a J i t x) (fun _ _ => zero_le)
    (Finset.mem_univ t)

/-- For a kept index the common part is a subset of the good part. -/
theorem common_subset_good {t : Fin (n + 1) → Bool} {i : Fin (n + 1)} (hi : IsKept M J t i)
    (c : Bool) : common M s r₀ lam h a J t (boxClass N (spot a J i c)) ⊆ good s r₀ lam h a J i c := by
  obtain ⟨e, he, j, rfl⟩ := hi
  intro o ho
  exact ho.2 e he j c (H.boxClass_spot (names_mem he j).1 c).symm

theorem first_of_kept {t : Fin (n + 1) → Bool} {i : Fin (n + 1)} (hi : IsKept M J t i) (x : Plane) :
    first s r₀ lam lam' h a J i (t i) x = two lam' s (spot a J i) (good s r₀ lam h a J i) x := by
  obtain ⟨e, he, j, rfl⟩ := hi
  rw [first, (names_mem he j).2, if_pos rfl, base, if_pos ⟨e, (names_mem he j).1⟩]

theorem second_add (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) (x : Plane) :
    ∑ b : Bool, second M s r₀ lam lam' h a J t i b x = first s r₀ lam lam' h a J i (t i) x := by
  rw [Fintype.sum_bool]
  by_cases hi : IsKept M J t i
  · rw [H.first_of_kept hi]
    simp only [second, hi, if_true, Bool.false_eq_true, if_false]
    exact two_add_sdiff (H.common_subset_good hi) x
  · simp only [second, hi, if_true, Bool.false_eq_true, if_false, add_zero]

theorem second_le (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) (b : Bool) (x : Plane) :
    second M s r₀ lam lam' h a J t i b x ≤ h i x := by
  refine le_trans ?_ (H.first_le i (t i) x)
  rw [← H.second_add t i x]
  exact Finset.single_le_sum (f := fun b => second M s r₀ lam lam' h a J t i b x)
    (fun _ _ => zero_le) (Finset.mem_univ b)

theorem measurable_second (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) (b : Bool) :
    Measurable (second M s r₀ lam lam' h a J t i b) := by
  classical
  by_cases hi : IsKept M J t i
  · cases b
    · have : second M s r₀ lam lam' h a J t i false = two lam' s (spot a J i)
          (fun c => good s r₀ lam h a J i c \ common M s r₀ lam h a J t (boxClass N (spot a J i c))) :=
        funext fun x => by simp [second, hi]
      rw [this]
      exact measurable_two fun c => (H.measurableSet_good i c).diff (H.measurableSet_common t _)
    · have : second M s r₀ lam lam' h a J t i true = two lam' s (spot a J i)
          (fun c => common M s r₀ lam h a J t (boxClass N (spot a J i c))) :=
        funext fun x => by simp [second, hi]
      rw [this]
      exact measurable_two fun c => H.measurableSet_common t _
  · cases b
    · have : second M s r₀ lam lam' h a J t i false = fun _ => 0 :=
        funext fun x => by simp [second, hi]
      rw [this]; exact measurable_const
    · have : second M s r₀ lam lam' h a J t i true = first s r₀ lam lam' h a J i (t i) :=
        funext fun x => by simp [second, hi]
      rw [this]; exact H.measurable_first i _

/-! ### The piece of a pair of labels -/

/-- The names of the placed points. -/
def keptEmb (t t' : Fin (n + 1) → Bool) : Kept (labelMask M J t t') M ↪ Fin (n + 1) where
  toFun k := names M J t k.1.1 k.1.2
  inj' := by
    rintro ⟨⟨e, j⟩, hm⟩ ⟨⟨e', j'⟩, hm'⟩ hkk
    simp only at hkk
    have he := (labelMask_eq_false.1 hm).1
    have he' := (labelMask_eq_false.1 hm').1
    have hee : e = e' := by
      by_contra hne
      refine Finset.disjoint_left.1 (H.data.disjoint _ _ hne) (names_mem he j).1 ?_
      rw [hkk]; exact (names_mem he' j').1
    subst hee
    have hjj := names_injective he hkk
    subst hjj
    rfl

theorem keptEmb_apply (t t' : Fin (n + 1) → Bool) (k : Kept (labelMask M J t t') M) :
    H.keptEmb t t' k = names M J t k.1.1 k.1.2 := rfl

theorem isPiece (t t' : Fin (n + 1) → Bool) : IsPiece K s r₀ τ η (common M s r₀ lam h a J t) h
    (fun i => second M s r₀ lam lam' h a J t i (t' i)) a (H.keptEmb t t') where
  four_le := H.four_le
  one_le := H.one_le
  side := H.side
  range := H.range
  range_le := H.range_le'
  loss := H.tau_nonneg
  shape := H.isShape_common t
  sparse := H.isSparse
  total := H.total
  measurable i := H.measurable_second t i _
  anchor k := H.boxClass_anchor (names_mem (labelMask_eq_false.1 k.2).1 k.1.2).1
  support c i x hx := by
    by_cases hi : i ∈ Set.range (H.keptEmb t t')
    · obtain ⟨k, rfl⟩ := hi
      rw [placed_apply] at hx
      have he := (labelMask_eq_false.1 k.2).1
      have hJ : H.keptEmb t t' k ∈ J k.1.1 := (names_mem he k.1.2).1
      have h1 := block_ne_zero hx
      have h2 : place (H.keptEmb t t') a c k =
          spot a J (H.keptEmb t t' k) (c k.1.1 k.1.2) := by
        rw [place, spot, H.edgeOf_eq hJ]
      rw [h2] at h1
      have hk : IsKept M J t (H.keptEmb t t' k) := ⟨k.1.1, he, k.1.2, rfl⟩
      have h3 := (H.common_subset_good hk _ h1).2
      rw [sub_add_cancel] at h3
      refine ne_of_gt (lt_of_lt_of_le ?_ h3)
      have := H.lam_pos.trans_le H.lam_le
      have := H.side
      exact ENNReal.ofReal_pos.2 (by positivity)
    · rw [placed_of_notMem _ hi] at hx
      exact fun h0 => hx (le_antisymm ((H.second_le t i _ x).trans h0.le) zero_le)

/-- The normalization of a piece. -/
def scale (lam' : ℝ) (m : Mask N) (M : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal lam' ^ Fintype.card (Kept m M) / idle m M

theorem density_eq (t t' : Fin (n + 1) → Bool) (y : Fin (n + 1) → Plane) :
    exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y =
      scale lam' (labelMask M J t t') M * ∑ c, coinDensity s r₀ (common M s r₀ lam h a J t)
        (fun i => second M s r₀ lam lam' h a J t i (t' i)) a (H.keptEmb t t') c y := by
  classical
  have h1 := idle_mul_exclusionDensity (s := s) (r₀ := r₀) (P := common M s r₀ lam h a J t)
    (f := fun i => second M s r₀ lam lam' h a J t i (t' i)) (a := a) (κ := H.keptEmb t t')
    (g := fun i => second M s r₀ lam lam' h a J t i (t' i)) (w := ENNReal.ofReal lam')
    (fun k x => ?_) (fun i _ => rfl) y
  · have h2 : (idle (labelMask M J t t') M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have h3 : (idle (labelMask M J t t') M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [scale, ENNReal.div_eq_inv_mul, mul_assoc, ← h1, ← mul_assoc, ENNReal.inv_mul_cancel h2 h3,
      one_mul]
  · obtain ⟨he, ht'⟩ := labelMask_eq_false.1 k.2
    have hJ : H.keptEmb t t' k ∈ J k.1.1 := (names_mem he k.1.2).1
    have hk : IsKept M J t (H.keptEmb t t' k) := ⟨k.1.1, he, k.1.2, rfl⟩
    have ht : t' (H.keptEmb t t' k) = true := ht' k.1.2
    simp only [second, hk, ht, if_true]
    rw [two_eq_block H.lam_pos.le]
    have h4 : ∀ c, spot a J (H.keptEmb t t' k) c = a (H.keptEmb t t' k) + cellStep k.1.1.2 c :=
      fun c => by rw [spot, H.edgeOf_eq hJ]
    simp only [h4]

/-- The masses of the masks for a pair of labels. -/
def labelWeight (t t' : Fin (n + 1) → Bool) (m : Mask N) : ℝ≥0∞ :=
  scale lam' (labelMask M J t t') M * pieceWeight s r₀ η (common M s r₀ lam h a J t)
    (fun i => second M s r₀ lam lam' h a J t i (t' i)) a (H.keptEmb t t') m

theorem isGood_label (t t' : Fin (n + 1) → Bool) :
    IsGood M s (exclusionDensity (N * s) r₀ fun i => second M s r₀ lam lam' h a J t i (t' i))
      (H.labelWeight t t') := by
  have h1 := ((H.isPiece t t').isGood H.small).const_mul (scale lam' (labelMask M J t t') M)
  have h2 : (exclusionDensity (N * s) r₀ fun i => second M s r₀ lam lam' h a J t i (t' i)) =
      fun y => scale lam' (labelMask M J t t') M * ∑ c, coinDensity s r₀ (common M s r₀ lam h a J t)
        (fun i => second M s r₀ lam lam' h a J t i (t' i)) a (H.keptEmb t t') c y :=
    funext (H.density_eq t t')
  rw [h2]
  exact h1

open Classical in
theorem sum_labelWeight_erased_le {θ : ℝ≥0∞} (hθ : θ ≤ 1)
    (hb : 1 - ENNReal.ofReal (1 - η) ^ (4 * M) ≤ θ ^ 4) (t t' : Fin (n + 1) → Bool)
    (S : Finset (Edge N)) (hS : ∀ e ∈ S, labelMask M J t t' e = false) :
    ∑ m, H.labelWeight t t' m * (if ∀ e ∈ S, m e = true then 1 else 0) ≤ (2 * θ) ^ S.card *
      ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y := by
  have h1 := (H.isPiece t t').sum_pieceWeight_erased_le hθ hb S hS
  simp only [H.density_eq t t', labelWeight, mul_assoc]
  rw [← Finset.mul_sum, lintegral_const_mul _ ((H.isPiece t t').isGood H.small).measurable,
    mul_left_comm]
  exact mul_le_mul_right h1 _

/-- The density is the sum of the pieces. -/
theorem sum_labels (y : Fin (n + 1) → Plane) :
    ∑ t : Fin (n + 1) → Bool, ∑ t' : Fin (n + 1) → Bool,
      exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y =
        exclusionDensity (N * s) r₀ h y := by
  have h1 : exclusionDensity (N * s) r₀ h y =
      exclusionDensity (N * s) r₀ (fun i x => ∑ t : Bool, first s r₀ lam lam' h a J i t x) y := by
    congr 1
    funext i x
    exact (H.first_add i x).symm
  rw [h1, exclusionDensity_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← exclusionDensity_sum (N * s) r₀ fun i b => second M s r₀ lam lam' h a J t i b]
  congr 1
  funext i x
  exact H.second_add t i x

end IsSetup

end BoseGas2D.Gas.Choice
