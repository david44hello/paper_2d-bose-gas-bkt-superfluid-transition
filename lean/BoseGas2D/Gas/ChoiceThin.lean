-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoicePiece

/-!
# The two thinnings

The first label of an index says that its point comes from the uniform density on the good parts of the
two cells of its edge. An edge with at least `M` such indices keeps `M` of them. The second label says
that the point of a kept index lies in the part of the cell that is good for all kept indices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

/-! ### Uniform densities on parts of two cells -/

section Two

variable {w s : ℝ} {q : Bool → Fin 2 → ℤ} {S S' : Bool → Set Plane}

/-- The density `w/s²` on the parts `S c` of the cells `q c`. -/
def two (w s : ℝ) (q : Bool → Fin 2 → ℤ) (S : Bool → Set Plane) (x : Plane) : ℝ≥0∞ :=
  ∑ c, ENNReal.ofReal (w / s ^ 2) * (S c).indicator 1 (x - corner s (q c))

theorem measurable_two (hS : ∀ c, MeasurableSet (S c)) : Measurable (two w s q S) := by
  unfold two
  refine Finset.measurable_sum _ fun c _ => Measurable.const_mul ?_ _
  have h1 : Measurable fun x : Plane => (S c).indicator (1 : Plane → ℝ≥0∞) x :=
    measurable_one.indicator (hS c)
  exact h1.comp (measurable_id.sub_const _)

theorem two_add_sdiff (h : ∀ c, S c ⊆ S' c) (x : Plane) :
    two w s q S x + two w s q (fun c => S' c \ S c) x = two w s q S' x := by
  unfold two
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_add]
  congr 1
  by_cases h1 : x - corner s (q c) ∈ S c
  · rw [indicator_of_mem h1, indicator_of_mem (h c h1), indicator_of_notMem fun h2 => h2.2 h1,
      add_zero]
  · by_cases h2 : x - corner s (q c) ∈ S' c
    · rw [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_mem (show x - corner s (q c) ∈ S' c \ S c from ⟨h2, h1⟩), zero_add]
    · rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem fun h3 => h2 h3.1,
        zero_add]

theorem lintegral_two (hS : ∀ c, MeasurableSet (S c)) :
    ∫⁻ x, two w s q S x = ENNReal.ofReal (w / s ^ 2) * ∑ c, volume (S c) := by
  unfold two
  have h1 : ∀ c, Measurable fun x : Plane => (S c).indicator (1 : Plane → ℝ≥0∞) (x - corner s (q c)) :=
    fun c => by
      have h1 : Measurable fun x : Plane => (S c).indicator (1 : Plane → ℝ≥0∞) x :=
        measurable_one.indicator (hS c)
      exact h1.comp (measurable_id.sub_const _)
  rw [lintegral_finsetSum _ fun c _ => (h1 c).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [lintegral_const_mul _ (h1 c),
    lintegral_sub_right_eq_self fun x => (S c).indicator (1 : Plane → ℝ≥0∞) x,
    lintegral_indicator_one (hS c)]

theorem two_eq_block {N : ℕ} (hw : 0 ≤ w) (P : Vertex N → Set Plane) (x : Plane) :
    two w s q (fun c => P (boxClass N (q c))) x = ENNReal.ofReal w * ∑ c, block s P (q c) x := by
  unfold two block
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hw, mul_one_div]

end Two

/-! ### Labels -/

variable {n N : ℕ}

open Classical in
/-- The edge of an index. -/
def edgeOf (J : Edge N → Finset (Fin (n + 1))) (i : Fin (n + 1)) : Edge N :=
  if h : ∃ e, i ∈ J e then h.choose else ((0, 0), .east)

/-- The two cells of an index. -/
def spot (a : Fin (n + 1) → Fin 2 → ℤ) (J : Edge N → Finset (Fin (n + 1))) (i : Fin (n + 1))
    (c : Bool) : Fin 2 → ℤ := a i + cellStep (edgeOf J i).2 c

/-- The part of a cell where the density of an index is bounded below. -/
def good (s r₀ lam : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ)
    (J : Edge N → Finset (Fin (n + 1))) (i : Fin (n + 1)) (c : Bool) : Set Plane :=
  {o | o ∈ core s r₀ ∧ ENNReal.ofReal (lam / s ^ 2) ≤ h i (o + corner s (spot a J i c))}

open Classical in
/-- The uniform part of the density of an index. -/
def base (s r₀ lam lam' : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ)
    (J : Edge N → Finset (Fin (n + 1))) (i : Fin (n + 1)) (x : Plane) : ℝ≥0∞ :=
  if ∃ e, i ∈ J e then two lam' s (spot a J i) (good s r₀ lam h a J i) x else 0

/-- The density with the first label. -/
def first (s r₀ lam lam' : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ)
    (J : Edge N → Finset (Fin (n + 1))) (i : Fin (n + 1)) (t : Bool) (x : Plane) : ℝ≥0∞ :=
  if t then base s r₀ lam lam' h a J i x else h i x - base s r₀ lam lam' h a J i x

/-- The edge has at least `M` indices with the first label. -/
def enough (M : ℕ) (J : Edge N → Finset (Fin (n + 1))) (t : Fin (n + 1) → Bool) (e : Edge N) : Prop :=
  M ≤ ((J e).filter fun i => t i = true).card

open Classical in
/-- The kept indices of an edge. -/
def names (M : ℕ) (J : Edge N → Finset (Fin (n + 1))) (t : Fin (n + 1) → Bool) (e : Edge N)
    (j : Fin M) : Fin (n + 1) :=
  if h : enough M J t e then ((J e).filter fun i => t i = true).orderEmbOfCardLe h j else 0

/-- An index that is kept. -/
def IsKept (M : ℕ) (J : Edge N → Finset (Fin (n + 1))) (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    Prop := ∃ e, enough M J t e ∧ ∃ j, names M J t e j = i

/-- The part of a cell that is good for all kept indices. -/
def common (M : ℕ) (s r₀ lam : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ)
    (J : Edge N → Finset (Fin (n + 1))) (t : Fin (n + 1) → Bool) (v : Vertex N) : Set Plane :=
  {o | o ∈ core s r₀ ∧ ∀ e, enough M J t e → ∀ j c, endOf e c = v →
    o ∈ good s r₀ lam h a J (names M J t e j) c}

open Classical in
/-- The density with both labels. -/
def second (M : ℕ) (s r₀ lam lam' : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (a : Fin (n + 1) → Fin 2 → ℤ)
    (J : Edge N → Finset (Fin (n + 1))) (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) (b : Bool)
    (x : Plane) : ℝ≥0∞ :=
  if IsKept M J t i then
    if b then two lam' s (spot a J i) (fun c => common M s r₀ lam h a J t (boxClass N (spot a J i c))) x
    else two lam' s (spot a J i) (fun c => good s r₀ lam h a J i c \
      common M s r₀ lam h a J t (boxClass N (spot a J i c))) x
  else if b then first s r₀ lam lam' h a J i (t i) x else 0

open Classical in
/-- The mask of a pair of labels. -/
def labelMask (M : ℕ) (J : Edge N → Finset (Fin (n + 1))) (t t' : Fin (n + 1) → Bool) : Mask N :=
  fun e => !decide (enough M J t e ∧ ∀ j, t' (names M J t e j) = true)

theorem labelMask_eq_false {M : ℕ} {J : Edge N → Finset (Fin (n + 1))} {t t' : Fin (n + 1) → Bool}
    {e : Edge N} : labelMask M J t t' e = false ↔
      enough M J t e ∧ ∀ j, t' (names M J t e j) = true := by
  simp [labelMask]

theorem names_mem {M : ℕ} {J : Edge N → Finset (Fin (n + 1))} {t : Fin (n + 1) → Bool} {e : Edge N}
    (he : enough M J t e) (j : Fin M) : names M J t e j ∈ J e ∧ t (names M J t e j) = true := by
  rw [names, dif_pos he]
  exact Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ he j)

theorem names_injective {M : ℕ} {J : Edge N → Finset (Fin (n + 1))} {t : Fin (n + 1) → Bool}
    {e : Edge N} (he : enough M J t e) : Function.Injective (names M J t e) := by
  intro j j' h
  rw [names, names, dif_pos he, dif_pos he] at h
  exact (Finset.orderEmbOfCardLe _ he).injective h

/-! ### The assumptions -/

/-- The assumptions on the constants. -/
structure IsSetup (M K M₁ : ℕ) (s r₀ ν lam lam' τ η : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞)
    (a : Fin (n + 1) → Fin 2 → ℤ) (J : Edge N → Finset (Fin (n + 1))) : Prop where
  data : IsChoiceData N K M₁ s r₀ ν lam h a J
  four_le : 4 ≤ N
  one_le : 1 ≤ M
  side : 0 < s
  range : 0 < r₀
  range_le : 2 * r₀ ≤ s
  nu_nonneg : 0 ≤ ν
  lam_pos : 0 < lam'
  lam_le : lam' ≤ lam
  lam_one : lam' ≤ 1
  loss : 4 * r₀ * s + 4 * M * (ν * s ^ 2) ≤ τ * s ^ 2
  total : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2
  small : η ≤ 1 / 16

namespace IsSetup

variable [NeZero N] {M K M₁ : ℕ} {s r₀ ν lam lam' τ η : ℝ} {h : Fin (n + 1) → Plane → ℝ≥0∞}
  {a : Fin (n + 1) → Fin 2 → ℤ} {J : Edge N → Finset (Fin (n + 1))}
  (H : IsSetup M K M₁ s r₀ ν lam lam' τ η h a J)

include H

theorem edgeOf_eq {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) : edgeOf J i = e := by
  have h1 : ∃ e, i ∈ J e := ⟨e, hi⟩
  rw [edgeOf, dif_pos h1]
  by_contra hne
  exact Finset.disjoint_left.1 (H.data.disjoint _ _ hne) h1.choose_spec hi

theorem boxClass_anchor {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) : boxClass N (a i) = e.1 :=
  boxClass_eq_iff.2 (H.data.anchor e i hi)

theorem boxClass_spot {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) (c : Bool) :
    boxClass N (spot a J i c) = endOf e c := by
  rw [spot, H.edgeOf_eq hi]
  exact boxClass_add_cellStep (H.boxClass_anchor hi) c

theorem measurableSet_good (i : Fin (n + 1)) (c : Bool) :
    MeasurableSet (good s r₀ lam h a J i c) :=
  (measurableSet_core s r₀).inter (measurableSet_le measurable_const
    ((H.data.measurable i).comp (measurable_id.add_const _)))

omit H in
theorem good_subset (i : Fin (n + 1)) (c : Bool) : good s r₀ lam h a J i c ⊆ core s r₀ :=
  fun _ h => h.1

theorem tau_nonneg : 0 ≤ τ := by
  have h1 := H.side
  have h2 := H.range
  have h3 := H.nu_nonneg
  by_contra hc
  push Not at hc
  have h4 : 0 ≤ 4 * r₀ * s + 4 * M * (ν * s ^ 2) := by positivity
  have := H.loss
  nlinarith [sq_pos_of_pos h1]

/-- The bad part of the core of a cell. -/
theorem volume_core_sdiff_good_le {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) (c : Bool) :
    volume (core s r₀ \ good s r₀ lam h a J i c) ≤ ENNReal.ofReal (ν * s ^ 2) := by
  have hs := H.side
  set q := spot a J i c with hq
  have h1 := H.data.lower e i hi c
  rw [show a i + cellStep e.2 c = q by rw [hq, spot, H.edgeOf_eq hi]] at h1
  set G := {y | y ∈ planeBox s q ∧ ENNReal.ofReal (lam / s ^ 2) ≤ h i y} with hG
  have hGm : MeasurableSet G := (measurableSet_planeBox s q).inter
    (measurableSet_le measurable_const (H.data.measurable i))
  have h2 : volume (planeBox s q \ G) ≤ ENNReal.ofReal (ν * s ^ 2) := by
    rw [measure_sdiff (fun x hx => hx.1) hGm.nullMeasurableSet
      (ne_top_of_le_ne_top (by rw [volume_planeBox hs]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun x hx => hx.1)), volume_planeBox hs]
    refine tsub_le_iff_right.2 ?_
    calc ENNReal.ofReal (s ^ 2) = ENNReal.ofReal (ν * s ^ 2 + (1 - ν) * s ^ 2) := by congr 1; ring
      _ ≤ ENNReal.ofReal (ν * s ^ 2) + ENNReal.ofReal ((1 - ν) * s ^ 2) := ENNReal.ofReal_add_le
      _ ≤ _ := by gcongr
  refine le_trans ?_ h2
  rw [← measure_preimage_add_right volume (corner s q) (planeBox s q \ G)]
  refine measure_mono fun o ho => ?_
  have h3 : o + corner s q ∈ planeBox s q := by
    rw [mem_planeBox_iff, add_sub_cancel_right]
    exact core_subset_cell H.range ho.1
  exact ⟨h3, fun h4 => ho.2 ⟨ho.1, h4.2⟩⟩

theorem volume_strip : volume (cell s \ core s r₀) ≤ ENNReal.ofReal (4 * r₀ * s) :=
  volume_strip_le H.range H.range_le

theorem volume_union_le {A B : Set Plane} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : volume A ≤ ENNReal.ofReal x) (hB : volume B ≤ ENNReal.ofReal y) (hz : x + y ≤ z) :
    volume (A ∪ B) ≤ ENNReal.ofReal z :=
  (measure_union_le _ _).trans ((add_le_add hA hB).trans
    (by rw [← ENNReal.ofReal_add hx hy]; exact ENNReal.ofReal_le_ofReal hz))

/-- The good part of one cell as a constant shape. -/
theorem isShape_good {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) (c : Bool) :
    IsShape s r₀ τ fun _ : Vertex N => good s r₀ lam h a J i c where
  measurable _ := H.measurableSet_good i c
  subset _ := good_subset i c
  large _ := by
    have h1 := H.side
    have h2 := H.range
    have h3 := H.nu_nonneg
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast H.one_le
    refine (measure_mono (t := (cell s \ core s r₀) ∪ (core s r₀ \ good s r₀ lam h a J i c)) ?_).trans
      (H.volume_union_le (by positivity) (by positivity) H.volume_strip
        (H.volume_core_sdiff_good_le hi c) (le_trans ?_ H.loss))
    · intro o ho
      by_cases h : o ∈ core s r₀
      exacts [.inr ⟨h, ho.2⟩, .inl ⟨ho.1, h⟩]
    · have : 0 ≤ ν * s ^ 2 := by positivity
      nlinarith

theorem measurableSet_common (t : Fin (n + 1) → Bool) (v : Vertex N) :
    MeasurableSet (common M s r₀ lam h a J t v) := by
  have : common M s r₀ lam h a J t v = core s r₀ ∩ ⋂ e, ⋂ _ : enough M J t e, ⋂ j, ⋂ c,
      ⋂ _ : endOf e c = v, good s r₀ lam h a J (names M J t e j) c := by
    ext o; simp [common]
  rw [this]
  exact (measurableSet_core s r₀).inter (.iInter fun e => .iInter fun _ => .iInter fun j =>
    .iInter fun c => .iInter fun _ => H.measurableSet_good _ c)

/-- The common parts are large. -/
theorem isShape_common (t : Fin (n + 1) → Bool) : IsShape s r₀ τ (common M s r₀ lam h a J t) where
  measurable := H.measurableSet_common t
  subset _ _ h := h.1
  large v := by
    classical
    have h1 := H.side
    have h2 := H.range
    have h3 := H.nu_nonneg
    let T : Finset (Edge N × Bool) := Finset.univ.filter fun p => enough M J t p.1 ∧ endOf p.1 p.2 = v
    have hT : T.card ≤ 4 := by
      refine (Finset.card_le_card (t := {((v, .east), false), ((v, .north), false),
        (((v.1 - 1, v.2), .east), true), (((v.1, v.2 - 1), .north), true)}) fun p hp => ?_).trans
          Finset.card_le_four
      obtain ⟨⟨⟨x, y⟩, d⟩, c⟩ := p
      obtain ⟨-, -, rfl⟩ := Finset.mem_filter.1 hp
      cases c <;> cases d <;> simp [endOf, target]
    refine (measure_mono (t := (cell s \ core s r₀) ∪ ⋃ p ∈ T, ⋃ j : Fin M,
      (core s r₀ \ good s r₀ lam h a J (names M J t p.1 j) p.2)) ?_).trans
        (H.volume_union_le (y := 4 * M * (ν * s ^ 2)) (by positivity) (by positivity) H.volume_strip
          ?_ H.loss)
    · intro o ho
      by_cases h : o ∈ core s r₀
      · right
        have h4 := ho.2
        simp only [common, mem_setOf_eq, not_and, not_forall] at h4
        obtain ⟨e, he, j, c, hc, hn⟩ := h4 h
        exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ (e, c), he, hc⟩))
          (mem_iUnion.2 ⟨j, h, hn⟩)
      · exact .inl ⟨ho.1, h⟩
    · calc _ ≤ ∑ p ∈ T, volume (⋃ j : Fin M,
            (core s r₀ \ good s r₀ lam h a J (names M J t p.1 j) p.2)) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ p ∈ T, M * ENNReal.ofReal (ν * s ^ 2) := by
            refine Finset.sum_le_sum fun p hp => (measure_iUnion_fintype_le _ _).trans ?_
            refine (Finset.sum_le_sum fun j _ => H.volume_core_sdiff_good_le
              (names_mem (Finset.mem_filter.1 hp).2.1 j).1 p.2).trans ?_
            simp
        _ ≤ 4 * (M * ENNReal.ofReal (ν * s ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact_mod_cast hT
        _ = _ := by
            rw [ENNReal.ofReal_mul (p := 4 * (M : ℝ)) (by positivity),
              ENNReal.ofReal_mul (p := (4 : ℝ)) (by norm_num), ENNReal.ofReal_natCast,
              show ENNReal.ofReal 4 = 4 by simp, mul_assoc]

end IsSetup

end BoseGas2D.Gas.Choice
