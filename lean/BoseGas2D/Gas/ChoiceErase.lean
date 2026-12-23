-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceLabel

/-!
# The erased edges are sparse

An edge is erased because it has too few indices with the first label, because the second label fails for
one of its kept indices, or because one of its cells is exceptional.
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

/-! ### One index -/

/-- The mass of the uniform part of an index, given all other points. -/
theorem le_lintegral_away_base {e : Edge N} {i : Fin (n + 1)} (hi : i ∈ J e) (A : Finset (Fin (n + 1)))
    (y : Fin (n + 1) → Plane) (hy : ∀ i' ∈ A, h i' (y i') ≠ 0) :
    ENNReal.ofReal lam' ≤ ∫⁻ x, away (N * s) r₀ A y x * base s r₀ lam lam' h a J i x := by
  have hN : 1 ≤ N := NeZero.one_le
  have h1 : ∀ c, ENNReal.ofReal (1 - η) ≤ ∫⁻ x, away (N * s) r₀ A y x *
      block s (fun _ : Vertex N => good s r₀ lam h a J i c) (spot a J i c) x := fun c =>
    le_lintegral_away_block hN H.side H.range H.range_le' H.tau_nonneg (H.isShape_good hi c) H.isSparse
      H.total A y hy _
  have h2 : ∀ x, away (N * s) r₀ A y x * base s r₀ lam lam' h a J i x = ENNReal.ofReal lam' *
      ∑ c, away (N * s) r₀ A y x *
        block s (fun _ : Vertex N => good s r₀ lam h a J i c) (spot a J i c) x := fun x => by
    rw [base, if_pos ⟨e, hi⟩, two, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [block, ← mul_one_div lam', ENNReal.ofReal_mul H.lam_pos.le]
    ring
  have hm : ∀ c, Measurable fun x => away (N * s) r₀ A y x *
      block s (fun _ : Vertex N => good s r₀ lam h a J i c) (spot a J i c) x := fun c =>
    (measurable_away _ _ A y).mul (measurable_block (fun _ => H.measurableSet_good i c) _)
  simp only [h2]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun c _ => hm c),
    lintegral_finsetSum _ fun c _ => hm c]
  refine le_mul_of_one_le_right' ?_
  rw [Fintype.sum_bool]
  refine le_trans ?_ (add_le_add (h1 true) (h1 false))
  have := H.small
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.one_le_ofReal.2 (by linarith)

/-- The mass of the part of a kept index where the second label fails. -/
theorem lintegral_fail_le (t : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    ∫⁻ x, two lam' s (spot a J i) (fun c => good s r₀ lam h a J i c \
      common M s r₀ lam h a J t (boxClass N (spot a J i c))) x ≤
        ENNReal.ofReal (2 * τ) * ENNReal.ofReal lam' := by
  have hs := H.side
  have hτ := H.tau_nonneg
  have hl := H.lam_pos
  rw [lintegral_two fun c => (H.measurableSet_good i c).diff (H.measurableSet_common t _)]
  have h1 : ∀ c, volume (good s r₀ lam h a J i c \
      common M s r₀ lam h a J t (boxClass N (spot a J i c))) ≤ ENNReal.ofReal (τ * s ^ 2) := fun c =>
    (measure_mono (diff_subset_diff_left ((good_subset i c).trans (core_subset_cell H.range)))).trans
      ((H.isShape_common t).large _)
  calc _ ≤ ENNReal.ofReal (lam' / s ^ 2) * ∑ _c : Bool, ENNReal.ofReal (τ * s ^ 2) := by
        gcongr with c
        exact h1 c
    _ = _ := by
        rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring

/-! ### The second label -/

/-- The failure of the second label for the indices in `I`. -/
theorem sum_fail_le (t : Fin (n + 1) → Bool) (I : Finset (Fin (n + 1))) (hI : ∀ i ∈ I, IsKept M J t i) :
    ∑ t' : Fin (n + 1) → Bool, (if ∀ i ∈ I, t' i = false then ∫⁻ y, exclusionDensity (N * s) r₀
      (fun i => second M s r₀ lam lam' h a J t i (t' i)) y else 0) ≤
        ENNReal.ofReal (2 * τ) ^ I.card *
          ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y := by
  classical
  have hm : ∀ t' : Fin (n + 1) → Bool, Measurable (exclusionDensity (N * s) r₀
      fun i => second M s r₀ lam lam' h a J t i (t' i)) := fun t' =>
    measurable_exclusionDensity _ _ fun i => H.measurable_second t i _
  -- the factors of the indices in `I` are the parts where the label fails
  let g : Fin (n + 1) → Bool → Plane → ℝ≥0∞ := fun i b x =>
    if i ∈ I ∧ b = true then 0 else second M s r₀ lam lam' h a J t i b x
  have h1 : ∀ y, ∑ t' : Fin (n + 1) → Bool, (if ∀ i ∈ I, t' i = false then exclusionDensity (N * s) r₀
      (fun i => second M s r₀ lam lam' h a J t i (t' i)) y else 0) =
        exclusionDensity (N * s) r₀ (fun i => if i ∈ I then second M s r₀ lam lam' h a J t i false
          else first s r₀ lam lam' h a J i (t i)) y := fun y => by
    have h2 : (fun i => if i ∈ I then second M s r₀ lam lam' h a J t i false
          else first s r₀ lam lam' h a J i (t i)) = fun i x => ∑ b, g i b x := by
      funext i x
      by_cases hi : i ∈ I
      · simp [g, hi]
      · simp only [g, hi, if_false, false_and]
        exact (H.second_add t i x).symm
    rw [h2, exclusionDensity_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs with ht
    · congr 1
      funext i x
      by_cases hi : i ∈ I
      · simp [g, ht i hi]
      · simp [g, hi]
    · push Not at ht
      obtain ⟨i, hi, hti⟩ := ht
      rw [exclusionDensity_eq, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [g, hi, hti]
  have h3 : ∑ t' : Fin (n + 1) → Bool, (if ∀ i ∈ I, t' i = false then ∫⁻ y, exclusionDensity (N * s) r₀
      (fun i => second M s r₀ lam lam' h a J t i (t' i)) y else 0) =
        ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => if i ∈ I then second M s r₀ lam lam' h a J t i false
          else first s r₀ lam lam' h a J i (t i)) y := by
    simp only [← h1]
    rw [lintegral_finsetSum _ fun t' _ => by
      split_ifs
      exacts [hm t', measurable_const]]
    refine Finset.sum_congr rfl fun t' _ => ?_
    split_ifs <;> simp
  rw [h3]
  refine lintegral_exclusionDensity_le (g := h) (fun i => H.measurable_first i _)
    (fun i => H.measurable_second t i false)
    (fun i x hx h0 => hx (le_antisymm ((H.first_le i _ x).trans h0.le) zero_le))
    (fun i x hx h0 => hx (le_antisymm ((H.second_le t i _ x).trans h0.le) zero_le)) I
    fun i hi y hy => ?_
  obtain ⟨e, he, j, rfl⟩ := hI i hi
  have hk := hI _ hi
  have hJ := (names_mem he j).1
  have h4 : first s r₀ lam lam' h a J (names M J t e j) (t (names M J t e j)) =
      base s r₀ lam lam' h a J (names M J t e j) := funext fun x => by
    rw [(names_mem he j).2]; simp [first]
  have h5 := H.le_lintegral_away_base hJ (Finset.univ.erase (names M J t e j)) y
    fun i' hi' => hy i' (Finset.ne_of_mem_erase hi')
  calc _ ≤ ∫⁻ x, second M s r₀ lam lam' h a J t (names M J t e j) false x :=
        lintegral_mono fun x => mul_le_of_le_one_left' (away_le_one _ _ _ _ _)
    _ ≤ ENNReal.ofReal (2 * τ) * ENNReal.ofReal lam' := by
        have h6 : second M s r₀ lam lam' h a J t (names M J t e j) false =
            two lam' s (spot a J (names M J t e j)) (fun c => good s r₀ lam h a J (names M J t e j) c \
              common M s r₀ lam h a J t (boxClass N (spot a J (names M J t e j) c))) :=
          funext fun x => by simp [second, hk]
        rw [h6]
        exact H.lintegral_fail_le t _
    _ ≤ _ := by
        rw [h4]
        gcongr

open Classical in
/-- The second labels of the edges in `A`. -/
theorem sum_second_le (t : Fin (n + 1) → Bool) (r : ℝ≥0∞) (A : Finset (Edge N))
    (hA : ∀ e ∈ A, enough M J t e) (I : Finset (Fin (n + 1))) (hI : ∀ i ∈ I, IsKept M J t i)
    (hAI : ∀ e ∈ A, ∀ j, names M J t e j ∉ I) :
    ∑ t' : Fin (n + 1) → Bool, (if ∀ i ∈ I, t' i = false then
      (∏ e ∈ A, (r + ∑ j, if t' (names M J t e j) = false then 1 else 0)) *
        ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y else 0) ≤
      (r + M * ENNReal.ofReal (2 * τ)) ^ A.card * (ENNReal.ofReal (2 * τ) ^ I.card *
        ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y) := by
  induction A using Finset.induction generalizing I with
  | empty => simpa using H.sum_fail_le t I hI
  | insert e A he ih =>
    set W := ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y
    set Q := ENNReal.ofReal (2 * τ)
    set Z : (Fin (n + 1) → Bool) → ℝ≥0∞ := fun t' =>
      ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y
    set G : (Fin (n + 1) → Bool) → ℝ≥0∞ := fun t' =>
      ∏ e ∈ A, (r + ∑ j, if t' (names M J t e j) = false then 1 else 0)
    have hA' : ∀ e ∈ A, enough M J t e := fun e he => hA e (Finset.mem_insert_of_mem he)
    have hen := hA e (Finset.mem_insert_self e A)
    have h1 : ∀ t' : Fin (n + 1) → Bool, (if ∀ i ∈ I, t' i = false then
        (∏ e ∈ insert e A, (r + ∑ j, if t' (names M J t e j) = false then 1 else 0)) * Z t' else 0) =
        r * (if ∀ i ∈ I, t' i = false then G t' * Z t' else 0) +
          ∑ j, if ∀ i ∈ insert (names M J t e j) I, t' i = false then G t' * Z t' else 0 := fun t' => by
      have hGt : ∏ e ∈ A, (r + ∑ j, if t' (names M J t e j) = false then 1 else 0) = G t' := rfl
      rw [Finset.prod_insert he, hGt]
      by_cases hI' : ∀ i ∈ I, t' i = false
      · have h2 : ∀ j, (∀ i ∈ insert (names M J t e j) I, t' i = false) ↔
            t' (names M J t e j) = false := fun j => by
          simp only [Finset.mem_insert, forall_eq_or_imp]
          exact and_iff_left hI'
        simp only [h2]
        rw [if_pos hI', if_pos hI', add_mul, add_mul, mul_assoc, Finset.sum_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
      · have h2 : ∀ j, ¬∀ i ∈ insert (names M J t e j) I, t' i = false := fun j h =>
          hI' fun i hi => h i (Finset.mem_insert_of_mem hi)
        simp only [h2, hI', if_false, mul_zero, Finset.sum_const_zero, add_zero]
    refine (le_of_eq (Finset.sum_congr rfl fun t' _ => h1 t')).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h3 := ih hA' I hI fun e he => hAI e (Finset.mem_insert_of_mem he)
    have h4 : ∀ j, ∑ t' : Fin (n + 1) → Bool,
        (if ∀ i ∈ insert (names M J t e j) I, t' i = false then G t' * Z t' else 0) ≤
          (r + M * Q) ^ A.card * (Q ^ (I.card + 1) * W) := fun j => by
      have hn : names M J t e j ∉ I := hAI e (Finset.mem_insert_self e A) j
      rw [← Finset.card_insert_of_notMem hn]
      refine ih hA' _ (fun i hi => ?_) fun e' he' j' => ?_
      · rcases Finset.mem_insert.1 hi with rfl | hi
        exacts [⟨e, hen, j, rfl⟩, hI i hi]
      · rw [Finset.mem_insert, not_or]
        refine ⟨fun heq => ?_, hAI e' (Finset.mem_insert_of_mem he') j'⟩
        have hne : e' ≠ e := fun h => he (h ▸ he')
        refine Finset.disjoint_left.1 (H.data.disjoint _ _ hne) (names_mem (hA' e' he') j').1 ?_
        rw [heq]; exact (names_mem hen j).1
    calc _ ≤ r * ((r + M * Q) ^ A.card * (Q ^ I.card * W)) +
          ∑ _j : Fin M, (r + M * Q) ^ A.card * (Q ^ (I.card + 1) * W) :=
          add_le_add (mul_le_mul_right h3 r) (Finset.sum_le_sum fun j _ => h4 j)
      _ = _ := by
          rw [Finset.card_insert_of_notMem he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, pow_succ, pow_succ]
          ring

/-! ### The first label -/

/-- A lower tail: one index in the group of an edge of `A` counts with the weight one half when it has the
first label. -/
theorem lintegral_half_le (A : Finset (Edge N)) (hA : ∀ e ∈ A, J e ≠ ∅) :
    ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => if i ∈ A.biUnion J then
      (fun x => 2⁻¹ * first s r₀ lam lam' h a J i true x + first s r₀ lam lam' h a J i false x)
        else h i) y ≤
      (ENNReal.ofReal (1 - lam' / 2) ^ M₁) ^ A.card * ∫⁻ y, exclusionDensity (N * s) r₀ h y := by
  classical
  have hcard : (A.biUnion J).card = M₁ * A.card := by
    rw [Finset.card_biUnion fun e _ e' _ hne => H.data.disjoint e e' hne,
      Finset.sum_congr rfl fun e he => (H.data.size e).resolve_left (hA e he), Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [← pow_mul, ← hcard]
  have hsum : ∀ i x, first s r₀ lam lam' h a J i true x + first s r₀ lam lam' h a J i false x =
      h i x := fun i x => by rw [← H.first_add i x, Fintype.sum_bool]
  have hle : ∀ i x, 2⁻¹ * first s r₀ lam lam' h a J i true x + first s r₀ lam lam' h a J i false x ≤
      h i x := fun i x => by
    rw [← hsum]
    gcongr
    exact mul_le_of_le_one_left' (by simp)
  have hmf : ∀ i, Measurable fun x =>
      2⁻¹ * first s r₀ lam lam' h a J i true x + first s r₀ lam lam' h a J i false x := fun i =>
    ((H.measurable_first i true).const_mul _).add (H.measurable_first i false)
  refine lintegral_exclusionDensity_le (g := h) H.data.measurable hmf (fun i x hx => hx)
    (fun i x hx h0 => hx (le_antisymm ((hle i x).trans h0.le) zero_le)) _ fun i hi y hy => ?_
  obtain ⟨e, -, hi⟩ := Finset.mem_biUnion.1 hi
  have h1 := H.le_lintegral_away_base hi (Finset.univ.erase i) y
    fun i' hi' => hy i' (Finset.ne_of_mem_erase hi')
  set ω : Plane → ℝ≥0∞ := away (N * s) r₀ (Finset.univ.erase i) y with hω
  have hωm : Measurable ω := measurable_away _ _ _ _
  have hb : first s r₀ lam lam' h a J i true = base s r₀ lam lam' h a J i :=
    funext fun x => by simp [first]
  set I₁ := ∫⁻ x, ω x * (2⁻¹ * first s r₀ lam lam' h a J i true x +
    first s r₀ lam lam' h a J i false x) with hI₁
  set I₂ := ∫⁻ x, ω x * h i x with hI₂
  have h2 : I₁ + 2⁻¹ * ∫⁻ x, ω x * base s r₀ lam lam' h a J i x = I₂ := by
    have hm1 : Measurable fun x => ω x * base s r₀ lam lam' h a J i x := hωm.mul (H.measurable_base i)
    have hm2 : Measurable fun x => ω x * (2⁻¹ * first s r₀ lam lam' h a J i true x +
        first s r₀ lam lam' h a J i false x) := hωm.mul (hmf i)
    rw [hI₁, ← lintegral_const_mul _ hm1, ← lintegral_add_left hm2, hI₂]
    refine lintegral_congr fun x => ?_
    rw [← hsum i x, ← hb]
    have h3 : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    calc _ = ω x * ((2⁻¹ + 2⁻¹) * first s r₀ lam lam' h a J i true x +
          first s r₀ lam lam' h a J i false x) := by ring
      _ = _ := by rw [h3, one_mul]
  have h3 : I₂ ≤ 1 := (lintegral_mono fun x => mul_le_of_le_one_left' (away_le_one _ _ _ _ _)).trans
    (H.data.finite i)
  have h4 : ENNReal.ofReal (lam' / 2) * I₂ ≤ 2⁻¹ * ∫⁻ x, ω x * base s r₀ lam lam' h a J i x := by
    calc _ ≤ ENNReal.ofReal (lam' / 2) * 1 := by gcongr
      _ = 2⁻¹ * ENNReal.ofReal lam' := by
          rw [mul_one, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
      _ ≤ _ := by gcongr
  have h5 : I₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h3
  have h6 : I₁ + ENNReal.ofReal (lam' / 2) * I₂ ≤ I₂ := (add_le_add_right h4 I₁).trans h2.le
  have hl := H.lam_pos
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.sub_mul fun _ _ => h5, one_mul]
  exact ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h5) h6

omit [NeZero N] H in
/-- The weight of the first labels of one edge. -/
theorem one_le_tail {t : Fin (n + 1) → Bool} {e : Edge N} (he : ¬enough M J t e) :
    (1 : ℝ≥0∞) ≤ 2 ^ M * ∏ i ∈ J e, if t i = true then 2⁻¹ else 1 := by
  have h1 : ∏ i ∈ J e, (if t i = true then (2⁻¹ : ℝ≥0∞) else 1) =
      2⁻¹ ^ ((J e).filter fun i => t i = true).card := by
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [enough, not_le] at he
  rw [h1]
  calc (1 : ℝ≥0∞) = 2 ^ ((J e).filter fun i => t i = true).card *
        2⁻¹ ^ ((J e).filter fun i => t i = true).card := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    _ ≤ _ := by
        gcongr
        norm_num

open Classical in
/-- The sum over the first labels. -/
theorem sum_first_le (r : ℝ≥0∞) (S : Finset (Edge N)) (hS : ∀ e ∈ S, J e ≠ ∅) :
    ∑ t : Fin (n + 1) → Bool, (∏ e ∈ S, if enough M J t e then r else 1) *
      ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y ≤
        (2 ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ + r) ^ S.card *
          ∫⁻ y, exclusionDensity (N * s) r₀ h y := by
  set Z : (Fin (n + 1) → Bool) → ℝ≥0∞ := fun t =>
    ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y with hZ
  set W := ∫⁻ y, exclusionDensity (N * s) r₀ h y with hW
  let wt : Finset (Edge N) → Fin (n + 1) → Bool → ℝ≥0∞ := fun A i b =>
    if i ∈ A.biUnion J ∧ b = true then 2⁻¹ else 1
  have h1 : ∀ A ⊆ S, ∑ t : Fin (n + 1) → Bool, (∏ i, wt A i (t i)) * Z t ≤
      (ENNReal.ofReal (1 - lam' / 2) ^ M₁) ^ A.card * W := fun A hA => by
    refine le_trans (le_of_eq ?_) (H.lintegral_half_le A fun e he => hS e (hA he))
    have hm : ∀ t : Fin (n + 1) → Bool, Measurable (exclusionDensity (N * s) r₀
        fun i => first s r₀ lam lam' h a J i (t i)) := fun t =>
      measurable_exclusionDensity _ _ fun i => H.measurable_first i _
    have h2 : (fun i => if i ∈ A.biUnion J then (fun x => 2⁻¹ * first s r₀ lam lam' h a J i true x +
        first s r₀ lam lam' h a J i false x) else h i) =
        fun i x => ∑ b, wt A i b * first s r₀ lam lam' h a J i b x := by
      funext i x
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ A.biUnion J
      · simp only [wt, hi, if_true, true_and, Bool.false_eq_true, if_false, one_mul]
      · simp only [wt, hi, if_false, false_and, one_mul]
        rw [← H.first_add i x, Fintype.sum_bool]
    rw [h2]
    simp only [exclusionDensity_sum]
    have h3 : ∀ (t : Fin (n + 1) → Bool) y, exclusionDensity (N * s) r₀
        (fun i x => wt A i (t i) * first s r₀ lam lam' h a J i (t i) x) y = (∏ i, wt A i (t i)) *
          exclusionDensity (N * s) r₀ (fun i => first s r₀ lam lam' h a J i (t i)) y := fun t y =>
      exclusionDensity_const_mul _ _ (fun i => wt A i (t i)) _ y
    simp only [h3]
    rw [lintegral_finsetSum _ fun t _ => (hm t).const_mul _]
    exact Finset.sum_congr rfl fun t _ => (lintegral_const_mul _ (hm t)).symm
  have h2 : ∀ (t : Fin (n + 1) → Bool) (A : Finset (Edge N)),
      ∏ e ∈ A, ((2 : ℝ≥0∞) ^ M * ∏ i ∈ J e, if t i = true then 2⁻¹ else 1) =
        (2 ^ M) ^ A.card * ∏ i, wt A i (t i) := fun t A => by
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      ← Finset.prod_biUnion fun e _ e' _ hne => H.data.disjoint e e' hne]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ (A.biUnion J)) fun i _ hi => ?_]
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [wt, hi, true_and]
    · simp only [wt, hi, false_and, if_false]
  calc ∑ t, (∏ e ∈ S, if enough M J t e then r else 1) * Z t
      ≤ ∑ t, (∑ A ∈ S.powerset, (2 ^ M) ^ A.card * (∏ i, wt A i (t i)) * r ^ (S \ A).card) * Z t := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_left ?_ _
        have h3 : ∏ e ∈ S, (if enough M J t e then r else 1) ≤
            ∏ e ∈ S, ((2 ^ M * ∏ i ∈ J e, if t i = true then 2⁻¹ else 1) + r) := by
          refine Finset.prod_le_prod' fun e _ => ?_
          split_ifs with he
          · exact le_add_self
          · exact (one_le_tail he).trans le_self_add
        refine h3.trans (le_of_eq ?_)
        rw [Finset.prod_add]
        exact Finset.sum_congr rfl fun A _ => by rw [h2, Finset.prod_const]
    _ = ∑ A ∈ S.powerset, (2 ^ M) ^ A.card * r ^ (S \ A).card *
          ∑ t, (∏ i, wt A i (t i)) * Z t := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ A ∈ S.powerset, (2 ^ M) ^ A.card * r ^ (S \ A).card *
          ((ENNReal.ofReal (1 - lam' / 2) ^ M₁) ^ A.card * W) :=
        Finset.sum_le_sum fun A hA => mul_le_mul_right (h1 A (Finset.mem_powerset.1 hA)) _
    _ = (∑ A ∈ S.powerset, (2 ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁) ^ A.card *
          r ^ (S.card - A.card)) * W := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [mul_pow, Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hA)]
        ring
    _ = _ := by rw [Finset.sum_pow_mul_eq_add_pow]

open Classical in
/-- **Sparse erasure.** -/
theorem sum_erased_le {θ : ℝ≥0∞} (hθ : θ ≤ 1)
    (hb : 1 - ENNReal.ofReal (1 - η) ^ (4 * M) ≤ θ ^ 4) (S : Finset (Edge N))
    (hS : ∀ e ∈ S, J e ≠ ∅) :
    ∑ m, (∑ t, ∑ t', H.labelWeight t t' m) * (if ∀ e ∈ S, m e = true then 1 else 0) ≤
      (2 ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ + (2 * θ + M * ENNReal.ofReal (2 * τ))) ^ S.card *
        ∫⁻ y, exclusionDensity (N * s) r₀ h y := by
  set r := 2 * θ + M * ENNReal.ofReal (2 * τ) with hr
  refine le_trans ?_ (H.sum_first_le r S hS)
  have h0 : ∑ m, (∑ t, ∑ t', H.labelWeight t t' m) * (if ∀ e ∈ S, m e = true then 1 else 0) =
      ∑ t, ∑ t', ∑ m, H.labelWeight t t' m * (if ∀ e ∈ S, m e = true then 1 else 0) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [h0]
  refine Finset.sum_le_sum fun t _ => ?_
  set A := S.filter fun e => enough M J t e with hA
  have h1 : ∀ t', ∑ m, H.labelWeight t t' m * (if ∀ e ∈ S, m e = true then 1 else 0) ≤
      (∏ e ∈ A, (2 * θ + ∑ j, if t' (names M J t e j) = false then 1 else 0)) *
        ∫⁻ y, exclusionDensity (N * s) r₀ (fun i => second M s r₀ lam lam' h a J t i (t' i)) y := by
    intro t'
    set S₃ := S.filter fun e => labelMask M J t t' e = false with hS₃
    calc _ ≤ ∑ m, H.labelWeight t t' m * (if ∀ e ∈ S₃, m e = true then 1 else 0) := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_right ?_ _
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd (fun e he => h1 e (Finset.mem_filter.1 he).1) h2
          · exact zero_le
          · exact le_rfl
      _ ≤ _ := H.sum_labelWeight_erased_le hθ hb t t' S₃ fun e he => (Finset.mem_filter.1 he).2
      _ ≤ _ := by
          refine mul_le_mul_left ?_ _
          rw [hA, Finset.prod_filter, ← Finset.prod_const, hS₃, Finset.prod_filter]
          refine Finset.prod_le_prod' fun e _ => ?_
          by_cases he : enough M J t e
          · rw [if_pos he]
            split_ifs with hm
            · exact le_self_add
            · refine le_trans ?_ le_add_self
              have h2 : ∃ j, t' (names M J t e j) = false := by
                by_contra hc
                push Not at hc
                exact hm (labelMask_eq_false.2 ⟨he, fun j => by simpa using hc j⟩)
              obtain ⟨j, hj⟩ := h2
              refine le_trans (le_of_eq ?_) (Finset.single_le_sum
                (f := fun j => if t' (names M J t e j) = false then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ j))
              rw [if_pos hj]
          · rw [if_neg he, if_neg fun hm => he (labelMask_eq_false.1 hm).1]
  refine (Finset.sum_le_sum fun t' _ => h1 t').trans ?_
  have h2 := H.sum_second_le t (2 * θ) A (fun e he => (Finset.mem_filter.1 he).2) ∅ (by simp) (by simp)
  simp only [Finset.notMem_empty, false_imp_iff, implies_true, if_true, Finset.card_empty, pow_zero,
    one_mul] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← hr, hA, ← Finset.prod_const, Finset.prod_filter]

/-- The masses of the masks for the whole density. -/
theorem isGood : IsGood M s (exclusionDensity (N * s) r₀ h)
    fun m => ∑ t, ∑ t', H.labelWeight t t' m := by
  have h1 := IsGood.sum (Finset.univ : Finset (Fin (n + 1) → Bool)) fun t =>
    IsGood.sum (Finset.univ : Finset (Fin (n + 1) → Bool)) fun t' => H.isGood_label t t'
  have h2 : exclusionDensity (N * s) r₀ h = fun y => ∑ t : Fin (n + 1) → Bool,
      ∑ t' : Fin (n + 1) → Bool, exclusionDensity (N * s) r₀
        (fun i => second M s r₀ lam lam' h a J t i (t' i)) y := funext fun y => (H.sum_labels y).symm
  rw [h2]
  exact h1

end IsSetup

end BoseGas2D.Gas.Choice
