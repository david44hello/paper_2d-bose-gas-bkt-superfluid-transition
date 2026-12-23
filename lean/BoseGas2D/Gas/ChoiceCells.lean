-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceMarginal
public import BoseGas2D.Gas.ChoicePlaced

/-!
# The weights of the cells

The integral over the placed points is a product of weights of the cells, each between `b` and one. The
expansion of the product into `b` and the rest singles out a random set of exceptional cells.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-! ### The points of one cell -/

/-- The pairs with one point in `S` and the other in `S` or in `O`. -/
def pairs (S O : Finset ι) (i i' : ι) : Prop :=
  i ≠ i' ∧ ((i ∈ S ∧ (i' ∈ S ∨ i' ∈ O)) ∨ (i ∈ O ∧ i' ∈ S))

/-- The density of the points in `S`, given the points in `O`. -/
def cluster (L r₀ : ℝ) (O S : Finset ι) (g : ι → Plane → ℝ≥0∞) (y : ι → Plane) : ℝ≥0∞ :=
  apart L r₀ (pairs S O) y * ∏ i ∈ S, g i (y i)

theorem measurable_cluster (L r₀ : ℝ) (O S : Finset ι) {g : ι → Plane → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) : Measurable (cluster L r₀ O S g) :=
  (measurable_apart L r₀ _).mul
    (Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i))

theorem dependsOn_cluster (L r₀ : ℝ) (O S : Finset ι) (g : ι → Plane → ℝ≥0∞) :
    DependsOn (cluster L r₀ O S g) {i | i ∈ S ∨ i ∈ O} := fun x y h => by
  unfold cluster
  congr 1
  · refine apart_congr (forall_congr' fun i => forall_congr' fun i' => imp_congr_right fun hp => ?_)
    rw [h i (hp.2.elim (fun h => .inl h.1) fun h => .inr h.1),
      h i' (hp.2.elim (fun h => h.2) fun h => .inl h.2)]
  · exact Finset.prod_congr rfl fun i hi => by rw [h i (.inl hi)]

theorem cluster_insert (L r₀ : ℝ) {O S : Finset ι} {i : ι} (hi : i ∉ S) (hiO : i ∉ O)
    (g : ι → Plane → ℝ≥0∞) (y : ι → Plane) (a : Plane) :
    cluster L r₀ O (insert i S) g (Function.update y i a) =
      cluster L r₀ O S g y * (away L r₀ (S ∪ O) y a * g i a) := by
  have h1 : apart L r₀ (pairs (insert i S) O) (Function.update y i a) =
      apart L r₀ (pairs S O) y * away L r₀ (S ∪ O) y a := by
    rw [← apart_insert L r₀ _ i _ (by simp [hi, hiO]) y a fun i' i'' h => ?_]
    · refine apart_congr (forall_congr' fun i' => forall_congr' fun i'' => imp_congr_left ?_)
      simp only [pairs, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hne, h⟩
        by_cases h1 : i' = i <;> by_cases h2 : i'' = i <;> simp_all <;> tauto
      · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · tauto
        · exact ⟨fun h' => by subst h'; tauto, by tauto⟩
        · exact ⟨fun h' => by subst h'; tauto, by tauto⟩
    · obtain ⟨-, h⟩ := h
      constructor <;> rintro rfl <;> tauto
  unfold cluster
  rw [h1, Finset.prod_insert hi, Function.update_self]
  have h2 : ∏ i' ∈ S, g i' (Function.update y i a i') = ∏ i' ∈ S, g i' (y i') :=
    Finset.prod_congr rfl fun i' hi' => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi' hi)]
  rw [h2]
  ring

theorem marg_cluster_insert (L r₀ : ℝ) {O S : Finset ι} {i : ι} (hi : i ∉ S) (hiO : i ∉ O)
    {g : ι → Plane → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) :
    marg (insert i S) (cluster L r₀ O (insert i S) g) =
      marg S fun y => cluster L r₀ O S g y * ∫⁻ a, away L r₀ (S ∪ O) y a * g i a := by
  rw [marg_insert hi (measurable_cluster L r₀ O _ hg)]
  congr 1
  funext y
  have h1 : Measurable fun a => away L r₀ (S ∪ O) y a * g i a := (measurable_away L r₀ _ y).mul (hg i)
  rw [← lintegral_const_mul _ h1]
  exact lintegral_congr fun a => cluster_insert L r₀ hi hiO g y a

theorem marg_cluster_le_one (L r₀ : ℝ) {O S : Finset ι} (hSO : Disjoint S O) {g : ι → Plane → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (h1 : ∀ i ∈ S, ∫⁻ a, g i a ≤ 1) (y : ι → Plane) :
    marg S (cluster L r₀ O S g) y ≤ 1 := by
  induction S using Finset.induction with
  | empty =>
    rw [marg_empty]
    exact mul_le_one' (apart_le_one _ _ _ _) (by simp)
  | insert i S hi ih =>
    rw [Finset.disjoint_insert_left] at hSO
    rw [marg_cluster_insert L r₀ hi hSO.1 hg]
    refine le_trans (marg_mono_at fun y' _ => ?_) (ih hSO.2 fun i' hi' =>
      h1 i' (Finset.mem_insert_of_mem hi'))
    refine mul_le_of_le_one_right' (le_trans (lintegral_mono fun a => ?_)
      (h1 i (Finset.mem_insert_self i S)))
    exact mul_le_of_le_one_left' (away_le_one L r₀ _ y' a)

theorem le_marg_cluster (L r₀ : ℝ) {O S : Finset ι} (hSO : Disjoint S O) {g h : ι → Plane → ℝ≥0∞}
    (hg : ∀ i, Measurable (g i)) (hgh : ∀ i ∈ S, ∀ x, g i x ≠ 0 → h i x ≠ 0) {a₀ : ℝ≥0∞}
    (h1 : ∀ i ∈ S, ∀ (A : Finset ι) (y : ι → Plane), (∀ i' ∈ A, h i' (y i') ≠ 0) →
      a₀ ≤ ∫⁻ a, away L r₀ A y a * g i a) (y : ι → Plane) (hy : ∀ i ∈ O, h i (y i) ≠ 0) :
    a₀ ^ S.card ≤ marg S (cluster L r₀ O S g) y := by
  induction S using Finset.induction with
  | empty =>
    rw [marg_empty]
    have : apart L r₀ (pairs ∅ O) y = 1 := by
      rw [apart, if_pos]
      rintro i i' ⟨-, h⟩
      simp at h
    simp [cluster, this]
  | insert i S hi ih =>
    rw [Finset.disjoint_insert_left] at hSO
    rw [marg_cluster_insert L r₀ hi hSO.1 hg, Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    refine le_trans (mul_le_mul_right (ih hSO.2
      (fun i' hi' => hgh i' (Finset.mem_insert_of_mem hi'))
      fun i' hi' => h1 i' (Finset.mem_insert_of_mem hi')) a₀) ?_
    rw [← marg_const_mul S a₀ (measurable_cluster L r₀ O S hg)]
    refine marg_mono_at fun y' hy' => ?_
    by_cases hz : cluster L r₀ O S g y' = 0
    · simp [hz]
    rw [mul_comm]
    refine mul_le_mul_right (h1 i (Finset.mem_insert_self i S) _ _ fun i' hi' => ?_) _
    rcases Finset.mem_union.1 hi' with h2 | h2
    · refine hgh i' (Finset.mem_insert_of_mem h2) _ fun h0 => hz ?_
      rw [cluster, Finset.prod_eq_zero h2 h0, mul_zero]
    · rw [hy' i' fun h3 => Finset.disjoint_left.1 hSO.2 h3 h2]
      exact hy i' h2

/-! ### The product over the cells -/

variable {U : Type} [Fintype U] {N : ℕ}

/-- The names of the points that are placed in the cells of the class `v`. -/
def members (κ : U ↪ ι) (q : U → Fin 2 → ℤ) (v : Vertex N) : Finset ι :=
  (Finset.univ.filter fun k => boxClass N (q k) = v).map κ

/-- The names of the points that are not placed. -/
def others (κ : U ↪ ι) : Finset ι := (Finset.univ.map κ)ᶜ

theorem mem_members {κ : U ↪ ι} {q : U → Fin 2 → ℤ} {v : Vertex N} {i : ι} :
    i ∈ members κ q v ↔ ∃ k, boxClass N (q k) = v ∧ κ k = i := by simp [members]

theorem mem_others {κ : U ↪ ι} {i : ι} : i ∈ others κ ↔ i ∉ Set.range κ := by simp [others]

theorem disjoint_members_others (κ : U ↪ ι) (q : U → Fin 2 → ℤ) (v : Vertex N) :
    Disjoint (members κ q v) (others κ) := Finset.disjoint_left.2 fun i h1 h2 => by
  obtain ⟨k, -, rfl⟩ := mem_members.1 h1
  exact mem_others.1 h2 ⟨k, rfl⟩

theorem disjoint_members {κ : U ↪ ι} {q : U → Fin 2 → ℤ} {v v' : Vertex N} (h : v ≠ v') :
    Disjoint (members κ q v) (members κ q v') := Finset.disjoint_left.2 fun i h1 h2 => by
  obtain ⟨k, hk, rfl⟩ := mem_members.1 h1
  obtain ⟨k', hk', he⟩ := mem_members.1 h2
  rw [κ.injective he] at hk'
  exact h (hk.symm.trans hk')

/-- The density of the points that are not placed. -/
def outside (L r₀ : ℝ) (κ : U ↪ ι) (f : ι → Plane → ℝ≥0∞) (y : ι → Plane) : ℝ≥0∞ :=
  apart L r₀ (fun i i' => i ≠ i' ∧ i ∈ others κ ∧ i' ∈ others κ) y * ∏ i ∈ others κ, f i (y i)

variable [NeZero N] {s r₀ : ℝ} {P : Vertex N → Set Plane} {κ : U ↪ ι} {f : ι → Plane → ℝ≥0∞}

omit [Fintype U] in
theorem measurable_outside [Fintype U] (L r₀ : ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (outside L r₀ κ f) :=
  (measurable_apart L r₀ _).mul
    (Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i))

omit [NeZero N] in
theorem dependsOn_outside (L r₀ : ℝ) : DependsOn (outside L r₀ κ f) {i | i ∈ others κ} :=
    fun x y h => by
  unfold outside
  congr 1
  · refine apart_congr (forall_congr' fun i => forall_congr' fun i' => imp_congr_right fun hp => ?_)
    rw [h i hp.2.1, h i' hp.2.2]
  · exact Finset.prod_congr rfl fun i hi => by rw [h i hi]

omit [DecidableEq ι] in
theorem prod_placed [DecidableEq ι] (q : U → Fin 2 → ℤ) (F : ι → ℝ≥0∞) :
    ∏ i, F i = (∏ i ∈ others κ, F i) * ∏ v : Vertex N, ∏ i ∈ members κ q v, F i := by
  rw [← Finset.prod_compl_mul_prod (Finset.univ.map κ), Finset.prod_map]
  congr 1
  simp only [members, Finset.prod_map]
  exact (Finset.prod_fiberwise _ _ _).symm

/-- The density is a product over the cells. -/
theorem exclusionDensity_placed (hs : 0 < s) (hr : 0 < r₀) (hP : ∀ v, P v ⊆ core s r₀)
    (q : U → Fin 2 → ℤ) (y : ι → Plane) :
    exclusionDensity (N * s) r₀ (placed s P κ f q) y = outside (N * s) r₀ κ f y *
      ∏ v : Vertex N, cluster (N * s) r₀ (others κ) (members κ q v) (placed s P κ f q) y := by
  have h0 : ∏ i ∈ others κ, placed s P κ f q i (y i) = ∏ i ∈ others κ, f i (y i) :=
    Finset.prod_congr rfl fun i hi => by rw [placed_of_notMem _ (mem_others.1 hi)]
  rw [exclusionDensity_eq, prod_placed (N := N) (κ := κ) q, h0]
  unfold outside cluster
  rw [Finset.prod_mul_distrib, apart_prod]
  set A₁ := ∏ i ∈ others κ, f i (y i)
  set A₂ := ∏ v : Vertex N, ∏ i ∈ members κ q v, placed s P κ f q i (y i) with hA₂
  rw [show ∀ a b c d : ℝ≥0∞, a * b * (c * d) = a * c * (b * d) by intros; ring, apart_mul]
  by_cases hz : A₂ = 0
  · simp [hz]
  congr 1
  have hblock : ∀ k, y (κ k) - corner s (q k) ∈ core s r₀ := fun k => by
    refine hP _ (block_ne_zero (N := N) (P := P) fun h => hz ?_)
    refine Finset.prod_eq_zero (Finset.mem_univ (boxClass N (q k))) (Finset.prod_eq_zero
      (mem_members.2 ⟨k, rfl, rfl⟩) ?_)
    rw [placed_apply, h]
  have hcase : ∀ i, i ∈ others κ ∨ ∃ k, κ k = i := fun i => by
    by_cases h : i ∈ Set.range κ
    · exact .inr h
    · exact .inl (mem_others.2 h)
  refine apart_congr ⟨fun H i i' h => H i i' ?_, fun H i i' hne => ?_⟩
  · rcases h with h | ⟨v, -, h⟩
    exacts [h.1, h.1]
  · rcases hcase i with h1 | ⟨k, rfl⟩ <;> rcases hcase i' with h2 | ⟨k', rfl⟩
    · exact H _ _ (.inl ⟨hne, h1, h2⟩)
    · exact H _ _ (.inr ⟨boxClass N (q k'), Finset.mem_univ _, hne,
        .inr ⟨h1, mem_members.2 ⟨k', rfl, rfl⟩⟩⟩)
    · exact H _ _ (.inr ⟨boxClass N (q k), Finset.mem_univ _, hne,
        .inl ⟨mem_members.2 ⟨k, rfl, rfl⟩, .inr h2⟩⟩)
    · by_cases hv : boxClass N (q k) = boxClass N (q k')
      · exact H _ _ (.inr ⟨boxClass N (q k), Finset.mem_univ _, hne,
          .inl ⟨mem_members.2 ⟨k, rfl, rfl⟩, .inl (mem_members.2 ⟨k', hv.symm, rfl⟩)⟩⟩)
      · refine lt_torusNorm_of_boxClass_ne hs hr (fun h => hv ?_) (hblock k) (hblock k')
        exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- The weight of a cell, given the points that are not placed. -/
def cellWeight (s r₀ : ℝ) (P : Vertex N → Set Plane) (κ : U ↪ ι) (f : ι → Plane → ℝ≥0∞)
    (q : U → Fin 2 → ℤ) (v : Vertex N) : (ι → Plane) → ℝ≥0∞ :=
  marg (members κ q v) (cluster (N * s) r₀ (others κ) (members κ q v) (placed s P κ f q))

omit [NeZero N] in
theorem measurable_cellWeight (hP : ∀ v, MeasurableSet (P v)) (hf : ∀ i, Measurable (f i))
    (q : U → Fin 2 → ℤ) (v : Vertex N) : Measurable (cellWeight s r₀ P κ f q v) :=
  measurable_marg _ (measurable_cluster _ _ _ _ (measurable_placed hP hf q))

/-- The integral of the density in terms of the weights of the cells. -/
theorem lintegral_placed (hs : 0 < s) (hr : 0 < r₀) (hPm : ∀ v, MeasurableSet (P v))
    (hP : ∀ v, P v ⊆ core s r₀) (hf : ∀ i, Measurable (f i)) (q : U → Fin 2 → ℤ) :
    ∫⁻ y, exclusionDensity (N * s) r₀ (placed s P κ f q) y = marg (others κ)
      (fun y => outside (N * s) r₀ κ f y * ∏ v : Vertex N, cellWeight s r₀ P κ f q v y) 0 := by
  have hm := measurable_exclusionDensity (N * s) r₀ (measurable_placed (s := s) (κ := κ) hPm hf q)
  have hU : (Finset.univ : Finset ι) = others κ ∪ Finset.univ.biUnion (members (N := N) κ q) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff]
    by_cases h : i ∈ Set.range κ
    · obtain ⟨k, rfl⟩ := h
      exact .inr ⟨boxClass N (q k), mem_members.2 ⟨k, rfl, rfl⟩⟩
    · exact .inl (mem_others.2 h)
  have hd : Disjoint (others κ) (Finset.univ.biUnion (members (N := N) κ q)) :=
    (Finset.disjoint_biUnion_right _ _ _).2 fun v _ => (disjoint_members_others κ q v).symm
  rw [← marg_univ _ (0 : ι → Plane), hU, marg_union hd hm]
  congr 1
  funext y
  have h1 : exclusionDensity (N * s) r₀ (placed s P κ f q) = fun y => outside (N * s) r₀ κ f y *
      ∏ v : Vertex N, cluster (N * s) r₀ (others κ) (members κ q v) (placed s P κ f q) y :=
    funext (exclusionDensity_placed hs hr hP q)
  have hc : ∀ v : Vertex N, Measurable
      (cluster (N * s) r₀ (others κ) (members κ q v) (placed s P κ f q)) := fun v =>
    measurable_cluster _ _ _ _ (measurable_placed hPm hf q)
  rw [h1, marg_mul (T := {i | i ∈ others κ})
    (fun i hi h => Finset.disjoint_left.1 hd h hi) (dependsOn_outside _ _)
    (Finset.measurable_prod _ fun v _ => hc v)]
  congr 1
  refine marg_biUnion_prod Finset.univ (members κ q)
    (fun v => {i | i ∈ members κ q v ∨ i ∈ others κ}) hc (fun v => dependsOn_cluster _ _ _ _ _)
    (fun v v' hv i hi h => ?_) (fun v v' hv => disjoint_members hv) y
  rcases h with h | h
  · exact Finset.disjoint_left.1 (disjoint_members hv) hi h
  · exact Finset.disjoint_left.1 (disjoint_members_others κ q v) hi h

end BoseGas2D.Gas.Choice
