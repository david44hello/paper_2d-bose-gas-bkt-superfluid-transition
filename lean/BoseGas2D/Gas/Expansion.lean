-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# A positive expansion for weak pair interactions on a graph of bounded degree

Formula (8.1). Independent variables sit at the vertices of a graph. Every edge `e` carries a factor
`1 - d_e` with `0 ≤ d_e ≤ 1` that depends on the variables at its two ends and has a small mean. The
mean of the product is a mixture over random subsets `S` of the vertices, with positive weights
`U_S` that use the variables in `S` only.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace BoseGas2D.Gas

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]

/-- The vertices touched by a set of edges. -/
def touched (F : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ F, v ∈ e

/-- The weight `U_S = ∑_{V(F) ⊆ S} (-1)^{|F|} q^{-|V(F)|} E ∏_{e ∈ F} d_e`. -/
def expansionWeight (P : ∀ v, Measure (Ω v)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → (∀ v, Ω v) → ℝ) (q : ℝ) (S : Finset V) : ℝ :=
  ∑ F ∈ G.edgeFinset.powerset with touched F ⊆ S,
    (-1) ^ F.card * (q ^ (touched F).card)⁻¹ * ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P

namespace Expansion

/-! ### Edge sets, touched vertices and the component of a vertex -/

lemma mem_touched {F : Finset (Sym2 V)} {v : V} : v ∈ touched F ↔ ∃ e ∈ F, v ∈ e := by
  simp [touched]

lemma touched_empty : touched (∅ : Finset (Sym2 V)) = ∅ := by
  ext v; simp [mem_touched]

lemma touched_union (F F' : Finset (Sym2 V)) : touched (F ∪ F') = touched F ∪ touched F' := by
  ext v; simp only [mem_touched, mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

/-- The edges of `E` with both ends in `S`. -/
def inside (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e => ∀ v, v ∈ e → v ∈ S

lemma mem_inside {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ inside E S ↔ e ∈ E ∧ ∀ v, v ∈ e → v ∈ S := by simp [inside]

lemma subset_inside {E F : Finset (Sym2 V)} {S : Finset V} :
    F ⊆ inside E S ↔ F ⊆ E ∧ touched F ⊆ S := by
  constructor
  · intro h
    refine ⟨fun e he => (mem_inside.1 (h he)).1, fun v hv => ?_⟩
    obtain ⟨e, he, hve⟩ := mem_touched.1 hv
    exact (mem_inside.1 (h he)).2 v hve
  · rintro ⟨h1, h2⟩ e he
    exact mem_inside.2 ⟨h1 he, fun v hv => h2 (mem_touched.2 ⟨e, he, hv⟩)⟩

lemma inside_powerset (E : Finset (Sym2 V)) (S : Finset V) :
    (E.powerset.filter fun F => touched F ⊆ S) = (inside E S).powerset := by
  ext F; simp [subset_inside]

/-- The vertex `v` can be reached from `i` along edges of `F`. -/
def Linked (F : Finset (Sym2 V)) (i : V) : V → Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ F) i

open Classical in
/-- The edges of `F` in the component of `i`. -/
def comp (i : V) (F : Finset (Sym2 V)) : Finset (Sym2 V) :=
  F.filter fun e => ∃ v, v ∈ e ∧ Linked F i v

lemma mem_comp {i : V} {F : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ comp i F ↔ e ∈ F ∧ ∃ v, v ∈ e ∧ Linked F i v := by simp [comp]

lemma comp_subset (i : V) (F : Finset (Sym2 V)) : comp i F ⊆ F :=
  fun _ he => (mem_comp.1 he).1

omit [Fintype V] in
lemma Linked.step {F : Finset (Sym2 V)} {i v w : V} {e : Sym2 V} (h : Linked F i v)
    (he : e ∈ F) (hv : v ∈ e) (hw : w ∈ e) : Linked F i w := by
  by_cases hvw : v = w
  · exact hvw ▸ h
  · have : e = s(v, w) := (Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩
    exact Relation.ReflTransGen.tail h (this ▸ he)

lemma Linked.comp {F : Finset (Sym2 V)} {i v : V} (h : Linked F i v) :
    Linked (comp i F) i v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hb hbc ih =>
    exact Relation.ReflTransGen.tail ih (mem_comp.2 ⟨hbc, b, Sym2.mem_mk_left b c, hb⟩)

lemma comp_comp (i : V) (F : Finset (Sym2 V)) : comp i (comp i F) = comp i F := by
  refine Subset.antisymm (comp_subset _ _) fun e he => ?_
  obtain ⟨_, v, hv, hl⟩ := mem_comp.1 he
  exact mem_comp.2 ⟨he, v, hv, hl.comp⟩

lemma linked_of_mem {i v : V} {F : Finset (Sym2 V)}
    (hv : v ∈ insert i (touched (comp i F))) : Linked F i v := by
  rcases mem_insert.1 hv with rfl | hv
  · exact Relation.ReflTransGen.refl
  · obtain ⟨e, he, hve⟩ := mem_touched.1 hv
    obtain ⟨heF, w, hw, hl⟩ := mem_comp.1 he
    exact hl.step heF hw hve

lemma rest_avoids {i v : V} {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F \ comp i F)
    (hv : v ∈ e) : v ∉ insert i (touched (comp i F)) := by
  intro h
  obtain ⟨heF, hec⟩ := mem_sdiff.1 he
  exact hec (mem_comp.2 ⟨heF, v, hv, linked_of_mem h⟩)

lemma linked_union {i v : V} {F₀ F' : Finset (Sym2 V)}
    (h' : ∀ e ∈ F', ∀ v, v ∈ e → v ∉ insert i (touched F₀)) (h : Linked (F₀ ∪ F') i v) :
    Linked F₀ i v ∧ v ∈ insert i (touched F₀) := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, mem_insert_self _ _⟩
  | @tail b c _ hbc ih =>
    rcases mem_union.1 hbc with hbc | hbc
    · exact ⟨Relation.ReflTransGen.tail ih.1 hbc,
        mem_insert_of_mem (mem_touched.2 ⟨_, hbc, Sym2.mem_mk_right b c⟩)⟩
    · exact absurd ih.2 (h' _ hbc b (Sym2.mem_mk_left b c))

omit [Fintype V] [DecidableEq V] in
lemma linked_mono {i v : V} {F F' : Finset (Sym2 V)} (hF : F ⊆ F') (h : Linked F i v) :
    Linked F' i v :=
  Relation.ReflTransGen.mono (fun _ _ hab => hF hab) _ _ h

lemma comp_union {i : V} {F₀ F' : Finset (Sym2 V)} (h₀ : comp i F₀ = F₀)
    (h' : ∀ e ∈ F', ∀ v, v ∈ e → v ∉ insert i (touched F₀)) : comp i (F₀ ∪ F') = F₀ := by
  ext e
  constructor
  · intro he
    obtain ⟨heF, v, hv, hl⟩ := mem_comp.1 he
    rcases mem_union.1 heF with heF | heF
    · exact heF
    · exact absurd (linked_union h' hl).2 (h' e heF v hv)
  · intro he
    rw [← h₀] at he
    obtain ⟨heF, v, hv, hl⟩ := mem_comp.1 he
    exact mem_comp.2 ⟨mem_union_left _ heF, v, hv, linked_mono subset_union_left hl⟩

lemma union_sdiff_of_avoid {i : V} {F₀ F' : Finset (Sym2 V)}
    (h' : ∀ e ∈ F', ∀ v, v ∈ e → v ∉ insert i (touched F₀)) : (F₀ ∪ F') \ F₀ = F' := by
  refine union_sdiff_cancel_left (disjoint_left.2 fun e he₀ he => ?_)
  induction e with
  | _ a b =>
    exact h' _ he a (Sym2.mem_mk_left a b)
      (mem_insert_of_mem (mem_touched.2 ⟨_, he₀, Sym2.mem_mk_left a b⟩))

/-- The sets of edges in `S` that are equal to their component of `i`. -/
def comps (E : Finset (Sym2 V)) (S : Finset V) (i : V) : Finset (Finset (Sym2 V)) :=
  (inside E S).powerset.filter fun F => comp i F = F

lemma mem_comps {E : Finset (Sym2 V)} {S : Finset V} {i : V} {F : Finset (Sym2 V)} :
    F ∈ comps E S i ↔ F ⊆ inside E S ∧ comp i F = F := by simp [comps]

lemma empty_mem_comps (E : Finset (Sym2 V)) (S : Finset V) (i : V) : ∅ ∈ comps E S i :=
  mem_comps.2 ⟨empty_subset _, subset_empty.1 (comp_subset _ _)⟩

/-- A sum over all sets of edges in `S`, sorted by the component of `i`. -/
lemma sum_decomp (E : Finset (Sym2 V)) (S : Finset V) (i : V) (g : Finset (Sym2 V) → ℝ) :
    ∑ F ∈ (inside E S).powerset, g F = ∑ F₀ ∈ comps E S i,
      ∑ F' ∈ (inside E (S \ insert i (touched F₀))).powerset, g (F₀ ∪ F') := by
  have avoid : ∀ F₀ F' : Finset (Sym2 V), F' ⊆ inside E (S \ insert i (touched F₀)) →
      ∀ e ∈ F', ∀ v, v ∈ e → v ∉ insert i (touched F₀) := fun F₀ F' h e he v hv =>
    (mem_sdiff.1 ((mem_inside.1 (h he)).2 v hv)).2
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun F _ => ⟨comp i F, F \ comp i F⟩) (fun x _ => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [mem_powerset] at hF
    refine mem_sigma.2 ⟨mem_comps.2 ⟨(comp_subset i F).trans hF, comp_comp i F⟩, ?_⟩
    refine mem_powerset.2 fun e he => ?_
    have heF := mem_inside.1 (hF (mem_sdiff.1 he).1)
    exact mem_inside.2 ⟨heF.1, fun v hv => mem_sdiff.2 ⟨heF.2 v hv, rest_avoids he hv⟩⟩
  · rintro ⟨F₀, F'⟩ hx
    obtain ⟨h₀, h'⟩ := mem_sigma.1 hx
    rw [mem_powerset] at h' ⊢
    refine union_subset (mem_comps.1 h₀).1 fun e he => ?_
    have := mem_inside.1 (h' he)
    exact mem_inside.2 ⟨this.1, fun v hv => (mem_sdiff.1 (this.2 v hv)).1⟩
  · intro F _
    exact union_sdiff_of_subset (comp_subset i F)
  · rintro ⟨F₀, F'⟩ hx
    obtain ⟨h₀, h'⟩ := mem_sigma.1 hx
    have ha := avoid F₀ F' (mem_powerset.1 h')
    have hc : comp i (F₀ ∪ F') = F₀ := comp_union (mem_comps.1 h₀).2 ha
    simp only [hc, union_sdiff_of_avoid ha]
  · intro F _
    simp only [union_sdiff_of_subset (comp_subset i F)]

/-! ### Counting components -/

/-- The edges of `E` at the vertex `v`. -/
def star (E : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) := E.filter fun e => v ∈ e

lemma card_inside_le {E : Finset (Sym2 V)} {Δ : ℕ} (hE : ∀ v, (star E v).card ≤ Δ)
    (S K : Finset V) : (inside E S).card ≤ (inside E (S \ K)).card + Δ * K.card := by
  have hsub : inside E S ⊆ inside E (S \ K) ∪ K.biUnion (star E) := by
    intro e he
    obtain ⟨heE, heS⟩ := mem_inside.1 he
    by_cases h : ∃ v ∈ K, v ∈ e
    · obtain ⟨v, hvK, hv⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨v, hvK, mem_filter.2 ⟨heE, hv⟩⟩)
    · refine mem_union_left _ (mem_inside.2 ⟨heE, fun v hv => mem_sdiff.2 ⟨heS v hv, ?_⟩⟩)
      exact fun hvK => h ⟨v, hvK, hv⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ?_ _
  rw [mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun v _ => hE v

lemma touched_nonempty {F : Finset (Sym2 V)} (hF : F.Nonempty) : 1 ≤ (touched F).card := by
  obtain ⟨e, he⟩ := hF
  induction e with
  | _ a b => exact card_pos.2 ⟨a, mem_touched.2 ⟨_, he, Sym2.mem_mk_left a b⟩⟩

/-- The components of `i` have total weight at most `1`, if every touched vertex costs `4^{-Δ}`. -/
lemma sum_comps_le {E : Finset (Sym2 V)} {Δ : ℕ} (hE : ∀ v, (star E v).card ≤ Δ)
    (S : Finset V) (i : V) :
    ∑ F ∈ (comps E S i).erase ∅, ((1 / 4 : ℝ) ^ Δ) ^ (touched F).card ≤ 1 := by
  have h1 : ∑ F ∈ (inside E S).powerset, (1 / 2 : ℝ) ^ (inside E S).card = 1 := by
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]; norm_num
  rw [sum_decomp E S i] at h1
  refine le_trans ?_ h1.le
  refine (sum_le_sum fun F hF => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun F _ _ => ?_)
  · have hne : 1 ≤ (touched F).card :=
      touched_nonempty (nonempty_iff_ne_empty.2 (ne_of_mem_erase hF))
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast
    set n := (inside E (S \ insert i (touched F))).card
    have hcard : (inside E S).card ≤ n + 2 * (Δ * (touched F).card) := by
      refine (card_inside_le hE S (insert i (touched F))).trans (Nat.add_le_add_left ?_ _)
      calc Δ * (insert i (touched F)).card ≤ Δ * (2 * (touched F).card) :=
            Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (by omega))
        _ = _ := by ring
    calc ((1 / 4 : ℝ) ^ Δ) ^ (touched F).card
        = 2 ^ n * (1 / 2 : ℝ) ^ (n + 2 * (Δ * (touched F).card)) := by
          rw [pow_add, ← mul_assoc, ← mul_pow, pow_mul (1 / 2 : ℝ) 2, ← pow_mul]; norm_num
      _ ≤ 2 ^ n * (1 / 2 : ℝ) ^ (inside E S).card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard)
            (by positivity)
  · exact sum_nonneg fun _ _ => by positivity

/-! ### Ratios of weights -/

omit [Fintype V] in
/-- Removing the vertices of `L` one after another costs at most a factor `2` each. -/
lemma sdiff_le {U : Finset V → ℝ} (T : Finset V) (hpos : ∀ S ⊆ T, 0 ≤ U S)
    (hU : ∀ S ⊆ T, ∀ j ∈ S, U (S.erase j) ≤ 2 * U S) (L : Finset V) :
    U (T \ L) ≤ 2 ^ L.card * U T := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert j L hj ih =>
    have hs : T \ insert j L = (T \ L).erase j := by
      ext v; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    rw [card_insert_of_notMem hj, hs, pow_succ']
    have h0 := hpos (T \ L) sdiff_subset
    by_cases hjT : j ∈ T \ L
    · linarith [hU _ sdiff_subset j hjT]
    · rw [erase_eq_of_notMem hjT]; linarith

/-- The inductive step for the ratios. -/
lemma ratio_step {E : Finset (Sym2 V)} {Δ : ℕ} (hE : ∀ v, (star E v).card ≤ Δ)
    {U : Finset V → ℝ} {u : Finset (Sym2 V) → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hq' : 2 * q ≤ (1 / 4) ^ Δ / 2) (hu0 : u ∅ = 1)
    (hu : ∀ F ⊆ E, |u F| ≤ q ^ (touched F).card) {S : Finset V} {i : V}
    (hdec : U S = ∑ F ∈ comps E S i, u F * U (S \ insert i (touched F)))
    (hpos : ∀ T ⊆ S.erase i, 0 ≤ U T)
    (hU : ∀ T ⊆ S.erase i, ∀ j ∈ T, U (T.erase j) ≤ 2 * U T) :
    |U S - U (S.erase i)| ≤ 1 / 2 * U (S.erase i) := by
  have h0 := hpos _ subset_rfl
  have hsd : ∀ F : Finset (Sym2 V), S \ insert i (touched F) = S.erase i \ touched F := by
    intro F; ext v; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
  rw [← add_sum_erase _ _ (empty_mem_comps E S i), hu0, hsd, touched_empty, sdiff_empty,
    one_mul] at hdec
  rw [hdec, add_sub_cancel_left]
  calc |∑ F ∈ (comps E S i).erase ∅, u F * U (S \ insert i (touched F))|
      ≤ ∑ F ∈ (comps E S i).erase ∅, |u F * U (S \ insert i (touched F))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ (comps E S i).erase ∅,
        ((1 / 4 : ℝ) ^ Δ) ^ (touched F).card * (1 / 2 * U (S.erase i)) := by
        refine sum_le_sum fun F hF => ?_
        have hne : 1 ≤ (touched F).card :=
          touched_nonempty (nonempty_iff_ne_empty.2 (ne_of_mem_erase hF))
        have hFE : F ⊆ E := (subset_inside.1 (mem_comps.1 (mem_of_mem_erase hF)).1).1
        rw [abs_mul, hsd, abs_of_nonneg (hpos _ sdiff_subset)]
        have h1 := sdiff_le (S.erase i) hpos hU (touched F)
        calc |u F| * U (S.erase i \ touched F)
            ≤ q ^ (touched F).card * (2 ^ (touched F).card * U (S.erase i)) :=
              mul_le_mul (hu F hFE) h1 (hpos _ sdiff_subset) (by positivity)
          _ = (2 * q) ^ (touched F).card * U (S.erase i) := by rw [mul_pow]; ring
          _ ≤ ((1 / 4) ^ Δ / 2) ^ (touched F).card * U (S.erase i) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq' _) h0
          _ = ((1 / 4 : ℝ) ^ Δ) ^ (touched F).card *
                ((1 / 2) ^ (touched F).card * U (S.erase i)) := by
              rw [div_eq_mul_one_div, mul_pow]; ring
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h0) (by positivity)
              calc (1 / 2 : ℝ) ^ (touched F).card ≤ (1 / 2) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hne
                _ = 1 / 2 := pow_one _
    _ = (∑ F ∈ (comps E S i).erase ∅, ((1 / 4 : ℝ) ^ Δ) ^ (touched F).card) *
          (1 / 2 * U (S.erase i)) := by rw [sum_mul]
    _ ≤ 1 * (1 / 2 * U (S.erase i)) :=
        mul_le_mul_of_nonneg_right (sum_comps_le hE S i) (by positivity)
    _ = _ := one_mul _

/-- All ratios `U_S / U_{S∖{i}}` lie between `1/2` and `3/2`, and all weights are positive. -/
lemma ratio_bounds {E : Finset (Sym2 V)} {Δ : ℕ} (hE : ∀ v, (star E v).card ≤ Δ)
    {U : Finset V → ℝ} {u : Finset (Sym2 V) → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hq' : 2 * q ≤ (1 / 4) ^ Δ / 2) (hu0 : u ∅ = 1)
    (hu : ∀ F ⊆ E, |u F| ≤ q ^ (touched F).card) (hU0 : U ∅ = 1)
    (hdec : ∀ S, ∀ i ∈ S, U S = ∑ F ∈ comps E S i, u F * U (S \ insert i (touched F)))
    (S : Finset V) :
    0 < U S ∧ ∀ i ∈ S, 1 / 2 * U (S.erase i) ≤ U S ∧ U S ≤ 3 / 2 * U (S.erase i) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    have key : ∀ i ∈ S, 1 / 2 * U (S.erase i) ≤ U S ∧ U S ≤ 3 / 2 * U (S.erase i) := by
      intro i hi
      have hlt : ∀ T ⊆ S.erase i, T ⊂ S := fun T hT => hT.trans_ssubset (erase_ssubset hi)
      have := abs_le.1 (ratio_step hE hq hq' hu0 hu (hdec S i hi)
        (fun T hT => (ih T (hlt T hT)).1.le)
        (fun T hT j hj => by linarith [((ih T (hlt T hT)).2 j hj).1]))
      constructor <;> linarith [this.1, this.2]
    refine ⟨?_, key⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [hU0]; norm_num
    · linarith [(key i hi).1, (ih _ (erase_ssubset hi)).1]

/-! ### The probability of containing a given set -/

/-- Adding one vertex to the given set costs a factor `3q`. -/
lemma sum_insert_le {U : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hpos : ∀ S, 0 < U S) (hU : ∀ S, ∀ i ∈ S, U S ≤ 3 / 2 * U (S.erase i))
    {a : V} {A : Finset V} (ha : a ∉ A) :
    ∑ S : Finset V with insert a A ⊆ S,
        q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * U S ≤
      3 * q * ∑ S : Finset V with A ⊆ S,
        q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * U S := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hterm : ∀ S : Finset V, 0 ≤ q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * U S :=
    fun S => mul_nonneg (by positivity) (hpos S).le
  have haS : ∀ S ∈ univ.filter (fun S : Finset V => insert a A ⊆ S), a ∈ S := fun S hS =>
    (mem_filter.1 hS).2 (mem_insert_self _ _)
  calc _ ≤ ∑ S : Finset V with insert a A ⊆ S, 3 * q * (q ^ (S.erase a).card *
          (1 - q) ^ (Fintype.card V - (S.erase a).card) * U (S.erase a)) := by
        refine sum_le_sum fun S hS => ?_
        have hmem := haS S hS
        have hc := card_erase_add_one hmem
        have hle := card_le_univ S
        have e2 : Fintype.card V - (S.erase a).card = Fintype.card V - S.card + 1 := by omega
        rw [e2, ← hc, pow_succ, pow_succ, hc]
        set m := Fintype.card V - S.card
        have hw : 0 ≤ q ^ (S.erase a).card * (1 - q) ^ m := by positivity
        have h3 : U S ≤ 3 * (1 - q) * U (S.erase a) := by
          nlinarith [hU S a hmem, hpos (S.erase a)]
        calc q ^ (S.erase a).card * q * (1 - q) ^ m * U S
            = q * (q ^ (S.erase a).card * (1 - q) ^ m) * U S := by ring
          _ ≤ q * (q ^ (S.erase a).card * (1 - q) ^ m) * (3 * (1 - q) * U (S.erase a)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = _ := by ring
    _ = ∑ T ∈ (univ.filter (fun S : Finset V => insert a A ⊆ S)).image (fun S => S.erase a),
          3 * q * (q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) * U T) := by
        rw [sum_image]
        intro S hS T hT hST
        rw [← insert_erase (haS S hS), ← insert_erase (haS T hT)]
        exact congrArg _ hST
    _ ≤ ∑ T : Finset V with A ⊆ T,
          3 * q * (q ^ T.card * (1 - q) ^ (Fintype.card V - T.card) * U T) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun T _ _ =>
          mul_nonneg (by positivity) (hterm T)
        intro T hT
        obtain ⟨S, hS, rfl⟩ := mem_image.1 hT
        refine mem_filter.2 ⟨mem_univ _, fun v hv => mem_erase.2 ⟨?_, ?_⟩⟩
        · exact fun h => ha (h ▸ hv)
        · exact (mem_filter.1 hS).2 (mem_insert_of_mem hv)
    _ = _ := by rw [mul_sum]

/-- A given set `A` is contained in `S` with weight at most `(3q)^{|A|}`. -/
lemma sum_superset_le {U : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hpos : ∀ S, 0 < U S) (hU : ∀ S, ∀ i ∈ S, U S ≤ 3 / 2 * U (S.erase i)) (A : Finset V) :
    ∑ S : Finset V with A ⊆ S, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * U S ≤
      (3 * q) ^ A.card *
        ∑ S : Finset V, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * U S := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact (sum_insert_le hq hq' hpos hU ha).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

/-- The law of a random set that takes every vertex with probability `q`. -/
lemma sum_superset_eq (q : ℝ) (T : Finset V) :
    ∑ S : Finset V with T ⊆ S, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) =
      q ^ T.card := by
  have h := sum_pow_mul_eq_add_pow q (1 - q) (Tᶜ)
  rw [add_sub_cancel, one_pow] at h
  refine Eq.trans ?_ ((congrArg (fun x => q ^ T.card * x) h).trans (mul_one _))
  rw [mul_sum]
  refine sum_bij' (fun S _ => S \ T) (fun R _ => T ∪ R) ?_ ?_ ?_ ?_ ?_
  · intro S _
    exact mem_powerset.2 fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
  · intro R _
    exact mem_filter.2 ⟨mem_univ _, subset_union_left⟩
  · intro S hS
    exact union_sdiff_of_subset (mem_filter.1 hS).2
  · intro R hR
    refine union_sdiff_cancel_left (disjoint_left.2 fun v hv hvR => ?_)
    exact mem_compl.1 (mem_powerset.1 hR hvR) hv
  · intro S hS
    have hTS := (mem_filter.1 hS).2
    have h1 := card_sdiff_add_card_eq_card hTS
    have h2 := card_le_univ S
    have h3 := card_compl T
    have e1 : T.card + (S \ T).card = S.card := by omega
    have e2 : (Tᶜ).card - (S \ T).card = Fintype.card V - S.card := by omega
    rw [← mul_assoc, ← pow_add, e1, e2]

/-! ### Means of products of the edge factors -/

/-- Functions of disjoint sets of variables are independent. -/
lemma integral_mul_of_dependsOn (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    {A B : Finset V} (hAB : Disjoint A B) {f g : (∀ v, Ω v) → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfA : DependsOn f (A : Set V)) (hgB : DependsOn g (B : Set V)) :
    ∫ ω, f ω * g ω ∂Measure.pi P =
      (∫ ω, f ω ∂Measure.pi P) * ∫ ω, g ω ∂Measure.pi P := by
  have hne : ∀ v, Nonempty (Ω v) := fun v => (P v).nonempty_of_neZero
  let ext (C : Finset V) (x : ∀ v : C, Ω v) : ∀ v, Ω v :=
    fun v => if h : v ∈ C then x ⟨v, h⟩ else Classical.choice (hne v)
  have hext : ∀ C, Measurable (ext C) := by
    intro C
    refine measurable_pi_iff.2 fun v => ?_
    by_cases h : v ∈ C
    · simpa [ext, h] using measurable_pi_apply (⟨v, h⟩ : C)
    · simp [ext, h]
  have hind := ProbabilityTheory.iIndepFun_pi (μ := P) (X := fun v (x : Ω v) => x)
    fun v => aemeasurable_id
  have h2 := hind.indepFun_finset A B hAB fun v => measurable_pi_apply v
  have h3 := h2.comp (hf.comp (hext A)) (hg.comp (hext B))
  have ef : f = (f ∘ ext A) ∘ fun ω (v : A) => ω v :=
    funext fun ω => hfA fun v hv => by simp [ext, mem_coe.1 hv]
  have eg : g = (g ∘ ext B) ∘ fun ω (v : B) => ω v :=
    funext fun ω => hgB fun v hv => by simp [ext, mem_coe.1 hv]
  rw [← ef, ← eg] at h3
  exact h3.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

section Means

variable {d : Sym2 V → (∀ v, Ω v) → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma measurable_prod_edges (hm : ∀ e, Measurable (d e)) (F : Finset (Sym2 V)) :
    Measurable fun ω => ∏ e ∈ F, d e ω :=
  Finset.measurable_fun_prod _ fun e _ => hm e

omit [Fintype V] [DecidableEq V] [∀ v, MeasurableSpace (Ω v)] in
lemma prod_edges_mem (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) (F : Finset (Sym2 V))
    (ω : ∀ v, Ω v) : 0 ≤ ∏ e ∈ F, d e ω ∧ ∏ e ∈ F, d e ω ≤ 1 :=
  ⟨prod_nonneg fun e _ => (h01 e ω).1,
    prod_le_one₀ (fun e _ => (h01 e ω).1) fun e _ => (h01 e ω).2⟩

omit [DecidableEq V] in
lemma integrable_prod_edges (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (hm : ∀ e, Measurable (d e)) (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) (F : Finset (Sym2 V)) :
    Integrable (fun ω => ∏ e ∈ F, d e ω) (Measure.pi P) := by
  refine Integrable.of_bound (measurable_prod_edges hm F).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (prod_edges_mem h01 F ω).1]
  exact (prod_edges_mem h01 F ω).2

omit [∀ v, MeasurableSpace (Ω v)] in
lemma dependsOn_prod_edges (hdep : ∀ e, DependsOn (d e) {v | v ∈ e}) (F : Finset (Sym2 V)) :
    DependsOn (fun ω => ∏ e ∈ F, d e ω) (touched F : Set V) := fun _ _ hxy =>
  prod_congr rfl fun e he => hdep e fun v hv => hxy v (mem_coe.2 (mem_touched.2 ⟨e, he, hv⟩))

lemma disjoint_of_touched {F F' : Finset (Sym2 V)} (h : Disjoint (touched F) (touched F')) :
    Disjoint F F' := by
  refine disjoint_left.2 fun e he he' => ?_
  induction e with
  | _ a b =>
    exact disjoint_left.1 h (mem_touched.2 ⟨_, he, Sym2.mem_mk_left a b⟩)
      (mem_touched.2 ⟨_, he', Sym2.mem_mk_left a b⟩)

lemma mean_union (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (hm : ∀ e, Measurable (d e)) (hdep : ∀ e, DependsOn (d e) {v | v ∈ e})
    {F F' : Finset (Sym2 V)} (h : Disjoint (touched F) (touched F')) :
    ∫ ω, ∏ e ∈ F ∪ F', d e ω ∂Measure.pi P =
      (∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P) * ∫ ω, ∏ e ∈ F', d e ω ∂Measure.pi P := by
  rw [← integral_mul_of_dependsOn P h (measurable_prod_edges hm F) (measurable_prod_edges hm F')
    (dependsOn_prod_edges hdep F) (dependsOn_prod_edges hdep F')]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    prod_union (disjoint_of_touched h))

lemma mean_mono (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (hm : ∀ e, Measurable (d e)) (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1)
    {F F' : Finset (Sym2 V)} (h : F' ⊆ F) :
    ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P ≤ ∫ ω, ∏ e ∈ F', d e ω ∂Measure.pi P := by
  refine integral_mono (integrable_prod_edges P hm h01 F) (integrable_prod_edges P hm h01 F')
    fun ω => ?_
  change ∏ e ∈ F, d e ω ≤ ∏ e ∈ F', d e ω
  rw [← prod_sdiff h]
  exact mul_le_of_le_one_left (prod_edges_mem h01 F' ω).1 (prod_edges_mem h01 (F \ F') ω).2

/-- The vertices touched by the edges at `a` are `a` and its neighbours. -/
lemma mem_insert_neighbor {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} {a v : V}
    (he : e ∈ G.edgeFinset) (ha : a ∈ e) (hv : v ∈ e) : v ∈ insert a (G.neighborFinset a) := by
  by_cases h : a = v
  · exact h ▸ mem_insert_self _ _
  · have : e = s(a, v) := (Sym2.mem_and_mem_iff h).1 ⟨ha, hv⟩
    rw [this, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact mem_insert_of_mem ((G.mem_neighborFinset a v).2 he)

/-- The mean of a product over `F` is small in the number of touched vertices. The edges are
removed greedily: one edge `s(a, b)` and all edges that share an end with it. -/
lemma mean_le (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ : ℕ} (hG : ∀ v, G.degree v ≤ Δ) (hm : ∀ e, Measurable (d e))
    (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) (hdep : ∀ e, DependsOn (d e) {v | v ∈ e})
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hd : ∀ e ∈ G.edgeFinset, ∫ ω, d e ω ∂Measure.pi P ≤ q ^ (4 + 4 * Δ))
    (F : Finset (Sym2 V)) (hF : F ⊆ G.edgeFinset) :
    ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P ≤ q ^ (2 * (touched F).card) := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  rcases F.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp [touched_empty]
  induction e with
  | _ a b =>
  set F' := F.filter fun e' => a ∉ e' ∧ b ∉ e' with hF'
  have hsub : F' ⊆ F := filter_subset _ _
  have hss : F' ⊂ F := (ssubset_iff_of_subset hsub).2 ⟨_, he, fun h =>
    (mem_filter.1 h).2.1 (Sym2.mem_mk_left a b)⟩
  have hdisj : Disjoint (touched {s(a, b)}) (touched F') := by
    refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨e₁, he₁, hve₁⟩ := mem_touched.1 hv
    obtain ⟨e₂, he₂, hve₂⟩ := mem_touched.1 hv'
    rw [mem_singleton] at he₁
    subst he₁
    rcases Sym2.mem_iff.1 hve₁ with rfl | rfl
    · exact (mem_filter.1 he₂).2.1 hve₂
    · exact (mem_filter.1 he₂).2.2 hve₂
  have hcard : (touched F).card ≤ (touched F').card + 2 * (Δ + 1) := by
    have hcov : touched F ⊆ touched F' ∪
        (insert a (G.neighborFinset a) ∪ insert b (G.neighborFinset b)) := by
      intro v hv
      obtain ⟨e', he', hve'⟩ := mem_touched.1 hv
      by_cases h1 : a ∈ e'
      · exact mem_union_right _ (mem_union_left _ (mem_insert_neighbor (hF he') h1 hve'))
      by_cases h2 : b ∈ e'
      · exact mem_union_right _ (mem_union_right _ (mem_insert_neighbor (hF he') h2 hve'))
      exact mem_union_left _ (mem_touched.2 ⟨e', mem_filter.2 ⟨he', h1, h2⟩, hve'⟩)
    have hN : ∀ c, (insert c (G.neighborFinset c)).card ≤ Δ + 1 := fun c =>
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((G.card_neighborFinset_eq_degree c).le.trans (hG c)) 1)
    have := card_le_card hcov
    have := card_union_le (touched F')
      (insert a (G.neighborFinset a) ∪ insert b (G.neighborFinset b))
    have := card_union_le (insert a (G.neighborFinset a)) (insert b (G.neighborFinset b))
    have := hN a
    have := hN b
    omega
  have hone : ∫ ω, ∏ e ∈ {s(a, b)}, d e ω ∂Measure.pi P ≤ q ^ (4 + 4 * Δ) := by
    simpa using hd _ (hF he)
  calc ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P
      ≤ ∫ ω, ∏ e ∈ {s(a, b)} ∪ F', d e ω ∂Measure.pi P :=
        mean_mono P hm h01 (union_subset (singleton_subset_iff.2 he) hsub)
    _ = _ := mean_union P hm hdep hdisj
    _ ≤ q ^ (4 + 4 * Δ) * q ^ (2 * (touched F').card) :=
        mul_le_mul hone (ih F' hss (hsub.trans hF))
          (integral_nonneg fun ω => (prod_edges_mem h01 F' ω).1) (by positivity)
    _ = q ^ (4 + 4 * Δ + 2 * (touched F').card) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_of_le_one hq hq1 (by omega)

/-- The term of one set of edges in the weights. -/
def term (P : ∀ v, Measure (Ω v)) (d : Sym2 V → (∀ v, Ω v) → ℝ) (q : ℝ)
    (F : Finset (Sym2 V)) : ℝ :=
  (-1) ^ F.card * (q ^ (touched F).card)⁻¹ * ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P

lemma term_empty (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)] (q : ℝ) :
    term P d q ∅ = 1 := by
  simp [term, touched_empty]

lemma term_union (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (hm : ∀ e, Measurable (d e)) (hdep : ∀ e, DependsOn (d e) {v | v ∈ e}) (q : ℝ)
    {F F' : Finset (Sym2 V)} (h : Disjoint (touched F) (touched F')) :
    term P d q (F ∪ F') = term P d q F * term P d q F' := by
  rw [term, term, term, mean_union P hm hdep h, touched_union, card_union_of_disjoint h,
    card_union_of_disjoint (disjoint_of_touched h), pow_add, pow_add, mul_inv]
  ring

lemma abs_term_le (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) {q : ℝ} (hq : 0 < q) {F : Finset (Sym2 V)}
    (h : ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P ≤ q ^ (2 * (touched F).card)) :
    |term P d q F| ≤ q ^ (touched F).card := by
  have h0 : 0 ≤ ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi P :=
    integral_nonneg fun ω => (prod_edges_mem h01 F ω).1
  have hpos : 0 < q ^ (touched F).card := by positivity
  rw [term, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (inv_pos.2 hpos), abs_of_nonneg h0, inv_mul_le_iff₀ hpos, ← pow_add, ← two_mul]
  exact h

lemma expansionWeight_eq (P : ∀ v, Measure (Ω v)) (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (S : Finset V) :
    expansionWeight P G d q S = ∑ F ∈ (inside G.edgeFinset S).powerset, term P d q F := by
  rw [← inside_powerset]; rfl

lemma expansionWeight_decomp (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : ∀ e, Measurable (d e))
    (hdep : ∀ e, DependsOn (d e) {v | v ∈ e}) (q : ℝ) (S : Finset V) (i : V) :
    expansionWeight P G d q S = ∑ F ∈ comps G.edgeFinset S i,
      term P d q F * expansionWeight P G d q (S \ insert i (touched F)) := by
  rw [expansionWeight_eq, sum_decomp _ S i]
  refine sum_congr rfl fun F _ => ?_
  rw [expansionWeight_eq, mul_sum]
  refine sum_congr rfl fun F' hF' => term_union P hm hdep q (disjoint_left.2 fun v hv hv' => ?_)
  have := (subset_inside.1 (mem_powerset.1 hF')).2 hv'
  exact (mem_sdiff.1 this).2 (mem_insert_of_mem hv)

/-- The expansion is exact. -/
lemma expansion_identity (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hm : ∀ e, Measurable (d e))
    (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) {q : ℝ} (hq : 0 < q) :
    ∫ ω, ∏ e ∈ G.edgeFinset, (1 - d e ω) ∂Measure.pi P =
      ∑ S : Finset V, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) *
        expansionWeight P G d q S := by
  have h1 : ∀ ω : ∀ v, Ω v, ∏ e ∈ G.edgeFinset, (1 - d e ω) =
      ∑ F ∈ G.edgeFinset.powerset, (-1) ^ F.card * ∏ e ∈ F, d e ω := by
    intro ω
    simp only [sub_eq_add_neg]
    rw [prod_one_add]
    exact sum_congr rfl fun F _ => prod_neg _
  simp only [h1]
  rw [integral_finsetSum _ fun F _ => (integrable_prod_edges P hm h01 F).const_mul _]
  have h2 : ∀ S : Finset V, q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) *
      expansionWeight P G d q S = ∑ F ∈ G.edgeFinset.powerset, if touched F ⊆ S then
        q ^ S.card * (1 - q) ^ (Fintype.card V - S.card) * term P d q F else 0 := by
    intro S
    rw [expansionWeight, mul_sum, sum_filter]; rfl
  simp only [h2]
  rw [sum_comm]
  refine sum_congr rfl fun F _ => ?_
  rw [← sum_filter, ← sum_mul, sum_superset_eq, integral_const_mul, term]
  have : q ^ (touched F).card ≠ 0 := by positivity
  field_simp

end Means

end Expansion

/-- **The positive expansion.** For every bound `Δ` on the degrees there is `η₀ > 0` such that for
means `E d_e ≤ η ≤ η₀` and `q = η^{1/(4+4Δ)}` the weights are positive, the expansion is exact, and
a given set of `k` vertices is contained in `S` with probability at most `(3q)^k`. -/
theorem exists_positive_expansion (Δ : ℕ) : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < 1 ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] {Ω : V → Type} [∀ v, MeasurableSpace (Ω v)]
      (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : Sym2 V → (∀ v, Ω v) → ℝ) (η : ℝ),
      (∀ v, G.degree v ≤ Δ) → (∀ e, Measurable (d e)) → (∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) →
      (∀ e, DependsOn (d e) {v | v ∈ e}) → 0 < η → η ≤ η₀ →
      (∀ e ∈ G.edgeFinset, ∫ ω, d e ω ∂Measure.pi P ≤ η) →
        (∀ S, 0 < expansionWeight P G d (η ^ (1 / (4 + 4 * (Δ : ℝ)))) S) ∧
        (∫ ω, ∏ e ∈ G.edgeFinset, (1 - d e ω) ∂Measure.pi P =
          ∑ S : Finset V, (η ^ (1 / (4 + 4 * (Δ : ℝ)))) ^ S.card *
            (1 - η ^ (1 / (4 + 4 * (Δ : ℝ)))) ^ (Fintype.card V - S.card) *
              expansionWeight P G d (η ^ (1 / (4 + 4 * (Δ : ℝ)))) S) ∧
        ∀ A : Finset V, ∑ S : Finset V with A ⊆ S, (η ^ (1 / (4 + 4 * (Δ : ℝ)))) ^ S.card *
            (1 - η ^ (1 / (4 + 4 * (Δ : ℝ)))) ^ (Fintype.card V - S.card) *
              expansionWeight P G d (η ^ (1 / (4 + 4 * (Δ : ℝ)))) S ≤
          (3 * η ^ (1 / (4 + 4 * (Δ : ℝ)))) ^ A.card *
            ∫ ω, ∏ e ∈ G.edgeFinset, (1 - d e ω) ∂Measure.pi P := by
  have hn : (4 + 4 * Δ : ℕ) ≠ 0 := by omega
  have hexp : (1 / (4 + 4 * (Δ : ℝ))) = ((4 + 4 * Δ : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  have hr : (0 : ℝ) < (1 / 4) ^ (Δ + 1) := by positivity
  have hr1 : (1 / 4 : ℝ) ^ (Δ + 1) ≤ 1 / 4 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      (Nat.le_add_left 1 Δ)
  refine ⟨((1 / 4 : ℝ) ^ (Δ + 1)) ^ (4 + 4 * Δ), by positivity,
    pow_lt_one₀ hr.le (by linarith) hn, ?_⟩
  intro V _ _ Ω _ P _ G _ d η hG hm h01 hdep hη hη₀ hd
  rw [hexp]
  set q : ℝ := η ^ ((4 + 4 * Δ : ℕ) : ℝ)⁻¹ with hqdef
  have hq : 0 < q := Real.rpow_pos_of_pos hη _
  have hqη : q ^ (4 + 4 * Δ) = η := Real.rpow_inv_natCast_pow hη.le hn
  have hqr : q ≤ (1 / 4) ^ (Δ + 1) := by
    have := Real.rpow_le_rpow hη.le hη₀ (by positivity : (0 : ℝ) ≤ ((4 + 4 * Δ : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast hr.le hn] at this
  have hq2 : 2 * q ≤ (1 / 4) ^ Δ / 2 := by rw [pow_succ] at hqr; linarith
  have hstar : ∀ v, (Expansion.star G.edgeFinset v).card ≤ Δ := by
    intro v
    have h : Expansion.star G.edgeFinset v = G.incidenceFinset v := by
      rw [SimpleGraph.incidenceFinset_eq_filter]; rfl
    rw [h, SimpleGraph.card_incidenceFinset_eq_degree]
    exact hG v
  have hmean := Expansion.mean_le P hG hm h01 hdep hq.le (by linarith) (by rwa [hqη])
  have hbounds := Expansion.ratio_bounds hstar hq.le hq2 (Expansion.term_empty (d := d) P q)
    (fun F hF => Expansion.abs_term_le P h01 hq (hmean F hF))
    (by rw [Expansion.expansionWeight_eq]
        have : Expansion.inside G.edgeFinset (∅ : Finset V) = ∅ := by
          refine eq_empty_of_forall_notMem fun e he => ?_
          induction e with
          | _ a b => exact absurd ((Expansion.mem_inside.1 he).2 a (Sym2.mem_mk_left a b))
                      (notMem_empty a)
        rw [this, powerset_empty, sum_singleton, Expansion.term_empty])
    (fun S i _ => Expansion.expansionWeight_decomp P G hm hdep q S i)
  have hid := Expansion.expansion_identity P G hm h01 hq
  refine ⟨fun S => (hbounds S).1, hid, fun A => ?_⟩
  rw [hid]
  exact Expansion.sum_superset_le hq.le (by linarith) (fun S => (hbounds S).1)
    (fun S i hi => ((hbounds S).2 i hi).2) A

end BoseGas2D.Gas
