-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmExpansionLaw
public import BoseGas2D.Gas.Expansion
import BoseGas2D.Gas.ArmExpansionTools

/-!
# The weights of the expansion for arms

Two arms are joined if their starts are close. The weight of a set `S` of arms is the weight of the
positive expansion for the laws of the single arms. It is computed from data in which the end points
of all arms outside `S` are replaced by `0`. So it depends on the end points of the arms in `S` only.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ArmExpansion

variable {n j : ℕ}

/-! ### The graph -/

/-- Two different points are joined if their distance on the torus is at most `R`. -/
def nearGraph (L R : ℝ) {V : Type*} (a : V → Plane) : SimpleGraph V :=
  SimpleGraph.fromRel fun u u' => torusNorm L (a u - a u') ≤ R

theorem nearGraph_adj {L R : ℝ} {V : Type*} {a : V → Plane} {u u' : V} :
    (nearGraph L R a).Adj u u' ↔ u ≠ u' ∧ torusNorm L (a u - a u') ≤ R := by
  rw [nearGraph, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ?_
  rw [← torusNorm_neg L (a u' - a u), neg_sub, or_self]

theorem card_filter_near_le {G : Finset (Fin n)} {p : Fin n → Prop} [DecidablePred p]
    {Γ : SimpleGraph G} [DecidableRel Γ.Adj] {x : G} (h : ∀ y, Γ.Adj x y → p y) :
    Γ.degree x ≤ (G.filter p).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_map (Function.Embedding.subtype fun i => i ∈ G)]
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hi
  exact Finset.mem_filter.2 ⟨y.2, h y ((SimpleGraph.mem_neighborFinset _ _ _).1 hy)⟩

/-- A bound for the number of near starts or of near ends bounds the degrees of the graph. -/
theorem degree_le {L s : ℝ} (hs : 0 < s) {G : Finset (Fin n)} {a z : Fin n → Plane} {K : ℕ}
    (hz : ∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s)
    [∀ i, DecidablePred fun i' => torusNorm L (a i - a i') ≤ 50 * s]
    [∀ i, DecidablePred fun i' => torusNorm L (z i - z i') ≤ 50 * s]
    (hK : (∀ i ∈ G, (G.filter fun i' => torusNorm L (a i - a i') ≤ 50 * s).card ≤ K) ∨
      ∀ i ∈ G, (G.filter fun i' => torusNorm L (z i - z i') ≤ 50 * s).card ≤ K)
    [DecidableRel (nearGraph L (21 * s) fun i : G => a i).Adj] (x : G) :
    (nearGraph L (21 * s) fun i : G => a i).degree x ≤ K := by
  rcases hK with hK | hK
  · refine (card_filter_near_le fun y hy => ?_).trans (hK x x.2)
    exact (nearGraph_adj.1 hy).2.trans (by linarith)
  · refine (card_filter_near_le fun y hy => ?_).trans (hK x x.2)
    have h1 := (nearGraph_adj.1 hy).2
    have h2 := torusNorm_add_le L (a x - a y) ((z x - a x) - (z y - a y))
    have h3 : (a x - a y) + ((z x - a x) - (z y - a y)) = z x - z y := by abel
    have h4 := norm_sub_le (z x - a x) (z y - a y)
    have h5 := hz x x.2
    have h6 := hz y y.2
    rw [h3] at h2
    linarith

/-! ### The defects of the edges -/

section Defects

variable {V : Type*}

/-- The interaction energy of the two arms of an edge. -/
def edgeEnergy (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (w : V → Fin (j + 1) → Plane) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u u' => legEnergy v L h m (w u) (w u'), fun _ _ => legEnergy_comm v L h m _ _⟩

/-- The defect `1 - exp(-E)` of an edge. -/
def edgeDefect (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (e : Sym2 V) (w : V → Fin (j + 1) → Plane) : ℝ :=
  1 - Real.exp (-edgeEnergy v L h m w e)

theorem edgeEnergy_mk (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (w : V → Fin (j + 1) → Plane) (x y : V) :
    edgeEnergy v L h m w s(x, y) = legEnergy v L h m (w x) (w y) := rfl

theorem edgeEnergy_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (w : V → Fin (j + 1) → Plane) (e : Sym2 V) : 0 ≤ edgeEnergy v L h m w e := by
  induction e with
  | _ x y => exact legEnergy_nonneg v L hh m _ _

theorem measurable_edgeDefect {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (e : Sym2 V) :
    Measurable (edgeDefect (j := j) v L h m e) := by
  induction e with
  | _ x y =>
    have h1 : Measurable fun w : V → Fin (j + 1) → Plane => legEnergy v L h m (w x) (w y) :=
      measurable_interaction hv L h m (measurable_pi_apply x) (measurable_pi_apply y)
    exact measurable_const.sub (Real.measurable_exp.comp h1.neg)

theorem edgeDefect_mem (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) (e : Sym2 V)
    (w : V → Fin (j + 1) → Plane) : 0 ≤ edgeDefect v L h m e w ∧ edgeDefect v L h m e w ≤ 1 := by
  have h1 : Real.exp (-edgeEnergy v L h m w e) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (edgeEnergy_nonneg v L hh m w e))
  have h2 := Real.exp_pos (-edgeEnergy v L h m w e)
  unfold edgeDefect
  constructor <;> linarith

theorem dependsOn_edgeDefect (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (e : Sym2 V) :
    DependsOn (edgeDefect (j := j) v L h m e) {u | u ∈ e} := by
  induction e with
  | _ x y =>
    intro w w' hw
    have h1 : w x = w' x := hw x (Sym2.mem_mk_left x y)
    have h2 : w y = w' y := hw y (Sym2.mem_mk_right x y)
    rw [edgeDefect, edgeDefect, edgeEnergy_mk, edgeEnergy_mk, h1, h2]

end Defects

/-! ### The weights -/

/-- The points `a i`, `i ∈ S`, and zero for the other indices. -/
def keep (S : Finset (Fin n)) (a : Fin n → Plane) (i : Fin n) : Plane := if i ∈ S then a i else 0

theorem keep_of_mem {S : Finset (Fin n)} (a : Fin n → Plane) {i : Fin n} (hi : i ∈ S) :
    keep S a i = a i := ite_eq_left hi

theorem keep_congr {S : Finset (Fin n)} {a a' : Fin n → Plane} (h : ∀ i ∈ S, a i = a' i) :
    keep S a = keep S a' := by
  funext i
  unfold keep
  split_ifs with hi
  · exact h i hi
  · rfl

theorem measurable_keep (S : Finset (Fin n)) (i : Fin n) :
    Measurable fun a : Fin n → Plane => keep S a i := by
  unfold keep
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

open Classical in
/-- The weight of a set of arms of the legs in `G` for given laws and a given graph. -/
def rawWeight (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s q : ℝ) (G : Finset (Fin n)) (S' : Finset G)
    (c : Fin n → Fin (j + 1) → Plane) (a z : Fin n → Plane) : ℝ :=
  q ^ S'.card * (1 - q) ^ (Fintype.card G - S'.card) *
    expansionWeight (fun i : G => armLaw v L h m s Gᶜ c (a i) (z i))
      (nearGraph L (21 * s) fun i : G => a i) (edgeDefect v L h m) q S'

/-- The weight of the set `S` of arms, computed from the end points of the arms in `S`. -/
def armWeight (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s q : ℝ) (G S : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (a z : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (rawWeight v L h m s q G (S.subtype (· ∈ G)) c (keep S a) (keep S z))

theorem armWeight_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s q : ℝ)
    (G S : Finset (Fin n)) (c : Fin n → Fin (j + 1) → Plane) (a z : Fin n → Plane) :
    armWeight v L h m s q G S c a z =
      ENNReal.ofReal (rawWeight v L h m s q G (S.subtype (· ∈ G)) c a z) := by
  classical
  unfold armWeight rawWeight
  rw [expansionWeight_congr
    (P := fun i : G => armLaw v L h m s Gᶜ c (keep S a i) (keep S z i))
    (P' := fun i : G => armLaw v L h m s Gᶜ c (a i) (z i))
    (G := nearGraph L (21 * s) fun i : G => keep S a i) (G' := nearGraph L (21 * s) fun i : G => a i)
    (measurable_edgeDefect hv L h m) (dependsOn_edgeDefect v L h m) q]
  · intro i hi
    have hi' := Finset.mem_subtype.1 hi
    simp only [keep_of_mem _ hi']
  · intro i hi i' hi'
    rw [nearGraph_adj, nearGraph_adj]
    simp only [keep_of_mem _ (Finset.mem_subtype.1 hi), keep_of_mem _ (Finset.mem_subtype.1 hi')]

theorem armWeight_congr (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s q : ℝ) (G S : Finset (Fin n))
    {c c' : Fin n → Fin (j + 1) → Plane} {a a' z z' : Fin n → Plane} (hc : ∀ i ∉ G, c i = c' i)
    (haz : ∀ i ∈ S, a i = a' i ∧ z i = z' i) :
    armWeight v L h m s q G S c a z = armWeight v L h m s q G S c' a' z' := by
  unfold armWeight rawWeight
  rw [keep_congr fun i hi => (haz i hi).1, keep_congr fun i hi => (haz i hi).2]
  have h1 : (fun i : G => armLaw v L h m s Gᶜ c (keep S a' i) (keep S z' i)) =
      fun i : G => armLaw v L h m s Gᶜ c' (keep S a' i) (keep S z' i) := by
    funext i
    exact armLaw_congr (fun i hi => hc i (Finset.mem_compl.1 hi)) _ _
  rw [h1]

theorem measurable_armWeight {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (s q : ℝ) (G S : Finset (Fin n)) :
    Measurable fun x : (Fin n → Fin (j + 1) → Plane) × (Fin n → Plane) × (Fin n → Plane) =>
      armWeight v L h m s q G S x.1 x.2.1 x.2.2 := by
  classical
  have ha : ∀ i, Measurable fun x : (Fin n → Fin (j + 1) → Plane) × (Fin n → Plane) ×
      (Fin n → Plane) => keep S x.2.1 i := fun i =>
    (measurable_keep S i).comp (measurable_fst.comp measurable_snd)
  have hz : ∀ i, Measurable fun x : (Fin n → Fin (j + 1) → Plane) × (Fin n → Plane) ×
      (Fin n → Plane) => keep S x.2.2 i := fun i =>
    (measurable_keep S i).comp (measurable_snd.comp measurable_snd)
  unfold armWeight rawWeight
  refine (Measurable.const_mul (measurable_expansionWeight (fun i => ?_) (fun i i' => ?_)
    (measurable_edgeDefect hv L h m) (edgeDefect_mem v L hh m) q _) _).ennreal_ofReal
  · exact measurable_armLaw hv L h m s Gᶜ measurable_fst (ha i) (hz i)
  · simp only [nearGraph_adj]
    exact (MeasurableSet.const _).inter (measurableSet_le
      ((measurable_torusNorm L).comp ((ha i).sub (ha i'))) measurable_const)

/-! ### Sums over subsets -/

theorem sum_powerset_subtype {G D : Finset (Fin n)} (hD : D ⊆ G) (f : Finset G → ℝ≥0∞) :
    ∑ S ∈ G.powerset with D ⊆ S, f (S.subtype (· ∈ G)) =
      ∑ S' : Finset G with D.subtype (· ∈ G) ⊆ S', f S' := by
  refine Finset.sum_bij' (fun S _ => S.subtype (· ∈ G))
    (fun S' _ => S'.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro S hS
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi => ?_⟩
    exact Finset.mem_subtype.2 ((Finset.mem_filter.1 hS).2 (Finset.mem_subtype.1 hi))
  · intro S' hS'
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hi
      exact y.2
    · exact Finset.mem_map.2 ⟨⟨i, hD hi⟩, (Finset.mem_filter.1 hS').2 (Finset.mem_subtype.2 hi), rfl⟩
  · intro S hS
    have hSG := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
    exact Finset.subtype_map_of_mem fun i hi => hSG hi
  · intro S' _
    ext i
    simp

theorem sum_powerset_subtype_univ (G : Finset (Fin n)) (f : Finset G → ℝ≥0∞) :
    ∑ S ∈ G.powerset, f (S.subtype (· ∈ G)) = ∑ S' : Finset G, f S' := by
  have h := sum_powerset_subtype (Finset.empty_subset G) f
  have h1 : (∅ : Finset (Fin n)).subtype (· ∈ G) = ∅ := by ext i; simp
  rw [h1] at h
  simpa using h

end BoseGas2D.Gas.ArmExpansion
