-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceCells
public import BoseGas2D.Gas.ChoicePoint

/-!
# Exceptional cells
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

/-! ### The expansion of a product -/

section Algebra

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The term of the exceptional set `X` in the expansion of `∏ (b + (Z v - b))`. -/
def term (b : ℝ≥0∞) (Z : V → ℝ≥0∞) (X : Finset V) : ℝ≥0∞ := (∏ v ∈ X, (Z v - b)) * ∏ _v ∈ Xᶜ, b

theorem sum_term {b : ℝ≥0∞} {Z : V → ℝ≥0∞} (hb : ∀ v, b ≤ Z v) : ∑ X, term b Z X = ∏ v, Z v := by
  have h := Finset.prod_add (fun v => Z v - b) (fun _ => b) (Finset.univ : Finset V)
  simp only [tsub_add_cancel_of_le (hb _), Finset.powerset_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun X _ => by rw [term, Finset.compl_eq_univ_sdiff]

theorem sum_term_superset {b : ℝ≥0∞} {Z : V → ℝ≥0∞} (hb : ∀ v, b ≤ Z v) (hZ : ∀ v, Z v ≤ 1)
    (T : Finset V) : ∑ X with T ⊆ X, term b Z X ≤ (1 - b) ^ T.card * ∏ v, Z v := by
  have h := Finset.prod_add (fun v => Z v - b) (fun v => if v ∈ T then 0 else b) (Finset.univ : Finset V)
  rw [Finset.powerset_univ] at h
  have h1 : ∑ X with T ⊆ X, term b Z X = ∏ v, ((Z v - b) + if v ∈ T then 0 else b) := by
    rw [h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [term, ← Finset.compl_eq_univ_sdiff]
    split_ifs with hX
    · congr 1
      refine Finset.prod_congr rfl fun v hv => ?_
      rw [if_neg fun h => Finset.mem_compl.1 hv (hX h)]
    · obtain ⟨v, hv, hvX⟩ := Finset.not_subset.1 hX
      have h0 : ∏ v ∈ Xᶜ, (if v ∈ T then (0 : ℝ≥0∞) else b) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.2 hvX) (if_pos hv)
      rw [h0, mul_zero]
  have h2 : (1 - b) ^ T.card * ∏ v, Z v = ∏ v, (if v ∈ T then (1 - b) else 1) * Z v := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [h1, h2]
  refine Finset.prod_le_prod' fun v _ => ?_
  split_ifs
  · rw [add_zero]
    have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((hb v).trans (hZ v))
    rw [ENNReal.sub_mul fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hZ v), one_mul]
    exact tsub_le_tsub_left (mul_le_of_le_one_right' (hZ v)) _
  · rw [tsub_add_cancel_of_le (hb v), one_mul]

end Algebra

/-! ### Edges at exceptional cells -/

section Edges

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem card_le_two_mul_tails (S : Finset (Edge N)) : S.card ≤ 2 * (S.image Prod.fst).card := by
  refine Finset.card_le_mul_card_image S 2 fun v _ => ?_
  refine (Finset.card_le_card (t := {(v, Dir.east), (v, Dir.north)}) fun e he => ?_).trans
    (Finset.card_le_two)
  obtain ⟨x, d⟩ := e
  simp only [Finset.mem_filter] at he
  obtain ⟨-, rfl⟩ := he
  cases d <;> simp

omit [NeZero N] in
theorem card_le_two_mul_heads (S : Finset (Edge N)) : S.card ≤ 2 * (S.image target).card := by
  refine Finset.card_le_mul_card_image S 2 fun v _ => ?_
  refine (Finset.card_le_card (t := {((v.1 - 1, v.2), Dir.east), ((v.1, v.2 - 1), Dir.north)})
    fun e he => ?_).trans (Finset.card_le_two)
  obtain ⟨⟨x, y⟩, d⟩ := e
  simp only [Finset.mem_filter] at he
  obtain ⟨-, rfl⟩ := he
  cases d <;> simp [target]

/-- The edges with an end in `X`. -/
def touches (X : Finset (Vertex N)) (e : Edge N) : Prop := e.1 ∈ X ∨ target e ∈ X

/-- Many edges touch many cells. -/
theorem sum_touching_le {θ : ℝ≥0∞} (hθ : θ ≤ 1) {b : ℝ≥0∞} (hb : 1 - b ≤ θ ^ 4) (S : Finset (Edge N))
    {u : Finset (Vertex N) → ℝ≥0∞} {z : ℝ≥0∞}
    (hu : ∀ T : Finset (Vertex N), ∑ X with T ⊆ X, u X ≤ (1 - b) ^ T.card * z)
    [DecidablePred fun X : Finset (Vertex N) => ∀ e ∈ S, touches X e] :
    ∑ X with ∀ e ∈ S, touches X e, u X ≤ (2 * θ) ^ S.card * z := by
  classical
  let W : Finset (Edge N) → Finset (Vertex N) := fun A => A.image Prod.fst ∪ (S \ A).image target
  have hW : ∀ A ⊆ S, S.card ≤ 4 * (W A).card := fun A hA => by
    have h1 := card_le_two_mul_tails A
    have h2 := card_le_two_mul_heads (S \ A)
    have h3 : (A.image Prod.fst).card ≤ (W A).card := Finset.card_le_card Finset.subset_union_left
    have h4 : ((S \ A).image target).card ≤ (W A).card :=
      Finset.card_le_card Finset.subset_union_right
    have h5 := Finset.card_sdiff_add_card_eq_card hA
    omega
  calc ∑ X with ∀ e ∈ S, touches X e, u X
      ≤ ∑ X, ∑ A ∈ S.powerset, if W A ⊆ X then u X else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X _ => ?_
        split_ifs with h
        · refine le_trans (le_of_eq ?_) (Finset.single_le_sum
            (f := fun A => if W A ⊆ X then u X else 0) (fun _ _ => zero_le)
              (Finset.mem_powerset.2 (Finset.filter_subset (fun e => e.1 ∈ X) S)))
          rw [if_pos]
          refine Finset.union_subset (fun v hv => ?_) fun v hv => ?_
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
            exact (Finset.mem_filter.1 he).2
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
            simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at he
            exact (h e he.1).resolve_left (he.2 he.1)
        · exact zero_le
    _ = ∑ A ∈ S.powerset, ∑ X with W A ⊆ X, u X := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun A _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ A ∈ S.powerset, θ ^ S.card * z := by
        refine Finset.sum_le_sum fun A hA => (hu (W A)).trans (mul_le_mul_left ?_ z)
        calc (1 - b) ^ (W A).card ≤ (θ ^ 4) ^ (W A).card := by gcongr
          _ = θ ^ (4 * (W A).card) := (pow_mul _ _ _).symm
          _ ≤ θ ^ S.card := pow_le_pow_right_of_le_one' hθ (hW A (Finset.mem_powerset.1 hA))
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powerset, mul_pow, nsmul_eq_mul]
        push_cast; ring

end Edges

/-! ### The mass of a set of exceptional cells -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] {U : Type} [Fintype U] {N : ℕ} [NeZero N]
  {s r₀ : ℝ} {P : Vertex N → Set Plane} {κ : U ↪ ι} {f : ι → Plane → ℝ≥0∞}

/-- The mass of the density with the exceptional cells `X`. -/
def exceptional (s r₀ : ℝ) (P : Vertex N → Set Plane) (κ : U ↪ ι) (f : ι → Plane → ℝ≥0∞) (b : ℝ≥0∞)
    (q : U → Fin 2 → ℤ) (X : Finset (Vertex N)) : ℝ≥0∞ :=
  marg (others κ) (fun y => outside (N * s) r₀ κ f y *
    term b (fun v => cellWeight s r₀ P κ f q v y) X) 0

theorem measurable_exceptional (hP : ∀ v, MeasurableSet (P v)) (hf : ∀ i, Measurable (f i))
    (b : ℝ≥0∞) (q : U → Fin 2 → ℤ) (X : Finset (Vertex N)) :
    Measurable fun y => outside (N * s) r₀ κ f y *
      term b (fun v => cellWeight s r₀ P κ f q v y) X := by
  refine (measurable_outside _ _ hf).mul (Measurable.mul ?_ measurable_const)
  exact Finset.measurable_prod _ fun v _ => (measurable_cellWeight hP hf q v).sub_const b

section

variable {b : ℝ≥0∞} {q : U → Fin 2 → ℤ} (hs : 0 < s) (hr : 0 < r₀) (hPm : ∀ v, MeasurableSet (P v))
  (hP : ∀ v, P v ⊆ core s r₀) (hf : ∀ i, Measurable (f i))
  (hb : ∀ y : ι → Plane, outside (N * s) r₀ κ f y ≠ 0 → ∀ v, b ≤ cellWeight s r₀ P κ f q v y ∧
    cellWeight s r₀ P κ f q v y ≤ 1)

include hs hr hPm hP hf hb

theorem sum_exceptional :
    ∑ X, exceptional s r₀ P κ f b q X = ∫⁻ y, exclusionDensity (N * s) r₀ (placed s P κ f q) y := by
  rw [lintegral_placed hs hr hPm hP hf q]
  unfold exceptional
  rw [← marg_sum _ _ fun X => measurable_exceptional hPm hf b q X]
  refine marg_congr_at fun y _ => ?_
  rw [← Finset.mul_sum]
  by_cases hz : outside (N * s) r₀ κ f y = 0
  · simp [hz]
  · rw [sum_term fun v => (hb y hz v).1]

theorem sum_exceptional_superset (T : Finset (Vertex N)) :
    ∑ X with T ⊆ X, exceptional s r₀ P κ f b q X ≤
      (1 - b) ^ T.card * ∫⁻ y, exclusionDensity (N * s) r₀ (placed s P κ f q) y := by
  rw [lintegral_placed hs hr hPm hP hf q]
  unfold exceptional
  rw [← marg_sum _ _ fun X => measurable_exceptional hPm hf b q X, ← marg_const_mul]
  · refine marg_mono_at fun y _ => ?_
    rw [← Finset.mul_sum]
    by_cases hz : outside (N * s) r₀ κ f y = 0
    · simp [hz]
    · rw [mul_left_comm]
      gcongr
      exact sum_term_superset (fun v => (hb y hz v).1) (fun v => (hb y hz v).2) T
  · exact (measurable_outside _ _ hf).mul
      (Finset.measurable_prod _ fun v _ => measurable_cellWeight hPm hf q v)

end

omit [NeZero N] in
theorem cellWeight_congr {q q' : U → Fin 2 → ℤ} {v : Vertex N}
    (h : ∀ k, boxClass N (q k) = v ∨ boxClass N (q' k) = v → q k = q' k) :
    cellWeight s r₀ P κ f q v = cellWeight s r₀ P κ f q' v := by
  have h1 : members κ q v = members κ q' v := by
    ext i
    simp only [mem_members]
    refine exists_congr fun k => and_congr_left fun _ => ?_
    constructor <;> intro hk
    · rw [← h k (.inl hk), hk]
    · rw [h k (.inr hk), hk]
  unfold cellWeight
  rw [← h1]
  congr 1
  funext y
  unfold cluster
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨k, hk, rfl⟩ := mem_members.1 hi
  rw [placed_apply, placed_apply, h k (.inl hk)]

/-- The mass depends on the places at the exceptional cells only. -/
theorem exceptional_congr {b : ℝ≥0∞} {q q' : U → Fin 2 → ℤ} {X : Finset (Vertex N)}
    (h : ∀ k, boxClass N (q k) ∈ X ∨ boxClass N (q' k) ∈ X → q k = q' k) :
    exceptional s r₀ P κ f b q X = exceptional s r₀ P κ f b q' X := by
  unfold exceptional
  congr 1
  funext y
  congr 1
  unfold term
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have h1 : cellWeight s r₀ P κ f q v = cellWeight s r₀ P κ f q' v :=
    cellWeight_congr fun k hk => h k <| by
      rcases hk with hk | hk
      · left; rw [hk]; exact hv
      · right; rw [hk]; exact hv
  simp only [h1]

/-- The bounds for the weights of the cells. -/
theorem cellWeight_bounds {K : ℕ} {τ η : ℝ} {h : ι → Plane → ℝ≥0∞} (hs : 0 < s) (hr : 0 < r₀)
    (hrs : r₀ ≤ s) (hτ : 0 ≤ τ) (hP : IsShape s r₀ τ P) (hK : IsSparse N K s h)
    (hη : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2) (hf : ∀ i, Measurable (f i))
    (q : U → Fin 2 → ℤ) (hsub : ∀ i x, placed s P κ f q i x ≠ 0 → h i x ≠ 0) {D : ℕ}
    (hD : ∀ v : Vertex N, (members κ q v).card ≤ D) (y : ι → Plane)
    (hy : outside (N * s) r₀ κ f y ≠ 0) (v : Vertex N) :
    ENNReal.ofReal (1 - η) ^ D ≤ cellWeight s r₀ P κ f q v y ∧ cellWeight s r₀ P κ f q v y ≤ 1 := by
  have hN : 1 ≤ N := NeZero.one_le
  have hη0 : 0 ≤ η := by
    by_contra hc
    push Not at hc
    have : 0 ≤ τ * s ^ 2 + K * (16 * r₀ ^ 2) := by positivity
    nlinarith [sq_pos_of_pos hs]
  have hg := measurable_placed (s := s) (κ := κ) hP.measurable hf q
  constructor
  · refine le_trans (pow_le_pow_right_of_le_one' ?_ (hD v)) ?_
    · exact ENNReal.ofReal_le_one.2 (by linarith)
    refine le_marg_cluster _ _ (disjoint_members_others κ q v) hg (fun i _ x hx => hsub i x hx)
      (fun i hi A y hyA => ?_) y fun i hi => ?_
    · obtain ⟨k, -, rfl⟩ := mem_members.1 hi
      rw [placed_apply]
      exact le_lintegral_away_block hN hs hr hrs hτ hP hK hη A y hyA (q k)
    · refine hsub i _ ?_
      rw [placed_of_notMem _ (mem_others.1 hi)]
      intro h0
      exact hy (by rw [outside, Finset.prod_eq_zero hi h0, mul_zero])
  · refine marg_cluster_le_one _ _ (disjoint_members_others κ q v) hg (fun i hi => ?_) y
    obtain ⟨k, -, rfl⟩ := mem_members.1 hi
    rw [placed_apply]
    exact lintegral_block_le_one hs hP.measurable
      (fun v => (hP.subset v).trans (core_subset_cell hr)) (q k)

end BoseGas2D.Gas.Choice
