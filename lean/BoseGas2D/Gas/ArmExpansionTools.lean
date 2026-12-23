-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Expansion
public import BoseGas2D.Gas.LoopDefs
import BoseGas2D.Gas.UnfoldLegs

/-!
# Product measures and the weights of the positive expansion

Integrals of products over a finite product of measures, products of measures that depend on a
parameter, and the dependence of the weights of the positive expansion on the laws and on the graph.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ArmExpansion

/-! ### Densities of product measures -/

section Density

variable {α : Type*} [MeasurableSpace α]

theorem lintegral_fin_prod : ∀ {n : ℕ} (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)]
    {f : Fin n → α → ℝ≥0∞} (_ : ∀ i, Measurable (f i)),
    ∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i
  | 0, μ, _, f, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]; simp
  | n + 1, μ, _, f, hf => by
    have hm : Measurable fun w : Fin (n + 1) → α => ∏ i, f i (w i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hm' : Measurable fun w : Fin n → α => ∏ i : Fin n, f i.succ (w i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    rw [Unfold.lintegral_pi_cons _ hm]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [fun x => lintegral_const_mul (μ := Measure.pi fun i : Fin n => μ i.succ) (f 0 x) hm']
    rw [lintegral_mul_const _ (hf 0),
      lintegral_fin_prod (fun i : Fin n => μ i.succ) fun i => hf i.succ]

/-- The mean of a function of two variables with densities. -/
theorem lintegral_two_densities {μ μ' : Measure α} [SFinite μ'] {f f' : α → ℝ≥0∞}
    (hf : Measurable f) (hf' : Measurable f') {D : α → α → ℝ≥0∞}
    (hD : Measurable (Function.uncurry D)) (k k' : ℝ≥0∞) :
    ∫⁻ x, ∫⁻ y, D x y ∂(k' • μ'.withDensity f') ∂(k • μ.withDensity f) =
      k * (k' * ∫⁻ x, f x * ∫⁻ y, f' y * D x y ∂μ' ∂μ) := by
  have h1 : ∀ x, ∫⁻ y, D x y ∂(k' • μ'.withDensity f') = k' * ∫⁻ y, f' y * D x y ∂μ' := by
    intro x
    have hDx : Measurable (D x) := hD.comp measurable_prodMk_left
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hf' hDx]
    rfl
  have h2 : Measurable fun x => ∫⁻ y, f' y * D x y ∂μ' :=
    Measurable.lintegral_prod_right' (f := fun p : α × α => f' p.2 * D p.1 p.2)
      ((hf'.comp measurable_snd).mul hD)
  simp_rw [h1]
  rw [lintegral_const_mul _ h2, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hf h2, mul_left_comm]
  rfl

variable {V : Type*} [Fintype V]

/-- Tonelli's theorem for a product of functions of one variable each. -/
theorem lintegral_prod_apply (μ : V → Measure α) [∀ i, SigmaFinite (μ i)] {f : V → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  have hm : Measurable fun w : V → α => ∏ i, f i (w i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  let e := (Fintype.equivFin V).symm
  rw [← (measurePreserving_piCongrLeft (α := fun _ : V => α) μ e).lintegral_comp hm]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod (fun i => μ (e i)) fun i => hf (e i)

theorem pi_withDensity (μ : V → Measure α) [∀ i, SigmaFinite (μ i)] {f : V → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hfin : ∀ i, ∫⁻ x, f i x ∂μ i ≠ ∞) :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity fun w => ∏ i, f i (w i) := by
  have : ∀ i, IsFiniteMeasure ((μ i).withDensity (f i)) := fun i =>
    isFiniteMeasure_withDensity (hfin i)
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    lintegral_prod_apply _ hf]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Passage to the normalized measures with the densities `f i`. -/
theorem lintegral_prod_mul (μ : V → Measure α) [∀ i, SigmaFinite (μ i)] {f : V → α → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {k : V → ℝ≥0∞} (hk : ∀ i, ∫⁻ x, f i x ∂μ i = k i)
    (h0 : ∀ i, k i ≠ 0) (hfin : ∀ i, k i ≠ ∞) {H : (V → α) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ w, (∏ i, f i (w i)) * H w ∂Measure.pi μ =
      (∏ i, k i) * ∫⁻ w, H w ∂Measure.pi fun i => (k i)⁻¹ • (μ i).withDensity (f i) := by
  have hm : Measurable fun w : V → α => ∏ i, f i (w i) :=
    Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have h1 : ∀ i, (k i)⁻¹ • (μ i).withDensity (f i) = (μ i).withDensity ((k i)⁻¹ • f i) := fun i =>
    (withDensity_smul _ (hf i)).symm
  have hg : ∀ i, Measurable ((k i)⁻¹ • f i) := fun i => (hf i).const_smul _
  have h2 : ∀ i, ∫⁻ x, ((k i)⁻¹ • f i) x ∂μ i ≠ ∞ := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul _ (hf i), hk i, ENNReal.inv_mul_cancel (h0 i) (hfin i)]
    exact ENNReal.one_ne_top
  have hm2 : Measurable fun w : V → α => ∏ i, ((k i)⁻¹ • f i) (w i) :=
    Finset.measurable_fun_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  simp_rw [h1]
  rw [pi_withDensity μ hg h2, lintegral_withDensity_eq_lintegral_mul _ hm2 hH]
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_assoc]
  have hmH : Measurable fun w : V → α => (∏ i, f i (w i)) * H w := hm.mul hH
  rw [lintegral_const_mul _ hmH, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun i _ => ENNReal.mul_inv_cancel (h0 i) (hfin i), one_mul]

end Density

/-! ### Products of probability measures -/

section Laws

variable {V : Type*} [Fintype V] {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]

theorem measurable_pi_law {α : Type*} [MeasurableSpace α] {μ : α → ∀ v, Measure (Ω v)}
    [∀ a v, IsProbabilityMeasure (μ a v)] (hμ : ∀ v, Measurable fun a => μ a v) :
    Measurable fun a => Measure.pi (μ a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun v _ =>
    (Measure.measurable_coe (ht v (mem_univ v))).comp (hμ v)

/-- The mean of a function of the variables in `A` depends on the laws of these variables only. -/
theorem integral_pi_congr {P P' : ∀ v, Measure (Ω v)} [∀ v, IsProbabilityMeasure (P v)]
    [∀ v, IsProbabilityMeasure (P' v)] {A : Finset V} (hP : ∀ v ∈ A, P v = P' v)
    {f : (∀ v, Ω v) → ℝ} (hf : Measurable f) (hA : DependsOn f (A : Set V)) :
    ∫ ω, f ω ∂Measure.pi P = ∫ ω, f ω ∂Measure.pi P' := by
  classical
  have hne : ∀ v, Nonempty (Ω v) := fun v => (P v).nonempty_of_neZero
  let ext (x : ∀ v : A, Ω v) : ∀ v, Ω v :=
    fun v => if h : v ∈ A then x ⟨v, h⟩ else Classical.choice (hne v)
  have hext : Measurable ext := by
    refine measurable_pi_iff.2 fun v => ?_
    by_cases h : v ∈ A
    · simpa [ext, h] using measurable_pi_apply (⟨v, h⟩ : A)
    · simp [ext, h]
  have ef : ∀ ω, f ω = f (ext (A.restrict ω)) := fun ω =>
    hA fun v hv => by simp [ext, Finset.mem_coe.1 hv]
  have key : ∀ (R : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (R v)],
      ∫ ω, f ω ∂Measure.pi R = ∫ x, f (ext x) ∂Measure.pi fun v : A => R v := by
    intro R _
    have hfe : Measurable fun x => f (ext x) := hf.comp hext
    rw [← Measure.infinitePi_map_restrict (μ := R) (I := A), integral_map
      (Finset.measurable_restrict A).aemeasurable hfe.aestronglyMeasurable,
      Measure.infinitePi_eq_pi]
    exact integral_congr_ae (Filter.Eventually.of_forall ef)
  rw [key P, key P']
  congr 2
  funext v
  exact hP v v.2

theorem lintegral_pi_pair (P : ∀ v, Measure (Ω v)) [∀ v, IsProbabilityMeasure (P v)] {u v : V}
    (huv : u ≠ v) {g : Ω u → Ω v → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (ω u) (ω v) ∂Measure.pi P = ∫⁻ x, ∫⁻ y, g x y ∂P v ∂P u := by
  have hind := (ProbabilityTheory.iIndepFun_pi (μ := P) (X := fun v (x : Ω v) => x)
    fun v => aemeasurable_id).indepFun huv
  have h := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply u).aemeasurable (measurable_pi_apply v).aemeasurable).1 hind
  have h1 : ∀ v, (Measure.pi P).map (fun ω => ω v) = P v := fun v =>
    (measurePreserving_eval P v).map_eq
  rw [h1, h1] at h
  have h2 := lintegral_map (μ := Measure.pi P) hg
    ((measurable_pi_apply u).prodMk (measurable_pi_apply v))
  rw [h, lintegral_prod _ hg.aemeasurable] at h2
  exact h2.symm

end Laws

/-! ### The weights of the expansion -/

section Weights

variable {V : Type*} [Fintype V] [DecidableEq V] {Ω : V → Type*} [∀ v, MeasurableSpace (Ω v)]
  {d : Sym2 V → (∀ v, Ω v) → ℝ}

/-- The weight of `S` depends on the laws of the variables in `S` and on the edges in `S` only. -/
theorem expansionWeight_congr {P P' : ∀ v, Measure (Ω v)} [∀ v, IsProbabilityMeasure (P v)]
    [∀ v, IsProbabilityMeasure (P' v)] {G G' : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel G'.Adj] (hm : ∀ e, Measurable (d e)) (hdep : ∀ e, DependsOn (d e) {v | v ∈ e})
    (q : ℝ) {S : Finset V} (hP : ∀ v ∈ S, P v = P' v)
    (hG : ∀ u ∈ S, ∀ v ∈ S, (G.Adj u v ↔ G'.Adj u v)) :
    expansionWeight P G d q S = expansionWeight P' G' d q S := by
  unfold expansionWeight
  have hF : G.edgeFinset.powerset.filter (fun F => touched F ⊆ S) =
      G'.edgeFinset.powerset.filter fun F => touched F ⊆ S := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine and_congr_left fun hS => ?_
    refine forall_congr' fun e => forall_congr' fun he => ?_
    have hmem : ∀ v ∈ e, v ∈ S := fun v hv => hS (Expansion.mem_touched.2 ⟨e, he, hv⟩)
    induction e with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeSet]
      exact hG x (hmem x (Sym2.mem_mk_left x y)) y (hmem y (Sym2.mem_mk_right x y))
  rw [hF]
  refine Finset.sum_congr rfl fun F hFS => ?_
  rw [integral_pi_congr hP (Expansion.measurable_prod_edges hm F)]
  exact (Expansion.dependsOn_prod_edges hdep F).mono
    (Finset.coe_subset.2 (Finset.mem_filter.1 hFS).2)

theorem measurable_integral_law {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : α → Measure β} (hμ : Measurable μ) {g : β → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x) :
    Measurable fun a => ∫ x, g x ∂μ a := by
  have h : ∀ a, ∫ x, g x ∂μ a = (∫⁻ x, ENNReal.ofReal (g x) ∂μ a).toReal := fun a =>
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hg.aestronglyMeasurable
  simp_rw [h]
  exact ((Measure.measurable_lintegral hg.ennreal_ofReal).comp hμ).ennreal_toReal

theorem measurable_expansionWeight {α : Type*} [MeasurableSpace α] {P : α → ∀ v, Measure (Ω v)}
    [∀ a v, IsProbabilityMeasure (P a v)] {G : α → SimpleGraph V} [∀ a, DecidableRel (G a).Adj]
    (hP : ∀ v, Measurable fun a => P a v) (hG : ∀ u v, MeasurableSet {a | (G a).Adj u v})
    (hm : ∀ e, Measurable (d e)) (h01 : ∀ e ω, 0 ≤ d e ω ∧ d e ω ≤ 1) (q : ℝ) (S : Finset V) :
    Measurable fun a => expansionWeight (P a) (G a) d q S := by
  classical
  have h : ∀ a, expansionWeight (P a) (G a) d q S = ∑ F : Finset (Sym2 V),
      if F ⊆ (G a).edgeFinset ∧ touched F ⊆ S then (-1) ^ F.card * (q ^ (touched F).card)⁻¹ *
        ∫ ω, ∏ e ∈ F, d e ω ∂Measure.pi (P a) else 0 := by
    intro a
    rw [expansionWeight, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext F
    simp
  simp_rw [h]
  refine Finset.measurable_fun_sum _ fun F _ => Measurable.ite ?_ ?_ measurable_const
  · have hs : {a | F ⊆ (G a).edgeFinset ∧ touched F ⊆ S} =
        (⋂ e ∈ F, {a | e ∈ (G a).edgeSet}) ∩ {_a | touched F ⊆ S} := by
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.subset_iff,
        SimpleGraph.mem_edgeFinset]
    rw [hs]
    refine (Finset.measurableSet_biInter F fun e _ => ?_).inter (MeasurableSet.const _)
    induction e with
    | _ x y => simpa only [SimpleGraph.mem_edgeSet] using hG x y
  · exact (measurable_integral_law (measurable_pi_law hP) (Expansion.measurable_prod_edges hm F)
      fun ω => (Expansion.prod_edges_mem h01 F ω).1).const_mul _

end Weights

/-! ### Sums over pairs and sums over edges -/

section Pairs

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_adj_eq (G : SimpleGraph V) [DecidableRel G.Adj] (g : Sym2 V → ℝ) :
    ∑ u, ∑ v, (if G.Adj u v then g s(u, v) else 0) = 2 * ∑ e ∈ G.edgeFinset, g e := by
  rw [← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := fun p : V × V => s(p.1, p.2))
      fun p hp => by simpa using hp]
  refine Finset.sum_congr rfl fun e he => ?_
  induction e with
  | _ x y =>
    have hxy : G.Adj x y := by simpa using he
    have hf : ((Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).filter
        fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
    have hne : (x, y) ≠ (y, x) := fun h => hxy.ne (Prod.mk.inj h).1
    rw [hf, Finset.sum_pair hne, Sym2.eq_swap (a := y)]
    ring

/-- If only neighbours in the graph `G` interact, the energy is a sum over the edges. -/
theorem pairSum_eq_sum_edges {S : Type*} (E : S → S → ℝ) (w : V → S) (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Sym2 V → ℝ) (hg : ∀ u v, g s(u, v) = E (w u) (w v))
    (h0 : ∀ u v, u ≠ v → ¬G.Adj u v → E (w u) (w v) = 0) :
    pairSum E w = ∑ e ∈ G.edgeFinset, g e := by
  have h : ∀ u v, (if u = v then 0 else E (w u) (w v)) = if G.Adj u v then g s(u, v) else 0 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases ha : G.Adj u v
      · simp [huv, ha, hg]
      · simp [huv, ha, h0 u v huv ha]
  unfold pairSum
  simp_rw [h]
  rw [sum_adj_eq]
  ring

end Pairs

end BoseGas2D.Gas.ArmExpansion
