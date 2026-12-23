-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveWeights
public import BoseGas2D.Gas.ArmExpansion

/-!
# Integrals over the inner points of the arms

The inner points of the two arms of a leg form a pair. Integrals over the pairs of all legs are split
into the legs outside a set `G` and the legs in `G`, and into the first and the second arms. The
expansion for the arms of one side is restated as an integral over the inner points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Unfold

/-- The inner points of the two arms of all legs. -/
abbrev Inner (ι : Type) (j : ℕ) : Type := ι → (Fin j → Plane) × (Fin j → Plane)

instance instMeasureSpacePairs (κ : Type) [Fintype κ] (j : ℕ) :
    MeasureSpace (κ → (Fin j → Plane) × (Fin j → Plane)) :=
  @MeasureSpace.pi κ _ (fun _ => (Fin j → Plane) × (Fin j → Plane)) fun _ => Measure.prod.measureSpace

instance instSigmaFinitePairs (κ : Type) [Fintype κ] (j : ℕ) :
    SigmaFinite (volume : Measure (κ → (Fin j → Plane) × (Fin j → Plane))) :=
  inferInstanceAs (SigmaFinite (Measure.pi fun _ : κ =>
    (volume : Measure ((Fin j → Plane) × (Fin j → Plane)))))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

/-- The inner points of the legs outside `G`, extended by zero. -/
def outer (G : Finset ι) (θ : (Gᶜ : Finset ι) → (Fin j → Plane) × (Fin j → Plane)) : Inner ι j :=
  Function.updateFinset 0 Gᶜ θ

/-- The inner points of the legs outside `G` and in `G` together. -/
def join (G : Finset ι) (θ : (Gᶜ : Finset ι) → (Fin j → Plane) × (Fin j → Plane))
    (ξ : G → (Fin j → Plane) × (Fin j → Plane)) : Inner ι j :=
  Function.updateFinset (outer G θ) G ξ

theorem join_of_notMem {G : Finset ι} (θ : (Gᶜ : Finset ι) → (Fin j → Plane) × (Fin j → Plane))
    (ξ : G → (Fin j → Plane) × (Fin j → Plane)) {i : ι} (hi : i ∉ G) : join G θ ξ i = outer G θ i := by
  simp [join, Function.updateFinset, hi]

theorem join_of_mem {G : Finset ι} (θ : (Gᶜ : Finset ι) → (Fin j → Plane) × (Fin j → Plane))
    (ξ : G → (Fin j → Plane) × (Fin j → Plane)) (i : G) : join G θ ξ i = ξ i := by
  simp [join, Function.updateFinset]

theorem measurable_outer (G : Finset ι) : Measurable (outer (j := j) G) :=
  measurable_updateFinset

theorem measurable_join (G : Finset ι)
    (θ : (Gᶜ : Finset ι) → (Fin j → Plane) × (Fin j → Plane)) : Measurable (join G θ) :=
  measurable_updateFinset

/-- **Tonelli** for the legs outside `G` and in `G`. -/
theorem lintegral_join (G : Finset ι) {f : Inner ι j → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω = ∫⁻ θ, ∫⁻ ξ, f (join G θ ξ) := by
  have h1 : (Finset.univ : Finset ι) = Gᶜ ∪ G := by
    rw [Finset.union_comm]; exact (Finset.union_compl G).symm
  have h2 : Disjoint Gᶜ G := disjoint_compl_left
  have h3 := lintegral_eq_lmarginal_univ
    (μ := fun _ : ι => (volume : Measure ((Fin j → Plane) × (Fin j → Plane)))) (f := f) 0
  rw [h1, lmarginal_union _ f hf h2] at h3
  exact h3

theorem measurePreserving_id_prod (α : Type) [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (fun p : α × α => (p.1, p.2)) ((volume : Measure α).prod volume) volume :=
  MeasurePreserving.id _

/-- **Tonelli** for the first and the second arms. -/
theorem lintegral_pairs {κ : Type} [Fintype κ]
    {F : (κ → Fin j → Plane) → (κ → Fin j → Plane) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω : κ → (Fin j → Plane) × (Fin j → Plane), F (fun i => (ω i).1) (fun i => (ω i).2) =
      ∫⁻ ξ, ∫⁻ ζ, F ξ ζ := by
  have h1 : Measurable fun ω : κ → (Fin j → Plane) × (Fin j → Plane) =>
      F (fun i => (ω i).1) (fun i => (ω i).2) :=
    hF.comp (f := fun ω : κ → (Fin j → Plane) × (Fin j → Plane) =>
      ((fun i => (ω i).1), fun i => (ω i).2)) (by fun_prop)
  exact lintegral_pi_prod (measurePreserving_id_prod (Fin j → Plane)) h1

theorem lintegral_pairs_mul {κ : Type} [Fintype κ] {f g : (κ → Fin j → Plane) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω : κ → (Fin j → Plane) × (Fin j → Plane), f (fun i => (ω i).1) * g (fun i => (ω i).2) =
      (∫⁻ ξ, f ξ) * ∫⁻ ζ, g ζ := by
  rw [lintegral_pairs (F := fun ξ ζ => f ξ * g ζ)
    ((hf.comp measurable_fst).mul (hg.comp measurable_snd))]
  simp_rw [lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

/-! ### Arms with given starting points -/

theorem measurePreserving_startLegs (x : Plane) (j : ℕ) :
    MeasurePreserving (fun Q : Fin j → Plane => (Fin.cons x Q : Fin (j + 1) → Plane)) volume
      (startLegs x j) := by
  have hm : Measurable fun Q : Fin j → Plane => (Fin.cons x Q : Fin (j + 1) → Plane) :=
    measurable_cons measurable_const measurable_id
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS, ← lintegral_indicator_one hS,
    lintegral_startLegs x j (measurable_one.indicator hS), ← lintegral_indicator_one (hm hS)]
  rfl

theorem lintegral_pi_startLegs {κ : Type} [Fintype κ] (a : κ → Plane) (j : ℕ)
    {f : (κ → Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂Measure.pi (fun i => startLegs (a i) j) =
      ∫⁻ ξ : κ → Fin j → Plane, f (Cut.consPath a ξ) :=
  ((measurePreserving_pi (fun _ : κ => (volume : Measure (Fin j → Plane)))
    (fun i => startLegs (a i) j) fun i => measurePreserving_startLegs (a i) j).lintegral_comp hf).symm

/-- The weight of confined arms is integrable. -/
theorem lintegral_inWeight_ne_top {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hh : 0 < h) (m : ℕ)
    (s : ℝ) (G : Finset ι) (c : ι → Fin (j + 1) → Plane) (a : G → Plane) (Y : ι → Plane) :
    ∫⁻ ξ : G → Fin j → Plane, inWeight v L h m s G c Y (Cut.consPath a ξ) ≠ ∞ := by
  have h1 := Cut.pathInt_const (measurable_energy hv L m) (energy_nonneg v L m) hh j a
    (fun i : G => Y i) 1
  refine ne_top_of_le_ne_top ?_ (lintegral_mono (g := fun ξ => Cut.pathWeight (energy v L m) h
    (Cut.consPath a ξ) (fun i : G => Y i) * 1) fun ξ => ?_)
  · unfold Cut.pathInt at h1
    rw [h1, mul_one]
    exact ENNReal.ofReal_ne_top
  · dsimp only
    rw [mul_one]
    unfold inWeight Cut.pathWeight
    rw [pairSum_legEnergy, neg_mul]
    refine mul_le_mul_left (Finset.prod_le_prod' fun i _ => ?_) _
    refine mul_le_of_le_one_right' ?_
    split_ifs
    · exact Finset.prod_le_one' fun i' _ => ENNReal.ofReal_le_one.2
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (legEnergy_nonneg v L hh.le m _ _)))
    · exact zero_le

/-! ### The expansion -/

/-- The weights `U S` of an expansion for the arms in `G`. -/
structure IsExpansion (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s r₀ : ℝ) (K : ℕ) (q : ℝ) {n j : ℕ}
    (G : Finset (Fin n)) (U : Finset (Fin n) → (Fin n → Fin (j + 1) → Plane) → (Fin n → Plane) →
      (Fin n → Plane) → ℝ≥0∞) : Prop where
  measurable : ∀ S, Measurable fun x : (Fin n → Fin (j + 1) → Plane) × (Fin n → Plane) ×
    (Fin n → Plane) => U S x.1 x.2.1 x.2.2
  dep : ∀ S c c' a a' z z', (∀ i ∉ G, c i = c' i) → (∀ i ∈ S, a i = a' i ∧ z i = z' i) →
    U S c a z = U S c' a' z'
  integral : ∀ c a z,
    (∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s ∧ ENNReal.ofReal (heat ((j + 1) * h) (z i - a i) / 2) ≤
      armKernel v L h m s Gᶜ c (a i) (z i)) →
    (∀ i ∈ G, ∀ i' ∈ G, i ≠ i' → r₀ < torusNorm L (a i - a i') ∧ r₀ < torusNorm L (z i - z i')) →
    ((∀ i ∈ G, ∀ F ⊆ G, (∀ i' ∈ F, torusNorm L (a i - a i') ≤ 50 * s) → F.card ≤ K) ∨
      ∀ i ∈ G, ∀ F ⊆ G, (∀ i' ∈ F, torusNorm L (z i - z i') ≤ 50 * s) → F.card ≤ K) →
    ∫⁻ ξ : G → Fin j → Plane, inWeight v L h m s G c z (Cut.consPath (fun i : G => a i) ξ) =
        (∏ i ∈ G, armKernel v L h m s Gᶜ c (a i) (z i)) * ∑ S ∈ G.powerset, U S c a z ∧
      ∀ D ⊆ G, ∀ PP : Finset (Finset (Fin n)), (∀ S, S ∈ PP ↔ S ⊆ G ∧ D ⊆ S) →
        ∑ S ∈ PP, U S c a z ≤ ENNReal.ofReal (q ^ D.card) * ∑ S ∈ G.powerset, U S c a z

theorem exists_isExpansion (K : ℕ) (q : ℝ) (hq : 0 < q) : ∃ η : ℝ, 0 < η ∧
    ∀ (v : ℝ → ℝ≥0∞) (N n m j : ℕ) (s h r₀ B ε : ℝ), IsRepulsive v →
      IsArmScale v N s h r₀ B ε η m j → ∀ G : Finset (Fin n),
      ∃ U, IsExpansion v (N * s) h m s r₀ K q (j := j) G U := by
  classical
  obtain ⟨η, hη, H⟩ := exists_arm_expansion K q hq
  refine ⟨η, hη, fun v N n m j s h r₀ B ε hv hs G => ?_⟩
  obtain ⟨U, h1, h2, h3⟩ := H v N n m j s h r₀ B ε hv hs G
  refine ⟨U, h1, h2, fun c a z hz hsep hcap => ?_⟩
  obtain ⟨h4, h5⟩ := h3 c a z hz hsep (hcap.imp
    (fun H i hi => H i hi _ (Finset.filter_subset _ _) fun i' hi' => (Finset.mem_filter.1 hi').2)
    (fun H i hi => H i hi _ (Finset.filter_subset _ _) fun i' hi' => (Finset.mem_filter.1 hi').2))
  refine ⟨?_, fun D hD PP hPP => ?_⟩
  · rw [← h4]
    exact (lintegral_pi_startLegs (fun i : G => a i) j (f := fun w => inWeight v (N * s) h m s G c z w)
      (measurable_inWeight hv.measurable _ h m s G (c := fun _ => c) measurable_const z
        measurable_id)).symm
  · refine le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (h5 D hD)
    ext S
    rw [hPP, Finset.mem_filter, Finset.mem_powerset]

end BoseGas2D.Gas.Survive
