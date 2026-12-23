-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveIsPiece

/-!
# The weight of the arms on the event that `G` is the greatest good set

On this event the weight is a function of the legs outside `G` times the weights of the confined arms
in `G`. The integral over the arms in `G` is given by the two expansions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Unfold

variable {n j : ℕ}

/-- The weight of all arms. -/
def full (X : Par) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  Cut.pathWeight (energy X.v X.L X.m) X.h (fstArm A ω) y *
    Cut.pathWeight (energy X.v X.L X.m) X.h (sndArm y ω) b

/-- The greatest good set as a function of the inner points. -/
def surv (X : Par) (σ : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : Finset (Fin n) :=
  survivors X.v X.L X.h X.m X.s X.r₀ X.K (fstArm A ω) (sndArm y ω) b σ

/-- The conditions on the data outside `G`, on the anchors and on the middle points. -/
def Cond (X : Par) (σ G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : Prop :=
  OutsideOK X σ G A b y ω ∧ (∀ i ∈ G, Tested X G A b y ω i (y i)) ∧ Sep X.L X.r₀ y G

open Classical in
/-- The weight of the legs outside `G`. -/
def envWeight (X : Par) (σ G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  if Cond X σ G A b y ω then
    outWeight X.v X.L X.h X.m G (fstArm A ω) y * outWeight X.v X.L X.h X.m G (sndArm y ω) b else 0

/-- The weight of the first arms in `G`. -/
def inFst (X : Par) (G : Finset (Fin n)) (A y : Fin n → Plane) (ω : Inner (Fin n) j)
    (ξ : G → Fin j → Plane) : ℝ≥0∞ :=
  inWeight X.v X.L X.h X.m X.s G (fstArm A ω) y (Cut.consPath (fun i : G => A i) ξ)

/-- The weight of the second arms in `G`. -/
def inSnd (X : Par) (G : Finset (Fin n)) (b y : Fin n → Plane) (ω : Inner (Fin n) j)
    (ξ : G → Fin j → Plane) : ℝ≥0∞ :=
  inWeight X.v X.L X.h X.m X.s G (sndArm y ω) b (Cut.consPath (fun i : G => y i) ξ)

variable {X : Par} {G σ : Finset (Fin n)} {A b y : Fin n → Plane}
  {θ : (Gᶜ : Finset (Fin n)) → (Fin j → Plane) × (Fin j → Plane)}
  {ξ : G → (Fin j → Plane) × (Fin j → Plane)}

theorem common_eq (ω : Inner (Fin n) j) : common X σ G A b y ω =
    ENNReal.ofReal (markWeight X.α σ) * envWeight X σ G A b y ω *
      ∏ i ∈ G, armPair X G A b y ω i (y i) := by
  classical
  unfold common envWeight Cond base
  split_ifs
  · ring
  · simp

theorem fstArm_join (i : G) :
    fstArm A (join G θ ξ) i = Cut.consPath (fun i : G => A i) (fun i => (ξ i).1) i := by
  simp only [fstArm, Cut.consPath, join_of_mem]

theorem sndArm_join (i : G) :
    sndArm y (join G θ ξ) i = Cut.consPath (fun i : G => y i) (fun i => (ξ i).2) i := by
  simp only [sndArm, Cut.consPath, join_of_mem]

theorem cond_join : Cond X σ G A b y (join G θ ξ) ↔ Cond X σ G A b y (outer G θ) := by
  have hω : ∀ i ∉ G, join G θ ξ i = outer G θ i := fun i hi => join_of_notMem θ ξ hi
  unfold Cond
  rw [outsideOK_congr (fun _ _ => rfl) hω]
  simp only [tested_congr (fun _ _ => rfl) hω]

theorem surv_eq_iff (hh : 0 ≤ X.h) (ω : Inner (Fin n) j) : surv X σ A b y ω = G ↔
    Cond X σ G A b y ω ∧ (∀ i ∈ G, Confined (10 * X.s) (fstArm A ω i)) ∧
      ∀ i ∈ G, Confined (10 * X.s) (sndArm y ω i) := by
  unfold surv
  rw [survivors_eq_iff hh]
  constructor
  · rintro ⟨H, H'⟩
    exact ⟨⟨⟨H.sub, fun i hi => (H.legal i hi).anchor, H'⟩, fun i hi => (H.legal i hi).tests, H.sep⟩,
      fun i hi => (H.legal i hi).conf.1, fun i hi => (H.legal i hi).conf.2⟩
  · rintro ⟨⟨⟨H1, H2, H3⟩, H4, H5⟩, H6, H7⟩
    exact ⟨⟨H1, fun i hi => ⟨H2 i hi, ⟨H6 i hi, H7 i hi⟩, H4 i hi⟩, H5⟩, H3⟩

open Classical in
/-- **The weight on the event that `G` is the greatest good set.** -/
theorem full_join (hh : 0 ≤ X.h) :
    (if surv X σ A b y (join G θ ξ) = G then full X A b y (join G θ ξ) else 0) =
      envWeight X σ G A b y (outer G θ) *
        (inFst X G A y (outer G θ) (fun i => (ξ i).1) * inSnd X G b y (outer G θ) fun i => (ξ i).2) := by
  have hω : ∀ i ∉ G, join G θ ξ i = outer G θ i := fun i hi => join_of_notMem θ ξ hi
  have h1 := surv_eq_iff (X := X) (σ := σ) (G := G) (A := A) (b := b) (y := y) hh (join G θ ξ)
  rw [cond_join] at h1
  unfold envWeight
  by_cases hc : Cond X σ G A b y (outer G θ)
  · by_cases h2 : ∀ i ∈ G, Confined (10 * X.s) (fstArm A (join G θ ξ) i)
    · by_cases h3 : ∀ i ∈ G, Confined (10 * X.s) (sndArm y (join G θ ξ) i)
      · rw [if_pos (h1.2 ⟨hc, h2, h3⟩), if_pos hc]
        unfold full
        rw [pathWeight_split h2, pathWeight_split h3,
          outWeight_congr (fun i hi => fstArm_congr (hω i hi)) (fun _ _ => rfl),
          outWeight_congr (w := sndArm y (join G θ ξ)) (fun i hi => sndArm_congr rfl (hω i hi))
            (fun _ _ => rfl),
          inWeight_congr (fun i hi => fstArm_congr (hω i hi)),
          inWeight_congr (c := sndArm y (join G θ ξ)) (fun i hi => sndArm_congr rfl (hω i hi))]
        have h4 : (fun i : G => fstArm A (join G θ ξ) i) =
            Cut.consPath (fun i : G => A i) fun i => (ξ i).1 := funext fun i => fstArm_join i
        have h5 : (fun i : G => sndArm y (join G θ ξ) i) =
            Cut.consPath (fun i : G => y i) fun i => (ξ i).2 := funext fun i => sndArm_join i
        rw [h4, h5]
        unfold inFst inSnd
        ring
      · have h4 : inSnd X G b y (outer G θ) (fun i => (ξ i).2) = 0 := by
          refine inWeight_eq_zero fun h => h3 fun i hi => ?_
          rw [sndArm_join ⟨i, hi⟩]
          exact h ⟨i, hi⟩
        rw [if_neg fun h => h3 (h1.1 h).2.2, h4, mul_zero, mul_zero]
    · have h4 : inFst X G A y (outer G θ) (fun i => (ξ i).1) = 0 := by
        refine inWeight_eq_zero fun h => h2 fun i hi => ?_
        rw [fstArm_join ⟨i, hi⟩]
        exact h ⟨i, hi⟩
      rw [if_neg fun h => h2 (h1.1 h).2.1, h4, zero_mul, mul_zero]
  · rw [if_neg fun h => hc (h1.1 h).1, if_neg hc, zero_mul]

theorem measurable_inFst (hv : Measurable X.v) (ω : Inner (Fin n) j) : Measurable (inFst X G A y ω) :=
  measurable_inWeight hv _ _ _ _ G (c := fun _ => fstArm A ω) measurable_const y
    (Cut.measurable_consPath_right _)

theorem measurable_inSnd (hv : Measurable X.v) (ω : Inner (Fin n) j) : Measurable (inSnd X G b y ω) :=
  measurable_inWeight hv _ _ _ _ G (c := fun _ => sndArm y ω) measurable_const b
    (Cut.measurable_consPath_right _)

/-! ### The two expansions -/

/-- The sum of the weights of the first arms. -/
def sumFst (G : Finset (Fin n)) (U : Weights n j) (A y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  ∑ S ∈ G.powerset, U S (fstArm A ω) A y

/-- The sum of the weights of the second arms. -/
def sumSnd (G : Finset (Fin n)) (U : Weights n j) (b y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  ∑ S ∈ G.powerset, U S (sndArm y ω) y b

variable {U : Weights n j} {q : ℝ} {ω : Inner (Fin n) j}

theorem expansion_fst (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (H : Cond X σ G A b y ω) :
    ∫⁻ ξ, inFst X G A y ω ξ =
        (∏ i ∈ G, armKernel X.v X.L X.h X.m X.s Gᶜ (fstArm A ω) (A i) (y i)) * sumFst G U A y ω ∧
      ∀ D ⊆ G, ∀ PP : Finset (Finset (Fin n)), (∀ S, S ∈ PP ↔ S ⊆ G ∧ D ⊆ S) →
        ∑ S ∈ PP, U S (fstArm A ω) A y ≤ ENNReal.ofReal (q ^ D.card) * sumFst G U A y ω := by
  classical
  refine hU.integral (fstArm A ω) A y (fun i hi => ⟨(H.2.1 i hi).near_start, (H.2.1 i hi).first⟩)
    (fun i hi i' hi' hne => ⟨((H.1.2.1 i hi).2 i' hne.symm).1, H.2.2 i hi i' hi' hne⟩)
    (Or.inl fun i hi F hF hF' => ?_)
  refine le_trans (Finset.card_le_card fun i' hi' => ?_) (H.1.2.1 i hi).1.1
  exact Finset.mem_filter.2 ⟨H.1.1 (hF hi'), hF' i' hi'⟩

theorem expansion_snd (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) (H : Cond X σ G A b y ω) :
    ∫⁻ ξ, inSnd X G b y ω ξ =
        (∏ i ∈ G, armKernel X.v X.L X.h X.m X.s Gᶜ (sndArm y ω) (y i) (b i)) * sumSnd G U b y ω ∧
      ∀ D ⊆ G, ∀ PP : Finset (Finset (Fin n)), (∀ S, S ∈ PP ↔ S ⊆ G ∧ D ⊆ S) →
        ∑ S ∈ PP, U S (sndArm y ω) y b ≤ ENNReal.ofReal (q ^ D.card) * sumSnd G U b y ω := by
  classical
  refine hU.integral (sndArm y ω) y b (fun i hi => ⟨(H.2.1 i hi).near_end, (H.2.1 i hi).second⟩)
    (fun i hi i' hi' hne => ⟨H.2.2 i hi i' hi' hne, ((H.1.2.1 i hi).2 i' hne.symm).2⟩)
    (Or.inr fun i hi F hF hF' => ?_)
  refine le_trans (Finset.card_le_card fun i' hi' => ?_) (H.1.2.1 i hi).1.2
  exact Finset.mem_filter.2 ⟨H.1.1 (hF hi'), hF' i' hi'⟩

/-- **The integral over the arms in `G`.** -/
theorem lintegral_in (hv : Measurable X.v) (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U)
    (H : Cond X σ G A b y ω) :
    ∫⁻ ξ : G → (Fin j → Plane) × (Fin j → Plane),
        inFst X G A y ω (fun i => (ξ i).1) * inSnd X G b y ω (fun i => (ξ i).2) =
      (∏ i ∈ G, armPair X G A b y ω i (y i)) * (sumFst G U A y ω * sumSnd G U b y ω) := by
  rw [lintegral_pairs_mul (measurable_inFst hv ω) (measurable_inSnd hv ω), (expansion_fst hU H).1,
    (expansion_snd hU H).1]
  unfold armPair
  rw [Finset.prod_mul_distrib]
  ring

theorem lintegral_in_ne_top (hv : Measurable X.v) (hh : 0 < X.h) :
    ∫⁻ ξ : G → (Fin j → Plane) × (Fin j → Plane),
        inFst X G A y ω (fun i => (ξ i).1) * inSnd X G b y ω (fun i => (ξ i).2) ≠ ∞ := by
  rw [lintegral_pairs_mul (measurable_inFst hv ω) (measurable_inSnd hv ω)]
  exact ENNReal.mul_ne_top (lintegral_inWeight_ne_top hv hh _ _ G _ _ _)
    (lintegral_inWeight_ne_top hv hh _ _ G _ _ _)

/-! ### All arms -/

/-- An integral over the arms of both sides. -/
theorem pathInt_pathInt (hv : Measurable X.v) (A b y : Fin n → Plane)
    {Φ : (Fin n → Fin (j + 1) → Plane) → (Fin n → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    Cut.pathInt (energy X.v X.L X.m) X.h j A y (fun P =>
        Cut.pathInt (energy X.v X.L X.m) X.h j y b fun Q => Φ P Q) =
      ∫⁻ ω : Inner (Fin n) j, full X A b y ω * Φ (fstArm A ω) (sndArm y ω) := by
  have hU := measurable_energy (ι := Fin n) hv X.L X.m
  have h1 : Measurable fun ξ : Fin n → Fin j → Plane =>
      Cut.pathWeight (energy X.v X.L X.m) X.h (Cut.consPath A ξ) y :=
    (Cut.measurable_pathWeight hU X.h j y).comp (Cut.measurable_consPath_right A)
  have h2 : Measurable fun ζ : Fin n → Fin j → Plane =>
      Cut.pathWeight (energy X.v X.L X.m) X.h (Cut.consPath y ζ) b :=
    (Cut.measurable_pathWeight hU X.h j b).comp (Cut.measurable_consPath_right y)
  have h3 : Measurable fun p : (Fin n → Fin j → Plane) × (Fin n → Fin j → Plane) =>
      Φ (Cut.consPath A p.1) (Cut.consPath y p.2) :=
    hΦ.comp (((Cut.measurable_consPath_right A).comp measurable_fst).prodMk
      ((Cut.measurable_consPath_right y).comp measurable_snd))
  have h4 := lintegral_pairs (j := j) (κ := Fin n) (F := fun ξ ζ =>
    Cut.pathWeight (energy X.v X.L X.m) X.h (Cut.consPath A ξ) y *
      (Cut.pathWeight (energy X.v X.L X.m) X.h (Cut.consPath y ζ) b *
        Φ (Cut.consPath A ξ) (Cut.consPath y ζ)))
    ((h1.comp measurable_fst).mul ((h2.comp measurable_snd).mul h3))
  unfold Cut.pathInt full fstArm sndArm
  simp_rw [mul_assoc]
  refine Eq.trans (lintegral_congr fun ξ => ?_) h4.symm
  exact (lintegral_const_mul _ (h2.mul (h3.comp measurable_prodMk_left))).symm

theorem measurable_full (hv : Measurable X.v) (A b y : Fin n → Plane) :
    Measurable (full (j := j) X A b y) := by
  have hU := measurable_energy (ι := Fin n) hv X.L X.m
  exact ((Cut.measurable_pathWeight hU X.h j y).comp (measurable_fstArm (A := fun _ => A)
    measurable_const measurable_id)).mul ((Cut.measurable_pathWeight hU X.h j b).comp
      (measurable_sndArm (y := fun _ => y) measurable_const measurable_id))

theorem measurableSet_surv (hv : Measurable X.v) (hh : 0 ≤ X.h) (σ G : Finset (Fin n))
    (A b y : Fin n → Plane) : MeasurableSet {ω : Inner (Fin n) j | surv X σ A b y ω = G} := by
  have hP := measurable_fstArm (j := j) (A := fun _ => A) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  have hQ := measurable_sndArm (j := j) (y := fun _ => y) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  unfold surv
  simp_rw [survivors_eq_iff hh]
  exact (measurableSet_isGood hv _ _ _ _ _ _ hP hQ (b := fun _ => b) measurable_const σ G).inter
    (measurableSet_isClosed hv _ _ _ _ _ _ hP hQ (b := fun _ => b) measurable_const σ G)

open Classical in
/-- **The sum over the marks and over the greatest good set.** -/
theorem lintegral_full_mul (hv : Measurable X.v) (hh : 0 ≤ X.h) (A b y : Fin n → Plane)
    {Ψ : Finset (Fin n) → (Fin n → Fin (j + 1) → Plane) → (Fin n → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hΨ : ∀ σ, Measurable (Function.uncurry (Ψ σ))) :
    ∫⁻ ω : Inner (Fin n) j, full X A b y ω *
        ∑ σ, ENNReal.ofReal (markWeight X.α σ) * Ψ σ (fstArm A ω) (sndArm y ω) =
      ∑ σ, ∑ G, ∫⁻ θ, ∫⁻ ξ, (if surv X σ A b y (join G θ ξ) = G then full X A b y (join G θ ξ) else 0) *
        (ENNReal.ofReal (markWeight X.α σ) *
          Ψ σ (fstArm A (join G θ ξ)) (sndArm y (join G θ ξ))) := by
  have hP := measurable_fstArm (j := j) (A := fun _ => A) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  have hQ := measurable_sndArm (j := j) (y := fun _ => y) (ω := fun ω : Inner (Fin n) j => ω)
    measurable_const measurable_id
  have hm : ∀ σ G, Measurable fun ω : Inner (Fin n) j =>
      (if surv X σ A b y ω = G then full X A b y ω else 0) *
        (ENNReal.ofReal (markWeight X.α σ) * Ψ σ (fstArm A ω) (sndArm y ω)) := fun σ G =>
    (Measurable.ite (measurableSet_surv hv hh σ G A b y) (measurable_full hv A b y)
      measurable_const).mul (((hΨ σ).comp (hP.prodMk hQ)).const_mul _)
  have h1 : ∀ ω : Inner (Fin n) j, full X A b y ω *
        ∑ σ, ENNReal.ofReal (markWeight X.α σ) * Ψ σ (fstArm A ω) (sndArm y ω) =
      ∑ σ, ∑ G, (if surv X σ A b y ω = G then full X A b y ω else 0) *
        (ENNReal.ofReal (markWeight X.α σ) * Ψ σ (fstArm A ω) (sndArm y ω)) := by
    intro ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  simp_rw [h1]
  rw [lintegral_finset_sum _ fun σ _ => Finset.measurable_fun_sum _ fun G _ => hm σ G]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [lintegral_finset_sum _ fun G _ => hm σ G]
  exact Finset.sum_congr rfl fun G _ => lintegral_join G (hm σ G)

end BoseGas2D.Gas.Survive
