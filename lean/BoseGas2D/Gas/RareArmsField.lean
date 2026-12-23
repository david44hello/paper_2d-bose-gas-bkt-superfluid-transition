-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsConf
public import BoseGas2D.Gas.RareArmsAtom
public import BoseGas2D.Gas.RareArmsLimit
public import BoseGas2D.Gas.GridLaw

/-!
# The gas without mixing

Without mixing a particle stays on the torus or in its state for the whole period. The partition
function of such a gas is bounded by the partition functions with a field on the torus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

open LoopBounds

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

omit [Fintype σ] [DecidableEq σ] in
instance : MeasurableSingletonClass (Site σ) where
  measurableSet_singleton ξ := by
    rcases ξ with x | s
    · rw [← image_singleton]; exact (measurableSet_singleton x).inl_image
    · rw [← image_singleton]; exact (MeasurableSet.of_discrete (s := {s})).inr_image

/-- A leg on the torus. -/
def inlLeg {j : ℕ} (w : Fin (j + 1) → Plane) : Fin (j + 1) → Site σ := fun k => Sum.inl (w k)

/-- The leg of a particle that waits in the state `s`. -/
def waitLeg (j : ℕ) (s : σ) : Fin (j + 1) → Site σ := fun _ => Sum.inr s

/-- The legs on the torus and those that wait in a state of `T`. -/
def goodLegs (T : Finset σ) (j : ℕ) : Set (Fin (j + 1) → Site σ) :=
  (univ.pi fun _ => range Sum.inl) ∪ ⋃ s ∈ T, {waitLeg j s}

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_inlLeg (j : ℕ) : Measurable (inlLeg (σ := σ) (j := j)) :=
  measurable_pi_iff.2 fun k => measurable_inl.comp (measurable_pi_apply k)

theorem siteM_restrict_inl (L : ℝ) : (siteM L σ).restrict (range Sum.inl) =
    ((volume : Measure Plane).restrict (cell L)).map Sum.inl := by
  have hr : MeasurableSet (range (Sum.inl : Plane → Site σ)) := measurableSet_range_inl
  unfold siteM
  rw [Measure.restrict_add, Measure.restrict_map measurable_inl hr,
    Measure.restrict_map measurable_inr hr]
  have h1 : (Sum.inl ⁻¹' range (Sum.inl : Plane → Site σ)) = univ := by simp
  have h2 : (Sum.inr ⁻¹' range (Sum.inl : Plane → Site σ)) = (∅ : Set σ) := by
    ext s; simp
  rw [h1, h2]
  simp

theorem siteM_singleton (L : ℝ) (s : σ) : siteM L σ {Sum.inr s} = 1 := by
  have hs : MeasurableSet ({Sum.inr s} : Set (Site σ)) := measurableSet_singleton _
  have h1 : (Sum.inl ⁻¹' ({Sum.inr s} : Set (Site σ))) = (∅ : Set Plane) := by ext x; simp
  have h2 : (Sum.inr ⁻¹' ({Sum.inr s} : Set (Site σ))) = {s} := by ext s'; simp
  unfold siteM
  rw [Measure.add_apply, Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs,
    h1, h2]
  simp

theorem measurableSet_goodLegs (T : Finset σ) (j : ℕ) : MeasurableSet (goodLegs T j) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_range_inl).union
    (T.measurableSet_biUnion fun _ _ => measurableSet_singleton _)

instance (L : ℝ) (j : ℕ) : IsFiniteMeasure (cellLegs L j) := by unfold cellLegs; infer_instance

/-- The law of the legs, restricted to the good ones. -/
theorem siteLegs_restrict (L : ℝ) (j : ℕ) (T : Finset σ) :
    (siteLegs L σ j).restrict (goodLegs T j) =
      addPoints ((cellLegs L j).map inlLeg) (waitLeg j) T := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [goodLegs, addPoints, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty,
      Finset.sum_empty, add_zero]
    rw [Measure.restrict_pi_pi]
    simp_rw [siteM_restrict_inl]
    unfold cellLegs
    exact (Measure.pi_map_pi (f := fun _ : Fin (j + 1) => (Sum.inl : Plane → Site σ))
      fun _ => measurable_inl.aemeasurable).symm
  | insert s T hs ih =>
    have h1 : goodLegs (insert s T) j = goodLegs T j ∪ {waitLeg j s} := by
      unfold goodLegs
      rw [Finset.set_biUnion_insert, union_assoc, union_comm {waitLeg j s}]
    have h2 : Disjoint (goodLegs T j) {waitLeg j s} := by
      rw [disjoint_singleton_right]
      rintro (h | h)
      · obtain ⟨x, hx⟩ := h 0 (mem_univ _)
        exact Sum.inl_ne_inr hx
      · simp only [mem_iUnion, mem_singleton_iff, exists_prop] at h
        obtain ⟨s', hs', h⟩ := h
        have h3 : (Sum.inr s : Site σ) = Sum.inr s' := congrFun h 0
        exact hs (Sum.inr_injective h3 ▸ hs')
    have h3 : siteLegs L σ j {waitLeg j s} = 1 := by
      rw [Measure.pi_singleton]
      exact Finset.prod_eq_one fun k _ => siteM_singleton L s
    rw [h1, Measure.restrict_union h2 (measurableSet_singleton _), ih, Measure.restrict_singleton, h3,
      one_smul]
    unfold addPoints
    rw [Finset.sum_insert hs, add_comm (Measure.dirac (waitLeg j s)), ← add_assoc]

/-- A partition function after a map of the paths. -/
theorem part_map {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S'] {ν : Measure S}
    [IsFiniteMeasure ν] {f : S → S'} (hf : Measurable f) {M : S' → S' → ℝ≥0∞} {E : S' → S' → ℝ}
    (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E)) (n : ℕ) :
    part (ν.map f) M E n = part ν (fun x y => M (f x) (f y)) (fun x y => E (f x) (f y)) n := by
  rw [part_eq_gasWeight, part_eq_gasWeight]
  congr 1
  have h1 : (Measure.pi fun _ : Fin n => ν.map f) =
      (Measure.pi fun _ : Fin n => ν).map fun w i => f (w i) :=
    (Measure.pi_map_pi (f := fun _ : Fin n => f) fun _ => hf.aemeasurable).symm
  rw [h1, lintegral_map (measurable_gasWeight hM hE n) (by fun_prop)]
  rfl

/-- The second path may be restricted, too. -/
theorem part_indicator {S : Type*} [MeasurableSpace S] {ν : Measure S} {M : S → S → ℝ≥0∞}
    (E : S → S → ℝ) {R : Set S} (h : ∀ x ∉ R, ∀ y, M x y = 0) (n : ℕ) :
    part ν M E n = part ν (fun x y => M x y * R.indicator 1 y) E n := by
  rw [part_eq_gasWeight, part_eq_gasWeight]
  congr 1
  refine lintegral_congr fun w => ?_
  unfold gasWeight links
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finset.prod_mul_distrib, Equiv.prod_comp π fun i => R.indicator 1 (w i)]
  by_cases hw : ∀ i, w i ∈ R
  · have h1 : ∏ i, R.indicator (1 : S → ℝ≥0∞) (w i) = 1 :=
      Finset.prod_eq_one fun i _ => indicator_of_mem (hw i) _
    rw [h1, mul_one]
  · push Not at hw
    obtain ⟨i, hi⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (h _ hi _), zero_mul]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
/-- Steps without mixing keep a leg on the torus or in its state. -/
theorem legProd_field_eq_zero {L h : ℝ} {ω : Plane → ℝ≥0∞} {b : σ → ℝ≥0∞} {j : ℕ}
    {ξ : Fin (j + 1) → Site σ} (hξ : ξ ∉ goodLegs Finset.univ j) (ξ' : Fin (j + 1) → Site σ) :
    legProd (fun _ => fieldStep L h ω b) ξ ξ' = 0 := by
  by_contra hne
  refine hξ ?_
  have hstep : ∀ k : Fin j, fieldStep L h ω b (ξ k.castSucc) (ξ k.succ) ≠ 0 := by
    intro k h0
    refine hne ?_
    unfold legProd
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, zero_mul]
  rcases h0 : ξ 0 with x | s
  · left
    intro k _
    induction k using Fin.induction with
    | zero => exact ⟨x, h0.symm⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih (mem_univ _)
      have h1 := hstep k
      rw [← hy] at h1
      rcases h2 : ξ k.succ with z | s
      · exact ⟨z, rfl⟩
      · rw [h2, fieldStep_inl_inr] at h1; exact absurd rfl h1
  · right
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_singleton_iff]
    refine ⟨s, funext fun k => ?_⟩
    change ξ k = Sum.inr s
    induction k using Fin.induction with
    | zero => exact h0
    | succ k ih =>
      have h1 := hstep k
      rw [ih] at h1
      rcases h2 : ξ k.succ with z | s'
      · rw [h2, fieldStep_inr_inl] at h1; exact absurd rfl h1
      · rw [h2, fieldStep_inr_inr] at h1
        by_cases hs : s = s'
        · rw [hs]
        · rw [ite_eq_right hs] at h1; exact absurd rfl h1

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_sitePair {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ) :
    Measurable (Function.uncurry (sitePair v L h m : (Fin (j + 1) → Site σ) → _ → ℝ)) := by
  unfold sitePair Function.uncurry
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ => ?_) _
  have h1 : Measurable fun p : (Fin (j + 1) → Site σ) × (Fin (j + 1) → Site σ) => (p.1 k, p.2 k) := by
    fun_prop
  exact (measurable_pairPot hv L m).comp h1

theorem measurable_legField {L h : ℝ} {ω : Plane → ℝ≥0∞} (hω : Measurable ω) (b : σ → ℝ≥0∞) (j : ℕ) :
    Measurable (Function.uncurry (legProd (j := j) fun _ => fieldStep L h ω b)) :=
  measurable_legProd (g := fun _ => fieldStep L h ω b)
    (fun _ => measurable_fieldStep hω measurable_fst measurable_snd) measurable_fst measurable_snd

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_legFree (L h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry (legProd (j := j) fun _ => (freeStep L h : Site σ → Site σ → ℝ≥0∞))) :=
  measurable_legProd (g := fun _ => freeStep L h)
    (fun _ => measurable_freeStep measurable_fst measurable_snd) measurable_fst measurable_snd

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem sitePair_inlLeg (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {j : ℕ} (w w' : Fin (j + 1) → Plane) :
    sitePair v L h m (inlLeg w : Fin (j + 1) → Site σ) (inlLeg w') = legEnergy v L h m w w' := by
  simp [sitePair, legEnergy, inlLeg]

/-- **The gas without mixing**, bounded by gases on the torus. -/
theorem part_field_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ) {ω : Plane → ℝ≥0∞}
    (hω : Measurable ω) {b : σ → ℝ≥0∞} {D : ℕ → ℝ≥0∞} {ζ : ℝ≥0∞} {N : ℕ}
    (hD : ∀ n ≤ N, part (cellLegs L j) (fun w w' => legProd (fun _ => fieldStep L h ω b)
      (inlLeg w : Fin (j + 1) → Site σ) (inlLeg w')) (legEnergy v L h m) n ≤ D n)
    (hζ : ∀ n < N, D n ≤ ζ * D (n + 1)) (hb : ∀ s, 2 * (ζ * (b s ^ 2) ^ (j + 1)) ≤ 1) :
    ∀ n ≤ N, part (siteLegs L σ j) (legProd fun _ => fieldStep L h ω b) (sitePair v L h m) n ≤
      (∏ s, (1 + 2 * (ζ * (b s ^ 2) ^ (j + 1)))) * D n := by
  classical
  set M : (Fin (j + 1) → Site σ) → (Fin (j + 1) → Site σ) → ℝ≥0∞ :=
    legProd fun _ => fieldStep L h ω b with hMdef
  set R : Set (Fin (j + 1) → Site σ) := goodLegs Finset.univ j with hR
  have hMm : Measurable (Function.uncurry M) := measurable_legField hω b j
  have hzero : ∀ x ∉ R, ∀ y, M x y = 0 := fun x hx y => legProd_field_eq_zero hx y
  have hRm : MeasurableSet R := measurableSet_goodLegs _ _
  set M' : (Fin (j + 1) → Site σ) → (Fin (j + 1) → Site σ) → ℝ≥0∞ :=
    fun x y => M x y * R.indicator 1 y with hM'def
  have hM'm : Measurable (Function.uncurry M') :=
    hMm.mul ((measurable_one.indicator hRm).comp measurable_snd)
  have hwR : ∀ s, waitLeg j s ∈ R := fun s => Or.inr (by simp)
  have hval : ∀ s, M' (waitLeg j s) (waitLeg j s) = (b s ^ 2) ^ (j + 1) := by
    intro s
    rw [hM'def]
    simp only [indicator_of_mem (hwR s), Pi.one_apply, mul_one, hMdef, legProd, waitLeg,
      fieldStep_inr_inr, ite_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_succ]
  have hP : Function.Injective (waitLeg (σ := σ) j) := fun s s' hss =>
    Sum.inr_injective (congrFun hss 0)
  have hν : ∀ s, ((cellLegs L j).map inlLeg) {waitLeg (σ := σ) j s} = 0 := by
    intro s
    rw [Measure.map_apply (measurable_inlLeg j) (measurableSet_singleton _)]
    have h1 : inlLeg ⁻¹' {waitLeg (σ := σ) j s} = (∅ : Set (Fin (j + 1) → Plane)) := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hw
      exact Sum.inl_ne_inr (congrFun hw 0)
    rw [h1, measure_empty]
  have hMl : ∀ s, ∀ x ≠ waitLeg j s, M' (waitLeg j s) x = 0 := by
    intro s x hx
    by_cases hxR : x ∈ R
    · have h1 : fieldStep L h ω b (Sum.inr s) (x 0) = 0 := by
        rcases hxR with h2 | h2
        · obtain ⟨y, hy⟩ := h2 0 (mem_univ _)
          rw [← hy, fieldStep_inr_inl]
        · simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_singleton_iff] at h2
          obtain ⟨s', rfl⟩ := h2
          have hs : s ≠ s' := fun hs => hx (by rw [hs])
          rw [waitLeg, fieldStep_inr_inr, ite_eq_right hs]
      have h2 : M (waitLeg j s) x = 0 := by
        rw [hMdef, legProd]
        change _ * fieldStep L h ω b (Sum.inr s) (x 0) = 0
        rw [h1, mul_zero]
      rw [hM'def]
      simp only [h2, zero_mul]
    · rw [hM'def]
      simp only [indicator_of_notMem hxR, mul_zero]
  have hl : ∀ (s : σ) x, sitePair v L h m (waitLeg j s) x = 0 := fun s x => by
    simp [sitePair, waitLeg]
  have hr : ∀ (s : σ) x, sitePair v L h m x (waitLeg j s) = 0 := fun s x => by
    simp [sitePair, waitLeg]
  have hmap : ∀ n, part ((cellLegs L j).map inlLeg) M' (sitePair v L h m) n =
      part (cellLegs L j) (fun w w' => M (inlLeg w) (inlLeg w')) (legEnergy v L h m) n := by
    intro n
    rw [part_map (measurable_inlLeg j) hM'm (measurable_sitePair hv L h m j)]
    simp_rw [sitePair_inlLeg]
    have h1 : ∀ w : Fin (j + 1) → Plane, (inlLeg w : Fin (j + 1) → Site σ) ∈ R := fun w =>
      Or.inl fun k _ => ⟨w k, rfl⟩
    congr 1
    funext w w'
    rw [hM'def]
    simp only [indicator_of_mem (h1 w'), Pi.one_apply, mul_one]
  intro n hn
  rw [part_indicator _ hzero, part_restrict (R := R) _ hRm fun x hx y => by rw [hzero x hx, zero_mul],
    siteLegs_restrict]
  have := part_addPoints_le (M := M') hM'm (measurable_sitePair hv L h m j) hP
    (fun s => measurableSet_singleton _) hν hMl hl hr (D := D) (ζ := ζ) (N := N)
    (fun n hn => by rw [hmap]; exact hD n hn) hζ (fun s => by rw [hval]; exact hb s) Finset.univ n hn
  simp_rw [hval] at this
  exact this

/-! ### The gas on the torus -/

theorem legProd_field_inlLeg {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (ω : Plane → ℝ≥0∞)
    (b : σ → ℝ≥0∞) {j : ℕ} (w w' : Fin (j + 1) → Plane) :
    legProd (fun _ => fieldStep L h ω b) (inlLeg w : Fin (j + 1) → Site σ) (inlLeg w') =
      (∏ k, ω (w k)) * (∏ k : Fin j, ω (w k.succ)) * ω (w' 0) *
        legKernel (periodicHeat L h) w w' := by
  rw [Unfold.legKernel_split, Fin.prod_univ_castSucc]
  simp only [legProd, inlLeg, fieldStep_inl_inl, Finset.prod_mul_distrib, ofReal_periodicHeat hL hh]
  ring

/-- The field at the times of the grid. -/
theorem part_field_torus_le {v : ℝ → ℝ≥0∞} {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (m j n : ℕ)
    {ω : Plane → ℝ≥0∞} (b : σ → ℝ≥0∞) {W : Plane → ℝ}
    (hW : ∀ x, ω x ^ 2 ≤ ENNReal.ofReal (Real.exp (t / (j + 1) * W x))) :
    part (cellLegs L j) (fun w w' => legProd (fun _ => fieldStep L (t / (j + 1)) ω b)
      (inlLeg w : Fin (j + 1) → Site σ) (inlLeg w')) (legEnergy v L (t / (j + 1)) m) n ≤
      fieldGrid L t (fun X : Fin n → Plane => energy v L m X - ∑ i, W (X i)) j := by
  have hh : 0 < t / ((j : ℝ) + 1) := by positivity
  set h := t / ((j : ℝ) + 1) with hhdef
  unfold part fieldGrid
  refine mul_le_mul_right (lintegral_mono fun w => ?_) _
  simp only
  have hlink : ∀ π : Equiv.Perm (Fin n), links (fun w w' => legProd (fun _ => fieldStep L h ω b)
      (inlLeg w : Fin (j + 1) → Site σ) (inlLeg w')) π w =
        (∏ i, ∏ k, ω (w i k) ^ 2) * links (legKernel (periodicHeat L h)) π w := by
    intro π
    unfold links
    simp_rw [legProd_field_inlLeg hL hh]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Equiv.prod_comp π fun i => ω (w i 0), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_assoc, mul_comm _ (ω (w i 0)), ← Fin.prod_univ_succ fun k => ω (w i k),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (sq _).symm
  simp_rw [hlink]
  rw [← Finset.mul_sum]
  have h1 : ∏ i, ∏ k, ω (w i k) ^ 2 ≤ ENNReal.ofReal (Real.exp (h * ∑ k, ∑ i, W (w i k))) := by
    calc ∏ i, ∏ k, ω (w i k) ^ 2 ≤ ∏ i, ∏ k, ENNReal.ofReal (Real.exp (h * W (w i k))) :=
          Finset.prod_le_prod fun i _ => Finset.prod_le_prod fun k _ => hW _
      _ = _ := by
          simp_rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
            ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
            ← Finset.mul_sum]
          rw [Finset.sum_comm]
  calc (∏ i, ∏ k, ω (w i k) ^ 2) * (∑ π : Equiv.Perm (Fin n),
        links (legKernel (periodicHeat L h)) π w) *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w))
      ≤ ENNReal.ofReal (Real.exp (h * ∑ k, ∑ i, W (w i k))) * (∑ π : Equiv.Perm (Fin n),
        links (legKernel (periodicHeat L h)) π w) *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := by gcongr
    _ = _ := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm,
          Unfold.pairSum_legEnergy]
        congr 3
        rw [Finset.sum_sub_distrib]
        ring

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem legProd_free_eq_zero {L h : ℝ} {j : ℕ} {ξ : Fin (j + 1) → Site σ}
    (hξ : ξ ∉ goodLegs (∅ : Finset σ) j) (ξ' : Fin (j + 1) → Site σ) :
    legProd (fun _ => freeStep L h) ξ ξ' = 0 := by
  simp only [goodLegs, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, Set.mem_pi,
    mem_univ, true_implies, not_forall] at hξ
  obtain ⟨k, hk⟩ := hξ
  rcases h0 : ξ k with x | s
  · exact absurd ⟨x, h0.symm⟩ hk
  · unfold legProd
    beta_reduce
    induction k using Fin.lastCases with
    | last => rw [h0, freeStep_inr_left, mul_zero]
    | cast k => rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [h0, freeStep_inr_left]), zero_mul]

/-- The gas of legs without mixing and without field. -/
theorem part_free_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m j n : ℕ) : part (siteLegs L σ j) (legProd fun _ => freeStep L (1 / T / (j + 1)))
      (sitePair v L (1 / T / (j + 1)) m) n = gridPart v L T m j n := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  set h := 1 / T / ((j : ℝ) + 1) with hhdef
  have hMm := measurable_legFree (σ := σ) L h j
  rw [part_restrict _ (measurableSet_goodLegs (∅ : Finset σ) j) fun x hx y =>
    legProd_free_eq_zero hx y, siteLegs_restrict, addPoints, Finset.sum_empty, add_zero,
    part_map (measurable_inlLeg j) hMm (measurable_sitePair hv L h m j)]
  unfold gridPart
  rw [← hhdef, Unfold.part_planeLegs_eq v hv hL hh]
  simp_rw [sitePair_inlLeg]
  congr 1
  funext w w'
  rw [Unfold.legKernel_split]
  simp [legProd, inlLeg, ofReal_periodicHeat hL hh]

end BoseGas2D.Gas.RareArms
