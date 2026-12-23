-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# The area swept out by a random walk in the plane

A walk with independent steps of the same law `ν` is realised on the space of all sequences of steps.
The area of the disks around its first `r` positions is a sum of the areas `newArea` that the single
positions add.

* First moment: from each newly covered point on, the walk comes back near this point as often as a
  walk that starts there. This gives `lintegral_walkArea_mul_occupation_le`.
* Exponential moment: the area that is added after the step `k` is at most the area of the walk that
  starts at the position `k`, which is independent of the steps before. This gives
  `lintegral_expArea_le_two`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Sausage

/-! ### Sequences of independent steps -/

/-- The law of a sequence of independent steps of law `ν`. -/
def walkLaw (ν : Measure Plane) [IsProbabilityMeasure ν] : Measure (ℕ → Plane) :=
  Measure.infinitePi fun _ => ν

instance (ν : Measure Plane) [IsProbabilityMeasure ν] : IsProbabilityMeasure (walkLaw ν) := by
  unfold walkLaw; infer_instance

/-- The sequence of the steps from step `k` on. -/
def shiftSteps (k : ℕ) (ω : ℕ → Plane) : ℕ → Plane := fun i => ω (k + i)

/-- The first `k` steps of the first sequence, followed by the second sequence. -/
def spliceSteps (k : ℕ) (p : (ℕ → Plane) × (ℕ → Plane)) : ℕ → Plane :=
  fun i => if i < k then p.1 i else p.2 (i - k)

theorem measurable_shiftSteps (k : ℕ) : Measurable (shiftSteps k) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (k + i)

theorem measurable_spliceSteps (k : ℕ) : Measurable (spliceSteps k) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold spliceSteps
  by_cases h : i < k
  · simpa [h, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : ℕ => Plane) i).comp
        (measurable_fst (β := ℕ → Plane))
  · simpa [h, Function.comp_def] using
      (measurable_pi_apply (X := fun _ : ℕ => Plane) (i - k)).comp
        (measurable_snd (α := ℕ → Plane))

theorem shiftSteps_spliceSteps (k : ℕ) (p : (ℕ → Plane) × (ℕ → Plane)) :
    shiftSteps k (spliceSteps k p) = p.2 := by
  funext i
  simp [shiftSteps, spliceSteps]

theorem spliceSteps_preimage_pi (k : ℕ) (s : Finset ℕ) (t : ℕ → Set Plane) :
    spliceSteps k ⁻¹' (Set.pi s t) =
      Set.pi (s.filter (· < k) : Finset ℕ) t ×ˢ
        Set.pi ((s.filter (¬ · < k)).image (· - k) : Finset ℕ) (fun i => t (k + i)) := by
  ext ⟨ω, ω'⟩
  simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_filter,
    Finset.mem_image, spliceSteps]
  constructor
  · intro h
    refine ⟨fun i hi => by simpa [hi.2] using h i hi.1, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    have := h i hi.1
    rw [ite_eq_right hi.2] at this
    rwa [show k + (i - k) = i by omega]
  · rintro ⟨h₁, h₂⟩ i hi
    by_cases hik : i < k
    · simpa [hik] using h₁ i ⟨hi, hik⟩
    · have := h₂ (i - k) ⟨i, ⟨hi, hik⟩, rfl⟩
      rw [show k + (i - k) = i by omega] at this
      simpa [hik] using this

variable (ν : Measure Plane) [IsProbabilityMeasure ν]

/-- The steps up to `k` and the steps after `k` are independent, and the latter have the same law as
the whole sequence. -/
theorem map_spliceSteps (k : ℕ) :
    ((walkLaw ν).prod (walkLaw ν)).map (spliceSteps k) = walkLaw ν := by
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => ν) fun s t ht => ?_
  rw [Measure.map_apply (measurable_spliceSteps k)
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i), spliceSteps_preimage_pi,
    Measure.prod_prod, walkLaw, Measure.infinitePi_pi _ (fun i _ => ht i),
    Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image,
    ← Finset.prod_filter_mul_prod_filter_not s (· < k)]
  · congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have := (Finset.mem_filter.1 hi).2
    rw [show k + (i - k) = i by omega]
  · intro i hi j hj hij
    have h₁ := (Finset.mem_filter.1 hi).2
    have h₂ := (Finset.mem_filter.1 hj).2
    simp only at hij
    omega

/-- The expectation of a function of the first `k` steps times a function of the later steps. -/
theorem lintegral_mul_shiftSteps (k : ℕ) {F G : (ℕ → Plane) → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) (hFk : ∀ p, F (spliceSteps k p) = F p.1) :
    ∫⁻ ω, F ω * G (shiftSteps k ω) ∂(walkLaw ν) =
      (∫⁻ ω, F ω ∂(walkLaw ν)) * ∫⁻ ω, G ω ∂(walkLaw ν) := by
  conv_lhs => rw [← map_spliceSteps ν k]
  rw [lintegral_map (f := fun ω => F ω * G (shiftSteps k ω))
    (hF.mul (hG.comp (measurable_shiftSteps k))) (measurable_spliceSteps k)]
  simp only [hFk, shiftSteps_spliceSteps]
  exact lintegral_prod_mul hF.aemeasurable hG.aemeasurable

/-! ### Positions, disks, areas -/

/-- The position after `k` steps. -/
def walkPos (ω : ℕ → Plane) (k : ℕ) : Plane := ∑ i ∈ Finset.range k, ω i

/-- The union of the disks around the first `k` positions. -/
def walkDisks (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : Set Plane :=
  ⋃ j ∈ Finset.range k, Metric.closedBall (walkPos ω j) R

/-- The part of the disk around the position `k` that is not covered before. -/
def newDisk (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : Set Plane :=
  Metric.closedBall (walkPos ω k) R \ walkDisks R k ω

/-- The area of the disks around the first `k` positions. -/
def walkArea (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : ℝ≥0∞ := volume (walkDisks R k ω)

/-- The area that the position `k` adds. -/
def newArea (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : ℝ≥0∞ := volume (newDisk R k ω)

/-- The number of the first `r` positions within the distance `R` of the start. -/
def occupation (R : ℝ) (r : ℕ) (ω : ℕ → Plane) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range r, (Metric.closedBall (0 : Plane) R).indicator 1 (walkPos ω j)

theorem measurable_walkPos (k : ℕ) : Measurable fun ω => walkPos ω k := by
  unfold walkPos
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem walkPos_add (ω : ℕ → Plane) (k j : ℕ) :
    walkPos ω (k + j) = walkPos ω k + walkPos (shiftSteps k ω) j := by
  simp [walkPos, shiftSteps, Finset.sum_range_add]

theorem walkPos_spliceSteps {k j : ℕ} (hj : j ≤ k) (p : (ℕ → Plane) × (ℕ → Plane)) :
    walkPos (spliceSteps k p) j = walkPos p.1 j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < k := (Finset.mem_range.1 hi).trans_le hj
  simp [spliceSteps, this]

theorem walkDisks_spliceSteps (R : ℝ) (k : ℕ) (p : (ℕ → Plane) × (ℕ → Plane)) :
    walkDisks R k (spliceSteps k p) = walkDisks R k p.1 := by
  refine iUnion₂_congr fun j hj => ?_
  rw [walkPos_spliceSteps (Finset.mem_range.1 hj).le]

theorem newArea_spliceSteps (R : ℝ) (k : ℕ) (p : (ℕ → Plane) × (ℕ → Plane)) :
    newArea R k (spliceSteps k p) = newArea R k p.1 := by
  rw [newArea, newDisk, walkDisks_spliceSteps, walkPos_spliceSteps le_rfl, newArea, newDisk]

theorem measurableSet_walkDisks (R : ℝ) (k : ℕ) (ω : ℕ → Plane) :
    MeasurableSet (walkDisks R k ω) :=
  Finset.measurableSet_biUnion _ fun _ _ => Metric.isClosed_closedBall.measurableSet

theorem measurableSet_newDisk (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : MeasurableSet (newDisk R k ω) :=
  Metric.isClosed_closedBall.measurableSet.diff (measurableSet_walkDisks R k ω)

theorem measurableSet_ball_graph (R : ℝ) (k : ℕ) :
    MeasurableSet {q : (ℕ → Plane) × Plane | q.2 ∈ Metric.closedBall (walkPos q.1 k) R} :=
  measurableSet_le (measurable_snd.dist ((measurable_walkPos k).comp measurable_fst))
    measurable_const

theorem measurableSet_walkDisks_graph (R : ℝ) (k : ℕ) :
    MeasurableSet {q : (ℕ → Plane) × Plane | q.2 ∈ walkDisks R k q.1} := by
  have : {q : (ℕ → Plane) × Plane | q.2 ∈ walkDisks R k q.1} =
      ⋃ j ∈ Finset.range k, {q | q.2 ∈ Metric.closedBall (walkPos q.1 j) R} := by
    ext q; simp [walkDisks]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_ball_graph R j

theorem measurable_walkArea (R : ℝ) (k : ℕ) : Measurable (walkArea R k) :=
  measurable_measure_prodMk_left (measurableSet_walkDisks_graph R k)

theorem measurable_newArea (R : ℝ) (k : ℕ) : Measurable (newArea R k) :=
  measurable_measure_prodMk_left
    ((measurableSet_ball_graph R k).diff (measurableSet_walkDisks_graph R k))

theorem measurable_occupation (R : ℝ) (r : ℕ) : Measurable (occupation R r) := by
  unfold occupation
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_one.indicator Metric.isClosed_closedBall.measurableSet).comp (measurable_walkPos j)

theorem walkDisks_succ (R : ℝ) (k : ℕ) (ω : ℕ → Plane) :
    walkDisks R (k + 1) ω = walkDisks R k ω ∪ newDisk R k ω := by
  rw [newDisk, union_sdiff_self, walkDisks, Finset.range_add_one, Finset.set_biUnion_insert,
    union_comm, walkDisks]

theorem walkDisks_mono (R : ℝ) {k l : ℕ} (hkl : k ≤ l) (ω : ℕ → Plane) :
    walkDisks R k ω ⊆ walkDisks R l ω :=
  biUnion_subset_biUnion_left fun _ hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hkl)

theorem walkArea_succ (R : ℝ) (k : ℕ) (ω : ℕ → Plane) :
    walkArea R (k + 1) ω = walkArea R k ω + newArea R k ω := by
  have hd : Disjoint (walkDisks R k ω) (newDisk R k ω) := disjoint_sdiff_right
  rw [walkArea, walkDisks_succ, measure_union hd (measurableSet_newDisk R k ω)]
  rfl

theorem walkArea_eq_sum (R : ℝ) (r : ℕ) (ω : ℕ → Plane) :
    walkArea R r ω = ∑ k ∈ Finset.range r, newArea R k ω := by
  induction r with
  | zero => simp [walkArea, walkDisks]
  | succ r ih => rw [walkArea_succ, ih, Finset.sum_range_succ]

theorem walkArea_le (R : ℝ) (r : ℕ) (ω : ℕ → Plane) :
    walkArea R r ω ≤ r * volume (Metric.closedBall (0 : Plane) R) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  simp [Measure.addHaar_closedBall_center]

theorem walkArea_ne_top (R : ℝ) (r : ℕ) (ω : ℕ → Plane) : walkArea R r ω ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne)
    (walkArea_le R r ω)

theorem newArea_ne_top (R : ℝ) (k : ℕ) (ω : ℕ → Plane) : newArea R k ω ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne

/-- The disks of a walk are covered by those of its first `k` positions and those of the walk that
starts at the position `k`. -/
theorem walkArea_le_add_shift (R : ℝ) (k r : ℕ) (ω : ℕ → Plane) :
    walkArea R r ω ≤ walkArea R k ω + walkArea R r (shiftSteps k ω) := by
  have hsub : walkDisks R r ω ⊆
      walkDisks R k ω ∪ (fun z => walkPos ω k + z) '' walkDisks R r (shiftSteps k ω) := by
    intro z hz
    simp only [walkDisks, mem_iUnion, Finset.mem_range, exists_prop] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    by_cases hjk : j < k
    · exact Or.inl (mem_biUnion (Finset.mem_range.2 hjk) hzj)
    · refine Or.inr ⟨z - walkPos ω k, ?_, by simp⟩
      refine mem_biUnion (x := j - k) (Finset.mem_range.2 (by omega)) ?_
      rw [show j = k + (j - k) by omega, walkPos_add] at hzj
      rw [mem_closedBall_iff_norm] at hzj ⊢
      rwa [sub_sub]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [walkArea, walkArea, image_add_left, measure_preimage_add]

/-! ### The law of a position -/

/-- One more step convolves the law of the position with the law of the steps. -/
theorem map_walkPos_succ (k : ℕ) :
    (walkLaw ν).map (fun ω => walkPos ω (k + 1)) =
      ((walkLaw ν).map fun ω => walkPos ω k).conv ν := by
  have hν : (walkLaw ν).map (fun ω => ω 0) = ν := Measure.infinitePi_map_eval _ 0
  have h0 : Measurable fun ω : ℕ → Plane => ω 0 := measurable_pi_apply 0
  refine Eq.trans ?_ (congrArg ((walkLaw ν).map fun ω => walkPos ω k).conv hν)
  rw [Measure.conv, Measure.map_prod_map _ _ (measurable_walkPos k) h0,
    Measure.map_map (by fun_prop) ((measurable_walkPos k).prodMap h0)]
  conv_lhs => rw [← map_spliceSteps ν k]
  rw [Measure.map_map (measurable_walkPos _) (measurable_spliceSteps k)]
  congr 1
  funext p
  simp only [Function.comp_apply, Prod.map]
  rw [walkPos_add, walkPos_spliceSteps le_rfl, shiftSteps_spliceSteps]
  simp [walkPos]

/-! ### The first moment -/

theorem pairwiseDisjoint_newDisk (R : ℝ) (ω : ℕ → Plane) (s : Set ℕ) :
    s.PairwiseDisjoint fun k => newDisk R k ω := by
  have key : ∀ k l, k < l → Disjoint (newDisk R k ω) (newDisk R l ω) := fun k l hkl =>
    disjoint_sdiff_right.mono_left (sdiff_subset.trans
      (subset_biUnion_of_mem (u := fun j => Metric.closedBall (walkPos ω j) R)
        (Finset.mem_coe.2 (Finset.mem_range.2 hkl))))
  intro k _ l _ hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact key k l h
  · exact (key l k h).symm

/-- The number of the first `n` positions within the distance `R` of `z`. -/
def visits (R : ℝ) (n : ℕ) (ω : ℕ → Plane) (z : Plane) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, (Metric.closedBall (walkPos ω i) R).indicator 1 z

/-- If the position `k` is close to `z`, then every return to this position is a visit near `z`. -/
theorem occupation_shift_le_visits (R : ℝ) {k r : ℕ} (hk : k < r) (ω : ℕ → Plane) {z : Plane}
    (hz : z ∈ Metric.closedBall (walkPos ω k) R) :
    occupation R r (shiftSteps k ω) ≤ visits (2 * R) (2 * r) ω z := by
  calc occupation R r (shiftSteps k ω)
      ≤ ∑ j ∈ Finset.range r, (Metric.closedBall (walkPos ω (k + j)) (2 * R)).indicator 1 z := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases h : walkPos (shiftSteps k ω) j ∈ Metric.closedBall (0 : Plane) R
        · have : z ∈ Metric.closedBall (walkPos ω (k + j)) (2 * R) := by
            rw [mem_closedBall_iff_norm] at hz ⊢
            rw [mem_closedBall_zero_iff] at h
            rw [walkPos_add, ← sub_sub]
            exact (norm_sub_le _ _).trans (by linarith)
          simp [indicator_of_mem h, indicator_of_mem this]
        · simp [indicator_of_notMem h]
    _ = ∑ i ∈ Finset.Ico k (k + r), (Metric.closedBall (walkPos ω i) (2 * R)).indicator 1 z := by
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    _ ≤ visits (2 * R) (2 * r) ω z := by
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        exact Finset.mem_range.2 (by omega)

theorem lintegral_visits (R : ℝ) (n : ℕ) (ω : ℕ → Plane) :
    ∫⁻ z, visits R n ω z = n * volume (Metric.closedBall (0 : Plane) R) := by
  unfold visits
  rw [lintegral_finsetSum _ fun i _ =>
    measurable_one.indicator Metric.isClosed_closedBall.measurableSet]
  simp only [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet,
    Measure.addHaar_closedBall_center, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Every newly covered point is visited again as often as the start of the later walk. -/
theorem sum_newArea_mul_occupation_le (R : ℝ) (r : ℕ) (ω : ℕ → Plane) :
    ∑ k ∈ Finset.range r, newArea R k ω * occupation R r (shiftSteps k ω) ≤
      (2 * r : ℕ) * volume (Metric.closedBall (0 : Plane) (2 * R)) := by
  calc ∑ k ∈ Finset.range r, newArea R k ω * occupation R r (shiftSteps k ω)
      ≤ ∑ k ∈ Finset.range r, ∫⁻ z in newDisk R k ω, visits (2 * R) (2 * r) ω z := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_comm, newArea, ← setLIntegral_const]
        exact setLIntegral_mono' (measurableSet_newDisk R k ω) fun z hz =>
          occupation_shift_le_visits R (Finset.mem_range.1 hk) ω hz.1
    _ = ∫⁻ z in ⋃ k ∈ Finset.range r, newDisk R k ω, visits (2 * R) (2 * r) ω z :=
        (lintegral_biUnion_finset (pairwiseDisjoint_newDisk R ω _)
          (fun k _ => measurableSet_newDisk R k ω) _).symm
    _ ≤ ∫⁻ z, visits (2 * R) (2 * r) ω z := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_visits _ _ _

/-- **The first moment of the swept area.** -/
theorem lintegral_walkArea_mul_occupation_le (R : ℝ) (r : ℕ) :
    (∫⁻ ω, walkArea R r ω ∂(walkLaw ν)) * (∫⁻ ω, occupation R r ω ∂(walkLaw ν)) ≤
      (2 * r : ℕ) * volume (Metric.closedBall (0 : Plane) (2 * R)) := by
  have hmeas : ∀ k, Measurable fun ω => newArea R k ω * occupation R r (shiftSteps k ω) :=
    fun k => (measurable_newArea R k).mul
      ((measurable_occupation R r).comp (measurable_shiftSteps k))
  calc (∫⁻ ω, walkArea R r ω ∂(walkLaw ν)) * (∫⁻ ω, occupation R r ω ∂(walkLaw ν))
      = ∑ k ∈ Finset.range r,
          ∫⁻ ω, newArea R k ω * occupation R r (shiftSteps k ω) ∂(walkLaw ν) := by
        simp only [walkArea_eq_sum]
        rw [lintegral_finsetSum _ fun k _ => measurable_newArea R k, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [lintegral_mul_shiftSteps ν k (measurable_newArea R k) (measurable_occupation R r)
          (newArea_spliceSteps R k)]
    _ = ∫⁻ ω, ∑ k ∈ Finset.range r,
          newArea R k ω * occupation R r (shiftSteps k ω) ∂(walkLaw ν) :=
        (lintegral_finsetSum _ fun k _ => hmeas k).symm
    _ ≤ ∫⁻ _, (2 * r : ℕ) * volume (Metric.closedBall (0 : Plane) (2 * R)) ∂(walkLaw ν) :=
        lintegral_mono fun ω => sum_newArea_mul_occupation_le R r ω
    _ = _ := by simp

/-! ### The exponential moment -/

/-- The exponential of the swept area. -/
def expArea (c R : ℝ) (r : ℕ) (ω : ℕ → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (c * (walkArea R r ω).toReal))

theorem measurable_expArea (c R : ℝ) (r : ℕ) : Measurable (expArea c R r) :=
  (Real.measurable_exp.comp ((measurable_walkArea R r).ennreal_toReal.const_mul c)).ennreal_ofReal

/-- A discrete form of `exp(c a) - 1 = ∫ c exp(c (a - s)) ds`. -/
theorem exp_le_one_add_sum {c : ℝ} (hc : 0 ≤ c) (r : ℕ) (a d b : ℕ → ℝ) (ha : a 0 = 0)
    (hd : ∀ k, 0 ≤ d k) (hs : ∀ k, a (k + 1) = a k + d k) (hb : ∀ k, a r ≤ a k + b k) :
    Real.exp (c * a r) ≤ 1 + ∑ k ∈ Finset.range r, c * (d k * Real.exp (c * b k)) := by
  have htel := Finset.sum_range_sub' (fun k => Real.exp (c * (a r - a k))) r
  simp only [ha, sub_zero, sub_self, mul_zero, Real.exp_zero] at htel
  have hle : ∑ k ∈ Finset.range r,
      (Real.exp (c * (a r - a k)) - Real.exp (c * (a r - a (k + 1)))) ≤
        ∑ k ∈ Finset.range r, c * (d k * Real.exp (c * b k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h₁ : Real.exp (c * (a r - a (k + 1))) =
        Real.exp (c * (a r - a k)) * Real.exp (-(c * d k)) := by
      rw [← Real.exp_add, hs k]; ring_nf
    have h₂ : 1 - Real.exp (-(c * d k)) ≤ c * d k := by
      linarith [Real.add_one_le_exp (-(c * d k))]
    have h₃ : Real.exp (c * (a r - a k)) ≤ Real.exp (c * b k) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hb k]) hc)
    have h₄ : 0 ≤ c * d k := mul_nonneg hc (hd k)
    calc Real.exp (c * (a r - a k)) - Real.exp (c * (a r - a (k + 1)))
        = Real.exp (c * (a r - a k)) * (1 - Real.exp (-(c * d k))) := by rw [h₁]; ring
      _ ≤ Real.exp (c * (a r - a k)) * (c * d k) :=
          mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
      _ ≤ Real.exp (c * b k) * (c * d k) := mul_le_mul_of_nonneg_right h₃ h₄
      _ = c * (d k * Real.exp (c * b k)) := by ring
  linarith

theorem expArea_le_one_add_sum {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (r : ℕ) (ω : ℕ → Plane) :
    expArea c R r ω ≤ 1 + ∑ k ∈ Finset.range r,
      ENNReal.ofReal c * (newArea R k ω * expArea c R r (shiftSteps k ω)) := by
  have h := exp_le_one_add_sum hc r (fun k => (walkArea R k ω).toReal)
    (fun k => (newArea R k ω).toReal) (fun k => (walkArea R r (shiftSteps k ω)).toReal)
    (by simp [walkArea, walkDisks]) (fun k => ENNReal.toReal_nonneg)
    (fun k => by
      rw [walkArea_succ, ENNReal.toReal_add (walkArea_ne_top R k ω) (newArea_ne_top R k ω)])
    (fun k => by
      rw [← ENNReal.toReal_add (walkArea_ne_top R k ω) (walkArea_ne_top R r _)]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨walkArea_ne_top R k ω, walkArea_ne_top R r _⟩)
        (walkArea_le_add_shift R k r ω))
  have hnn : ∀ k ∈ Finset.range r, 0 ≤ c * ((newArea R k ω).toReal *
      Real.exp (c * (walkArea R r (shiftSteps k ω)).toReal)) := fun k _ => by positivity
  refine (ENNReal.ofReal_le_ofReal h).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg hnn), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg hnn]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (newArea_ne_top R k ω)]
  rfl

theorem lintegral_expArea_ne_top {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (r : ℕ) :
    ∫⁻ ω, expArea c R r ω ∂(walkLaw ν) ≠ ∞ := by
  set B : ℝ≥0∞ := r * volume (Metric.closedBall (0 : Plane) R) with hB
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top (by simp) measure_closedBall_lt_top.ne
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp (c * B.toReal))) (by simp) ?_
  calc ∫⁻ ω, expArea c R r ω ∂(walkLaw ν)
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (c * B.toReal)) ∂(walkLaw ν) :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hBt (walkArea_le R r ω)) hc))
    _ = _ := by simp

/-- **Exponential moments of the swept area** on the scale of its first moment. -/
theorem lintegral_expArea_le_two {c : ℝ} (hc : 0 ≤ c) (R : ℝ) (r : ℕ)
    (h : ENNReal.ofReal c * ∫⁻ ω, walkArea R r ω ∂(walkLaw ν) ≤ 2⁻¹) :
    ∫⁻ ω, expArea c R r ω ∂(walkLaw ν) ≤ 2 := by
  set X := ∫⁻ ω, expArea c R r ω ∂(walkLaw ν) with hX
  have hXt : X ≠ ∞ := lintegral_expArea_ne_top ν hc R r
  have hmeas : ∀ k, Measurable fun ω => newArea R k ω * expArea c R r (shiftSteps k ω) :=
    fun k => (measurable_newArea R k).mul
      ((measurable_expArea c R r).comp (measurable_shiftSteps k))
  have key : X ≤ 1 + 2⁻¹ * X := by
    calc X ≤ ∫⁻ ω, (1 + ∑ k ∈ Finset.range r,
          ENNReal.ofReal c * (newArea R k ω * expArea c R r (shiftSteps k ω))) ∂(walkLaw ν) :=
          lintegral_mono fun ω => expArea_le_one_add_sum hc R r ω
      _ = 1 + ENNReal.ofReal c * (∫⁻ ω, walkArea R r ω ∂(walkLaw ν)) * X := by
          rw [lintegral_add_left measurable_const,
            lintegral_finsetSum _ fun k _ => (hmeas k).const_mul _]
          simp only [walkArea_eq_sum]
          rw [lintegral_finsetSum _ fun k _ => measurable_newArea R k, Finset.mul_sum,
            Finset.sum_mul]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [lintegral_const_mul _ (hmeas k),
              lintegral_mul_shiftSteps ν k (measurable_newArea R k) (measurable_expArea c R r)
                (newArea_spliceSteps R k), mul_assoc]
      _ ≤ 1 + 2⁻¹ * X := by gcongr
  have hreal := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_mul] at hreal
  simp only [ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal
  rw [← ENNReal.ofReal_toReal hXt, ← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end BoseGas2D.Gas.Sausage
