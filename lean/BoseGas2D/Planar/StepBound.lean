-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Step
public import BoseGas2D.Planar.Laws

/-!
# Proof of Lemma 3.1

The probability of an error at a center is split into four parts: marks that are too far apart,
missed votes, false votes, and wrong rounding.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r)

/-! ### What the events and data depend on -/

lemma k_congr_error {m : Mask n} {x : Vertex n} {s : ℕ} {ξ ξ' : Edge n → ℝ}
    (h : ∀ e ∈ edgeBall x s, ξ e = ξ' e) {y : Vertex n} (hy : supDist y x + r ≤ s) :
    S.k m ξ y = S.k m ξ' y :=
  S.local_k m m ξ ξ' y fun e he => ⟨rfl, h e (by
    have := supDist_triangle e.1 y x
    simp only [edgeBall, mem_setOf_eq]; omega)⟩

lemma dependsOn_mark (m : Mask n) (x : Vertex n) {s : ℕ} (hs : 2 * r ≤ s) :
    DependsOn (· ∈ S.mark m x) (edgeBall x s) := fun ξ ξ' h => by
  refine propext (exists_congr fun y => and_congr_right fun hy => ?_)
  rw [S.k_congr_error h (by omega)]

omit [NeZero n] in
lemma dependsOn_localData [NeZero n] (x : Vertex n) {t s : ℕ} (hs : t + 1 ≤ s) :
    DependsOn (fun ξ : Edge n → ℝ => localize x t (faceData ξ)) (edgeBall x s) := fun ξ ξ' h =>
  localize_congr fun y hy => faceData_congr fun e he => h e (by
    have := supDist_triangle e.1 y x
    simp only [edgeBall, mem_setOf_eq]; omega)

lemma mem_wide_congr {m m' : Mask n} {z : Vertex n} {ξ ξ' : Edge n → ℝ}
    (h : ∀ u, supDist u z ≤ 300 * r → S.k m ξ u = S.k m' ξ' u) :
    ξ ∈ S.wide m z ↔ ξ' ∈ S.wide m' z := by
  refine exists_congr fun u => exists_congr fun u' => ?_
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨h u c ▸ a, h u' d ▸ b, c, d, e⟩
  · rintro ⟨a, b, c, d, e⟩; exact ⟨(h u c).symm ▸ a, (h u' d).symm ▸ b, c, d, e⟩

lemma patchCharge_congr {m m' : Mask n} {z : Vertex n} {ξ ξ' : Edge n → ℝ}
    (h : ∀ u, supDist u z ≤ 300 * r → S.k m ξ u = S.k m' ξ' u) :
    S.patchCharge m z ξ = S.patchCharge m' z ξ' :=
  Finset.sum_congr rfl fun u hu => h u (mem_ball.1 hu)

lemma mem_neutral_congr {m m' : Mask n} {z : Vertex n} {ξ ξ' : Edge n → ℝ}
    (h : ∀ u, supDist u z ≤ 300 * r → S.k m ξ u = S.k m' ξ' u) :
    ξ ∈ S.neutral m z ↔ ξ' ∈ S.neutral m' z := by
  refine and_congr (not_congr (S.mem_wide_congr h)) (or_congr ?_ (by rw [S.patchCharge_congr h]))
  constructor
  · intro H u a b; exact H u ((h u b).symm ▸ a) b
  · intro H u a b; exact H u (h u b ▸ a) b

/-! ### The posterior -/

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ}

lemma isPosterior (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (m : Mask n) (z : Vertex n) :
    IsPosterior (errorMeasure ν m) (patchData r z) (S.neutral m z) (S.posterior ν m z) := by
  classical
  set m' := truncMask z (305 * r) m with hm'
  have hmm : ∀ e ∈ edgeBall z (305 * r), m e = m' e := fun e he => by
    simp only [edgeBall, mem_setOf_eq] at he
    simp [hm', truncMask, he]
  have hP := hν.isProbability m'
  have hN : S.neutral m z = S.neutral m' z := by
    ext ξ
    exact S.mem_neutral_congr fun u hu => S.local_k m m' ξ ξ u fun e he =>
      ⟨hmm e (by have := supDist_triangle e.1 u z; simp only [edgeBall, mem_setOf_eq]; omega), rfl⟩
  have hex : ∃ p : (Vertex n → UnitAddCircle) → ℝ,
      IsPosterior (errorMeasure ν m') (patchData r z) (S.neutral m' z) p ∧ ∀ x, p (-x) = p x :=
    exists_posterior (measurable_patchData z) (S.measurableSet_neutral m' z)
      (hν.measurePreserving_neg m') measurable_neg (patchData_neg z)
      (S.neg_mem_neutral m' z) neg_neg
  have hp : IsPosterior (errorMeasure ν m') (patchData r z) (S.neutral m' z)
      (S.posterior ν m z) := by
    unfold posterior
    rw [dif_pos hex]
    exact hex.choose_spec.1
  have hdata : DependsOn (patchData (n := n) r z) (edgeBall z (305 * r)) :=
    dependsOn_localData z (by omega)
  refine ⟨hp.meas, hp.nonneg, hp.le_one, fun g hg hgb => ?_⟩
  have hD := measurable_patchData (n := n) (r := r) z
  have e₁ := hν.integral_congr_mask (F := fun ω => S.posterior ν m z (patchData r z ω) *
    g (patchData r z ω)) hmm ((hp.meas.comp hD).mul (hg.comp hD))
    fun ξ ξ' h => by simp only [hdata h]
  have e₂ := hν.integral_congr_mask (F := (S.neutral m z).indicator fun ω => g (patchData r z ω))
    hmm ((hg.comp hD).indicator (S.measurableSet_neutral m z)) ?_
  · rw [e₁, e₂, hN]
    exact hp.integral_eq g hg hgb
  · intro ξ ξ' h
    have h₁ := S.mem_neutral_congr (m := m) (m' := m) (z := z) (ξ := ξ) (ξ' := ξ') fun u hu =>
      S.k_congr_error h (by omega)
    have h₂ := hdata h
    by_cases a : ξ ∈ S.neutral m z
    · simp [a, h₁.1 a, h₂]
    · have a' : ξ' ∉ S.neutral m z := fun c => a (h₁.2 c)
      simp [a, a']

/-! ### The tests -/

/-- The test charge `⟨h_z, k⟩`. -/
def testCharge (a b : ℕ) (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) : ℝ :=
  ∑ x, cutoff r a b z x * (S.k m ξ x : ℝ)

lemma statistic_eq {a b : ℕ} {m : Mask n} {z : Vertex n} {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n) :
    S.statistic a b m z (faceData ξ) = S.testCharge a b m z ξ - S.testNoise a b m z ξ := by
  simp only [statistic, testCharge, testNoise, S.lift m ξ hξ, mul_sub, Finset.sum_sub_distrib]
  ring

lemma statistic_patchData {a b : ℕ} (hab : a < b) (hb : b + 1 ≤ 304) (m : Mask n) (z : Vertex n)
    (ξ : Edge n → ℝ) :
    S.statistic a b m z (patchData r z ξ) = S.statistic a b m z (faceData ξ) :=
  S.statistic_congr hab (fun _ _ => rfl) fun y hy => by
    have : supDist y z ≤ 304 * r := hy.trans (Nat.mul_le_mul_right r hb)
    simp [patchData, localize, this]

lemma testCharge_eq_patchCharge (hr : 0 < r) {a b : ℕ} (hab : a < b) (hb : b ≤ 300) {m : Mask n}
    {z : Vertex n} {ξ : Edge n → ℝ}
    (h : ∀ u, S.k m ξ u ≠ 0 → supDist u z ≤ 300 * r → supDist u z ≤ a * r) :
    S.testCharge a b m z ξ = S.patchCharge m z ξ := by
  have hbr : b * r ≤ 300 * r := Nat.mul_le_mul_right r hb
  unfold testCharge patchCharge
  push_cast
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun u hu => ?_) fun u hu => ?_
  · simp only [Finset.mem_sdiff, mem_ball, not_le] at hu
    rw [cutoff_eq_zero hab (by omega), zero_mul]
  · by_cases hk : S.k m ξ u = 0
    · simp [hk]
    · rw [cutoff_eq_one hr hab (h u hk (mem_ball.1 hu)), one_mul]

lemma testCharge_eq_zero {a b : ℕ} (hab : a < b) (hb : b ≤ 300) {m : Mask n}
    {z : Vertex n} {ξ : Edge n → ℝ}
    (h : ∀ u, S.k m ξ u ≠ 0 → supDist u z ≤ 300 * r → b * r ≤ supDist u z) :
    S.testCharge a b m z ξ = 0 := by
  have hbr : b * r ≤ 300 * r := Nat.mul_le_mul_right r hb
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hk : S.k m ξ u = 0
  · simp [hk]
  · rw [cutoff_eq_zero hab, zero_mul]
    by_cases hu : supDist u z ≤ 300 * r
    · exact h u hk hu
    · omega

lemma measurable_testNoise (a b : ℕ) (m : Mask n) (z : Vertex n) :
    Measurable (S.testNoise a b m z) := by
  have hE := fun e => measurable_pi_iff.1 (S.measurable_E m) e
  refine Finset.measurable_sum _ fun x _ => Measurable.const_mul ?_ _
  exact (((hE _).add (hE _)).sub (hE _)).sub (hE _)

omit [NeZero n] in
/-- Away from the ramp the transposed curl of a cutoff vanishes. -/
lemma cocurl_cutoff_eq_zero [NeZero n] (hr : 0 < r) {a b : ℕ} (hab : a < b) {z : Vertex n}
    {e : Edge n} (h : supDist e.1 z + 1 ≤ a * r) : cocurl (cutoff r a b z) e = 0 := by
  have h₁ : cutoff r a b z e.1 = 1 := cutoff_eq_one hr hab (by omega)
  obtain ⟨x, _ | _⟩ := e
  · have := supDist_triangle (x.1, x.2 - 1) x z
    have h₂ := supDist_south x
    simp only at h h₁
    simp only [cocurl, h₁, cutoff_eq_one hr hab (show supDist (x.1, x.2 - 1) z ≤ a * r by omega),
      sub_self]
  · have := supDist_triangle (x.1 - 1, x.2) x z
    have h₂ := supDist_west x
    simp only at h h₁
    simp only [cocurl, h₁, cutoff_eq_one hr hab (show supDist (x.1 - 1, x.2) z ≤ a * r by omega),
      sub_self]

lemma testNoise_eq (a b : ℕ) (m : Mask n) (z : Vertex n) (ξ : Edge n → ℝ) :
    S.testNoise a b m z ξ = ∑ e, cocurl (cutoff r a b z) e * S.E m ξ e := sum_mul_curl _ _

/-- The noise of a test does not use the errors near the center. -/
lemma dependsOn_testNoise (hr : 0 < r) {a b : ℕ} (hab : a < b) (m : Mask n) (z : Vertex n) :
    DependsOn (S.testNoise a b m z) {e | a * r ≤ supDist e.1 z + r} := fun ξ ξ' h => by
  rw [testNoise_eq, testNoise_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : supDist e.1 z + 1 ≤ a * r
  · rw [cocurl_cutoff_eq_zero hr hab he, zero_mul, zero_mul]
  · rw [S.local_E m m ξ ξ' e fun e' he' => ⟨rfl, h e' ?_⟩]
    have := supDist_triangle e.1 e'.1 z
    rw [supDist_comm e.1 e'.1] at this
    simp only [mem_setOf_eq]; omega

/-- The event that the noise of a test is at least one half. -/
def loud (a b : ℕ) (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | 1 / 2 ≤ |S.testNoise a b m z ξ|}

lemma measurableSet_loud (a b : ℕ) (m : Mask n) (z : Vertex n) : MeasurableSet (S.loud a b m z) :=
  measurableSet_le measurable_const (S.measurable_testNoise a b m z).abs

/-! ### Independence -/

/-- The local data of a mark. -/
def markData (r : ℕ) (x : Vertex n) (ξ : Edge n → ℝ) : Vertex n → UnitAddCircle :=
  localize x (3 * r) (faceData ξ)

omit [NeZero n] in
lemma measurable_markData [NeZero n] (x : Vertex n) : Measurable (markData (n := n) r x) :=
  (measurable_localize x _).comp measurable_faceData

lemma markData_eq {b : ℕ} (hb : b + 3 ≤ 304) {x z : Vertex n} (hx : supDist x z ≤ b * r)
    (ξ : Edge n → ℝ) : markData r x ξ = localize x (3 * r) (patchData r z ξ) := by
  refine (localize_localize ?_ _).symm
  have := Nat.mul_le_mul_right r hb
  rw [add_mul] at this
  omega

lemma freeOf_loud (hν : ErrorLaw σ ν) (hr : 1 ≤ r) {a b : ℕ} (hab : a < b) (m : Mask n)
    {x z : Vertex n} (hx : supDist x z + 5 * r < a * r) :
    FreeOf (errorMeasure ν m) (S.loud a b m z) (S.mark m x) (markData r x) := by
  have := hν.isProb m
  refine freeOf_of_dependsOn (S := {e | a * r ≤ supDist e.1 z + r}) (T := edgeBall x (4 * r)) ?_
    (S.measurableSet_loud a b m z) (S.measurableSet_mark m x) (measurable_markData x) ?_
    (S.dependsOn_mark m x (by omega)) (dependsOn_localData x (by omega))
  · rw [Set.disjoint_left]
    intro e he he'
    simp only [mem_setOf_eq, edgeBall] at he he'
    have := supDist_triangle e.1 x z
    omega
  · intro ξ ξ' h
    simp only [loud, mem_setOf_eq, S.dependsOn_testNoise hr hab m z h]

lemma rootCost_mark_inter_le (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (m : Mask n) {x x' z : Vertex n}
    (hx : supDist x z ≤ 301 * r) (hx' : supDist x' z ≤ 301 * r) (hd : 10 * r < supDist x x') :
    rootCost (errorMeasure ν m) (patchData r z) (S.mark m x ∩ S.mark m x') ≤
      S.markCost ν m x * S.markCost ν m x' := by
  have := hν.isProb m
  have := hν.isProbability m
  have dep : ∀ (y : Vertex n) (f : (Vertex n → UnitAddCircle) → ℝ),
      DependsOn ((S.mark m y).indicator fun ξ => f (markData r y ξ)) (edgeBall y (4 * r)) := by
    intro y f ξ ξ' h
    have h₁ : ξ ∈ S.mark m y ↔ ξ' ∈ S.mark m y := iff_of_eq (S.dependsOn_mark m y (by omega) h)
    have h₂ : markData r y ξ = markData r y ξ' := dependsOn_localData y (by omega) h
    by_cases a : ξ ∈ S.mark m y
    · simp [a, h₁.1 a, h₂]
    · have a' : ξ' ∉ S.mark m y := fun c => a (h₁.2 c)
      simp [a, a']
  have dep' : ∀ (y : Vertex n) (f : (Vertex n → UnitAddCircle) → ℝ),
      DependsOn (fun ξ => f (markData r y ξ)) (edgeBall y (4 * r)) := fun y f ξ ξ' h =>
    congrArg f (dependsOn_localData y (by omega) h)
  have disj : Disjoint (edgeBall x (4 * r)) (edgeBall x' (4 * r)) := by
    rw [Set.disjoint_left]
    intro e he he'
    simp only [mem_setOf_eq, edgeBall] at he he'
    have := supDist_triangle x e.1 x'
    rw [supDist_comm x e.1] at this
    omega
  refine rootCost_inter_mul_le (D₁ := markData r x) (D₂ := markData r x')
    (measurable_localize x _) (measurable_localize x' _)
    (markData_eq (b := 301) (by norm_num) hx) (markData_eq (b := 301) (by norm_num) hx') ?_
  intro f₁ f₂ h₁ h₂
  have m₁ := h₁.comp (measurable_markData (r := r) x)
  have m₂ := h₂.comp (measurable_markData (r := r) x')
  constructor
  · exact (indepFun_of_dependsOn (ν := fun e => ν e (m e)) disj
      (m₁.indicator (S.measurableSet_mark m x)) (m₂.indicator (S.measurableSet_mark m x'))
      (dep x f₁) (dep x' f₂)).integral_mul_eq_mul_integral
      (m₁.indicator (S.measurableSet_mark m x)).aestronglyMeasurable
      (m₂.indicator (S.measurableSet_mark m x')).aestronglyMeasurable
  · exact (indepFun_of_dependsOn (ν := fun e => ν e (m e)) disj m₁ m₂
      (dep' x f₁) (dep' x' f₂)).integral_mul_eq_mul_integral
      m₁.aestronglyMeasurable m₂.aestronglyMeasurable

/-! ### The four kinds of errors -/

variable {G : Finset (Vertex n)} {η : ℝ}

/-- A mark within `b r` of `z` is covered by a net ball with center within `(b+1) r`. -/
lemma exists_net_mark (hG : IsNet r G) {m : Mask n} {z u : Vertex n} {b : ℕ} {ξ : Edge n → ℝ}
    (hu : S.k m ξ u ≠ 0) (hd : supDist u z ≤ b * r) :
    ∃ x ∈ netBall G r z (b + 1), supDist x u ≤ r ∧ ξ ∈ S.mark m x := by
  obtain ⟨x, hx, hxu⟩ := hG.covers u
  refine ⟨x, ?_, hxu, u, by rw [supDist_comm]; exact hxu, hu⟩
  have := supDist_triangle x u z
  simp only [netBall, Finset.mem_filter]
  refine ⟨hx, ?_⟩
  rw [add_mul]; omega

lemma markCost_nonneg (hν : ErrorLaw σ ν) (m : Mask n) (x : Vertex n) : 0 ≤ S.markCost ν m x := by
  have := hν.isProbability m
  exact rootCost_nonneg

lemma rootCost_wide_le (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (hG : IsNet r G) (m : Mask n)
    (z : Vertex n) :
    rootCost (errorMeasure ν m) (patchData r z) (S.wide m z) ≤
      ∑ x ∈ netBall G r z 301, ∑ x' ∈ (netBall G r z 301).filter (fun x' => 10 * r < supDist x x'),
        S.markCost ν m x * S.markCost ν m x' := by
  have := hν.isProbability m
  have hD := measurable_patchData (n := n) (r := r) z
  have hmm : ∀ x x', MeasurableSet (S.mark m x ∩ S.mark m x') := fun x x' =>
    (S.measurableSet_mark m x).inter (S.measurableSet_mark m x')
  have hsub : S.wide m z ⊆ ⋃ x ∈ netBall G r z 301,
      ⋃ x' ∈ (netBall G r z 301).filter (fun x' => 10 * r < supDist x x'),
        S.mark m x ∩ S.mark m x' := by
    rintro ξ ⟨u, u', hu, hu', hd, hd', hw⟩
    obtain ⟨x, hx, hxu, hm⟩ := S.exists_net_mark hG hu hd
    obtain ⟨x', hx', hxu', hm'⟩ := S.exists_net_mark hG hu' hd'
    simp only [mem_iUnion]
    refine ⟨x, hx, x', Finset.mem_filter.2 ⟨hx', ?_⟩, hm, hm'⟩
    have t₁ := supDist_triangle u x u'
    have t₂ := supDist_triangle x x' u'
    rw [supDist_comm u x] at t₁
    omega
  refine (affinity_mono hD (Finset.measurableSet_biUnion _ fun x _ =>
    Finset.measurableSet_biUnion _ fun x' _ => hmm x x') MeasurableSet.univ hsub subset_rfl).trans ?_
  refine (affinity_biUnion_le hD MeasurableSet.univ _ _ fun x _ =>
    Finset.measurableSet_biUnion _ fun x' _ => hmm x x').trans (Finset.sum_le_sum fun x hx => ?_)
  refine (affinity_biUnion_le hD MeasurableSet.univ _ _ fun x' _ => hmm x x').trans
    (Finset.sum_le_sum fun x' hx' => ?_)
  simp only [netBall, Finset.mem_filter] at hx hx'
  exact S.rootCost_mark_inter_le hν hr m hx.2 hx'.1.2 hx'.2

/-- The probability of a vote. -/
lemma measure_vote_le (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (hG : IsNet r G) (hη : η < 1) (m : Mask n)
    (z : Vertex n) :
    (errorMeasure ν m).real (S.voteAt ν η m z) ≤ netSum G r (S.markCost ν m) z 301 / (1 - η) := by
  have := hν.isProbability m
  have hD := measurable_patchData (n := n) (r := r) z
  rw [le_div_iff₀ (by linarith), mul_comm]
  refine (one_sub_mul_measure_vote_le hD (S.measurableSet_neutral m z)
    (S.isPosterior hν hr m z)).trans ?_
  have hsub : (S.neutral m z)ᶜ ⊆ ⋃ x ∈ netBall G r z 301, S.mark m x := by
    intro ξ hξ
    have : ∃ u, S.k m ξ u ≠ 0 ∧ supDist u z ≤ 300 * r := by
      by_contra hc
      push Not at hc
      refine hξ ⟨?_, Or.inl fun u hu hd => absurd hd (not_le.2 (hc u hu))⟩
      rintro ⟨u, u', hu, -, hd, -⟩
      exact absurd hd (not_le.2 (hc u hu))
    obtain ⟨u, hu, hd⟩ := this
    obtain ⟨x, hx, -, hm⟩ := S.exists_net_mark hG hu hd
    simp only [mem_iUnion]
    exact ⟨x, hx, hm⟩
  calc (errorMeasure ν m).real (S.neutral m z)ᶜ
      ≤ (errorMeasure ν m).real (⋃ x ∈ netBall G r z 301, S.mark m x) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ netBall G r z 301, (errorMeasure ν m).real (S.mark m x) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ netSum G r (S.markCost ν m) z 301 := Finset.sum_le_sum fun x _ =>
        measure_le_rootCost (measurable_markData x) (S.measurableSet_mark m x)

lemma rootCost_falseVote_le (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (hG : IsNet r G) (hη : 0 < η)
    (hη1 : η < 1) (m : Mask n) (z : Vertex n) :
    rootCost (errorMeasure ν m) (patchData r z) (S.voteAt ν η m z ∩ S.neutral m z) ≤
      √η / (1 - η) * netSum G r (S.markCost ν m) z 301 := by
  have := hν.isProbability m
  refine (rootCost_vote_inter_le (measurable_patchData z) (S.measurableSet_neutral m z) hη
    (S.isPosterior hν hr m z)).trans ?_
  refine (mul_le_mul_of_nonneg_left (S.measure_vote_le hν hr hG hη1 m z)
    (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  ring

/-- Marks in a patch that is not wide lie close together. -/
lemma dist_of_not_wide {m : Mask n} {z : Vertex n} {ξ : Edge n → ℝ} (hw : ξ ∉ S.wide m z)
    {u : Vertex n} (hu : S.k m ξ u ≠ 0) (hd : supDist u z ≤ 300 * r) {v : Vertex n}
    (hv : S.k m ξ v ≠ 0) (hvd : supDist v z ≤ 300 * r) : supDist v z ≤ 12 * r + supDist u z := by
  by_contra hc
  refine hw ⟨v, u, hv, hu, hvd, hd, ?_⟩
  have := supDist_triangle v u z
  omega

/-- The estimate (3.2) for one of the first two tests. -/
lemma affinity_test_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G) {a b : ℕ}
    (ha : 16 ≤ a) (hab : a < b) (hb : b ≤ 300) (m : Mask n) (z : Vertex n)
    {Q : Set (Edge n → ℝ)} (hQ : MeasurableSet Q) (hQ0 : ∀ ξ ∈ Q, S.testCharge a b m z ξ = 0) :
    affinity (errorMeasure ν m) (patchData r z) (S.close m z) Q ≤
      2 * √(S.testTail ν a b m z) * netSum G r (S.markCost ν m) z 5 := by
  have := hν.isProbability m
  have har : 16 * r ≤ a * r := Nat.mul_le_mul_right r ha
  set μ := errorMeasure ν m with hμ
  have hD := measurable_patchData (n := n) (r := r) z
  have hP := S.measurableSet_close m z
  have hB := S.measurableSet_loud a b m z
  have hM : ∀ x, MeasurableSet (S.mark m x) := S.measurableSet_mark m
  set O : Set (Vertex n → UnitAddCircle) := {d | |S.statistic a b m z d| < 1 / 2} with hO
  have hOm : MeasurableSet O := measurableSet_lt (S.measurable_statistic a b m z).abs measurable_const
  have hstat : ∀ ξ ∈ Generic n, S.statistic a b m z (patchData r z ξ) =
      S.testCharge a b m z ξ - S.testNoise a b m z ξ := fun ξ hξ => by
    rw [S.statistic_patchData hab (by omega), S.statistic_eq hξ]
  -- the test charge is a nonzero integer on `P`
  have hcharge : ∀ ξ ∈ S.close m z, 1 ≤ |S.testCharge a b m z ξ| := by
    rintro ξ ⟨hw, ⟨u, hu, hd⟩, hq⟩
    rw [S.testCharge_eq_patchCharge (by omega) hab hb fun v hv hvd => ?_]
    · exact_mod_cast Int.one_le_abs hq
    · have h₁ := S.dist_of_not_wide hw hu (by omega) hv hvd
      omega
  have hcover : S.close m z ⊆ ⋃ x ∈ netBall G r z 5, S.mark m x := by
    rintro ξ ⟨-, ⟨u, hu, hd⟩, -⟩
    obtain ⟨x, hx, -, hm⟩ := S.exists_net_mark hG hu hd
    simp only [mem_iUnion]
    exact ⟨x, hx, hm⟩
  have hgen := hν.ae_generic hn m
  -- on the observable event `|X| < 1/2` the event `P` needs a loud test
  have b₁ : affinity μ (patchData r z) (S.close m z ∩ patchData r z ⁻¹' O) Q ≤
      √(S.testTail ν a b m z) * netSum G r (S.markCost ν m) z 5 := by
    have hU : MeasurableSet (⋃ x ∈ netBall G r z 5, S.mark m x ∩ S.loud a b m z) :=
      Finset.measurableSet_biUnion _ fun x _ => (hM x).inter hB
    refine (affinity_mono_ae hD hU MeasurableSet.univ ?_
      (Filter.Eventually.of_forall fun _ _ => mem_univ _)).trans ?_
    · filter_upwards [hgen] with ξ hξ hmem
      obtain ⟨hP', hO'⟩ := hmem
      have h₁ := hcover hP'
      simp only [mem_iUnion] at h₁ ⊢
      obtain ⟨x, hx, hm⟩ := h₁
      refine ⟨x, hx, hm, ?_⟩
      have h₂ := hcharge ξ hP'
      simp only [hO, mem_preimage, mem_setOf_eq, hstat ξ hξ] at hO'
      simp only [loud, mem_setOf_eq]
      have h₃ := abs_sub_abs_le_abs_sub (S.testCharge a b m z ξ) (S.testNoise a b m z ξ)
      linarith
    · refine (affinity_biUnion_le hD MeasurableSet.univ _ _ fun x _ => (hM x).inter hB).trans ?_
      rw [netSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      exact rootCost_inter_le (measurable_localize x _) (markData_eq (b := 5) (by norm_num) hx')
        (S.freeOf_loud hν hr hab m (by omega))
  -- on its complement the event `Q` needs a loud test
  have b₂ : affinity μ (patchData r z) (S.close m z ∩ patchData r z ⁻¹' Oᶜ) Q ≤
      √(S.testTail ν a b m z) * netSum G r (S.markCost ν m) z 5 := by
    refine (affinity_inter_data_le hD hOm.compl hP hQ).trans ?_
    refine (affinity_mono_ae hD (Finset.measurableSet_biUnion _ fun x _ => hM x) hB
      (Filter.Eventually.of_forall hcover) ?_).trans ?_
    · filter_upwards [hgen] with ξ hξ hmem
      obtain ⟨hQ', hO'⟩ := hmem
      simp only [hO, mem_preimage, mem_compl_iff, mem_setOf_eq, hstat ξ hξ, hQ0 ξ hQ', not_lt,
        zero_sub, abs_neg] at hO'
      exact hO'
    · refine (affinity_biUnion_le hD hB _ _ fun x _ => hM x).trans ?_
      rw [netSum, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      have hx' := (Finset.mem_filter.1 hx).2
      exact affinity_free_le (measurable_localize x _) (markData_eq (b := 5) (by norm_num) hx')
        (S.freeOf_loud hν hr hab m (by omega))
  have hsplit : S.close m z = (S.close m z ∩ patchData r z ⁻¹' O) ∪
      (S.close m z ∩ patchData r z ⁻¹' Oᶜ) := by
    rw [preimage_compl, inter_union_compl]
  rw [hsplit]
  refine (affinity_union_le hD (hP.inter (hD hOm)) (hP.inter (hD hOm.compl)) hQ).trans ?_
  linarith

lemma rootCost_missedVote_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G)
    (hη : 0 < η) (m : Mask n) (z : Vertex n) :
    rootCost (errorMeasure ν m) (patchData r z) (S.close m z \ S.voteAt ν η m z) ≤
      2 * (√(S.testTail ν 24 32 m z) + √(S.testTail ν 72 80 m z)) / √η *
        netSum G r (S.markCost ν m) z 5 := by
  have := hν.isProbability m
  have hD := measurable_patchData (n := n) (r := r) z
  have hN := S.measurableSet_neutral m z
  refine (rootCost_missed_le hD (S.measurableSet_close m z) hN hη (S.isPosterior hν hr m z)).trans ?_
  set far : Set (Edge n → ℝ) :=
    {ξ | ∀ u, S.k m ξ u ≠ 0 → supDist u z ≤ 300 * r → 48 * r < supDist u z} with hfar
  have hfarm : MeasurableSet far :=
    S.measurableSet_k m fun κ => ∀ u, κ u ≠ 0 → supDist u z ≤ 300 * r → 48 * r < supDist u z
  have h₁ := S.affinity_test_le hν hn hr hG (a := 24) (b := 32) (by norm_num) (by norm_num)
    (by norm_num) m z (hN.inter hfarm) fun ξ hξ =>
      S.testCharge_eq_zero (by norm_num) (by norm_num) fun u hu hd => by
        have := hξ.2 u hu hd; omega
  have h₂ := S.affinity_test_le hν hn hr hG (a := 72) (b := 80) (by norm_num) (by norm_num)
    (by norm_num) m z (hN.inter hfarm.compl) fun ξ hξ => by
      obtain ⟨⟨hw, hor⟩, hnf⟩ := hξ
      simp only [hfar, mem_compl_iff, mem_setOf_eq, not_forall, not_lt] at hnf
      obtain ⟨u, hu, hd, hd'⟩ := hnf
      rw [S.testCharge_eq_patchCharge (by omega) (by norm_num) (by norm_num) fun v hv hvd => by
        have := S.dist_of_not_wide hw hu hd hv hvd; omega]
      rcases hor with h | h
      · exact absurd (h u hu hd) (by omega)
      · rw [h]; simp
  have hsplit : S.neutral m z = (S.neutral m z ∩ far) ∪ (S.neutral m z ∩ farᶜ) := by
    rw [inter_union_compl]
  have h₃ : affinity (errorMeasure ν m) (patchData r z) (S.close m z) (S.neutral m z) ≤
      2 * (√(S.testTail ν 24 32 m z) + √(S.testTail ν 72 80 m z)) *
        netSum G r (S.markCost ν m) z 5 := by
    rw [hsplit]
    refine (affinity_union_right_le hD (S.measurableSet_close m z) (hN.inter hfarm)
      (hN.inter hfarm.compl)).trans ?_
    linarith
  refine (mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 (Real.sqrt_nonneg η))).trans (le_of_eq ?_)
  rw [div_eq_mul_inv]; ring

/-- A group with a mark within `96 r` and nonzero charge, for which the third test rounds wrongly. -/
def misrounded (m : Mask n) (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | ξ ∉ S.wide m z ∧ ξ ∉ S.neutral m z ∧
    roundZero (S.statistic 120 128 m z (faceData ξ)) ≠ S.patchCharge m z ξ}

lemma measurableSet_misrounded (m : Mask n) (z : Vertex n) :
    MeasurableSet (S.misrounded m z) := by
  refine (S.measurableSet_wide m z).compl.inter ((S.measurableSet_neutral m z).compl.inter ?_)
  have h₁ : Measurable fun ξ : Edge n → ℝ =>
      roundZero (S.statistic 120 128 m z (faceData ξ)) :=
    measurable_roundZero.comp ((S.measurable_statistic 120 128 m z).comp measurable_faceData)
  have h₂ : Measurable (S.patchCharge m z) :=
    Finset.measurable_sum _ fun u _ => measurable_pi_iff.1 (S.measurable_k m) u
  exact (measurableSet_eq_fun h₁ h₂).compl

lemma exists_of_not_neutral {m : Mask n} {z : Vertex n} {ξ : Edge n → ℝ} (hw : ξ ∉ S.wide m z)
    (hN : ξ ∉ S.neutral m z) :
    (∃ u, S.k m ξ u ≠ 0 ∧ supDist u z ≤ 96 * r) ∧ S.patchCharge m z ξ ≠ 0 := by
  constructor
  · by_contra hc
    push Not at hc
    exact hN ⟨hw, Or.inl fun u hu _ => hc u hu⟩
  · intro h; exact hN ⟨hw, Or.inr h⟩

lemma rootCost_misrounded_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G)
    (m : Mask n) (z : Vertex n) :
    rootCost (errorMeasure ν m) (patchData r z) (S.misrounded m z) ≤
      √(S.testTail ν 120 128 m z) * netSum G r (S.markCost ν m) z 97 := by
  have := hν.isProbability m
  have hD := measurable_patchData (n := n) (r := r) z
  have hB := S.measurableSet_loud 120 128 m z
  have hM : ∀ x, MeasurableSet (S.mark m x) := S.measurableSet_mark m
  refine (affinity_mono_ae hD (P' := ⋃ x ∈ netBall G r z 97, S.mark m x ∩ S.loud 120 128 m z)
    (Finset.measurableSet_biUnion _ fun x _ => (hM x).inter hB) MeasurableSet.univ ?_
    (Filter.Eventually.of_forall fun _ _ => mem_univ _)).trans ?_
  · filter_upwards [hν.ae_generic hn m] with ξ hξ hmem
    obtain ⟨hw, hN, hne⟩ := hmem
    obtain ⟨⟨u, hu, hd⟩, -⟩ := S.exists_of_not_neutral hw hN
    obtain ⟨x, hx, -, hm⟩ := S.exists_net_mark hG hu hd
    simp only [mem_iUnion]
    refine ⟨x, hx, hm, ?_⟩
    by_contra hq
    simp only [loud, mem_setOf_eq, not_le] at hq
    apply hne
    refine roundZero_eq ?_
    rw [S.statistic_eq hξ, S.testCharge_eq_patchCharge (by omega) (by norm_num) (by norm_num)
      fun v hv hvd => by have := S.dist_of_not_wide hw hu (by omega) hv hvd; omega]
    simpa using hq
  · refine (affinity_biUnion_le hD MeasurableSet.univ _ _ fun x _ => (hM x).inter hB).trans ?_
    rw [netSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx' := (Finset.mem_filter.1 hx).2
    exact rootCost_inter_le (measurable_localize x _) (markData_eq (b := 97) (by norm_num) hx')
      (S.freeOf_loud hν hr (by norm_num) m (by omega))

/-! ### All errors at a center, and the marks at the next scale -/

/-- The event `F_z` of an error at the center `z`. -/
def failure (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (m : Mask n) (z : Vertex n) :
    Set (Edge n → ℝ) :=
  (S.wide m z ∪ S.voteAt ν η m z ∩ S.neutral m z) ∪
    ((S.close m z \ S.voteAt ν η m z) ∪ S.misrounded m z)

lemma measurableSet_voteAt (m : Mask n) (z : Vertex n) : MeasurableSet (S.voteAt ν η m z) :=
  measurableSet_lt ((S.measurable_posterior ν m z).comp (measurable_patchData z)) measurable_const

lemma measurableSet_failure (m : Mask n) (z : Vertex n) : MeasurableSet (S.failure ν η m z) :=
  ((S.measurableSet_wide m z).union
    ((S.measurableSet_voteAt m z).inter (S.measurableSet_neutral m z))).union
    (((S.measurableSet_close m z).diff (S.measurableSet_voteAt m z)).union
      (S.measurableSet_misrounded m z))

theorem rootCost_failure_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G)
    (hη : 0 < η) (hη1 : η < 1) (m : Mask n) (z : Vertex n) :
    rootCost (errorMeasure ν m) (patchData r z) (S.failure ν η m z) ≤
      errorCost G r η (S.markCost ν m) (S.testTail ν 24 32 m) (S.testTail ν 72 80 m)
        (S.testTail ν 120 128 m) z := by
  have := hν.isProbability m
  have hD := measurable_patchData (n := n) (r := r) z
  have m₁ := S.measurableSet_wide m z
  have m₂ := (S.measurableSet_voteAt (ν := ν) (η := η) m z).inter (S.measurableSet_neutral m z)
  have m₃ := (S.measurableSet_close m z).diff (S.measurableSet_voteAt (ν := ν) (η := η) m z)
  have m₄ := S.measurableSet_misrounded m z
  have u₁ := affinity_union_le (μ := errorMeasure ν m) hD (m₁.union m₂) (m₃.union m₄)
    MeasurableSet.univ
  have u₂ := affinity_union_le (μ := errorMeasure ν m) hD m₁ m₂ MeasurableSet.univ
  have u₃ := affinity_union_le (μ := errorMeasure ν m) hD m₃ m₄ MeasurableSet.univ
  have e₁ := S.rootCost_wide_le hν hr hG m z
  have e₂ := S.rootCost_falseVote_le hν hr hG hη hη1 m z
  have e₃ := S.rootCost_missedVote_le hν hn hr hG hη m z
  have e₄ := S.rootCost_misrounded_le hν hn hr hG m z
  unfold rootCost at e₁ e₂ e₃ e₄ ⊢
  unfold failure errorCost
  linarith

/-- A mark at the next scale needs an error at a nearby center. -/
lemma mark_next_subset (hr : 1 ≤ r) (hG : IsNet r G) (m : Mask n) (y : Vertex n) :
    (S.next ν G η hr).mark m y ⊆ ⋃ z ∈ netBall G r y 2648, S.failure ν η m z := by
  rintro ξ ⟨w, hwy, hw⟩
  by_contra hc
  simp only [mem_iUnion, not_exists] at hc
  have good : ∀ z ∈ G, supDist z w ≤ 600 * r → ξ ∉ S.failure ν η m z := fun z hz hd =>
    hc z (Finset.mem_filter.2 ⟨hz, by have := supDist_triangle z w y; omega⟩)
  simp only [failure, mem_union, not_or] at good
  have hprop : ∀ z, S.proposal ν G η m (faceData ξ) z ≠ 0 → z ∈ G ∧ ξ ∈ S.voteAt ν η m z ∧
      S.proposal ν G η m (faceData ξ) z = roundZero (S.statistic 120 128 m z (faceData ξ)) := by
    intro z hz
    unfold proposal at hz ⊢
    split_ifs at hz ⊢ with h
    · exact ⟨h.1, h.2, rfl⟩
    · exact absurd rfl hz
  refine hw (no_charge_survives hr hG.covers (S.k m ξ) (S.proposal ν G η m (faceData ξ))
    (fun z hz => (hprop z hz).1) w ?_ ?_ ?_)
  · intro z hz hd u u' hu hu' hdu hdu'
    by_contra h
    exact (good z hz hd).1.1 ⟨u, u', hu, hu', hdu, hdu', not_le.1 h⟩
  · rintro z hz hd ⟨u, hu, hdu⟩ hq
    obtain ⟨⟨hw', hfv⟩, hmv, hmr⟩ := good z hz hd
    have hclose : ξ ∈ S.close m z := ⟨hw', ⟨u, hu, hdu⟩, hq⟩
    have hvote : ξ ∈ S.voteAt ν η m z := by
      by_contra hv; exact hmv ⟨hclose, hv⟩
    have hN : ξ ∉ S.neutral m z := fun h => hfv ⟨hvote, h⟩
    have hround : roundZero (S.statistic 120 128 m z (faceData ξ)) = S.patchCharge m z ξ := by
      by_contra h; exact hmr ⟨hw', hN, h⟩
    have : z ∈ G ∧ S.posterior ν m z (localize z (304 * r) (faceData ξ)) < η := ⟨hz, hvote⟩
    unfold proposal
    rw [if_pos this, hround]
    rfl
  · intro z hz hd hb
    obtain ⟨⟨hw', hfv⟩, -, hmr⟩ := good z hz hd
    obtain ⟨-, hvote, hval⟩ := hprop z hb
    have hN : ξ ∉ S.neutral m z := fun h => hfv ⟨hvote, h⟩
    refine ⟨(S.exists_of_not_neutral hw' hN).1, ?_⟩
    rw [hval]
    by_contra h; exact hmr ⟨hw', hN, h⟩

theorem markCost_next_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G)
    (hη : 0 < η) (hη1 : η < 1) (m : Mask n) (y : Vertex n) :
    (S.next ν G η hr).markCost ν m y ≤ ∑ z ∈ netBall G r y 2648,
      errorCost G r η (S.markCost ν m) (S.testTail ν 24 32 m) (S.testTail ν 72 80 m)
        (S.testTail ν 120 128 m) z := by
  have := hν.isProbability m
  have hD : Measurable fun ξ : Edge n → ℝ => localize y (3 * (2048 * r)) (faceData ξ) :=
    (measurable_localize y _).comp measurable_faceData
  have hF := fun z => S.measurableSet_failure (ν := ν) (η := η) m z
  refine (affinity_mono hD (Finset.measurableSet_biUnion _ fun z _ => hF z) MeasurableSet.univ
    (S.mark_next_subset hr hG m y) subset_rfl).trans ?_
  refine (affinity_biUnion_le hD MeasurableSet.univ _ _ fun z _ => hF z).trans
    (Finset.sum_le_sum fun z hz => ?_)
  refine le_trans ?_ (S.rootCost_failure_le hν hn hr hG hη hη1 m z)
  refine affinity_anti (φ := localize z (304 * r)) (measurable_localize z _) fun ξ => ?_
  refine (localize_localize ?_ _).symm
  have := (Finset.mem_filter.1 hz).2
  omega

lemma hidden_support {m : Mask n} {ξ : Edge n → ℝ} {e : Edge n} (hr : 1 ≤ r)
    (h : S.hidden ν G η m ξ e ≠ 0) :
    ∃ y, supDist y e.1 ≤ 257 * r ∧ (S.k m ξ y ≠ 0 ∨ (y ∈ G ∧ ξ ∈ S.voteAt ν η m y)) := by
  obtain ⟨w, hw, hd⟩ := transport_support h
  refine ⟨w, by omega, ?_⟩
  by_cases hk : S.k m ξ w = 0
  · right
    have hc : S.correction ν G η m (faceData ξ) w ≠ 0 := by
      intro hc; apply hw; simp [corrected, hk, hc]
    have hp : S.proposal ν G η m (faceData ξ) w ≠ 0 := by
      intro hp; apply hc; simp [correction, elect, hp]
    unfold proposal at hp
    split_ifs at hp with h'
    · exact h'
    · exact absurd rfl hp
  · exact Or.inl hk

end ScaleState

/-- **Lemma 3.1.** -/
theorem local_correction : LocalCorrection n := by
  intro σ ν hν r hr hn S G hG η hη hη2
  have hr1 : 1 ≤ r := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨S.next ν G η hr1, S.correction ν G η, S.hidden ν G η, S.voteAt ν η, ?_, fun _ _ _ => rfl,
    fun _ _ _ => rfl, ?_, S.hidden_neg ν G η, ?_, fun m y =>
      S.markCost_next_le hν hn2 hr1 hG hη (by linarith) m y, fun m z _ =>
      S.measure_vote_le hν hr1 hG (by linarith) m z, fun m ξ e h => S.hidden_support hr1 h⟩
  · intro m d z h
    have hp : S.proposal ν G η m d z ≠ 0 := by
      intro hp; apply h; simp [ScaleState.correction, elect, hp]
    unfold ScaleState.proposal at hp
    split_ifs at hp with h'
    · exact h'.1
    · exact absurd rfl hp
  · intro m ξ x
    have h₂ := congrFun (curl_transport (128 * r) (S.corrected ν G η m ξ)) x
    change residual (128 * r) (S.corrected ν G η m ξ) x = _
    unfold ScaleState.hidden
    rw [h₂]
    simp only [ScaleState.corrected, Pi.sub_apply]
    ring
  · intro m m' ξ ξ' e h
    exact S.hidden_congr ν G η hr1 fun e' he' => h e' (by omega)

end BoseGas2D.Planar
