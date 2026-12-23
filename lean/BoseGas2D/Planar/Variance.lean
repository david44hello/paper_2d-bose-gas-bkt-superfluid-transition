-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Mass
public import BoseGas2D.Planar.Cost

/-!
# Averages of the transports

The transport at scale `r` is rarely nonzero in a ball of radius `r`, (4.5). Its parts in distant
cells are independent and centered, which bounds the second moment of its average against a test
field, (4.6).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

/-- The second moment of a sum in which only related pairs are correlated. -/
lemma integral_sum_sq_le {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset κ)
    (X : κ → Ω → ℝ) (near : κ → κ → Prop) [DecidableRel near]
    (hsymm : ∀ i j, near i j → near j i) (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω => X i ω * X j ω) μ)
    (hfar : ∀ i ∈ s, ∀ j ∈ s, ¬near i j → ∫ ω, X i ω * X j ω ∂μ = 0) {N : ℝ}
    (hN : ∀ i ∈ s, ((s.filter fun j => near i j).card : ℝ) ≤ N) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ ≤ N * ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ := by
  have h₁ : ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, X i ω * X j ω ∂μ := by
    simp only [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => hint i hi j hj]
    exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun j hj => hint i hi j hj
  have hsq : ∀ i ∈ s, Integrable (fun ω => X i ω ^ 2) μ := fun i hi => by
    simpa only [sq] using hint i hi i hi
  set a : κ → ℝ := fun i => ∫ ω, X i ω ^ 2 ∂μ with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => integral_nonneg fun ω => sq_nonneg _
  have h₂ : ∀ i ∈ s, ∀ j ∈ s, ∫ ω, X i ω * X j ω ∂μ ≤ if near i j then (a i + a j) / 2 else 0 := by
    intro i hi j hj
    split_ifs with h
    · rw [ha]
      simp only
      rw [← integral_add (hsq i hi) (hsq j hj), ← integral_div]
      refine integral_mono (hint i hi j hj) (((hsq i hi).add (hsq j hj)).div_const 2) fun ω => ?_
      simp only
      nlinarith [sq_nonneg (X i ω - X j ω)]
    · exact (hfar i hi j hj h).le
  have h₃ : ∑ i ∈ s, ∑ j ∈ s, (if near i j then a j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if near i j then a i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : near i j
    · rw [if_pos h, if_pos (hsymm _ _ h)]
    · rw [if_neg h, if_neg fun h' => h (hsymm _ _ h')]
  rw [h₁]
  calc ∑ i ∈ s, ∑ j ∈ s, ∫ ω, X i ω * X j ω ∂μ
      ≤ ∑ i ∈ s, ∑ j ∈ s, if near i j then (a i + a j) / 2 else 0 :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h₂ i hi j hj
    _ = ((∑ i ∈ s, ∑ j ∈ s, if near i j then a i else 0) +
          ∑ i ∈ s, ∑ j ∈ s, if near i j then a j else 0) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> simp
    _ = ∑ i ∈ s, ∑ j ∈ s, if near i j then a i else 0 := by rw [h₃]; ring
    _ = ∑ i ∈ s, ((s.filter fun j => near i j).card : ℝ) * a i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, N * a i := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hN i hi) (ha0 i)
    _ = N * ∑ i ∈ s, a i := (Finset.mul_sum _ _ _).symm

variable {n : ℕ} [NeZero n]

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r) {σ : ℝ} {ν : Edge n → Bool → Measure ℝ}
  {G : Finset (Vertex n)} {η : ℝ}

/-- The event that the transport is nonzero within distance `r` of `z`. -/
def moved (ν : Edge n → Bool → Measure ℝ) (G : Finset (Vertex n)) (η : ℝ) (m : Mask n)
    (z : Vertex n) : Set (Edge n → ℝ) :=
  {ξ | ∃ e : Edge n, supDist e.1 z ≤ r ∧ S.hidden ν G η m ξ e ≠ 0}

/-- The probability `b_{j,Q}` of a transport near `z`. -/
def moveProb (ν : Edge n → Bool → Measure ℝ) (G : Finset (Vertex n)) (η : ℝ) (m : Mask n)
    (z : Vertex n) : ℝ := (errorMeasure ν m).real (S.moved ν G η m z)

lemma measurableSet_moved (m : Mask n) (z : Vertex n) :
    MeasurableSet (S.moved ν G η m z) :=
  S.measurable_hidden ν G η m
    (MeasurableSet.of_discrete (s := {J : Edge n → ℤ | ∃ e : Edge n, supDist e.1 z ≤ r ∧ J e ≠ 0}))

/-- (4.5) for a fixed mask. -/
lemma moveProb_le (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (hG : IsNet r G) (hη2 : η < 1 / 2)
    (m : Mask n) (z : Vertex n) :
    S.moveProb ν G η m z ≤ (∑ x ∈ netBall G r z 259, S.markCost ν m x) +
      ∑ y ∈ netBall G r z 258, 2 * netSum G r (S.markCost ν m) y 301 := by
  have hP := hν.isProbability m
  have hsub : S.moved ν G η m z ⊆ (⋃ x ∈ netBall G r z 259, S.mark m x) ∪
      ⋃ y ∈ netBall G r z 258, S.voteAt ν η m y := by
    rintro ξ ⟨e, he, hne⟩
    obtain ⟨y, hy, h⟩ := S.hidden_support hr hne
    have hd : supDist y z ≤ 258 * r := by have := supDist_triangle y e.1 z; omega
    rcases h with h | ⟨hyG, hv⟩
    · left
      obtain ⟨x, hx, -, hm⟩ := S.exists_net_mark hG h hd
      simp only [mem_iUnion]; exact ⟨x, hx, hm⟩
    · right
      simp only [mem_iUnion]; exact ⟨y, Finset.mem_filter.2 ⟨hyG, hd⟩, hv⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ =>
    measure_le_rootCost (measurable_markData x) (S.measurableSet_mark m x)))
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ => ?_))
  refine (S.measure_vote_le hν hr hG (by linarith) m y).trans ?_
  have h0 : 0 ≤ netSum G r (S.markCost ν m) y 301 :=
    Finset.sum_nonneg fun x _ => S.markCost_nonneg hν m x
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The constant in (4.5). -/
def moveConst : ℝ := (4 * 259 + 2) ^ 2 + (4 * 258 + 2) ^ 2 * (2 * (4 * 301 + 2) ^ 2)

lemma moveConst_pos : 0 < moveConst := by unfold moveConst; positivity

/-- (4.5). -/
theorem moveProb_hasCost (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (hG : IsNet r G) (hη2 : η < 1 / 2)
    {p a : ℝ} (ha : 0 ≤ a) (h : ∀ x, HasCost p (fun m => S.markCost ν m x) a) (z : Vertex n) :
    HasCost p (fun m => S.moveProb ν G η m z) (moveConst * a) := by
  have c : ∀ (y : Vertex n) (b : ℕ), HasCost p (fun m => ∑ x ∈ netBall G r y b, S.markCost ν m x)
      ((4 * b + 2) ^ 2 * a) := fun y b =>
    HasCost.sum_le_card _ ha (card_netBall_le hr hG y b) fun x _ => h x
  have h₁ := c z 259
  have h₂ : HasCost p (fun m => ∑ y ∈ netBall G r z 258, 2 * netSum G r (S.markCost ν m) y 301)
      ((4 * (258 : ℕ) + 2) ^ 2 * (2 * ((4 * (301 : ℕ) + 2) ^ 2 * a))) :=
    HasCost.sum_le_card _ (by positivity) (card_netBall_le hr hG z 258) fun y _ =>
      (c y 301).const_mul zero_le_two
  refine (h₁.add h₂).mono (fun m => S.moveProb_le hν hr hG hη2 m z) (le_of_eq ?_)
  unfold moveConst; push_cast; ring

lemma dependsOn_moved_error (hr : 1 ≤ r) (m : Mask n) (z : Vertex n) :
    DependsOn (· ∈ S.moved ν G η m z) (edgeBall z (1043 * r)) := by
  intro ξ ξ' h
  refine propext (exists_congr fun e => and_congr_right fun he => ?_)
  rw [S.hidden_congr ν G η hr fun e' he' => ⟨rfl, h e' (by
    have := supDist_triangle e'.1 e.1 z; simp only [edgeBall, mem_setOf_eq]; omega)⟩]

/-- The probability of a transport near `z` only uses the mask within `1043 r`. -/
lemma dependsOn_moveProb (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (z : Vertex n) :
    DependsOn (fun m => S.moveProb ν G η m z) (edgeBall z (1043 * r)) := by
  intro m m' h
  have hset : S.moved ν G η m z = S.moved ν G η m' z := by
    ext ξ
    refine exists_congr fun e => and_congr_right fun he => ?_
    rw [S.hidden_congr ν G η hr (ξ' := ξ) fun e' he' => ⟨h e' (by
      have := supDist_triangle e'.1 e.1 z; simp only [edgeBall, mem_setOf_eq]; omega), rfl⟩]
  have hB := S.measurableSet_moved (ν := ν) (G := G) (η := η) m z
  change (errorMeasure ν m).real (S.moved ν G η m z) = (errorMeasure ν m').real (S.moved ν G η m' z)
  rw [← hset, ← integral_indicator_one hB, ← integral_indicator_one hB]
  refine hν.integral_congr_mask h (measurable_const.indicator hB) ?_
  intro ξ ξ' hξ
  have h₁ : ξ ∈ S.moved ν G η m z ↔ ξ' ∈ S.moved ν G η m z :=
    iff_of_eq (S.dependsOn_moved_error hr m z hξ)
  by_cases c : ξ ∈ S.moved ν G η m z
  · simp [c, h₁.1 c]
  · have c' : ξ' ∉ S.moved ν G η m z := fun d => c (h₁.2 d)
    simp [c, c']

open Classical in
/-- The net faces whose ball meets the support of `g`. -/
def cells (r : ℕ) (G : Finset (Vertex n)) (g : Edge n → ℝ) : Finset (Vertex n) :=
  G.filter fun z => ∃ e : Edge n, g e ≠ 0 ∧ supDist e.1 z ≤ r

/-- (4.6): the second moment of the average of a transport against a field `g`. -/
theorem integral_hidden_sq_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (hr : 1 ≤ r) (hG : IsNet r G)
    {M : ℝ} (hM : S.MassBound M) (hM1 : 1 ≤ M) {g : Edge n → ℝ} {γ : ℝ}
    (hg : ∀ e, |g e| ≤ γ) (m : Mask n) :
    ∫ ξ, (∑ e, g e * (S.hidden ν G η m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m) ≤
      (4 * 2086 + 2) ^ 2 * ((γ * (256 * massFactor * r * M)) ^ 2 *
        ∑ z ∈ cells r G g, S.moveProb ν G η m z) := by
  classical
  have hP := hν.isProbability m
  have hpi := hν.isProb m
  have hγ : 0 ≤ γ := (abs_nonneg _).trans (hg (0, .east))
  set B : ℝ := γ * (256 * massFactor * r * M) with hB
  have hmf : 0 < massFactor := by unfold massFactor; positivity
  have hB0 : 0 ≤ B := by positivity
  -- each edge belongs to one cell
  choose cell hcellG hcell using fun e : Edge n => hG.covers e.1
  set J := S.hidden ν G η m with hJ
  set X : Vertex n → (Edge n → ℝ) → ℝ := fun z ξ =>
    ∑ e ∈ Finset.univ.filter (fun e => cell e = z), g e * (J ξ e : ℝ) with hX
  have hsum : ∀ ξ, ∑ e, g e * (J ξ e : ℝ) = ∑ z ∈ cells r G g, X z ξ := by
    intro ξ
    have h₁ : ∑ e, g e * (J ξ e : ℝ) =
        ∑ e ∈ Finset.univ.filter (fun e => g e ≠ 0), g e * (J ξ e : ℝ) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun e _ => by by_cases h : g e = 0 <;> simp [h]
    have h₂ : ∀ z, X z ξ = ∑ e ∈ (Finset.univ.filter fun e => g e ≠ 0).filter (fun e => cell e = z),
        g e * (J ξ e : ℝ) := by
      intro z
      simp only [hX]
      rw [Finset.filter_comm, Finset.sum_filter (s := Finset.univ.filter fun e => cell e = z)]
      exact Finset.sum_congr rfl fun e _ => by by_cases h : g e = 0 <;> simp [h]
    rw [h₁]
    simp only [h₂]
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun e he => ?_) _
    exact Finset.mem_filter.2 ⟨hcellG e, e, (Finset.mem_filter.1 he).2, by
      rw [supDist_comm]; exact hcell e⟩
  have hJm : ∀ e, Measurable fun ξ => (J ξ e : ℝ) := fun e =>
    (Measurable.of_discrete (f := fun q : ℤ => (q : ℝ))).comp
      (measurable_pi_iff.1 (S.measurable_hidden ν G η m) e)
  have hXm : ∀ z, Measurable (X z) := fun z => Finset.measurable_sum _ fun e _ => (hJm e).const_mul _
  -- the size of one cell
  have hXb : ∀ z, ∀ ξ ∈ Generic n, |X z ξ| ≤ B := by
    intro z ξ hξ
    calc |X z ξ| ≤ ∑ e ∈ Finset.univ.filter (fun e => cell e = z), |g e * (J ξ e : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e ∈ Finset.univ.filter (fun e : Edge n => supDist e.1 z ≤ r), γ * |(J ξ e : ℝ)| := by
          refine le_trans (Finset.sum_le_sum fun e _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun e _ _ => by positivity)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg e) (abs_nonneg _)
          · rw [Finset.mem_filter] at he ⊢
            refine ⟨he.1, ?_⟩
            rw [supDist_comm, ← he.2]; exact hcell e
      _ ≤ B := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (S.sum_edgeBall_abs_hidden_le hr hG hM hM1 m hξ z) hγ
  have hX0 : ∀ z ξ, ξ ∉ S.moved ν G η m z → X z ξ = 0 := by
    intro z ξ hξ
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases h : J ξ e = 0
    · simp [h]
    · refine absurd ⟨e, ?_, h⟩ hξ
      rw [supDist_comm, ← (Finset.mem_filter.1 he).2]; exact hcell e
  have hgen := hν.ae_generic hn m
  have hXae : ∀ z, ∀ᵐ ξ ∂(errorMeasure ν m), ‖X z ξ‖ ≤ B := fun z =>
    hgen.mono fun ξ hξ => hXb z ξ hξ
  have hXi : ∀ z, Integrable (X z) (errorMeasure ν m) := fun z =>
    Integrable.of_bound (hXm z).aestronglyMeasurable B (hXae z)
  have hXX : ∀ z z', Integrable (fun ξ => X z ξ * X z' ξ) (errorMeasure ν m) := fun z z' =>
    (hXi z).mul_bdd (c := B) (hXm z').aestronglyMeasurable (hXae z')
  have hdep : ∀ z, DependsOn (X z) (edgeBall z (1043 * r)) := by
    intro z ξ ξ' h
    refine Finset.sum_congr rfl fun e he => ?_
    have hz : supDist e.1 z ≤ r := by
      rw [supDist_comm, ← (Finset.mem_filter.1 he).2]; exact hcell e
    rw [hJ, S.hidden_congr ν G η hr (ξ := ξ) (ξ' := ξ') fun e' he' => ⟨rfl, h e' (by
      have := supDist_triangle e'.1 e.1 z; simp only [edgeBall, mem_setOf_eq]; omega)⟩]
  have hcent : ∀ z, ∫ ξ, X z ξ ∂(errorMeasure ν m) = 0 := by
    intro z
    have hodd : ∀ ξ, X z (-ξ) = -X z ξ := by
      intro ξ
      simp only [hX, hJ, S.hidden_neg ν G η m ξ, Pi.neg_apply, Int.cast_neg, mul_neg,
        Finset.sum_neg_distrib]
    have h₁ : ∫ ξ, X z (-ξ) ∂(errorMeasure ν m) = ∫ ξ, X z ξ ∂(errorMeasure ν m) := by
      have h₂ := hν.measurePreserving_neg m
      conv_rhs => rw [← h₂.map_eq]
      exact (integral_map h₂.measurable.aemeasurable (hXm z).aestronglyMeasurable).symm
    simp only [hodd, integral_neg] at h₁
    linarith
  have hfar : ∀ z ∈ cells r G g, ∀ z' ∈ cells r G g, ¬supDist z' z ≤ 2086 * r →
      ∫ ξ, X z ξ * X z' ξ ∂(errorMeasure ν m) = 0 := by
    intro z _ z' _ hd
    have disj : Disjoint (edgeBall z (1043 * r)) (edgeBall z' (1043 * r)) := by
      rw [Set.disjoint_left]
      intro e he he'
      simp only [edgeBall, mem_setOf_eq] at he he'
      have := supDist_triangle z' e.1 z
      rw [supDist_comm z' e.1] at this
      omega
    have h := (indepFun_of_dependsOn (ν := fun e => ν e (m e)) disj (hXm z) (hXm z') (hdep z)
      (hdep z')).integral_mul_eq_mul_integral (hXm z).aestronglyMeasurable
      (hXm z').aestronglyMeasurable
    have h' : ∫ ξ, X z ξ * X z' ξ ∂(errorMeasure ν m) =
        (∫ ξ, X z ξ ∂(errorMeasure ν m)) * ∫ ξ, X z' ξ ∂(errorMeasure ν m) := h
    rw [h', hcent, zero_mul]
  have hone : ∀ z, ∫ ξ, X z ξ ^ 2 ∂(errorMeasure ν m) ≤ B ^ 2 * S.moveProb ν G η m z := by
    intro z
    have hm := S.measurableSet_moved (ν := ν) (G := G) (η := η) m z
    calc ∫ ξ, X z ξ ^ 2 ∂(errorMeasure ν m)
        ≤ ∫ ξ, (S.moved ν G η m z).indicator (fun _ => B ^ 2) ξ ∂(errorMeasure ν m) := by
          refine integral_mono_ae (by simpa only [sq] using hXX z z)
            ((integrable_const _).indicator hm) ?_
          filter_upwards [hgen] with ξ hξ
          by_cases h : ξ ∈ S.moved ν G η m z
          · rw [indicator_of_mem h, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hXb z ξ hξ) 2
          · rw [indicator_of_notMem h, hX0 z ξ h]; simp
      _ = B ^ 2 * S.moveProb ν G η m z := by
          rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]; rfl
  simp only [hsum]
  refine (integral_sum_sq_le (cells r G g) X (fun z z' => supDist z' z ≤ 2086 * r)
    (fun z z' h => by rw [supDist_comm]; exact h) (fun z _ z' _ => hXX z z') hfar
    (N := (4 * 2086 + 2) ^ 2) fun z _ => ?_).trans ?_
  · have h := card_netBall_le hr hG z 2086
    refine le_trans ?_ (h.trans (by norm_num))
    exact_mod_cast Finset.card_le_card fun x hx => by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx.1).1, hx.2⟩
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => hone z

/-- The number of cells that meet a field carried by a ball. -/
lemma card_cells_le (hr : 1 ≤ r) (hG : IsNet r G) {g : Edge n → ℝ} {x : Vertex n} {s : ℕ}
    (hg : ∀ e, g e ≠ 0 → supDist e.1 x ≤ s) :
    ((cells r G g).card : ℝ) ≤ (4 * (s / r : ℝ) + 6) ^ 2 := by
  classical
  have h := card_net_le hr hG x (s + r)
  have hrpos : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have e : (4 * (((s + r : ℕ) : ℝ) / r) + 2) = 4 * (s / r : ℝ) + 6 := by
    push_cast; field_simp; ring
  rw [e] at h
  refine le_trans ?_ h
  exact_mod_cast Finset.card_le_card fun z hz => by
    obtain ⟨hzG, e, he, hd⟩ := Finset.mem_filter.1 hz
    refine Finset.mem_filter.2 ⟨hzG, ?_⟩
    have h₁ := supDist_triangle z e.1 x
    rw [supDist_comm z e.1] at h₁
    have := hg e he
    omega

end ScaleState

end BoseGas2D.Planar
