-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.StepBound
public import BoseGas2D.Planar.NetCount

/-!
# Locality in the mask, and deterministic bounds

The costs of marks and tests only use the mask nearby. The total size of the fields in a ball of
radius `r` grows by at most a constant factor per scale, which gives (4.4).
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r) {σ : ℝ} {ν : Edge n → Bool → Measure ℝ}

/-! ### Locality in the mask -/

lemma mark_congr {m m' : Mask n} {x : Vertex n} (h : ∀ e ∈ edgeBall x (2 * r), m e = m' e) :
    S.mark m x = S.mark m' x := by
  ext ξ
  refine exists_congr fun y => and_congr_right fun hy => ?_
  rw [S.local_k m m' ξ ξ y fun e he => ⟨h e (by
    have := supDist_triangle e.1 y x; simp only [edgeBall, mem_setOf_eq]; omega), rfl⟩]

lemma dependsOn_markCost (hν : ErrorLaw σ ν) (hr : 1 ≤ r) (x : Vertex n) :
    DependsOn (fun m => S.markCost ν m x) (edgeBall x (4 * r)) := by
  intro m m' h
  have hmark : S.mark m x = S.mark m' x := S.mark_congr fun e he => h e (by
    simp only [edgeBall, mem_setOf_eq] at he ⊢; omega)
  have hD := measurable_markData (n := n) (r := r) x
  have hdat : DependsOn (markData (n := n) r x) (edgeBall x (4 * r)) :=
    dependsOn_localData x (by omega)
  have key : ∀ g : (Vertex n → UnitAddCircle) → ℝ, IsWeight g →
      pairCost (errorMeasure ν m) (markData r x) (S.mark m x) univ g =
        pairCost (errorMeasure ν m') (markData r x) (S.mark m x) univ g := by
    intro g hg
    unfold pairCost
    congr 2
    · refine hν.integral_congr_mask h
        (((hg.meas.comp hD).inv).indicator (S.measurableSet_mark m x)) ?_
      intro ξ ξ' hξ
      have h₁ : ξ ∈ S.mark m x ↔ ξ' ∈ S.mark m x :=
        iff_of_eq (S.dependsOn_mark m x (by omega) hξ)
      by_cases a : ξ ∈ S.mark m x
      · simp [a, h₁.1 a, hdat hξ]
      · have a' : ξ' ∉ S.mark m x := fun c => a (h₁.2 c)
        simp [a, a']
    · refine hν.integral_congr_mask h ((hg.meas.comp hD).indicator MeasurableSet.univ) ?_
      intro ξ ξ' hξ
      simp only [indicator_univ, hdat hξ]
  change rootCost (errorMeasure ν m) (markData r x) (S.mark m x) =
    rootCost (errorMeasure ν m') (markData r x) (S.mark m' x)
  rw [← hmark]
  unfold rootCost affinity
  congr 1
  ext c
  refine exists_congr fun g => and_congr_right fun hg => ?_
  rw [key g hg]

lemma dependsOn_testTail (hν : ErrorLaw σ ν) (hr : 1 ≤ r) {a b : ℕ} (hab : a < b) (z : Vertex n) :
    DependsOn (fun m => S.testTail ν a b m z) {e | a * r ≤ supDist e.1 z + r} := by
  intro m m' h
  have hnoise : S.testNoise a b m z = S.testNoise a b m' z := by
    funext ξ
    rw [testNoise_eq, testNoise_eq]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : supDist e.1 z + 1 ≤ a * r
    · rw [cocurl_cutoff_eq_zero hr hab he, zero_mul, zero_mul]
    · rw [S.local_E m m' ξ ξ e fun e' he' => ⟨h e' ?_, rfl⟩]
      have := supDist_triangle e.1 e'.1 z
      rw [supDist_comm e.1 e'.1] at this
      simp only [mem_setOf_eq]; omega
  have hloud : S.loud a b m z = S.loud a b m' z := by unfold loud; rw [hnoise]
  have hB := S.measurableSet_loud a b m z
  change (errorMeasure ν m).real (S.loud a b m z) = (errorMeasure ν m').real (S.loud a b m' z)
  rw [← hloud, ← integral_indicator_one hB, ← integral_indicator_one hB]
  refine hν.integral_congr_mask h (measurable_const.indicator hB) ?_
  intro ξ ξ' hξ
  have h₁ : ξ ∈ S.loud a b m z ↔ ξ' ∈ S.loud a b m z := by
    simp only [loud, mem_setOf_eq, S.dependsOn_testNoise hr hab m z hξ]
  by_cases c : ξ ∈ S.loud a b m z
  · simp [c, h₁.1 c]
  · have c' : ξ' ∉ S.loud a b m z := fun d => c (h₁.2 d)
    simp [c, c']

/-! ### The mass in a ball -/

/-- The sum of `|v| + |k|` over every ball of radius `r` is at most `M`. -/
def MassBound (M : ℝ) : Prop :=
  ∀ m, ∀ ξ ∈ Generic n, ∀ x,
    ∑ y ∈ ball x r, (|S.v m (faceData ξ) y| + |(S.k m ξ y : ℝ)|) ≤ M

end ScaleState

lemma sum_biUnion_le_sum {α κ : Type*} [DecidableEq α] (s : Finset κ) (t : κ → Finset α)
    {F : α → ℝ} (hF : ∀ y, 0 ≤ F y) :
    ∑ y ∈ s.biUnion t, F y ≤ ∑ z ∈ s, ∑ y ∈ t z, F y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := F)
    have h' : 0 ≤ ∑ y ∈ t a ∩ s.biUnion t, F y := Finset.sum_nonneg fun y _ => hF y
    linarith

/-- A bound on balls of radius `r` gives a bound on larger balls. -/
lemma sum_ball_le {r : ℕ} (hr : 1 ≤ r) {F : Vertex n → ℝ} (hF : ∀ y, 0 ≤ F y) {M : ℝ}
    (hM : ∀ x, ∑ y ∈ ball x r, F y ≤ M) (x : Vertex n) (b : ℕ) :
    ∑ y ∈ ball x (b * r), F y ≤ (4 * (b + 1) + 2) ^ 2 * M := by
  classical
  obtain ⟨G, hG⟩ := exists_isNet n r
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun y _ => hF y).trans (hM x)
  have hsub : ball x (b * r) ⊆ (netBall G r x (b + 1)).biUnion fun z => ball z r := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hG.covers y
    rw [mem_ball] at hy
    refine Finset.mem_biUnion.2 ⟨z, Finset.mem_filter.2 ⟨hz, ?_⟩, ?_⟩
    · have := supDist_triangle z y x; rw [add_mul]; omega
    · rw [mem_ball, supDist_comm]; exact hzy
  calc ∑ y ∈ ball x (b * r), F y ≤ ∑ y ∈ (netBall G r x (b + 1)).biUnion fun z => ball z r, F y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hF y
    _ ≤ ∑ z ∈ netBall G r x (b + 1), ∑ y ∈ ball z r, F y :=
        sum_biUnion_le_sum _ _ hF
    _ ≤ ∑ _z ∈ netBall G r x (b + 1), M := Finset.sum_le_sum fun z _ => hM z
    _ = (netBall G r x (b + 1)).card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (b + 1) + 2) ^ 2 * M := by
        have := card_netBall_le hr hG x (b + 1)
        push_cast at this
        exact mul_le_mul_of_nonneg_right this hM0

namespace ScaleState

variable {r : ℕ} (S : ScaleState n r) {ν : Edge n → Bool → Measure ℝ} {G : Finset (Vertex n)}
  {η M : ℝ}

lemma sum_ball_abs_v_le (hr : 1 ≤ r) (hM : S.MassBound M) (m : Mask n) {ξ : Edge n → ℝ}
    (hξ : ξ ∈ Generic n) (x : Vertex n) (b : ℕ) :
    ∑ y ∈ ball x (b * r), |S.v m (faceData ξ) y| ≤ (4 * (b + 1) + 2) ^ 2 * M :=
  sum_ball_le hr (fun _ => abs_nonneg _) (fun x => (Finset.sum_le_sum fun y _ =>
    le_add_of_nonneg_right (abs_nonneg _)).trans (hM m ξ hξ x)) x b

lemma sum_ball_abs_k_le (hr : 1 ≤ r) (hM : S.MassBound M) (m : Mask n) {ξ : Edge n → ℝ}
    (hξ : ξ ∈ Generic n) (x : Vertex n) (b : ℕ) :
    ∑ y ∈ ball x (b * r), |(S.k m ξ y : ℝ)| ≤ (4 * (b + 1) + 2) ^ 2 * M :=
  sum_ball_le hr (fun _ => abs_nonneg _) (fun x => (Finset.sum_le_sum fun y _ =>
    le_add_of_nonneg_left (abs_nonneg _)).trans (hM m ξ hξ x)) x b

lemma abs_proposal_le (hr : 1 ≤ r) (hM : S.MassBound M) (hM1 : 1 ≤ M) (m : Mask n)
    {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n) (z : Vertex n) :
    |(S.proposal ν G η m (faceData ξ) z : ℝ)| ≤ (518 ^ 2 + 1) * M := by
  have h₁ : |S.statistic 120 128 m z (faceData ξ)| ≤ 518 ^ 2 * M := by
    have h := S.sum_ball_abs_v_le hr hM m hξ z 128
    norm_num at h
    refine le_trans ?_ (h.trans (by norm_num))
    unfold statistic
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e := Finset.sum_subset (Finset.subset_univ (ball z (128 * r)))
      (f := fun x => |cutoff r 120 128 z x * S.v m (faceData ξ) x|) fun x _ hx => by
        rw [mem_ball, not_le] at hx
        rw [cutoff_eq_zero (by norm_num) hx.le, zero_mul, abs_zero]
    rw [← e]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg r 120 128 z x)]
    exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one r 120 128 z x)
  unfold proposal
  split_ifs
  · refine (abs_roundZero_le _).trans ?_
    linarith
  · simp only [Int.cast_zero, abs_zero]
    positivity

lemma sum_ball_abs_correction_le (hr : 1 ≤ r) (hG : IsNet r G) (hM : S.MassBound M) (hM1 : 1 ≤ M)
    (m : Mask n) {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n) (x : Vertex n) (b : ℕ) :
    ∑ y ∈ ball x (b * r), |(S.correction ν G η m (faceData ξ) y : ℝ)| ≤
      (4 * b + 2) ^ 2 * ((518 ^ 2 + 1) * M) := by
  classical
  have hsupp : ∀ y, S.correction ν G η m (faceData ξ) y ≠ 0 → y ∈ G := by
    intro y hy
    by_contra hyG
    apply hy
    simp [correction, elect, proposal, hyG]
  have hle : ∀ y, |(S.correction ν G η m (faceData ξ) y : ℝ)| ≤ (518 ^ 2 + 1) * M := by
    intro y
    unfold correction elect
    split_ifs
    · exact S.abs_proposal_le hr hM hM1 m hξ y
    · simp only [Int.cast_zero, abs_zero]; positivity
  calc ∑ y ∈ ball x (b * r), |(S.correction ν G η m (faceData ξ) y : ℝ)|
      = ∑ y ∈ netBall G r x b, |(S.correction ν G η m (faceData ξ) y : ℝ)| := by
        symm
        refine Finset.sum_subset (fun y hy => mem_ball.2 (Finset.mem_filter.1 hy).2) fun y hy hy' => ?_
        have : S.correction ν G η m (faceData ξ) y = 0 := by
          by_contra hc
          exact hy' (Finset.mem_filter.2 ⟨hsupp y hc, mem_ball.1 hy⟩)
        simp [this]
    _ ≤ ∑ _y ∈ netBall G r x b, (518 ^ 2 + 1) * M := Finset.sum_le_sum fun y _ => hle y
    _ = (netBall G r x b).card * ((518 ^ 2 + 1) * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_netBall_le hr hG x b) (by positivity)

/-- The factor by which the mass may grow in one step. -/
def massFactor : ℝ := (4 * (2048 + 1) + 2) ^ 2 + (4 * (2048 + 1) + 2) ^ 2 +
  2 * ((4 * 2048 + 2) ^ 2 * (518 ^ 2 + 1))

theorem massBound_next (hr : 1 ≤ r) (hG : IsNet r G) (hM : S.MassBound M) (hM1 : 1 ≤ M) :
    (S.next ν G η hr).MassBound (massFactor * M) := by
  classical
  intro m ξ hξ x
  have h₁ := S.sum_ball_abs_v_le hr hM m hξ x 2048
  have h₂ := S.sum_ball_abs_k_le hr hM m hξ x 2048
  have h₃ := S.sum_ball_abs_correction_le (ν := ν) (η := η) hr hG hM hM1 m hξ x 2048
  have hpt : ∀ y, |(S.next ν G η hr).v m (faceData ξ) y| + |((S.next ν G η hr).k m ξ y : ℝ)| ≤
      |S.v m (faceData ξ) y| + |(S.k m ξ y : ℝ)| +
        2 * |(S.correction ν G η m (faceData ξ) y : ℝ)| := by
    intro y
    have a₁ : |(S.next ν G η hr).v m (faceData ξ) y| ≤
        |S.v m (faceData ξ) y| + |(S.correction ν G η m (faceData ξ) y : ℝ)| := abs_add_le _ _
    have a₂ : |((S.next ν G η hr).k m ξ y : ℝ)| ≤
        |(S.k m ξ y : ℝ)| + |(S.correction ν G η m (faceData ξ) y : ℝ)| := by
      change |((residual (128 * r) (S.corrected ν G η m ξ) y : ℤ) : ℝ)| ≤ _
      unfold residual
      split_ifs
      · simp only [Int.cast_zero, abs_zero]; positivity
      · simp only [corrected, Pi.sub_apply, Int.cast_sub]
        exact abs_sub _ _
    linarith
  refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at h₁ h₂ h₃
  unfold massFactor
  linarith

/-- The mass of the transport in a ball, (4.4). -/
theorem sum_edgeBall_abs_hidden_le (hr : 1 ≤ r) (hG : IsNet r G) (hM : S.MassBound M)
    (hM1 : 1 ≤ M) (m : Mask n) {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n) (x : Vertex n) :
    ∑ e ∈ Finset.univ.filter (fun e : Edge n => supDist e.1 x ≤ r), |(S.hidden ν G η m ξ e : ℝ)| ≤
      256 * massFactor * r * M := by
  classical
  set κ := S.corrected ν G η m ξ with hκ
  have hterm : ∀ (e : Edge n), |(S.hidden ν G η m ξ e : ℝ)| ≤
      ∑ w ∈ ball e.1 (257 * r), |(κ w : ℝ)| * |(path w (anchor (cluster (128 * r) κ w)) e : ℝ)| := by
    intro e
    unfold hidden transport
    rw [Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e' := Finset.sum_subset (Finset.subset_univ (ball e.1 (257 * r)))
      (f := fun w => |((if Isolated (128 * r) κ w then
        κ w * path w (anchor (cluster (128 * r) κ w)) e else 0 : ℤ) : ℝ)|) fun w _ hw => by
        rw [mem_ball, not_le] at hw
        split_ifs with hi
        · by_cases hp : path w (anchor (cluster (128 * r) κ w)) e = 0
          · simp [hp]
          · have := supDist_of_transport_term hi hp
            omega
        · simp
    rw [← e']
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · push_cast; rw [abs_mul]
    · simp only [Int.cast_zero, abs_zero]; positivity
  have hpath : ∀ w, S.corrected ν G η m ξ w ≠ 0 →
      ∑ e, |(path w (anchor (cluster (128 * r) κ w)) e : ℝ)| ≤ 256 * r := by
    intro w hw
    have h₁ := sum_abs_path w (anchor (cluster (128 * r) κ w))
    have hmem : w ∈ cluster (128 * r) κ w := mem_cluster.2 ⟨by simp, hw⟩
    have h₂ := (mem_cluster.1 (anchor_mem ⟨w, hmem⟩)).1
    rw [supDist_comm] at h₂
    have h₃ : ∑ e, |path w (anchor (cluster (128 * r) κ w)) e| ≤ 256 * (r : ℤ) := by
      have : (supDist w (anchor (cluster (128 * r) κ w)) : ℤ) ≤ 128 * r := by exact_mod_cast h₂
      linarith
    exact_mod_cast h₃
  calc ∑ e ∈ Finset.univ.filter (fun e : Edge n => supDist e.1 x ≤ r), |(S.hidden ν G η m ξ e : ℝ)|
      ≤ ∑ e ∈ Finset.univ.filter (fun e : Edge n => supDist e.1 x ≤ r),
          ∑ w ∈ ball x (258 * r),
            |(κ w : ℝ)| * |(path w (anchor (cluster (128 * r) κ w)) e : ℝ)| := by
        refine Finset.sum_le_sum fun e he => (hterm e).trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => by positivity
        have h₁ := (Finset.mem_filter.1 he).2
        rw [mem_ball] at hw ⊢
        have := supDist_triangle w e.1 x
        omega
    _ = ∑ w ∈ ball x (258 * r), |(κ w : ℝ)| *
          ∑ e ∈ Finset.univ.filter (fun e : Edge n => supDist e.1 x ≤ r),
            |(path w (anchor (cluster (128 * r) κ w)) e : ℝ)| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ w ∈ ball x (258 * r), |(κ w : ℝ)| * (256 * r) := by
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hw : κ w = 0
        · simp [hw]
        · refine mul_le_mul_of_nonneg_left (le_trans ?_ (hpath w hw)) (abs_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => abs_nonneg _
    _ ≤ (∑ w ∈ ball x (258 * r), (|(S.k m ξ w : ℝ)| +
          |(S.correction ν G η m (faceData ξ) w : ℝ)|)) * (256 * r) := by
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        simp only [hκ, corrected, Pi.sub_apply, Int.cast_sub]
        exact abs_sub _ _
    _ ≤ (massFactor * M) * (256 * r) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Finset.sum_add_distrib]
        have h₂ := S.sum_ball_abs_k_le hr hM m hξ x 258
        have h₃ := S.sum_ball_abs_correction_le (ν := ν) (η := η) hr hG hM hM1 m hξ x 258
        push_cast at h₂ h₃
        have hM0 : 0 ≤ M := by linarith
        unfold massFactor
        nlinarith
    _ = _ := by ring

end ScaleState

end BoseGas2D.Planar
