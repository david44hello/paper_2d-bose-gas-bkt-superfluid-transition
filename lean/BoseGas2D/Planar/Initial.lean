-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Mass
public import BoseGas2D.Planar.Cost

/-!
# The initial fields

At the first scale `E` is the original error, `v` the principal lift of the observed curl, and
`k = dE - v` the nearest integer to the curl of the errors. A mark needs an error of size at least
`1/8` nearby.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

variable {n : ℕ} [NeZero n]

/-! ### The principal lift -/

open Classical in
/-- The representative in `(-1/2, 1/2)`, and zero at the half turn. -/
def principal (c : UnitAddCircle) : ℝ :=
  if c = ((1 / 2 : ℝ) : UnitAddCircle) then 0 else (AddCircle.equivIoc (1 : ℝ) (-1 / 2) c : ℝ)

lemma coe_eq_coe_iff {s t : ℝ} : (s : UnitAddCircle) = t ↔ ∃ q : ℤ, s - t = q := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one]
  exact exists_congr fun q => eq_comm

lemma roundZero_close (s : ℝ) : |s - roundZero s| ≤ 1 / 2 := by
  unfold roundZero
  split_ifs with h0
  · have h₁ := Int.le_ceil (s - 1 / 2)
    have h₂ := Int.ceil_lt_add_one (s - 1 / 2)
    rw [abs_le]; constructor <;> linarith
  · have h₁ := Int.floor_le (s + 1 / 2)
    have h₂ := Int.lt_floor_add_one (s + 1 / 2)
    rw [abs_le]; constructor <;> linarith

lemma principal_coe {s : ℝ} (hs : (s : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    principal s = s - roundZero s := by
  classical
  unfold principal
  rw [if_neg hs]
  set l := (AddCircle.equivIoc (1 : ℝ) (-1 / 2)) (s : UnitAddCircle) with hl
  have h₁ : ((l : ℝ) : UnitAddCircle) = s := AddCircle.coe_equivIoc
  have h₂ : (l : ℝ) ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := l.2
  have h₃ : (l : ℝ) ≠ 1 / 2 := fun h => hs (by rw [← h₁, h])
  have h₄ : (l : ℝ) < 1 / 2 := lt_of_le_of_ne (by linarith [h₂.2]) h₃
  obtain ⟨q, hq⟩ := coe_eq_coe_iff.1 h₁
  have h₅ := abs_le.1 (roundZero_close s)
  have h₆ : s - roundZero s ≠ 1 / 2 := fun h => hs (coe_eq_coe_iff.2 ⟨roundZero s, by linarith⟩)
  have h₇ : s - roundZero s ≠ -(1 / 2) := fun h =>
    hs (coe_eq_coe_iff.2 ⟨roundZero s - 1, by push_cast; linarith⟩)
  have h₈ : s - roundZero s < 1 / 2 := lt_of_le_of_ne h₅.2 h₆
  have h₉ : -(1 / 2) < s - roundZero s := lt_of_le_of_ne h₅.1 (Ne.symm h₇)
  have h10 : (((q + roundZero s : ℤ)) : ℝ) = l - (s - roundZero s) := by push_cast; linarith
  have h11 : (((q + roundZero s : ℤ)) : ℝ) < 1 := by rw [h10]; linarith
  have h12 : (-1 : ℝ) < ((q + roundZero s : ℤ) : ℝ) := by rw [h10]; linarith [h₂.1]
  have h13 : q + roundZero s = 0 := by
    have a : q + roundZero s < 1 := by exact_mod_cast h11
    have b : -1 < q + roundZero s := by exact_mod_cast h12
    omega
  rw [h13] at h10
  push_cast at h10
  linarith

lemma neg_half : -((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_neg]
  exact coe_eq_coe_iff.2 ⟨-1, by norm_num⟩

lemma principal_neg (c : UnitAddCircle) : principal (-c) = -principal c := by
  by_cases h : c = ((1 / 2 : ℝ) : UnitAddCircle)
  · rw [h, neg_half]; simp [principal]
  · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective c
    have h' : ((-s : ℝ) : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
      intro e
      apply h
      have : -(-((s : ℝ) : UnitAddCircle)) = -((1 / 2 : ℝ) : UnitAddCircle) := by
        rw [← AddCircle.coe_neg, e]
      rw [neg_neg, neg_half] at this
      exact this
    change principal (-((s : ℝ) : UnitAddCircle)) = -principal ((s : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_neg, principal_coe h', principal_coe h, roundZero_neg]
    push_cast; ring

lemma abs_principal_le (c : UnitAddCircle) : |principal c| ≤ 1 / 2 := by
  unfold principal
  split_ifs
  · norm_num
  · have h := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) c).2
    rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma measurable_principal : Measurable principal := by
  classical
  refine Measurable.ite (measurableSet_singleton _) measurable_const ?_
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-1 / 2)).measurable

/-! ### The state -/

lemma curl_neg_apply (ξ : Edge n → ℝ) (x : Vertex n) : curl (-ξ) x = -curl ξ x :=
  congrFun (curl_neg ξ) x

lemma measurable_curl (x : Vertex n) : Measurable fun ξ : Edge n → ℝ => curl ξ x := by
  unfold curl; fun_prop

/-- The fields at scale 4. -/
def initial (n : ℕ) [NeZero n] : ScaleState n 4 where
  E _ ξ := ξ
  k _ ξ x := roundZero (curl ξ x)
  v _ d x := principal (d x)
  measurable_E _ := measurable_id
  measurable_k _ := measurable_pi_iff.2 fun x => measurable_roundZero.comp (measurable_curl x)
  measurable_v _ := measurable_pi_iff.2 fun x => measurable_principal.comp (measurable_pi_apply x)
  local_E _ _ _ _ e h := (h e (by simp)).2
  local_k _ _ _ _ x h := by rw [curl_congr fun e he => (h e (by omega)).2]
  local_v _ _ _ _ x _ h := by rw [h x (by simp)]
  odd_E _ _ := rfl
  odd_k _ ξ := by funext x; simp only [curl_neg_apply, roundZero_neg, Pi.neg_apply]
  odd_v _ d := by funext x; simp only [Pi.neg_apply, principal_neg]
  lift _ ξ hξ x := by
    have h := hξ.1 x
    rw [faceData_eq_coe] at h ⊢
    exact principal_coe h

lemma massBound_initial : (initial n).MassBound 324 := by
  intro m ξ hξ x
  have hpt : ∀ y, |(initial n).v m (faceData ξ) y| + |((initial n).k m ξ y : ℝ)| ≤ 4 := by
    intro y
    have h₁ : |(initial n).v m (faceData ξ) y| ≤ 1 / 2 := abs_principal_le _
    have h₂ : |((initial n).k m ξ y : ℝ)| ≤ |curl ξ y| + 1 := abs_roundZero_le _
    have h₃ : |curl ξ y| ≤ 2 := by
      have a := fun e => abs_le.1 (hξ.2 e)
      unfold curl
      have a₁ := a (y, .east)
      have a₂ := a ((y.1 + 1, y.2), .north)
      have a₃ := a ((y.1, y.2 + 1), .east)
      have a₄ := a (y, .north)
      rw [abs_le]; constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₄.1, a₄.2]
    linarith
  calc _ ≤ ∑ _y ∈ ball x 4, (4 : ℝ) := Finset.sum_le_sum fun y _ => hpt y
    _ = (ball x 4).card * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 324 := by
        have : ((ball x 4).card : ℝ) ≤ 81 := by exact_mod_cast card_ball_le x 4
        linarith

/-! ### Second moments of the original errors -/

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ}

lemma ErrorLaw.integrable_sq (hν : ErrorLaw σ ν) (e : Edge n) (b : Bool) :
    Integrable (fun s : ℝ => s ^ 2) (ν e b) := by
  have := hν.prob e b
  refine Integrable.of_bound (by fun_prop) (1 / 4) ?_
  have h : ∀ᵐ s ∂(ν e b), s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [ae_iff]; exact hν.support e b
  filter_upwards [h] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg s)]
  nlinarith [hs.1, hs.2]

/-- The second moment of an error is at most `σ²`, and at most one on erased edges. -/
lemma ErrorLaw.second_moment_le (hν : ErrorLaw σ ν) (e : Edge n) (b : Bool) :
    ∫ s, s ^ 2 ∂(ν e b) ≤ σ ^ 2 + if b then 1 else 0 := by
  have := hν.prob e b
  cases b
  · simpa using hν.second_moment e
  · have h : ∀ᵐ s ∂(ν e true), s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [ae_iff]; exact hν.support e true
    calc ∫ s, s ^ 2 ∂(ν e true) ≤ ∫ _, (1 : ℝ) ∂(ν e true) := by
          refine integral_mono_ae (hν.integrable_sq e true) (integrable_const _) ?_
          filter_upwards [h] with s hs
          nlinarith [hs.1, hs.2]
      _ = 1 := by simp
      _ ≤ _ := by simp [sq_nonneg]

lemma ErrorLaw.integral_eval_sq (hν : ErrorLaw σ ν) (m : Mask n) (e : Edge n) :
    ∫ ξ, ξ e ^ 2 ∂(errorMeasure ν m) = ∫ s, s ^ 2 ∂(ν e (m e)) := by
  have := hν.isProb m
  have h := (measurePreserving_eval (fun e => ν e (m e)) e).map_eq
  rw [← h, integral_map (measurable_pi_apply e).aemeasurable (by fun_prop)]
  rfl

lemma ErrorLaw.integrable_eval_sq (hν : ErrorLaw σ ν) (m : Mask n) (e : Edge n) :
    Integrable (fun ξ : Edge n → ℝ => ξ e ^ 2) (errorMeasure ν m) := by
  have := hν.isProb m
  exact (measurePreserving_eval (fun e => ν e (m e)) e).integrable_comp_of_integrable
    (hν.integrable_sq e (m e))

/-- At the first scale the cost of a mark is of the order `σ + √p`. -/
theorem initial_markCost_hasCost (hν : ErrorLaw σ ν) {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    (h : 15488 * (σ ^ 2 + p) ≤ c ^ 2) (x : Vertex n) :
    HasCost p (fun m => (initial n).markCost ν m x) c := by
  classical
  set F : Finset (Edge n) := Finset.univ.filter fun e => supDist e.1 x ≤ 5 with hF
  have hbase : HasCost p (fun m : Mask n => ∑ e ∈ F, 64 * (σ ^ 2 + if m e then 1 else 0))
      (242 * (64 * (σ ^ 2 + p))) := by
    refine HasCost.sum_le_card F ?_ ?_ fun e _ =>
      ((HasCost.const (sq_nonneg σ)).add (HasCost.bit e)).const_mul (by norm_num)
    · positivity
    · have := card_edgeBall_le x 5
      exact_mod_cast this
  refine (HasCost.sqrt hc (fun m => Finset.sum_nonneg fun e _ => ?_)
    (hbase.mono (fun _ => le_rfl) (by linarith))).mono (fun m => ?_) le_rfl
  · split_ifs <;> positivity
  have hP := hν.isProbability m
  have hle : (initial n).markCost ν m x ≤ √((errorMeasure ν m).real ((initial n).mark m x)) := by
    have h₁ := affinity_le_sqrt (μ := errorMeasure ν m) (D := ScaleState.markData 4 x)
      (P := (initial n).mark m x) (N := univ) (IsWeight.const (X := Vertex n → UnitAddCircle) one_pos)
      (a := (errorMeasure ν m).real ((initial n).mark m x)) (c := 1)
      (by
        have := integral_indicator_one (μ := errorMeasure ν m) ((initial n).measurableSet_mark m x)
        simp only [inv_one]
        exact le_of_eq this) (by simp) measureReal_nonneg zero_le_one
    rwa [mul_one] at h₁
  refine hle.trans (Real.sqrt_le_sqrt ?_)
  have hsub : (initial n).mark m x ⊆ ⋃ e ∈ F, {ξ : Edge n → ℝ | 1 / 64 ≤ ξ e ^ 2} := by
    rintro ξ ⟨y, hy, hk⟩
    have h₁ : 1 / 2 ≤ |curl ξ y| := by
      by_contra hc'
      push Not at hc'
      exact hk (roundZero_eq (by simpa using hc'))
    by_contra hcon
    simp only [mem_iUnion, not_exists, mem_setOf_eq, not_le] at hcon
    have small : ∀ e : Edge n, supDist e.1 y ≤ 1 → |ξ e| < 1 / 8 := by
      intro e he
      have h₂ := hcon e (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have := supDist_triangle e.1 y x; omega⟩)
      exact abs_lt_of_sq_lt_sq (by norm_num; linarith) (by norm_num)
    have b₁ := abs_lt.1 (small (y, .east) (by simp))
    have b₂ := abs_lt.1 (small ((y.1 + 1, y.2), .north) (supDist_east y))
    have b₃ := abs_lt.1 (small ((y.1, y.2 + 1), .east) (supDist_north y))
    have b₄ := abs_lt.1 (small (y, .north) (by simp))
    have : |curl ξ y| < 1 / 2 := by
      unfold curl
      rw [abs_lt]; constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2, b₄.1, b₄.2]
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun e _ => ?_))
  have h₁ := mul_meas_ge_le_integral_of_nonneg (μ := errorMeasure ν m)
    (f := fun ξ : Edge n → ℝ => ξ e ^ 2) (Filter.Eventually.of_forall fun ξ => sq_nonneg _)
    (hν.integrable_eval_sq m e) (1 / 64)
  rw [hν.integral_eval_sq] at h₁
  have h₂ := hν.second_moment_le e (m e)
  linarith

end BoseGas2D.Planar
