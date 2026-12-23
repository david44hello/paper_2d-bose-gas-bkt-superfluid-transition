-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Variance
public import BoseGas2D.Planar.Initial

/-!
# Iteration in a random environment

Lemma 4.1: the step of local correction is repeated at the scales `4 · 2048^j`. The cost of a mark
decays like any fixed power of the scale, and the remaining errors stay small when averaged against
a spread field.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

variable {n : ℕ} [NeZero n]

/-! ### The scales -/

/-- The scale `r_j = 4 · 2048^j`. -/
def scale : ℕ → ℕ
  | 0 => 4
  | j + 1 => 2048 * scale j

lemma scale_eq (j : ℕ) : scale j = 4 * 2048 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [scale, ih, pow_succ]; ring

lemma four_le_scale (j : ℕ) : 4 ≤ scale j := by
  rw [scale_eq]; have := Nat.one_le_pow j 2048 (by norm_num); omega

lemma one_le_scale (j : ℕ) : 1 ≤ scale j := by have := four_le_scale j; omega

lemma scale_mono {i j : ℕ} (h : i ≤ j) : scale i ≤ scale j := by
  rw [scale_eq, scale_eq]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) h)

lemma scale_lt {i j : ℕ} (h : i < j) : 2048 * scale i ≤ scale j := scale_mono (i := i + 1) h

lemma scale_pos_real (j : ℕ) : (0 : ℝ) < scale j := by exact_mod_cast one_le_scale j

/-- A fixed net at each scale. -/
def net (n : ℕ) [NeZero n] (r : ℕ) : Finset (Vertex n) := (exists_isNet n r).choose

lemma isNet_net (n : ℕ) [NeZero n] (r : ℕ) : IsNet r (net n r) := (exists_isNet n r).choose_spec

/-- The fields at all scales. -/
def states (ν : Edge n → Bool → Measure ℝ) (η : ℝ) : (j : ℕ) → ScaleState n (scale j)
  | 0 => initial n
  | j + 1 => (states ν η j).next ν (net n (scale j)) η (one_le_scale j)

/-- The transport `J_i`. -/
def transportAt (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (i : ℕ) (m : Mask n) (ξ : Edge n → ℝ) :
    Edge n → ℤ := (states ν η i).hidden ν (net n (scale i)) η m ξ

/-- The probability that `J_i` is nonzero near `z`. -/
def moveAt (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (i : ℕ) (m : Mask n) (z : Vertex n) : ℝ :=
  (states ν η i).moveProb ν (net n (scale i)) η m z

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

/-- `E_j = ξ - ∑_{i<j} J_i`. -/
lemma states_E (j : ℕ) (m : Mask n) (ξ : Edge n → ℝ) (e : Edge n) :
    (states ν η j).E m ξ e = ξ e - ∑ i ∈ Finset.range j, (transportAt ν η i m ξ e : ℝ) := by
  induction j with
  | zero => simp [states, initial]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    rfl

lemma one_le_massFactor : 1 ≤ massFactor := by unfold massFactor; norm_num

lemma massFactor_le : massFactor ≤ 2048 ^ 5 := by unfold massFactor; norm_num

lemma massBound_states (j : ℕ) : (states ν η j).MassBound (324 * massFactor ^ j) := by
  induction j with
  | zero => rw [pow_zero, mul_one]; exact massBound_initial
  | succ j ih =>
    have h := (states ν η j).massBound_next (ν := ν) (η := η) (one_le_scale j) (isNet_net n _) ih
      (by have := one_le_pow₀ one_le_massFactor (n := j); linarith)
    have e : massFactor * (324 * massFactor ^ j) = 324 * massFactor ^ (j + 1) := by ring
    rw [e] at h
    exact h

lemma massFactor_pow_le (j : ℕ) : massFactor ^ j ≤ (scale j : ℝ) ^ 5 := by
  have h0 : 0 ≤ massFactor := zero_le_one.trans one_le_massFactor
  calc massFactor ^ j ≤ (2048 ^ 5) ^ j := pow_le_pow_left₀ h0 massFactor_le j
    _ = ((2048 : ℝ) ^ j) ^ 5 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (scale j : ℝ) ^ 5 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 5
        rw [scale_eq]; push_cast
        have : (0 : ℝ) ≤ 2048 ^ j := by positivity
        linarith

/-- The constant in the variance bound. -/
def hiddenConst : ℝ := (4 * 2086 + 2) ^ 2 * (256 * massFactor * 324) ^ 2

lemma hiddenConst_pos : 0 < hiddenConst := by
  have := one_le_massFactor
  unfold hiddenConst; positivity

/-- (4.6) at the scale `r_i`. -/
theorem integral_transport_sq_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (i : ℕ) {g : Edge n → ℝ} {γ : ℝ}
    (hg : ∀ e, |g e| ≤ γ) (m : Mask n) :
    ∫ ξ, (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m) ≤
      hiddenConst * γ ^ 2 * (scale i : ℝ) ^ 12 *
        ∑ z ∈ ScaleState.cells (scale i) (net n (scale i)) g, moveAt ν η i m z := by
  have hP := hν.isProbability m
  have hmf := one_le_massFactor
  have h := (states ν η i).integral_hidden_sq_le (η := η) hν hn (one_le_scale i) (isNet_net n _)
    (massBound_states i) (by have := one_le_pow₀ hmf (n := i); linarith) hg m
  refine h.trans ?_
  set s := ∑ z ∈ ScaleState.cells (scale i) (net n (scale i)) g,
    (states ν η i).moveProb ν (net n (scale i)) η m z with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun z _ => measureReal_nonneg
  have hγ : 0 ≤ γ := (abs_nonneg _).trans (hg (0, .east))
  have hr := scale_pos_real i
  have h₁ : (γ * (256 * massFactor * scale i * (324 * massFactor ^ i))) ^ 2 ≤
      (256 * massFactor * 324) ^ 2 * γ ^ 2 * (scale i : ℝ) ^ 12 := by
    have h₂ : γ * (256 * massFactor * scale i * (324 * massFactor ^ i)) ≤
        (256 * massFactor * 324) * γ * (scale i : ℝ) ^ 6 := by
      have h₃ := massFactor_pow_le i
      calc γ * (256 * massFactor * scale i * (324 * massFactor ^ i))
          = (256 * massFactor * 324) * γ * scale i * massFactor ^ i := by ring
        _ ≤ (256 * massFactor * 324) * γ * scale i * (scale i : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = _ := by ring
    calc _ ≤ ((256 * massFactor * 324) * γ * (scale i : ℝ) ^ 6) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h₂ 2
      _ = _ := by ring
  calc _ ≤ (4 * 2086 + 2) ^ 2 * (((256 * massFactor * 324) ^ 2 * γ ^ 2 * (scale i : ℝ) ^ 12) * s) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hs0) (by positivity)
    _ = hiddenConst * γ ^ 2 * (scale i : ℝ) ^ 12 * s := by unfold hiddenConst; ring

/-! ### Averages of the original errors -/

lemma measurable_sum_mul (g : Edge n → ℝ) : Measurable fun ξ : Edge n → ℝ => ∑ e, g e * ξ e := by
  fun_prop

/-- The variance of a linear functional of the original errors. -/
lemma integral_sum_mul_sq_le (hν : ErrorLaw σ ν) (g : Edge n → ℝ) (m : Mask n) :
    ∫ ξ, (∑ e, g e * ξ e) ^ 2 ∂(errorMeasure ν m) ≤
      ∑ e, g e ^ 2 * (σ ^ 2 + if m e then 1 else 0) := by
  classical
  have hP := hν.isProbability m
  have hpi := hν.isProb m
  have hbd : ∀ e : Edge n, ∀ᵐ ξ ∂(errorMeasure ν m), ‖g e * ξ e‖ ≤ |g e| := by
    intro e
    have h : ∀ᵐ s ∂(ν e (m e)), s ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [ae_iff]; exact hν.support e (m e)
    have h' := (Measure.quasiMeasurePreserving_eval (fun e => ν e (m e)) e).ae h
    filter_upwards [h'] with ξ hξ
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · have := hξ.1; simp only [Function.eval] at this; linarith
    · have := hξ.2; simp only [Function.eval] at this; linarith
  have hm : ∀ e : Edge n, Measurable fun ξ : Edge n → ℝ => g e * ξ e := fun e => by fun_prop
  have hi : ∀ e, Integrable (fun ξ : Edge n → ℝ => g e * ξ e) (errorMeasure ν m) := fun e =>
    Integrable.of_bound (hm e).aestronglyMeasurable _ (hbd e)
  have hcent : ∀ e, ∫ ξ, g e * ξ e ∂(errorMeasure ν m) = 0 := by
    intro e
    have h₂ := hν.measurePreserving_neg m
    have h₁ : ∫ ξ, g e * (-ξ) e ∂(errorMeasure ν m) = ∫ ξ, g e * ξ e ∂(errorMeasure ν m) := by
      conv_rhs => rw [← h₂.map_eq]
      exact (integral_map h₂.measurable.aemeasurable (hm e).aestronglyMeasurable).symm
    simp only [Pi.neg_apply, mul_neg, integral_neg] at h₁
    linarith
  have hdep : ∀ e, DependsOn (fun ξ : Edge n → ℝ => g e * ξ e) {e} := fun e ξ ξ' h => by
    simp only [h e rfl]
  refine (integral_sum_sq_le Finset.univ (fun e (ξ : Edge n → ℝ) => g e * ξ e) (fun e e' => e = e')
    (fun _ _ h => h.symm) (fun e _ e' _ => (hi e).mul_bdd (hm e').aestronglyMeasurable (hbd e'))
    (fun e _ e' _ hne => ?_) (N := 1) fun e _ => ?_).trans ?_
  · have h := (indepFun_of_dependsOn (ν := fun e => ν e (m e)) (S := {e}) (T := {e'})
      (by simpa using hne) (hm e) (hm e') (hdep e) (hdep e')).integral_mul_eq_mul_integral (hm e).aestronglyMeasurable
      (hm e').aestronglyMeasurable
    have h' : ∫ ξ, g e * ξ e * (g e' * ξ e') ∂(errorMeasure ν m) =
      (∫ ξ, g e * ξ e ∂(errorMeasure ν m)) * ∫ ξ, g e' * ξ e' ∂(errorMeasure ν m) := h
    rw [h', hcent, zero_mul]
  · rw [Finset.filter_eq]; simp
  · rw [one_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    simp only [mul_pow]
    rw [integral_const_mul, hν.integral_eval_sq]
    exact mul_le_mul_of_nonneg_left (hν.second_moment_le e (m e)) (sq_nonneg _)

/-! ### Averages of the remaining errors -/

lemma sum_inv_scale_sq_le (j : ℕ) : ∑ i ∈ Finset.range j, 1 / (scale i : ℝ) ^ 2 ≤ 1 := by
  have h : ∀ j, ∑ i ∈ Finset.range j, 1 / (scale i : ℝ) ^ 2 ≤ 1 - (1 / 2) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have h₁ : 1 / (scale j : ℝ) ^ 2 ≤ (1 / 2) ^ (j + 1) := by
        rw [scale_eq, one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        push_cast
        have h₂ : (2 : ℝ) ^ j ≤ 2048 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        have h₃ : (1 : ℝ) ≤ 2048 ^ j := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        nlinarith
      have h₄ : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
      rw [h₄] at h₁ ⊢
      linarith
  exact (h j).trans (by have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
                        linarith)

lemma measurable_transportAt (i : ℕ) (m : Mask n) (e : Edge n) :
    Measurable fun ξ => (transportAt ν η i m ξ e : ℝ) :=
  (Measurable.of_discrete (f := fun q : ℤ => (q : ℝ))).comp
    (measurable_pi_iff.1 ((states ν η i).measurable_hidden ν _ η m) e)

lemma transportAt_bdd (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (i : ℕ) (m : Mask n) :
    ∃ C : ℝ, ∀ᵐ ξ ∂(errorMeasure ν m), ∀ e, |(transportAt ν η i m ξ e : ℝ)| ≤ C := by
  classical
  refine ⟨256 * massFactor * scale i * (324 * massFactor ^ i), ?_⟩
  filter_upwards [hν.ae_generic hn m] with ξ hξ e
  have h := (states ν η i).sum_edgeBall_abs_hidden_le (ν := ν) (η := η) (one_le_scale i)
    (isNet_net n _) (massBound_states i)
    (by have := one_le_pow₀ one_le_massFactor (n := i); linarith) m hξ e.1
  refine le_trans ?_ h
  exact Finset.single_le_sum (f := fun e => |((states ν η i).hidden ν (net n (scale i)) η m ξ e : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_filter.2 ⟨Finset.mem_univ e, by simp⟩)

lemma integrable_transport_sq (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (i : ℕ) (g : Edge n → ℝ)
    (m : Mask n) :
    Integrable (fun ξ => (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2) (errorMeasure ν m) := by
  have hP := hν.isProbability m
  obtain ⟨C, hC⟩ := transportAt_bdd (η := η) hν hn i m
  refine Integrable.of_bound ((Finset.measurable_sum _ fun e _ =>
    (measurable_transportAt i m e).const_mul _).pow_const 2).aestronglyMeasurable
    ((∑ e, |g e| * C) ^ 2) ?_
  filter_upwards [hC] with ξ hξ
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)) 2
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hξ e) (abs_nonneg _)

lemma integrable_error_sq (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (g : Edge n → ℝ) (m : Mask n) :
    Integrable (fun ξ : Edge n → ℝ => (∑ e, g e * ξ e) ^ 2) (errorMeasure ν m) := by
  have hP := hν.isProbability m
  refine Integrable.of_bound ((measurable_sum_mul g).pow_const 2).aestronglyMeasurable
    ((∑ e, |g e| * (1 / 2)) ^ 2) ?_
  filter_upwards [hν.ae_generic hn m] with ξ hξ
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun e _ => ?_)) 2
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hξ.2 e) (abs_nonneg _)

/-- The second moment of `⟨g, ξ - ∑_{i ∈ I} J_i⟩`, split over the scales with weights. -/
lemma integral_partial_sq_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (I : Finset ℕ) (g : Edge n → ℝ) (m : Mask n)
    {t : ℝ} (ht : 0 < t) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) :
    ∫ ξ, (∑ e, g e * ξ e - ∑ i ∈ I, ∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2
        ∂(errorMeasure ν m) ≤
      (t + ∑ i ∈ I, s i) *
        (t⁻¹ * ∫ ξ, (∑ e, g e * ξ e) ^ 2 ∂(errorMeasure ν m) + ∑ i ∈ I,
          (s i)⁻¹ * ∫ ξ, (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m)) := by
  have hpt : ∀ ξ, (∑ e, g e * ξ e - ∑ i ∈ I, ∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ≤
      (t + ∑ i ∈ I, s i) *
      (t⁻¹ * (∑ e, g e * ξ e) ^ 2 + ∑ i ∈ I,
        (s i)⁻¹ * (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2) := by
    intro ξ
    set a := ∑ e, g e * ξ e
    set b : ℕ → ℝ := fun i => ∑ e, g e * (transportAt ν η i m ξ e : ℝ)
    have h₂ : (∑ i ∈ I, b i) ^ 2 ≤ (∑ i ∈ I, s i) *
        ∑ i ∈ I, (s i)⁻¹ * b i ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => (hs i).le)
        (fun i _ => mul_nonneg (inv_pos.2 (hs i)).le (sq_nonneg _))
        fun i _ => by rw [← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul]
    change (a - ∑ i ∈ I, b i) ^ 2 ≤ _
    set A := ∑ i ∈ I, b i
    set U := ∑ i ∈ I, s i
    set W := ∑ i ∈ I, (s i)⁻¹ * b i ^ 2
    have hU : 0 ≤ U := Finset.sum_nonneg fun i _ => (hs i).le
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (hs i)).le (sq_nonneg _)
    -- `2 |a A| ≤ U a²/t + t W`
    have h₃ : -2 * a * A ≤ U * (t⁻¹ * a ^ 2) + t * W := by
      have h₄ : (a * A) ^ 2 ≤ (U * (t⁻¹ * a ^ 2)) * (t * W) := by
        have : (U * (t⁻¹ * a ^ 2)) * (t * W) = a ^ 2 * (U * W) := by field_simp
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      have h₅ : 0 ≤ U * (t⁻¹ * a ^ 2) := by positivity
      have h₆ : 0 ≤ t * W := by positivity
      have h₈ := abs_le_of_sq_le_sq (a := 2 * (a * A)) (b := U * (t⁻¹ * a ^ 2) + t * W)
        (by nlinarith [sq_nonneg (U * (t⁻¹ * a ^ 2) - t * W)]) (by positivity)
      linarith [(abs_le.1 h₈).1]
    have h₇ : t * (t⁻¹ * a ^ 2) = a ^ 2 := by field_simp
    calc (a - A) ^ 2 = a ^ 2 + (-2 * a * A) + A ^ 2 := by ring
      _ ≤ t * (t⁻¹ * a ^ 2) + (U * (t⁻¹ * a ^ 2) + t * W) + U * W := by rw [h₇]; linarith
      _ = (t + U) * (t⁻¹ * a ^ 2 + W) := by ring
  have hP := hν.isProbability m
  have i₁ := (integrable_error_sq hν hn g m).const_mul t⁻¹
  have i₂ : ∀ i ∈ I, Integrable (fun ξ => (s i)⁻¹ *
      (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2) (errorMeasure ν m) := fun i _ =>
    (integrable_transport_sq hν hn i g m).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => sq_nonneg _)
    ((i₁.add (integrable_finsetSum _ i₂)).const_mul _) (Filter.Eventually.of_forall hpt)).trans
    (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  have h := integral_add i₁ (integrable_finsetSum _ i₂)
  refine h.trans ?_
  rw [integral_const_mul, integral_finsetSum _ i₂]
  simp only [integral_const_mul]

/-- The second moment of `⟨g, E_j⟩`, split over the scales with weights. -/
lemma integral_states_sq_le (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (j : ℕ) (g : Edge n → ℝ) (m : Mask n)
    {t : ℝ} (ht : 0 < t) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) :
    ∫ ξ, (∑ e, g e * (states ν η j).E m ξ e) ^ 2 ∂(errorMeasure ν m) ≤
      (t + ∑ i ∈ Finset.range j, s i) *
        (t⁻¹ * ∫ ξ, (∑ e, g e * ξ e) ^ 2 ∂(errorMeasure ν m) + ∑ i ∈ Finset.range j,
          (s i)⁻¹ * ∫ ξ, (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m)) := by
  have h₁ : ∀ ξ, ∑ e, g e * (states ν η j).E m ξ e = ∑ e, g e * ξ e -
      ∑ i ∈ Finset.range j, ∑ e, g e * (transportAt ν η i m ξ e : ℝ) := by
    intro ξ
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [states_E, mul_sub, Finset.mul_sum]
  simp only [h₁]
  exact integral_partial_sq_le hν hn (Finset.range j) g m ht hs

/-- **(4.7).** The remaining errors stay small when averaged against a spread field. -/
theorem noise_hasCost {C₀ : ℝ} (hC₀ : 1 ≤ C₀) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (σ : ℝ) (ν : Edge n → Bool → Measure ℝ), ErrorLaw σ ν →
    ∀ p η ε : ℝ, 0 ≤ p → η < 1 / 2 → 0 < ε → σ ^ 2 + p ≤ ε → ∀ H : ℕ, 14 ≤ H → ∀ j : ℕ,
    (∀ i < j, ∀ x, HasCost p (fun m => (states ν η i).markCost ν m x) (ε / (scale i : ℝ) ^ H)) →
    ∀ (g : Edge n → ℝ) (x : Vertex n) (R : ℝ), 1 ≤ R → (∀ e, |g e| ≤ C₀ / R) →
    (∀ e, g e ≠ 0 → (supDist e.1 x : ℝ) ≤ C₀ * R) → (∀ i < j, (scale i : ℝ) ≤ R) →
    HasCost p (fun m => ∫ ξ, (∑ e, g e * (states ν η j).E m ξ e) ^ 2 ∂(errorMeasure ν m)) (C * ε) := by
  classical
  set C₁ : ℝ := hiddenConst * C₀ ^ 2 * (4 * C₀ + 6) ^ 2 * moveConst with hC₁
  set C₂ : ℝ := C₀ ^ 2 * (2 * (2 * C₀ + 1) ^ 2) with hC₂
  have hC₀' : 0 < C₀ := by linarith
  have hC₁0 : 0 < C₁ := by
    have := hiddenConst_pos; have := ScaleState.moveConst_pos; positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨(√C₂ + √C₁) ^ 2, by positivity, ?_⟩
  intro n _ hn σ ν hν p η ε hp hη hε hsp H hH j hA g x R hR hg hgx hiR
  have hR0 : 0 < R := by linarith
  -- the original errors
  have h₀ : HasCost p (fun m => ∫ ξ, (∑ e, g e * ξ e) ^ 2 ∂(errorMeasure ν m)) (C₂ * ε) := by
    set F : Finset (Edge n) := Finset.univ.filter fun e => supDist e.1 x ≤ ⌊C₀ * R⌋₊ with hF
    have hb : HasCost p (fun m : Mask n => ∑ e ∈ F, (C₀ / R) ^ 2 * (σ ^ 2 + if m e then 1 else 0))
        (2 * (2 * (C₀ * R) + 1) ^ 2 * ((C₀ / R) ^ 2 * (σ ^ 2 + p))) := by
      refine HasCost.sum_le_card F (by positivity) ?_ fun e _ =>
        ((HasCost.const (sq_nonneg σ)).add (HasCost.bit e)).const_mul (by positivity)
      have h₁ : (F.card : ℝ) ≤ 2 * (2 * (⌊C₀ * R⌋₊ : ℝ) + 1) ^ 2 := by
        exact_mod_cast card_edgeBall_le x ⌊C₀ * R⌋₊
      have h₂ : (⌊C₀ * R⌋₊ : ℝ) ≤ C₀ * R := Nat.floor_le (by positivity)
      refine h₁.trans ?_
      gcongr
    refine hb.mono (fun m => (integral_sum_mul_sq_le hν g m).trans ?_) ?_
    · have e' := Finset.sum_subset (Finset.subset_univ F)
        (f := fun e => g e ^ 2 * (σ ^ 2 + if m e then 1 else 0)) fun e _ he => by
          have : g e = 0 := by
            by_contra hc
            exact he (Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_floor (hgx e hc)⟩)
          rw [this]; ring
      rw [← e']
      refine Finset.sum_le_sum fun e _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> positivity)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg e) 2
    · have h₁ : 2 * (2 * (C₀ * R) + 1) ^ 2 * ((C₀ / R) ^ 2 * (σ ^ 2 + p)) =
          C₀ ^ 2 * (2 * (2 * C₀ + 1 / R) ^ 2) * (σ ^ 2 + p) := by field_simp
      have h₂ : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
      rw [h₁, hC₂]
      have : 0 ≤ 1 / R := by positivity
      gcongr
  -- the transports
  have h₁ : ∀ i ∈ Finset.range j, HasCost p (fun m =>
      ∫ ξ, (∑ e, g e * (transportAt ν η i m ξ e : ℝ)) ^ 2 ∂(errorMeasure ν m))
      (C₁ * ε / (scale i : ℝ) ^ 4) := by
    intro i hi
    have hij := Finset.mem_range.1 hi
    have hr := scale_pos_real i
    have hr1 : (1 : ℝ) ≤ scale i := by exact_mod_cast one_le_scale i
    have hmove : ∀ z, HasCost p (fun m => moveAt ν η i m z) (ScaleState.moveConst * (ε / (scale i : ℝ) ^ H)) :=
      fun z => (states ν η i).moveProb_hasCost hν (one_le_scale i) (isNet_net n _) hη
        (by positivity) (hA i hij) z
    have hcard : ((ScaleState.cells (scale i) (net n (scale i)) g).card : ℝ) ≤
        ((4 * C₀ + 6) * (R / scale i)) ^ 2 := by
      have h := ScaleState.card_cells_le (one_le_scale i) (isNet_net n _) (g := g) (x := x)
        (s := ⌊C₀ * R⌋₊) fun e he => Nat.le_floor (hgx e he)
      refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have h₂ : (⌊C₀ * R⌋₊ : ℝ) ≤ C₀ * R := Nat.floor_le (by positivity)
      have h₃ : 1 ≤ R / scale i := by rw [le_div_iff₀ hr, one_mul]; exact hiR i hij
      have h₄ : (⌊C₀ * R⌋₊ : ℝ) / scale i ≤ C₀ * (R / scale i) := by
        rw [← mul_div_assoc]; gcongr
      nlinarith
    have hs := HasCost.sum_le_card (ScaleState.cells (scale i) (net n (scale i)) g)
      (F := fun z m => moveAt ν η i m z)
      (show 0 ≤ ScaleState.moveConst * (ε / (scale i : ℝ) ^ H) by
        have := ScaleState.moveConst_pos; positivity) hcard fun z _ => hmove z
    have hs' := hs.const_mul (show 0 ≤ hiddenConst * (C₀ / R) ^ 2 * (scale i : ℝ) ^ 12 by
      have := hiddenConst_pos; positivity)
    refine hs'.mono (fun m => integral_transport_sq_le hν hn i hg m) ?_
    have e₁ : hiddenConst * (C₀ / R) ^ 2 * (scale i : ℝ) ^ 12 *
        (((4 * C₀ + 6) * (R / scale i)) ^ 2 * (ScaleState.moveConst * (ε / (scale i : ℝ) ^ H))) =
        C₁ * ε * ((scale i : ℝ) ^ 10 / (scale i : ℝ) ^ H) := by
      rw [hC₁]; field_simp
    have e₂ : (scale i : ℝ) ^ 10 / (scale i : ℝ) ^ H ≤ 1 / (scale i : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hr1 hH
    rw [e₁, div_eq_mul_one_div (C₁ * ε)]
    exact mul_le_mul_of_nonneg_left e₂ (by positivity)
  -- put together
  set t : ℝ := √(C₂ * ε) with ht
  set s : ℕ → ℝ := fun i => √(C₁ * ε) * (1 / (scale i : ℝ) ^ 2) with hs
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hs0 : ∀ i, 0 < s i := fun i => by
    have := scale_pos_real i
    exact mul_pos (Real.sqrt_pos.2 (by positivity)) (by positivity)
  have hU : t + ∑ i ∈ Finset.range j, s i ≤ (√C₂ + √C₁) * √ε := by
    rw [hs, ← Finset.mul_sum, ht, Real.sqrt_mul hC₂0.le, Real.sqrt_mul hC₁0.le]
    have h := sum_inv_scale_sq_le j
    have h' : 0 ≤ √C₁ * √ε := by positivity
    nlinarith
  have hU0 : 0 ≤ t + ∑ i ∈ Finset.range j, s i :=
    add_nonneg ht0.le (Finset.sum_nonneg fun i _ => (hs0 i).le)
  have h₂ := ((h₀.const_mul (inv_pos.2 ht0).le).add (HasCost.sum (Finset.range j) fun i hi =>
    (h₁ i hi).const_mul (inv_pos.2 (hs0 i)).le)).const_mul hU0
  refine h₂.mono (fun m => integral_states_sq_le hν hn j g m ht0 hs0) ?_
  have e₁ : t⁻¹ * (C₂ * ε) = t := by
    rw [ht]; nth_rewrite 2 [← Real.mul_self_sqrt (show 0 ≤ C₂ * ε by positivity)]
    field_simp
  have e₂ : ∀ i, (s i)⁻¹ * (C₁ * ε / (scale i : ℝ) ^ 4) = s i := by
    intro i
    have hr := scale_pos_real i
    have h : C₁ * ε / (scale i : ℝ) ^ 4 = s i * s i := by
      have h' := Real.mul_self_sqrt (show 0 ≤ C₁ * ε by positivity)
      simp only [hs]
      calc C₁ * ε / (scale i : ℝ) ^ 4 = (√(C₁ * ε) * √(C₁ * ε)) / (scale i : ℝ) ^ 4 := by rw [h']
        _ = _ := by field_simp
    rw [h, ← mul_assoc, inv_mul_cancel₀ (hs0 i).ne', one_mul]
  rw [e₁, Finset.sum_congr rfl fun i _ => e₂ i]
  calc (t + ∑ i ∈ Finset.range j, s i) * (t + ∑ i ∈ Finset.range j, s i)
      ≤ ((√C₂ + √C₁) * √ε) * ((√C₂ + √C₁) * √ε) := mul_le_mul hU hU hU0 (by positivity)
    _ = (√C₂ + √C₁) ^ 2 * (√ε * √ε) := by ring
    _ = (√C₂ + √C₁) ^ 2 * ε := by rw [Real.mul_self_sqrt hε.le]

end BoseGas2D.Planar
