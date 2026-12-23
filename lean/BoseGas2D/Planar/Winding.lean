-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Iteration

/-!
# The phase tests, and the winding test

Section 5.1: an integer edge field `j`, corrected by the observable lift, gives a test whose value is
the phase of a spread field `g` plus a contribution of the remaining charges. For a horizontal
circuit this is the test for a twist.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

variable {n : ℕ} [NeZero n]

/-! ### The function `e` -/

lemma eTurn_add (s t : UnitAddCircle) : eTurn (s + t) = eTurn s * eTurn t := by
  simp [eTurn, AddCircle.toCircle_add]

lemma eTurn_zero : eTurn 0 = 1 := by simp [eTurn]

lemma eTurn_neg (s : UnitAddCircle) : eTurn (-s) = (starRingEnd ℂ) (eTurn s) := by
  rw [eTurn, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]; rfl

lemma norm_eTurn (s : UnitAddCircle) : ‖eTurn s‖ = 1 := by simp [eTurn]

lemma eTurn_coe (s : ℝ) : eTurn (s : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) := by
  rw [eTurn, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1; push_cast; ring

lemma eTurn_coe_re (s : ℝ) : (eTurn (s : UnitAddCircle)).re = Real.cos (2 * Real.pi * s) := by
  have : (2 * Real.pi * Complex.I * (s : ℂ)) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eTurn_coe, this, Complex.exp_ofReal_mul_I_re]

lemma continuous_eTurn : Continuous eTurn :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma eTurn_coe_int (q : ℤ) : eTurn ((q : ℝ) : UnitAddCircle) = 1 := by
  have : ((q : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨q, by simp⟩
  rw [this, eTurn_zero]

/-! ### The tests -/

variable {σ : ℝ} {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

/-- The test `T_{j,f} = e(⟨j,Y⟩ - ⟨f,v_l⟩)`. -/
def phaseTest (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (l : ℕ) (j : Edge n → ℤ) (f : Vertex n → ℝ)
    (Y : Edge n → UnitAddCircle) (m : Mask n) : ℂ :=
  eTurn (∑ e, j e • Y e - ((∑ x, f x * (states ν η l).v m (curl Y) x : ℝ) : UnitAddCircle))

lemma norm_phaseTest (l : ℕ) (j : Edge n → ℤ) (f : Vertex n → ℝ) (Y : Edge n → UnitAddCircle)
    (m : Mask n) : ‖phaseTest ν η l j f Y m‖ = 1 := norm_eTurn _

lemma measurable_phaseTest (l : ℕ) (j : Edge n → ℤ) (f : Vertex n → ℝ) (m : Mask n) :
    Measurable fun Y => phaseTest ν η l j f Y m := by
  refine continuous_eTurn.measurable.comp (Measurable.sub ?_ ?_)
  · have : Continuous fun Y : Edge n → UnitAddCircle => ∑ e, j e • Y e := by fun_prop
    exact this.measurable
  · refine AddCircle.measurable_mk'.comp (Finset.measurable_sum _ fun x _ => ?_)
    have hc : Measurable fun Y : Edge n → UnitAddCircle => curl Y := by
      refine measurable_pi_iff.2 fun x => ?_
      have : Continuous fun Y : Edge n → UnitAddCircle => curl Y x := by unfold curl; fun_prop
      exact this.measurable
    exact ((measurable_pi_iff.1 ((states ν η l).measurable_v m) x).comp hc).const_mul _

/-- An added field without curl only enters through its pairing with `j`. -/
lemma phaseTest_add (l : ℕ) (j : Edge n → ℤ) (f : Vertex n → ℝ) (Y Z : Edge n → UnitAddCircle)
    (hZ : curl Z = 0) (m : Mask n) :
    phaseTest ν η l j f (Y + Z) m = eTurn (∑ e, j e • Z e) * phaseTest ν η l j f Y m := by
  unfold phaseTest
  rw [curl_add, hZ, add_zero, ← eTurn_add]
  congr 1
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

/-- The twist field with parameter `t`. -/
def twistField (n : ℕ) (t : ℝ) (e : Edge n) : UnitAddCircle := ((t * twist n e : ℝ) : UnitAddCircle)

omit [NeZero n] in
lemma curl_twistField (t : ℝ) : curl (twistField n t) = 0 := by
  funext x; simp [curl, twistField, twist]

/-- The phase of the spread field plus the contribution of the charges. -/
def restPhase (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (l : ℕ) (g : Edge n → ℝ) (f : Vertex n → ℝ)
    (m : Mask n) (ξ : Edge n → ℝ) : ℝ :=
  ∑ e, g e * (states ν η l).E m ξ e + ∑ x, f x * ((states ν η l).k m ξ x : ℝ)

/-- (5.2): the value of the test on an observation. -/
lemma phaseTest_error (l : ℕ) {j : Edge n → ℤ} {g : Edge n → ℝ} {f : Vertex n → ℝ}
    (hjg : ∀ e, (j e : ℝ) - g e = cocurl f e) (m : Mask n) {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n) :
    phaseTest ν η l j f (fun e => (ξ e : UnitAddCircle)) m =
      eTurn ((restPhase ν η l g f m ξ : ℝ) : UnitAddCircle) := by
  unfold phaseTest
  have h₁ : curl (fun e => (ξ e : UnitAddCircle)) = faceData ξ := rfl
  have h₂ : ∑ e, j e • ((ξ e : ℝ) : UnitAddCircle) = ((∑ e, (j e : ℝ) * ξ e : ℝ) : UnitAddCircle) := by
    have := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun e => (j e : ℝ) * ξ e) Finset.univ
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) this.symm
    change j e • ((ξ e : ℝ) : UnitAddCircle) = (((j e : ℝ) * ξ e : ℝ) : UnitAddCircle)
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [h₁, h₂, ← AddCircle.coe_sub]
  -- the difference is an integer
  set q : ℤ := ∑ e, j e * ∑ i ∈ Finset.range l, transportAt ν η i m ξ e with hq
  have h₃ : ∑ e, (j e : ℝ) * ξ e - ∑ x, f x * (states ν η l).v m (faceData ξ) x =
      restPhase ν η l g f m ξ + q := by
    have a₁ : ∑ x, f x * (states ν η l).v m (faceData ξ) x =
        ∑ e, cocurl f e * (states ν η l).E m ξ e - ∑ x, f x * ((states ν η l).k m ξ x : ℝ) := by
      rw [← sum_mul_curl, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [(states ν η l).lift m ξ hξ x]; ring
    have a₂ : (q : ℝ) = ∑ e, (j e : ℝ) * (ξ e - (states ν η l).E m ξ e) := by
      rw [hq]; push_cast
      exact Finset.sum_congr rfl fun e _ => by rw [states_E]; ring
    have a₃ : ∑ e, cocurl f e * (states ν η l).E m ξ e =
        ∑ e, (j e : ℝ) * (states ν η l).E m ξ e - ∑ e, g e * (states ν η l).E m ξ e := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [← hjg]; ring
    rw [a₁, a₂, a₃]
    unfold restPhase
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h₃, AddCircle.coe_add, eTurn_add, eTurn_coe_int, mul_one]

lemma phaseTest_observation (l : ℕ) {j : Edge n → ℤ} {g : Edge n → ℝ} {f : Vertex n → ℝ}
    (hjg : ∀ e, (j e : ℝ) - g e = cocurl f e) (m : Mask n) {ξ : Edge n → ℝ} (hξ : ξ ∈ Generic n)
    (θ : Vertex n → UnitAddCircle) (t : ℝ) :
    phaseTest ν η l j f (observation θ t ξ) m =
      eTurn (∑ e, j e • grad θ e) * eTurn (∑ e, j e • twistField n t e) *
        eTurn ((restPhase ν η l g f m ξ : ℝ) : UnitAddCircle) := by
  have h : observation θ t ξ = (fun e => (ξ e : UnitAddCircle)) + twistField n t + grad θ := by
    funext e; simp only [observation, twistField, Pi.add_apply]; abel
  rw [h, phaseTest_add _ _ _ _ _ (curl_grad θ), phaseTest_add _ _ _ _ _ (curl_twistField t),
    phaseTest_error l hjg m hξ, mul_assoc]

lemma measurable_restPhase (l : ℕ) (g : Edge n → ℝ) (f : Vertex n → ℝ) (m : Mask n) :
    Measurable (restPhase ν η l g f m) :=
  (Finset.measurable_sum _ fun e _ =>
    (measurable_pi_iff.1 ((states ν η l).measurable_E m) e).const_mul _).add
  (Finset.measurable_sum _ fun x _ => ((Measurable.of_discrete (f := fun q : ℤ => (q : ℝ))).comp
    (measurable_pi_iff.1 ((states ν η l).measurable_k m) x)).const_mul _)

lemma restPhase_neg (l : ℕ) (g : Edge n → ℝ) (f : Vertex n → ℝ) (m : Mask n) (ξ : Edge n → ℝ) :
    restPhase ν η l g f m (-ξ) = -restPhase ν η l g f m ξ := by
  unfold restPhase
  rw [(states ν η l).odd_E, (states ν η l).odd_k]
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The mean of the phase of an odd function is real. -/
lemma integral_eTurn_eq (hν : ErrorLaw σ ν) (m : Mask n) {F : (Edge n → ℝ) → ℝ} (hF : Measurable F)
    (hodd : ∀ ξ, F (-ξ) = -F ξ) :
    ∫ ξ, eTurn (F ξ : UnitAddCircle) ∂(errorMeasure ν m) =
      ((∫ ξ, Real.cos (2 * Real.pi * F ξ) ∂(errorMeasure ν m) : ℝ) : ℂ) := by
  have hP := hν.isProbability m
  have hm : Measurable fun ξ => eTurn (F ξ : UnitAddCircle) :=
    continuous_eTurn.measurable.comp (AddCircle.measurable_mk'.comp hF)
  have hi : Integrable (fun ξ => eTurn (F ξ : UnitAddCircle)) (errorMeasure ν m) :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ => (norm_eTurn _).le)
  have h₁ : (starRingEnd ℂ) (∫ ξ, eTurn (F ξ : UnitAddCircle) ∂(errorMeasure ν m)) =
      ∫ ξ, eTurn (F ξ : UnitAddCircle) ∂(errorMeasure ν m) := by
    rw [← integral_conj]
    have h₂ := hν.measurePreserving_neg m
    conv_rhs => rw [← h₂.map_eq]
    rw [integral_map h₂.measurable.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hodd, AddCircle.coe_neg, eTurn_neg]
  have h₃ : ((∫ ξ, eTurn (F ξ : UnitAddCircle) ∂(errorMeasure ν m)).re : ℂ) =
      ∫ ξ, eTurn (F ξ : UnitAddCircle) ∂(errorMeasure ν m) := Complex.conj_eq_iff_re.1 h₁
  rw [← h₃]
  congr 1
  have h₄ := integral_re hi
  simp only [RCLike.re_eq_complex_re] at h₄
  rw [← h₄]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => eTurn_coe_re _)

/-- The expectation of a phase test. -/
lemma expectation_phaseTest (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (μ : Measure (Mask n))
    [IsProbabilityMeasure μ] (l : ℕ) {j : Edge n → ℤ} {g : Edge n → ℝ} {f : Vertex n → ℝ}
    (hjg : ∀ e, (j e : ℝ) - g e = cocurl f e) (good : Mask n → ℂ) (θ : Vertex n → UnitAddCircle)
    (t : ℝ) :
    expectation μ ν θ t (fun Y m => good m * phaseTest ν η l j f Y m) =
      eTurn (∑ e, j e • grad θ e) * eTurn (∑ e, j e • twistField n t e) *
        ∫ m, good m * ((∫ ξ, Real.cos (2 * Real.pi * restPhase ν η l g f m ξ) ∂(errorMeasure ν m) : ℝ)
          : ℂ) ∂μ := by
  unfold expectation
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  simp only
  rw [← integral_eTurn_eq hν m (measurable_restPhase l g f m) (restPhase_neg l g f m),
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ((hν.ae_generic hn m).mono fun ξ hξ => ?_)
  simp only
  rw [phaseTest_observation l hjg m hξ]
  ring

/-! ### Choice of the last scale -/

lemma exists_last_scale {N : ℕ} (hN : 4 ≤ N) : ∃ l, scale l ≤ N ∧ N < 2048 * scale l := by
  classical
  have hex : ∃ l, N < scale (l + 1) := by
    refine ⟨N, ?_⟩
    rw [scale_eq]
    have : N + 1 < 2048 ^ (N + 1) := Nat.lt_pow_self (by norm_num)
    omega
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | l
  · exact hN
  · have := Nat.find_min hex (m := l) (by omega)
    push Not at this
    exact this

/-! ### Remaining charges -/

open Classical in
/-- The probability that a charge remains within distance `s` of `x` at the scale `r_l`, as a function
of the mask, has small cost. -/
lemma charge_hasCost (hν : ErrorLaw σ ν) {p a : ℝ} (ha : 0 ≤ a) (l : ℕ)
    (hA : ∀ x, HasCost p (fun m => (states ν η l).markCost ν m x) a) (x : Vertex n) (s : ℕ) :
    HasCost p (fun m => (errorMeasure ν m).real {ξ | ∃ y, supDist y x ≤ s ∧ (states ν η l).k m ξ y ≠ 0})
      ((4 * (s / scale l : ℝ) + 6) ^ 2 * a) := by
  set G := net n (scale l) with hG
  have hGn := isNet_net n (scale l)
  set F := G.filter fun z => supDist z x ≤ s + scale l with hF
  have hcard : (F.card : ℝ) ≤ (4 * (s / scale l : ℝ) + 6) ^ 2 := by
    have h := card_net_le (one_le_scale l) hGn x (s + scale l)
    have hr := scale_pos_real l
    have e : (4 * (((s + scale l : ℕ) : ℝ) / scale l) + 2) = 4 * (s / scale l : ℝ) + 6 := by
      push_cast; field_simp; ring
    rw [e] at h
    exact h
  refine (HasCost.sum_le_card F ha hcard fun z _ => hA z).mono (fun m => ?_) le_rfl
  have hP := hν.isProbability m
  have hsub : {ξ | ∃ y, supDist y x ≤ s ∧ (states ν η l).k m ξ y ≠ 0} ⊆
      ⋃ z ∈ F, (states ν η l).mark m z := by
    rintro ξ ⟨y, hy, hk⟩
    obtain ⟨z, hz, hzy⟩ := hGn.covers y
    simp only [mem_iUnion]
    refine ⟨z, Finset.mem_filter.2 ⟨hz, ?_⟩, y, by rw [supDist_comm]; exact hzy, hk⟩
    have := supDist_triangle z y x; omega
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun z _ =>
      measure_le_rootCost (measurable_markData z) ((states ν η l).measurableSet_mark m z)))

/-! ### The winding test -/

/-- One positively oriented horizontal circuit. -/
def circuit (n : ℕ) (e : Edge n) : ℤ :=
  match e.2 with
  | .east => if e.1.2 = 0 then 1 else 0
  | .north => 0

/-- The potential between the circuit and the spread field. -/
def circuitPotential (n : ℕ) [NeZero n] (x : Vertex n) : ℝ := 1 - ((x.2.val : ℝ) + 1) / n

lemma circuit_sub_twist (e : Edge n) :
    (circuit n e : ℝ) - twist n e = cocurl (circuitPotential n) e := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨⟨x, y⟩, _ | _⟩ := e
  · simp only [circuit, twist, cocurl, circuitPotential]
    by_cases hy : y = 0
    · subst hy
      have h : ((0 - 1 : ZMod n)).val = n - 1 := by
        rw [zero_sub]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        subst hk
        exact ZMod.val_neg_one k
      have h1 : 1 ≤ n := NeZero.one_le
      rw [h, ZMod.val_zero, Nat.cast_sub h1]
      simp only [if_true]
      push_cast; field_simp; ring
    · have h : (y - 1).val = y.val - 1 := by
        have h1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.2 fun h => hy ((ZMod.val_eq_zero y).1 h)
        have h2 : 1 < n := lt_of_le_of_lt h1 (ZMod.val_lt y)
        have : Fact (1 < n) := ⟨h2⟩
        rw [ZMod.val_sub (by rw [ZMod.val_one]; exact h1), ZMod.val_one]
      have h1 : 1 ≤ y.val := Nat.one_le_iff_ne_zero.2 fun h => hy ((ZMod.val_eq_zero y).1 h)
      rw [h, Nat.cast_sub h1]
      simp only [hy, if_false]
      push_cast; field_simp; ring
  · simp [circuit, twist, cocurl, circuitPotential]

lemma sum_circuit_smul {A : Type*} [AddCommGroup A] (F : Edge n → A) :
    ∑ e, circuit n e • F e = ∑ x : ZMod n, F ((x, 0), .east) := by
  rw [sum_edge]
  simp only [circuit, zero_smul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single 0] <;> simp +contextual

lemma sum_circuit_grad (φ : Vertex n → UnitAddCircle) : ∑ e, circuit n e • grad φ e = 0 := by
  rw [sum_circuit_smul]
  simp only [grad, target, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod n)) _ _ fun x => rfl

lemma sum_circuit_twist (t : ℝ) : ∑ e, circuit n e • twistField n t e = (t : UnitAddCircle) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [sum_circuit_smul]
  simp only [twistField, twist]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1; field_simp

private lemma cos_lower (x k : ℝ) (b : Prop) [Decidable b] (h : ¬b → k = 0) :
    1 - 2 * Real.pi ^ 2 * x ^ 2 - 2 * (if b then 1 else 0) ≤ Real.cos (2 * Real.pi * (x + k)) := by
  by_cases hb : b
  · simp only [hb, if_true]
    have := Real.neg_one_le_cos (2 * Real.pi * (x + k))
    have : 0 ≤ 2 * Real.pi ^ 2 * x ^ 2 := by positivity
    linarith
  · simp only [hb, if_false, h hb, add_zero]
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
    linarith [this, show (2 * Real.pi * x) ^ 2 / 2 = 2 * Real.pi ^ 2 * x ^ 2 by ring]

/-- A lower bound for the mean of a phase test at a fixed mask. -/
lemma integral_cos_restPhase_ge (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (l : ℕ) (g : Edge n → ℝ)
    (f : Vertex n → ℝ) (m : Mask n) {Q : Set (Vertex n)} (hf : ∀ x, f x ≠ 0 → x ∈ Q) :
    1 - 2 * Real.pi ^ 2 * (∫ ξ, (∑ e, g e * (states ν η l).E m ξ e) ^ 2 ∂(errorMeasure ν m)) -
      2 * (errorMeasure ν m).real {ξ | ∃ y ∈ Q, (states ν η l).k m ξ y ≠ 0} ≤
    ∫ ξ, Real.cos (2 * Real.pi * restPhase ν η l g f m ξ) ∂(errorMeasure ν m) := by
  classical
  have hP := hν.isProbability m
  set B : Set (Edge n → ℝ) := {ξ | ∃ y ∈ Q, (states ν η l).k m ξ y ≠ 0} with hB
  have hBm : MeasurableSet B := (states ν η l).measurableSet_k m fun κ => ∃ y ∈ Q, κ y ≠ 0
  have hsq := integrable_states_sq (η := η) hν hn l g m
  have i₁ : Integrable (fun ξ => 2 * B.indicator (fun _ => (1 : ℝ)) ξ) (errorMeasure ν m) :=
    ((integrable_const _).indicator hBm).const_mul _
  have i₂ : Integrable (fun ξ => 1 - 2 * Real.pi ^ 2 * (∑ e, g e * (states ν η l).E m ξ e) ^ 2)
      (errorMeasure ν m) := (integrable_const _).sub (hsq.const_mul _)
  have e : 1 - 2 * Real.pi ^ 2 * (∫ ξ, (∑ e, g e * (states ν η l).E m ξ e) ^ 2 ∂(errorMeasure ν m)) -
      2 * (errorMeasure ν m).real B = ∫ ξ, (1 - 2 * Real.pi ^ 2 *
        (∑ e, g e * (states ν η l).E m ξ e) ^ 2 - 2 * B.indicator (fun _ => (1 : ℝ)) ξ)
          ∂(errorMeasure ν m) := by
    rw [integral_sub i₂ i₁, integral_sub (integrable_const _) (hsq.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_const _ hBm]
    simp
  rw [e]
  refine integral_mono (i₂.sub i₁) (Integrable.of_bound ((Real.measurable_cos.comp
    ((measurable_restPhase l g f m).const_mul _))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ξ => Real.abs_cos_le_one _)) fun ξ => ?_
  have h := cos_lower (∑ e, g e * (states ν η l).E m ξ e)
    (∑ x, f x * ((states ν η l).k m ξ x : ℝ)) (ξ ∈ B) fun hξ => by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : f x = 0
      · simp [hx]
      · have : (states ν η l).k m ξ x = 0 := by
          by_contra hk; exact hξ ⟨x, hf x hx, hk⟩
        simp [this]
  simpa [indicator, restPhase] using h

/-- **Theorem 2.1, first test.** -/
theorem winding_test : ∃ τ : ℝ, 0 < τ ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n →
    ∀ (σ p : ℝ), 0 ≤ p → σ ^ 2 + p ≤ τ → ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ],
    ErasureBound p μ → ∀ (ν : Edge n → Bool → Measure ℝ), ErrorLaw σ ν →
    ∃ W : (Edge n → UnitAddCircle) → Mask n → ℂ,
      (∀ m, Measurable fun Y => W Y m) ∧ (∀ Y m, ‖W Y m‖ ≤ 1) ∧
      (∀ φ Y m, W (Y + grad φ) m = W Y m) ∧
      (∀ (t : ℝ) Y m, W (Y + twistField n t) m = eTurn (t : UnitAddCircle) * W Y m) ∧
      ∃ w : ℝ, 1 / 2 ≤ w ∧ ∀ θ t, expectation μ ν θ t W = w * eTurn (t : UnitAddCircle) := by
  obtain ⟨η, hη, hη2, ε₀, hε₀, hit⟩ := iteration 14 le_rfl
  obtain ⟨C, hC, hnoise⟩ := noise_hasCost (C₀ := 1) le_rfl
  set K : ℝ := 2 * Real.pi ^ 2 * C + 2 * 2054 ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := min ε₀ (1 / (2 * K)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, hτε, hA⟩ := hit ε hε0 (min_le_left _ _)
  refine ⟨τ, hτ, ?_⟩
  intro n _ hn σ p hp hsp μ _ hμ ν hν
  have hAj := hA n hn σ ν hν p hp hsp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨l, hl, hl'⟩ := exists_last_scale (N := 4 * n) (by omega)
  have hdist : ∀ x y : Vertex n, supDist x y ≤ n := fun x y => by
    have h₁ := ZMod.natAbs_valMinAbs_le (x.1 - y.1)
    have h₂ := ZMod.natAbs_valMinAbs_le (x.2 - y.2)
    simp only [supDist]; omega
  -- the two errors
  have h₁ := hnoise n hn σ ν hν p η ε hp hη2 hε0 (hsp.trans hτε) 14 le_rfl l
    (fun i _ x => hAj i x) (twist n) (0 : Vertex n) n hn1
    (by
      rintro ⟨x, _ | _⟩
      · simp only [twist]; rw [abs_of_nonneg (by positivity)]
      · simp only [twist, abs_zero]; positivity)
    (fun e _ => by rw [one_mul]; exact_mod_cast hdist _ _)
    (fun i hi => by
      have := scale_lt hi
      exact_mod_cast (by omega : scale i ≤ n))
  have h₂ := charge_hasCost (η := η) hν (a := ε / (scale l : ℝ) ^ 14)
    (by have := scale_pos_real l; positivity) l (hAj l) (0 : Vertex n) n
  set w : ℝ := ∫ m, ∫ ξ, Real.cos (2 * Real.pi * restPhase ν η l (twist n) (circuitPotential n) m ξ)
    ∂(errorMeasure ν m) ∂μ with hw
  refine ⟨fun Y m => phaseTest ν η l (circuit n) (circuitPotential n) Y m,
    measurable_phaseTest l _ _, fun Y m => (norm_phaseTest l _ _ Y m).le, ?_, ?_, w, ?_, ?_⟩
  · intro φ Y m
    beta_reduce
    rw [phaseTest_add _ _ _ _ _ (curl_grad φ), sum_circuit_grad, eTurn_zero, one_mul]
  · intro t Y m
    beta_reduce
    rw [phaseTest_add _ _ _ _ _ (curl_twistField t), sum_circuit_twist]
  · -- the lower bound
    have hsum := ((h₁.const_mul (show 0 ≤ 2 * Real.pi ^ 2 by positivity)).add
      (h₂.const_mul zero_le_two)).integral_le (μ := μ) hμ
    have hr1 : (1 : ℝ) ≤ scale l := by exact_mod_cast one_le_scale l
    have hc : (4 * ((n : ℝ) / scale l) + 6) ^ 2 * (ε / (scale l : ℝ) ^ 14) ≤ 2054 ^ 2 * ε := by
      have hr := scale_pos_real l
      have a₁ : (n : ℝ) / scale l ≤ 512 := by
        rw [div_le_iff₀ hr]
        have : 4 * n ≤ 2048 * scale l := hl'.le
        have : (4 * n : ℝ) ≤ 2048 * scale l := by exact_mod_cast this
        linarith
      have a₂ : ε / (scale l : ℝ) ^ 14 ≤ ε := div_le_self hε0.le (one_le_pow₀ hr1)
      have a₃ : 0 ≤ (n : ℝ) / scale l := by positivity
      calc _ ≤ (4 * (512 : ℝ) + 6) ^ 2 * ε := by gcongr
        _ = 2054 ^ 2 * ε := by norm_num
    have hεK : K * ε ≤ 1 / 2 := by
      have : ε ≤ 1 / (2 * K) := min_le_right _ _
      calc K * ε ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left this hK0.le
        _ = 1 / 2 := by field_simp
    have hpt : ∀ m, 1 - (2 * Real.pi ^ 2 *
        (∫ ξ, (∑ e, twist n e * (states ν η l).E m ξ e) ^ 2 ∂(errorMeasure ν m)) +
        2 * (errorMeasure ν m).real {ξ | ∃ y, supDist y (0 : Vertex n) ≤ n ∧ (states ν η l).k m ξ y ≠ 0}) ≤
        ∫ ξ, Real.cos (2 * Real.pi * restPhase ν η l (twist n) (circuitPotential n) m ξ)
          ∂(errorMeasure ν m) := by
      intro m
      have h := integral_cos_restPhase_ge (η := η) hν hn l (twist n) (circuitPotential n) m
        (Q := {y | supDist y (0 : Vertex n) ≤ n}) fun x _ => hdist x 0
      simp only [mem_setOf_eq] at h
      linarith
    have hint := integral_mono (μ := μ) .of_finite .of_finite hpt
    rw [integral_sub (integrable_const _) .of_finite] at hint
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
    rw [hw]
    have : K * ε = 2 * Real.pi ^ 2 * (C * ε) + 2 * (2054 ^ 2 * ε) := by rw [hK]; ring
    linarith
  · intro θ t
    have h := expectation_phaseTest (η := η) hν hn μ l circuit_sub_twist (fun _ => 1) θ t
    simp only [one_mul] at h
    rw [h, sum_circuit_grad, sum_circuit_twist, eTurn_zero, one_mul, mul_comm, hw]
    congr 1
    exact integral_ofReal

end BoseGas2D.Planar
