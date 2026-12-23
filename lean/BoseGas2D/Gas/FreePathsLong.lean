-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FreePathsMax

/-!
# Long free paths

A bound for the arms with every fixed end gives a bound for the walks with a free end. Then the
estimate for the paths with a large diameter.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FreePaths

open Sausage (walkLaw heatLaw walkPos shiftSteps spliceSteps)

variable {h : ℝ}

/-! ### From arms with a fixed end to walks -/

theorem withEnd_cons_eq {j : ℕ} (a z : Plane) (Q : Fin j → Plane) :
    withEnd (Fin.cons a Q : Fin (j + 1) → Plane) z =
      Fin.cons a (Fin.snoc Q z : Fin (j + 1) → Plane) := by
  unfold withEnd
  exact (Fin.cons_snoc_eq_snoc_cons a Q z).symm

theorem withEnd_last {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) :
    withEnd w z (Fin.last (j + 1)) = z := by
  unfold withEnd
  rw [Fin.snoc_last]

theorem withEnd_of_lt {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) {k : Fin (j + 2)}
    (hk : (k : ℕ) < j + 1) : withEnd w z k = w ⟨k, hk⟩ := by
  unfold withEnd
  exact Fin.snoc_castSucc (α := fun _ => Plane) z w ⟨k, hk⟩

/-- Integration over the end of a walk. -/
theorem walkIntegral_eq_lintegral {j : ℕ} (a : Plane) {S : Set (Fin (j + 1 + 1) → Plane)}
    (hS : MeasurableSet S) {φ : Plane → ℝ≥0∞} (hφ : Measurable φ) :
    walkIntegral h a (fun w : Fin (j + 1 + 1) → Plane =>
        S.indicator (fun w => φ (w (Fin.last (j + 1)))) w) =
      ∫⁻ z, armIntegral h a z ({w : Fin (j + 1) → Plane | withEnd w z ∈ S}.indicator 1) * φ z := by
  have hφl : Measurable fun w : Fin (j + 1 + 1) → Plane => φ (w (Fin.last (j + 1))) := by fun_prop
  have hind : Measurable (S.indicator fun w => φ (w (Fin.last (j + 1)))) := hφl.indicator hS
  have hG : Measurable fun w : Fin (j + 1 + 1) → Plane =>
      (∏ k : Fin (j + 1), ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
        S.indicator (fun w => φ (w (Fin.last (j + 1)))) w := by
    refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => ?_) hind
    fun_prop
  have hS' : ∀ z, MeasurableSet {w : Fin (j + 1) → Plane | withEnd w z ∈ S} := fun z =>
    hS.preimage (measurable_withEnd measurable_id measurable_const)
  unfold walkIntegral
  rw [Unfold.lintegral_startLegs a (j + 1) hG, volume_pi, Unfold.lintegral_pi_snoc _ (by fun_prop),
    lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  refine lintegral_congr fun z => ?_
  have hone : Measurable ({w : Fin (j + 1) → Plane | withEnd w z ∈ S}.indicator
      (1 : (Fin (j + 1) → Plane) → ℝ≥0∞)) := measurable_one.indicator (hS' z)
  unfold armIntegral
  rw [Unfold.lintegral_startLegs a j (by fun_prop), ← volume_pi, ← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun Q => ?_
  rw [← withEnd_cons_eq, ← legKernel_withEnd, mul_assoc]
  congr 1
  by_cases hw : withEnd (Fin.cons a Q : Fin (j + 1) → Plane) z ∈ S
  · rw [indicator_of_mem hw, withEnd_last, indicator_of_mem (by exact hw), Pi.one_apply, one_mul]
  · rw [indicator_of_notMem hw, indicator_of_notMem (by exact hw), zero_mul]

theorem isRareTest_of_armIntegral {L g : ℝ} {j : ℕ} {S : Set (Fin (j + 1 + 1) → Plane)}
    (hS : MeasurableSet S)
    (hper : ∀ w (u : Fin 2 → ℤ), (fun k => w k + period L u) ∈ S ↔ w ∈ S)
    (hpt : ∀ a z : Plane, armIntegral h a z
      ({w : Fin (j + 1) → Plane | withEnd w z ∈ S}.indicator 1) ≤
        ENNReal.ofReal (Real.exp (-g) * heat (2 * ((j + 1) * h)) (z - a))) :
    IsRareTest L h g S where
  measurable := hS
  periodic := hper
  rare a φ hφ := by
    rw [walkIntegral_eq_lintegral a hS hφ]
    refine lintegral_mono fun z => ?_
    push_cast
    gcongr
    exact hpt a z

/-! ### Sums of tests -/

theorem armIntegral_le_add {j : ℕ} (a z : Plane) {u f g : (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) (hu : ∀ w, u w ≤ f w + g w) :
    armIntegral h a z u ≤ armIntegral h a z f + armIntegral h a z g := by
  unfold armIntegral
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun w => ?_
  rw [← mul_add]
  gcongr
  exact hu w

theorem armIntegral_const_le [Fact (0 < h)] {j : ℕ} (a z : Plane) (c : ℝ≥0∞) :
    armIntegral h a z (fun _ : Fin (j + 1) → Plane => c) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * c := by
  have hw := measurable_walkPos j
  rw [armIntegral_eq_lintegral z j a measurable_const, lintegral_mul_const _ (by fun_prop),
    ← lintegral_heat_walkPos (h := h) j (z - a)]
  simp only [sub_sub]

/-- A factor of the heat kernel is lost for distant end points. -/
theorem heat_le_of_far {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) {z : Plane} (hz : x ≤ ‖z‖) :
    heat t z ≤ 2 * Real.exp (-(x ^ 2 / (8 * t))) * heat (2 * t) z := by
  have hpi := Real.pi_pos
  have h1 : heat t z = 2 * Real.exp (-(‖z‖ ^ 2 / (8 * t))) * heat (2 * t) z := by
    unfold heat
    have h2 : -‖z‖ ^ 2 / (4 * t) = -(‖z‖ ^ 2 / (8 * t)) + -‖z‖ ^ 2 / (4 * (2 * t)) := by
      field_simp; ring
    rw [h2, Real.exp_add]
    field_simp
  rw [h1]
  have h3 := Unfold.heat_nonneg (t := 2 * t) (by positivity) z
  gcongr

/-! ### Long paths -/

theorem measurableSet_isLong (d : ℝ) (r : ℕ) :
    MeasurableSet {l : Fin (r + 1) → Plane | IsLong d l} := by
  have h1 : {l : Fin (r + 1) → Plane | IsLong d l} = ⋃ k, ⋃ k', {l | d < ‖l k - l k'‖} := by
    ext l; simp [IsLong]
  rw [h1]
  exact .iUnion fun k => .iUnion fun k' => measurableSet_lt measurable_const (by fun_prop)

/-- The paths with a position far from `a` at one of the times `0, …, p`. -/
def farSet (p : ℕ) (x : ℝ) (a : Plane) (r : ℕ) : Set (Fin (r + 1) → Plane) :=
  {l | ∃ k : Fin (r + 1), (k : ℕ) ≤ p ∧ x ≤ ‖l k - a‖}

theorem measurableSet_farSet (p : ℕ) (x : ℝ) (a : Plane) (r : ℕ) :
    MeasurableSet (farSet p x a r) := by
  have h1 : farSet p x a r = ⋃ k : Fin (r + 1), ⋃ _ : (k : ℕ) ≤ p, {l | x ≤ ‖l k - a‖} := by
    ext l; simp [farSet]
  rw [h1]
  exact .iUnion fun k => .iUnion fun _ => measurableSet_le measurable_const (by fun_prop)

theorem dependsOnFirst_maxDisp (n : ℕ) (x : ℝ) : DependsOnFirst n {ω | x ≤ maxDisp n ω} := by
  intro ω ω' hω
  rw [mem_setOf_eq, mem_setOf_eq, maxDisp_congr hω]

theorem farSet_indicator_le {j p : ℕ} (hp : p < j + 1) (x : ℝ) (a z : Plane) (ω : ℕ → Plane) :
    (farSet p x a (j + 1)).indicator (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)
      (withEnd (fun k : Fin (j + 1) => a + walkPos ω k) z) ≤
        {ω | x ≤ maxDisp p ω}.indicator 1 ω := by
  refine indicator_one_le fun hl => ?_
  obtain ⟨k, hk, hx⟩ := hl
  rw [withEnd_of_lt _ _ (by omega), add_sub_cancel_left] at hx
  have h1 : ω ∈ {ω | x ≤ maxDisp p ω} := le_maxDisp_iff.2 ⟨k, hk, hx⟩
  rw [indicator_of_mem h1, Pi.one_apply]

theorem far_of_isLong {j p : ℕ} (hp : j ≤ 2 * p) {x : ℝ} {a z : Plane} (haz : ‖z - a‖ < x)
    {l : Fin (j + 1 + 1) → Plane} (hl : IsLong (3 * x) l) :
    l ∈ farSet p x a (j + 1) ∨ (fun k => l k.rev) ∈ farSet p x z (j + 1) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [farSet, mem_setOf_eq, not_exists, not_and, not_le] at h1 h2
  have h3 : ∀ k : Fin (j + 1 + 1), ‖l k - a‖ < x ∨ ‖l k - z‖ < x := by
    intro k
    by_cases hk : (k : ℕ) ≤ p
    · exact Or.inl (h1 k hk)
    · refine Or.inr ?_
      have h4 := h2 k.rev (by rw [Fin.val_rev]; omega)
      rwa [Fin.rev_rev] at h4
  have haz' : ‖a - z‖ < x := by rwa [norm_sub_rev]
  obtain ⟨k, k', hkk⟩ := hl
  refine absurd hkk (not_lt.2 ?_)
  have key : ∀ b b' : Plane, ‖l k - b‖ < x → ‖b - b'‖ ≤ x → ‖l k' - b'‖ < x →
      ‖l k - l k'‖ ≤ 3 * x := by
    intro b b' hb hbb hb'
    have h5 : l k - l k' = (l k - b) + (b - b') - (l k' - b') := by abel
    rw [h5]
    have h6 := norm_sub_le ((l k - b) + (b - b')) (l k' - b')
    have h7 := norm_add_le (l k - b) (b - b')
    linarith
  have hx : 0 ≤ x := (norm_nonneg _).trans haz.le
  rcases h3 k with hk | hk <;> rcases h3 k' with hk' | hk'
  · exact key a a hk (by simpa using hx) hk'
  · exact key a z hk haz'.le hk'
  · exact key z a hk haz.le hk'
  · exact key z z hk (by simpa using hx) hk'

/-- **Long paths with a fixed end.** -/
theorem armIntegral_isLong_le [hh : Fact (0 < h)] {j : ℕ} {D : ℝ} (hD : 0 ≤ D) (a z : Plane) :
    armIntegral h a z ({w : Fin (j + 1) → Plane | withEnd w z ∈
      {l : Fin (j + 1 + 1) → Plane | IsLong (D * √((j + 1) * h)) l}}.indicator 1) ≤
        ENNReal.ofReal (Real.exp (-(144⁻¹ * D ^ 2 - 4)) * heat (2 * ((j + 1) * h)) (z - a)) := by
  have hpos := hh.out
  set t : ℝ := (j + 1) * h with ht
  have ht0 : 0 < t := by positivity
  set x : ℝ := D * √t / 3 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 / (8 * t) = D ^ 2 / 72 := by
    rw [hx, div_pow, mul_pow, Real.sq_sqrt ht0.le]
    field_simp; ring
  set E : ℝ := Real.exp (-(D ^ 2 / 144)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (-(D ^ 2 / 72)) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE1 : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff]; have := sq_nonneg D; linarith
  have hH := Unfold.heat_nonneg (t := 2 * t) (by positivity) (z - a)
  set H := heat (2 * t) (z - a)
  have hfin : 18 * E ≤ Real.exp (-(144⁻¹ * D ^ 2 - 4)) := by
    have h1 : -(144⁻¹ * D ^ 2 - 4) = 4 + -(D ^ 2 / 144) := by ring
    rw [h1, Real.exp_add, ← hE]
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_gt_d9
    have h4 : (18 : ℝ) ≤ Real.exp 4 := by
      rw [h2]
      calc (18 : ℝ) ≤ 2.7 ^ 4 := by norm_num
        _ ≤ _ := by gcongr; linarith
    gcongr
  have hd3 : D * √t = 3 * x := by rw [hx]; ring
  by_cases haz : ‖z - a‖ < x
  · -- the end is close to the start
    set p := (j + 1) / 2 with hp
    have hnt : (p : ℝ) * h ≤ t := by
      have : (p : ℝ) ≤ j + 1 := by
        have : p ≤ j + 1 := by omega
        exact_mod_cast this
      rw [ht]; gcongr
    have hP : freeWalk h {ω | x ≤ maxDisp p ω} ≤ ENNReal.ofReal ((2 * E) ^ 2) := by
      refine (freeWalk_le_maxDisp ht0 hnt hx0).trans (le_of_eq ?_)
      rw [hx2, hE2]
      congr 1
      ring
    have hAm : MeasurableSet {ω : ℕ → Plane | x ≤ maxDisp p ω} :=
      measurableSet_le measurable_const (measurable_maxDisp p)
    have hF1 : Measurable ((farSet p x a (j + 1)).indicator
        (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_farSet _ _ _ _)
    have hF2 : Measurable ((farSet p x z (j + 1)).indicator
        (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_farSet _ _ _ _)
    have hrev : Measurable fun (l : Fin (j + 2) → Plane) (k : Fin (j + 2)) => l k.rev :=
      measurable_pi_iff.2 fun k => measurable_pi_apply _
    have b1 := armIntegral_le_of_first (h := h) (j := j) (p := p) (by omega) (θ := 2 * E)
      (by positivity) hAm (dependsOnFirst_maxDisp p x) hP a z
      (f := fun w => (farSet p x a (j + 1)).indicator 1 (withEnd w z)) (by fun_prop)
      fun ω => farSet_indicator_le (by omega) x a z ω
    have b2 := armIntegral_le_of_last (h := h) (j := j) (p := p) (by omega) (θ := 2 * E)
      (by positivity) hAm (dependsOnFirst_maxDisp p x) hP a z
      (F := fun l => (farSet p x z (j + 1)).indicator 1 fun k => l k.rev) (hF2.comp hrev)
      fun ω => by
        simp only [Fin.rev_rev]
        exact farSet_indicator_le (by omega) x z a ω
    refine (armIntegral_le_add a z (f := fun w => (farSet p x a (j + 1)).indicator 1 (withEnd w z))
      (g := fun w => (farSet p x z (j + 1)).indicator 1 fun k => withEnd w z k.rev)
      (by fun_prop) fun w => ?_).trans ((add_le_add b1 b2).trans ?_)
    · refine indicator_one_le fun hw => ?_
      have hw' : IsLong (3 * x) (withEnd w z) := by rw [← hd3]; exact hw
      rcases far_of_isLong (p := p) (by omega) haz hw' with h1 | h1
      · rw [indicator_of_mem h1]; exact le_self_add
      · rw [indicator_of_mem h1]; exact le_add_self
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 4 * (2 * E) * H + 4 * (2 * E) * H = 16 * E * H := by ring
        _ ≤ 18 * E * H := by gcongr; norm_num
        _ ≤ _ := by gcongr
  · -- the end is far from the start
    push Not at haz
    have h1 : armIntegral h a z ({w : Fin (j + 1) → Plane | withEnd w z ∈
        {l : Fin (j + 1 + 1) → Plane | IsLong (D * √t) l}}.indicator 1) ≤
          armIntegral h a z (fun _ : Fin (j + 1) → Plane => 1) := by
      unfold armIntegral
      gcongr with w
      exact indicator_one_le fun _ => le_rfl
    refine h1.trans ?_
    rw [armIntegral_const_le, mul_one]
    refine ENNReal.ofReal_le_ofReal ((heat_le_of_far ht0 hx0 haz).trans ?_)
    rw [hx2, hE2]
    gcongr
    calc 2 * E ^ 2 ≤ 2 * E := by nlinarith
      _ ≤ 18 * E := by linarith
      _ ≤ _ := hfin

theorem isRareTest_long {L D : ℝ} {r : ℕ} (hh : 0 < h) (hD : 0 ≤ D) (hr : 1 ≤ r) :
    IsRareTest L h (144⁻¹ * D ^ 2 - 4) {l : Fin (r + 1) → Plane | IsLong (D * √(r * h)) l} := by
  haveI : Fact (0 < h) := ⟨hh⟩
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  refine isRareTest_of_armIntegral (measurableSet_isLong _ _) (fun w u => ?_) fun a z => ?_
  · simp [IsLong]
  · have h1 := armIntegral_isLong_le (h := h) (j := j) hD a z
    push_cast
    exact h1

end BoseGas2D.Gas.FreePaths
