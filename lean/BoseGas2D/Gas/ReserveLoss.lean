-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
public import BoseGas2D.Gas.UnfoldChain

/-!
# The loss of an arm in the presence of obstacles

The kernel of a confined arm with interaction is at least the free kernel minus the weight of the arms
that leave the ball and the weights of the arms that come into contact with an obstacle.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Reserve

open Unfold

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

theorem armIntegral_eq (h : ℝ) (a z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = ∫⁻ Q : Fin j → Plane, legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane)
      (fun _ => z) * f (Fin.cons a Q) := by
  unfold armIntegral
  exact lintegral_startLegs a j ((measurable_legKernel_heat h measurable_id measurable_const).mul hf)

theorem measurableSet_confined (R : ℝ) (j : ℕ) :
    MeasurableSet {w : Fin (j + 1) → Plane | Confined R w} := by
  have : {w : Fin (j + 1) → Plane | Confined R w} = ⋂ k, {w | ‖w k - w 0‖ ≤ R} := by
    ext w; simp [Confined]
  rw [this]
  exact .iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem measurableSet_contact (L R : ℝ) (c : Fin (j + 1) → Plane) :
    MeasurableSet {w : Fin (j + 1) → Plane | Contact L R w c} := by
  have : {w : Fin (j + 1) → Plane | Contact L R w c} = ⋃ k, {w | torusNorm L (w k - c k) ≤ R} := by
    ext w; simp [Contact]
  rw [this]
  exact .iUnion fun k => measurableSet_le (by fun_prop) measurable_const

theorem legEnergy_eq_zero {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L h : ℝ) (m : ℕ)
    {w c : Fin (j + 1) → Plane} (hc : ¬Contact L R w c) : legEnergy v L h m w c = 0 := by
  unfold legEnergy
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  have h1 : R < torusNorm L (w k - c k) := by
    by_contra h2
    exact hc ⟨k, not_lt.1 h2⟩
  rw [hR _ h1]
  simp

open Classical in
/-- **Loss.** The obstacles outside `V` cannot be reached. -/
theorem armKernel_ge {v : ℝ → ℝ≥0∞} (hv : Measurable v) {R : ℝ} (hR : ∀ r, R < r → v r = 0)
    {L h s : ℝ} (hh : 0 < h) (m : ℕ) (O V : Finset ι) (c : ι → Fin (j + 1) → Plane) (a z : Plane)
    (hV : ∀ i ∈ O, i ∉ V → ∀ w : Fin (j + 1) → Plane, w 0 = a → Confined (10 * s) w →
      ¬Contact L R w (c i)) {e : ℝ} {κ : ι → ℝ} (he : 0 ≤ e) (hκ : ∀ i, 0 ≤ κ i)
    (hesc : armIntegral h a z ({w : Fin (j + 1) → Plane | ¬Confined (10 * s) w}.indicator 1) ≤
      ENNReal.ofReal (e * heat ((j + 1) * h) (z - a)))
    (hcon : ∀ i ∈ O, i ∈ V →
      armIntegral h a z ({w | Confined (10 * s) w ∧ Contact L R w (c i)}.indicator 1) ≤
        ENNReal.ofReal (heat ((j + 1) * h) (z - a) * κ i))
    (hloss : e + ∑ i ∈ V, κ i ≤ 1 / 2) :
    ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤ armKernel v L h m s O c a z := by
  set H := heat ((j + 1) * h) (z - a) with hH
  have hH0 : 0 ≤ H := by rw [hH]; unfold heat; positivity
  have hconf := measurableSet_confined (10 * s) j
  set g : (Fin (j + 1) → Plane) → ℝ≥0∞ := fun w => if Confined (10 * s) w then
    ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m w (c i))) else 0 with hg
  have hgm : Measurable g := by
    refine Measurable.ite hconf (Finset.measurable_prod _ fun i _ => ?_) measurable_const
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
    unfold legEnergy
    fun_prop
  set f₁ : (Fin (j + 1) → Plane) → ℝ≥0∞ := {w | ¬Confined (10 * s) w}.indicator 1 with hf₁
  have hf₁m : Measurable f₁ := measurable_one.indicator hconf.compl
  set f₂ : ι → (Fin (j + 1) → Plane) → ℝ≥0∞ := fun i =>
    {w | Confined (10 * s) w ∧ Contact L R w (c i)}.indicator 1 with hf₂
  have hf₂m : ∀ i, Measurable (f₂ i) := fun i =>
    measurable_one.indicator (hconf.inter (measurableSet_contact L R (c i)))
  have key : ∀ w : Fin (j + 1) → Plane, w 0 = a → 1 ≤ g w + f₁ w + ∑ i ∈ O with i ∈ V, f₂ i w := by
    intro w hw
    by_cases h1 : Confined (10 * s) w
    · by_cases h2 : ∃ i ∈ O, Contact L R w (c i)
      · obtain ⟨i, hi, hiw⟩ := h2
        have hiV : i ∈ V := by
          by_contra h3
          exact hV i hi h3 w hw h1 hiw
        refine le_trans ?_ (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ g w + f₁ w))
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => f₂ i w) (fun _ _ => zero_le)
          (Finset.mem_filter.2 ⟨hi, hiV⟩))
        simp only [hf₂]
        rw [indicator_of_mem (show w ∈ {w | Confined (10 * s) w ∧ Contact L R w (c i)} from ⟨h1, hiw⟩)]
        rfl
      · push Not at h2
        have h3 : g w = 1 := by
          simp only [hg, h1, if_true]
          refine Finset.prod_eq_one fun i hi => ?_
          rw [legEnergy_eq_zero hR L h m (h2 i hi)]
          simp
        rw [h3, add_assoc]
        exact le_add_of_nonneg_right zero_le
    · have h3 : f₁ w = 1 := by
        simp only [hf₁]
        rw [indicator_of_mem (show w ∈ {w | ¬Confined (10 * s) w} from h1)]
        rfl
      rw [h3, add_assoc, add_left_comm]
      exact le_add_of_nonneg_right zero_le
  have hK : Measurable fun Q : Fin j → Plane =>
      legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) := by fun_prop
  have hcons : Measurable fun Q : Fin j → Plane => (Fin.cons a Q : Fin (j + 1) → Plane) := by fun_prop
  have h1 : ENNReal.ofReal H ≤ armIntegral h a z g + armIntegral h a z f₁ +
      ∑ i ∈ O with i ∈ V, armIntegral h a z (f₂ i) := by
    rw [hH, ← lintegral_free_leg hh z j a, armIntegral_eq h a z hgm, armIntegral_eq h a z hf₁m]
    simp_rw [fun i => armIntegral_eq h a z (hf₂m i)]
    have m₀ : Measurable fun Q : Fin j → Plane =>
        legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * g (Fin.cons a Q) :=
      hK.mul (hgm.comp hcons)
    have m₁ : Measurable fun Q : Fin j → Plane =>
        legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * f₁ (Fin.cons a Q) :=
      hK.mul (hf₁m.comp hcons)
    have m₂ : ∀ i, Measurable fun Q : Fin j → Plane =>
        legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * f₂ i (Fin.cons a Q) :=
      fun i => hK.mul ((hf₂m i).comp hcons)
    have m₃ : Measurable fun Q : Fin j → Plane =>
        legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * g (Fin.cons a Q) +
        legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * f₁ (Fin.cons a Q) :=
      m₀.add m₁
    rw [← lintegral_finset_sum _ fun i _ => m₂ i, ← lintegral_add_left m₀, ← lintegral_add_left m₃]
    refine lintegral_mono fun Q => ?_
    simp only
    rw [← Finset.mul_sum, ← mul_add, ← mul_add]
    exact le_mul_of_one_le_right zero_le (key _ rfl)
  have h2 : armIntegral h a z f₁ + ∑ i ∈ O with i ∈ V, armIntegral h a z (f₂ i) ≤
      ENNReal.ofReal (H / 2) := by
    calc _ ≤ ENNReal.ofReal (e * H) + ∑ i ∈ O with i ∈ V, ENNReal.ofReal (H * κ i) := by
          refine add_le_add hesc (Finset.sum_le_sum fun i hi => ?_)
          exact hcon i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      _ ≤ ENNReal.ofReal (e * H) + ∑ i ∈ V, ENNReal.ofReal (H * κ i) := by
          gcongr
          exact fun i hi => (Finset.mem_filter.1 hi).2
      _ = ENNReal.ofReal (H * (e + ∑ i ∈ V, κ i)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hH0 (hκ i),
            ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg hH0 (hκ i)),
            ← Finset.mul_sum]
          congr 1
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc H * (e + ∑ i ∈ V, κ i) ≤ H * (1 / 2) := by gcongr
            _ = _ := by ring
  have h3 : ENNReal.ofReal (H / 2) + ENNReal.ofReal (H / 2) = ENNReal.ofReal H := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [← h3, add_assoc] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h1.trans (add_le_add le_rfl h2))

end BoseGas2D.Gas.Reserve
