-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
public import BoseGas2D.Gas.UnfoldLegs
import BoseGas2D.Gas.CutKernel

/-!
# Integrals over free arms

The first step of an arm is split off, an arm can be reversed, and there is a maximum principle: the
weight of the arms that hit given sets is bounded by every supersolution of the heat flow that lies
above the free weight on these sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

variable {h : ℝ} {j : ℕ}

theorem measurable_consPoint (a : Plane) (j : ℕ) :
    Measurable fun Q : Fin j → Plane => (Fin.cons a Q : Fin (j + 1) → Plane) :=
  Unfold.measurable_cons measurable_const measurable_id

theorem arm_eq (h : ℝ) (a z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = ∫⁻ Q : Fin j → Plane,
      legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * f (Fin.cons a Q) := by
  unfold armIntegral
  exact Unfold.lintegral_startLegs a j
    ((Unfold.measurable_legKernel_heat h measurable_id measurable_const).mul hf)

theorem arm_zero (h : ℝ) (a z : Plane) {f : (Fin (0 + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = ENNReal.ofReal (heat h (z - a)) * f fun _ => a := by
  rw [arm_eq h a z hf, volume_pi, Unfold.lintegral_pi_isEmpty _ _ (fun i => i.elim0),
    Unfold.legKernel_split]
  have h1 : (Fin.cons a (fun i => i.elim0) : Fin (0 + 1) → Plane) = fun _ => a := by
    funext i
    have : i = 0 := Fin.ext (by omega)
    subst this
    rfl
  rw [h1]
  simp

theorem arm_succ (h : ℝ) (a z : Plane) {f : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = ∫⁻ y, ENNReal.ofReal (heat h (y - a)) *
      armIntegral h y z fun w : Fin (j + 1) → Plane => f (Fin.cons a w) := by
  have hfa : Measurable fun w : Fin (j + 1) → Plane => f (Fin.cons a w) :=
    hf.comp (measurable_consPoint a _)
  have hk : Measurable fun Q : Fin (j + 1) → Plane =>
      legKernel (heat h) (Fin.cons a Q : Fin (j + 1 + 1) → Plane) (fun _ => z) *
        f (Fin.cons a Q) :=
    (Unfold.measurable_legKernel_heat h (measurable_consPoint a _) measurable_const).mul hfa
  rw [arm_eq h a z hf, volume_pi, Unfold.lintegral_pi_cons _ hk]
  refine lintegral_congr fun y => ?_
  rw [arm_eq h y z hfa, ← lintegral_const_mul, volume_pi]
  · refine lintegral_congr fun Q => ?_
    rw [Unfold.legKernel_cons (heat h) a (Fin.cons y Q : Fin (j + 1) → Plane) (fun _ => z)
      (fun _ => z) rfl, mul_assoc]
    rfl
  · exact (Unfold.measurable_legKernel_heat h (measurable_consPoint y _) measurable_const).mul
      (hfa.comp (measurable_consPoint y _))

theorem measurable_arm (h : ℝ) (z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun y => armIntegral h y z f := by
  simp_rw [fun y => arm_eq h y z hf]
  have hc : Measurable fun p : Plane × (Fin j → Plane) =>
      (Fin.cons p.1 p.2 : Fin (j + 1) → Plane) :=
    Unfold.measurable_cons measurable_fst measurable_snd
  exact Measurable.lintegral_prod_right'
    (f := fun p : Plane × (Fin j → Plane) =>
      legKernel (heat h) (Fin.cons p.1 p.2 : Fin (j + 1) → Plane) (fun _ => z) *
        f (Fin.cons p.1 p.2))
    ((Unfold.measurable_legKernel_heat h hc measurable_const).mul (hf.comp hc))

theorem arm_mono (h : ℝ) (a z : Plane) {f g : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hfg : ∀ w, w 0 = a → f w ≤ g w) :
    armIntegral h a z f ≤ armIntegral h a z g := by
  rw [arm_eq h a z hf, arm_eq h a z hg]
  exact lintegral_mono fun Q => mul_le_mul_right (hfg _ rfl) _

theorem arm_add (h : ℝ) (a z : Plane) {f g : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    armIntegral h a z (fun w => f w + g w) = armIntegral h a z f + armIntegral h a z g := by
  unfold armIntegral
  simp_rw [mul_add]
  exact lintegral_add_left
    ((Unfold.measurable_legKernel_heat h measurable_id measurable_const).mul hf) _

theorem arm_sum (h : ℝ) (a z : Plane) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    armIntegral h a z (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, armIntegral h a z (f i) := by
  unfold armIntegral
  simp_rw [Finset.mul_sum]
  exact lintegral_finsetSum _ fun i _ =>
    (Unfold.measurable_legKernel_heat h measurable_id measurable_const).mul (hf i)

theorem arm_mul_const (h : ℝ) (a z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (c : ℝ≥0∞) : armIntegral h a z (fun w => f w * c) = armIntegral h a z f * c := by
  unfold armIntegral
  simp_rw [← mul_assoc]
  exact lintegral_mul_const _
    ((Unfold.measurable_legKernel_heat h measurable_id measurable_const).mul hf)

theorem arm_one (hh : 0 < h) (z : Plane) : ∀ (j : ℕ) (a : Plane),
    armIntegral h a z (fun _ : Fin (j + 1) → Plane => 1) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a))
  | 0, a => by rw [arm_zero h a z measurable_const]; simp
  | j + 1, a => by
    rw [arm_succ h a z measurable_const]
    simp_rw [arm_one hh z j]
    rw [Unfold.lintegral_heat_mul_heat hh (by positivity)]
    congr 2
    push_cast
    ring

/-- A function of the start of the arm. -/
theorem arm_start (hh : 0 < h) (a z : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane => g (w 0)) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * g a := by
  rw [← arm_one hh z j a, ← arm_mul_const h a z measurable_const]
  have hm : Measurable fun w : Fin (j + 1) → Plane => g (w 0) := hg.comp (measurable_pi_apply 0)
  refine le_antisymm (arm_mono h a z hm (by fun_prop) fun w hw => ?_)
    (arm_mono h a z (by fun_prop) hm fun w hw => ?_) <;> simp [hw]

/-- A function of one later position of the arm. -/
theorem arm_point (hh : 0 < h) (z : Plane) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∀ (i j : ℕ) (hi : i + 1 < j + 1) (a : Plane),
      armIntegral h a z (fun w : Fin (j + 1) → Plane => g (w ⟨i + 1, hi⟩)) =
        ∫⁻ y, ENNReal.ofReal (heat ((i + 1) * h) (y - a)) *
          (ENNReal.ofReal (heat ((j - i) * h) (z - y)) * g y)
  | i, 0, hi, a => by omega
  | 0, j + 1, hi, a => by
    rw [arm_succ h a z (f := fun w => g (w ⟨0 + 1, hi⟩)) (hg.comp (measurable_pi_apply _))]
    refine lintegral_congr fun y => ?_
    have h1 : ∀ w : Fin (j + 1) → Plane,
        (Fin.cons a w : Fin (j + 1 + 1) → Plane) ⟨0 + 1, hi⟩ = w 0 := fun w => rfl
    simp_rw [h1]
    rw [arm_start hh y z hg]
    congr 3
    · push_cast; ring
    · congr 2; push_cast; ring
  | i + 1, j + 1, hi, a => by
    have hi' : i + 1 < j + 1 := by omega
    have hij : (0 : ℝ) < (j : ℝ) - i := by
      have : (i : ℝ) + 1 < j + 1 := by exact_mod_cast hi'
      linarith
    rw [arm_succ h a z (f := fun w => g (w ⟨i + 1 + 1, hi⟩)) (hg.comp (measurable_pi_apply _))]
    have h1 : ∀ w : Fin (j + 1) → Plane,
        (Fin.cons a w : Fin (j + 1 + 1) → Plane) ⟨i + 1 + 1, hi⟩ = w ⟨i + 1, hi'⟩ := fun w => rfl
    simp_rw [h1, arm_point hh z hg i j hi']
    have h2 : ∀ y, ENNReal.ofReal (heat h (y - a)) * ∫⁻ y', ENNReal.ofReal (heat ((i + 1) * h)
        (y' - y)) * (ENNReal.ofReal (heat ((j - i) * h) (z - y')) * g y') =
        ∫⁻ y', ENNReal.ofReal (heat h (y - a)) * (ENNReal.ofReal (heat ((i + 1) * h)
        (y' - y)) * (ENNReal.ofReal (heat ((j - i) * h) (z - y')) * g y')) := fun y =>
      (lintegral_const_mul _ (by fun_prop)).symm
    simp_rw [h2]
    rw [lintegral_lintegral_swap (by fun_prop)]
    refine lintegral_congr fun y' => ?_
    simp_rw [← mul_assoc _ _ (ENNReal.ofReal (heat ((j - i) * h) (z - y')) * g y')]
    rw [lintegral_mul_const _ (by fun_prop),
      Unfold.lintegral_heat_mul_heat hh (by positivity)]
    congr 3
    · push_cast; ring
    · congr 2; push_cast; ring

/-! ### The maximum principle -/

theorem measurableSet_hit {A : ℕ → Set Plane} (hA : ∀ k, MeasurableSet (A k)) (j : ℕ) :
    MeasurableSet {w : Fin (j + 1) → Plane | ∃ k : Fin _, w k ∈ A k} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun k => (hA k).preimage (measurable_pi_apply k)

/-- **Maximum principle.** A supersolution `Ψ` above the free weight on the sets `A k` bounds the
weight
of the arms that hit one of these sets. -/
theorem hit_le (hh : 0 < h) (z : Plane) : ∀ (j : ℕ) (A : ℕ → Set Plane) (Ψ : ℕ → Plane → ℝ≥0∞),
    (∀ k, MeasurableSet (A k)) →
    (∀ k < j, ∀ x, ∫⁻ y, ENNReal.ofReal (heat h (y - x)) * Ψ (k + 1) y ≤ Ψ k x) →
    (∀ k ≤ j, ∀ x ∈ A k, ENNReal.ofReal (heat ((j + 1 - k) * h) (z - x)) ≤ Ψ k x) → ∀ a,
      armIntegral h a z ({w : Fin (j + 1) → Plane | ∃ k : Fin _, w k ∈ A k}.indicator 1) ≤ Ψ 0 a
  | 0, A, Ψ, hA, hs, hΨ, a => by
    rw [arm_zero h a z (measurable_one.indicator (measurableSet_hit hA 0))]
    by_cases ha : a ∈ A 0
    · refine le_trans ?_ (hΨ 0 le_rfl a ha)
      refine (mul_le_mul_right (indicator_le_self' (fun _ _ => zero_le) _) _).trans ?_
      simp
    · rw [indicator_of_notMem]
      · simp
      · rintro ⟨k, hk⟩
        have : k = 0 := Fin.ext (by omega)
        subst this
        exact ha hk
  | j + 1, A, Ψ, hA, hs, hΨ, a => by
    have hm : Measurable ({w : Fin (j + 1 + 1) → Plane | ∃ k : Fin _, w k ∈ A k}.indicator
        (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)) :=
      measurable_one.indicator (measurableSet_hit hA (j + 1))
    by_cases ha : a ∈ A 0
    · refine le_trans ?_ (hΨ 0 (Nat.zero_le _) a ha)
      refine (arm_mono h a z hm measurable_const fun w _ =>
        indicator_le_self' (fun _ _ => zero_le) w).trans (le_of_eq ?_)
      refine (arm_one hh z (j + 1) a).trans ?_
      simp
    · rw [arm_succ h a z hm]
      refine le_trans (lintegral_mono fun y => mul_le_mul_right ?_ _) (hs 0 (Nat.succ_pos _) a)
      have ih := hit_le hh z j (fun k => A (k + 1)) (fun k => Ψ (k + 1)) (fun k => hA _)
        (fun k hk x => hs (k + 1) (by omega) x) (fun k hk x hx => by
          have := hΨ (k + 1) (by omega) x hx
          push_cast at this
          rwa [show (j : ℝ) + 1 + 1 - (k + 1) = j + 1 - k by ring] at this) y
      refine le_trans (arm_mono h y z (hm.comp (measurable_consPoint a _))
        (measurable_one.indicator (measurableSet_hit (fun k => hA (k + 1)) j)) fun w _ => ?_) ih
      by_cases hw : (Fin.cons a w : Fin (j + 1 + 1) → Plane) ∈
          {w : Fin (j + 1 + 1) → Plane | ∃ k : Fin _, w k ∈ A k}
      · obtain ⟨k, hk⟩ := hw
        have hw' : w ∈ {w : Fin (j + 1) → Plane | ∃ k : Fin _, w k ∈ A (k + 1)} := by
          induction k using Fin.cases with
          | zero => exact absurd hk ha
          | succ k => exact ⟨k, by simpa using hk⟩
        rw [indicator_of_mem hw']
        exact indicator_le_self' (fun _ _ => zero_le) _
      · rw [indicator_of_notMem hw]
        exact zero_le

/-! ### Reversal of the time -/

/-- The weight of an arm as a product over the steps of the path with its end. -/
theorem legKernel_eq_prod (h : ℝ) (w : Fin (j + 1) → Plane) (z : Plane) :
    legKernel (heat h) w (fun _ => z) = ∏ k : Fin (j + 1),
      ENNReal.ofReal (heat h (withEnd w z k.succ - withEnd w z k.castSucc)) := by
  rw [Unfold.legKernel_split, Fin.prod_univ_castSucc]
  unfold withEnd
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

/-- The positions of the reversed arm. -/
def reverseArm (a : Plane) (w : Fin (j + 1) → Plane) : Fin (j + 1) → Plane :=
  Fin.cons a fun i : Fin j => w (Fin.rev i).succ

theorem measurable_reverseArm (a : Plane) :
    Measurable (reverseArm a : (Fin (j + 1) → Plane) → Fin (j + 1) → Plane) := by
  unfold reverseArm
  exact Unfold.measurable_cons measurable_const (by fun_prop)

theorem withEnd_reverse (a z : Plane) (Q : Fin j → Plane) (k : Fin (j + 2)) :
    withEnd (Fin.cons z (fun i => Q (Fin.rev i)) : Fin (j + 1) → Plane) a k =
      withEnd (Fin.cons a Q : Fin (j + 1) → Plane) z (Fin.rev k) := by
  unfold withEnd
  induction k using Fin.lastCases with
  | last => rw [Fin.snoc_last, Fin.rev_last]; rfl
  | cast k =>
    rw [Fin.snoc_castSucc, Fin.rev_castSucc]
    induction k using Fin.cases with
    | zero => rw [Fin.cons_zero, Fin.rev_zero, Fin.succ_last, Fin.snoc_last]
    | succ k =>
      rw [Fin.cons_succ, Fin.rev_succ, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]

/-- The reversed arm has the same weight. -/
theorem arm_reverse (h : ℝ) (a z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = armIntegral h z a fun w => f (reverseArm a w) := by
  rw [arm_eq h a z hf, arm_eq h z a (f := fun w => f (reverseArm a w))
      (hf.comp (measurable_reverseArm a))]
  have hm : Measurable fun Q : Fin j → Plane =>
      legKernel (heat h) (Fin.cons a Q : Fin (j + 1) → Plane) (fun _ => z) * f (Fin.cons a Q) :=
    (Unfold.measurable_legKernel_heat h (measurable_consPoint a _) measurable_const).mul
      (hf.comp (measurable_consPoint a _))
  rw [← (Cut.measurePreserving_perm (n := j) Fin.revPerm).lintegral_comp hm]
  refine lintegral_congr fun Q => ?_
  have h1 : reverseArm a (Fin.cons z Q : Fin (j + 1) → Plane) =
      Fin.cons a fun i => Q (Fin.revPerm i) := by
    unfold reverseArm
    simp
  rw [h1]
  congr 1
  rw [legKernel_eq_prod, legKernel_eq_prod, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h2 := withEnd_reverse z a Q
  simp only [Fin.revPerm_apply]
  rw [h2, h2, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev, Unfold.heat_sub_comm]

end BoseGas2D.Gas.ContactBound
