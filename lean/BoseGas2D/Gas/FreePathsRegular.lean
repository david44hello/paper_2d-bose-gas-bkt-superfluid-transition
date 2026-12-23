-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs

/-!
# Regular paths: measurability, periodicity, reversal of the time

A path that is not regular fails a test that looks forward from a time in the first half, or its
reversal does.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.FreePaths

/-- The path fails one of the tests that look forward from a time in the first half. -/
def IsForwardBad (ρ ε c₀ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) : Prop :=
  (∃ k k' : Fin (r + 1), 2 * (k : ℕ) ≤ r ∧ k ≤ k' ∧ ((k' : ℝ) - k) * h ≤ ρ ^ (-1 + ε) ∧
    guardRadius ρ / 10 < ‖l k' - l k‖) ∨
  ∃ k : Fin (r + 1), 2 * (k : ℕ) ≤ r ∧
    ((goodScales ρ C₀ h l true k).card : ℝ) < c₀ * Real.log (1 / ρ)

/-! ### Measurability -/

theorem measurable_goodScales_card (ρ C₀ h : ℝ) {r : ℕ} (dir : Bool) (k : Fin (r + 1)) :
    Measurable fun l : Fin (r + 1) → Plane => ((goodScales ρ C₀ h l dir k).card : ℝ) := by
  unfold goodScales
  simp_rw [Finset.card_filter]
  push_cast
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  refine measurableSet_setOf.2 (measurable_const.and (measurable_const.and
    (Measurable.forall fun k' => measurable_const.imp (measurable_const.imp ?_))))
  exact measurableSet_setOf.1 (measurableSet_le (by fun_prop) measurable_const)

theorem measurableSet_isRegularArm (ρ ε c₀ C₀ h : ℝ) (r : ℕ) :
    MeasurableSet {l : Fin (r + 1) → Plane | IsRegularArm ρ ε c₀ C₀ h l} := by
  have h1 : {l : Fin (r + 1) → Plane | IsRegularArm ρ ε c₀ C₀ h l} =
      {l | (∀ k k' : Fin (r + 1), |(k' : ℝ) - k| * h ≤ ρ ^ (-1 + ε) →
        ‖l k' - l k‖ ≤ guardRadius ρ / 10) ∧
        (∀ k : Fin (r + 1), 2 * (k : ℕ) ≤ r →
          c₀ * Real.log (1 / ρ) ≤ (goodScales ρ C₀ h l true k).card) ∧
        ∀ k : Fin (r + 1), r ≤ 2 * (k : ℕ) →
          c₀ * Real.log (1 / ρ) ≤ (goodScales ρ C₀ h l false k).card} := by
    ext l
    exact ⟨fun hl => ⟨hl.1, hl.2, hl.3⟩, fun hl => ⟨hl.1, hl.2.1, hl.2.2⟩⟩
  rw [h1]
  refine measurableSet_setOf.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact Measurable.forall fun k => Measurable.forall fun k' => measurable_const.imp
      (measurableSet_setOf.1 (measurableSet_le (by fun_prop) measurable_const))
  · exact Measurable.forall fun k => measurable_const.imp (measurableSet_setOf.1
      (measurableSet_le measurable_const (measurable_goodScales_card _ _ _ _ _)))
  · exact Measurable.forall fun k => measurable_const.imp (measurableSet_setOf.1
      (measurableSet_le measurable_const (measurable_goodScales_card _ _ _ _ _)))

theorem measurableSet_isForwardBad (ρ ε c₀ C₀ h : ℝ) (r : ℕ) :
    MeasurableSet {l : Fin (r + 1) → Plane | IsForwardBad ρ ε c₀ C₀ h l} := by
  unfold IsForwardBad
  refine measurableSet_setOf.2 (Measurable.or ?_ ?_)
  · exact Measurable.exists fun k => Measurable.exists fun k' => measurable_const.and
      (measurable_const.and (measurable_const.and
        (measurableSet_setOf.1 (measurableSet_lt measurable_const (by fun_prop)))))
  · exact Measurable.exists fun k => measurable_const.and (measurableSet_setOf.1
      (measurableSet_lt (measurable_goodScales_card _ _ _ _ _) measurable_const))

/-! ### Shifts of all positions -/

theorem goodScales_add (ρ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) (y : Plane) (dir : Bool)
    (k : Fin (r + 1)) :
    goodScales ρ C₀ h (fun k => l k + y) dir k = goodScales ρ C₀ h l dir k := by
  unfold goodScales
  simp only [add_sub_add_right_eq_sub]

theorem isRegularArm_add (ρ ε c₀ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) (y : Plane) :
    IsRegularArm ρ ε c₀ C₀ h (fun k => l k + y) ↔ IsRegularArm ρ ε c₀ C₀ h l := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    simp only [add_sub_add_right_eq_sub, goodScales_add] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp only [add_sub_add_right_eq_sub, goodScales_add] <;> assumption

/-! ### Reversal -/

theorem val_rev_cast {r : ℕ} (k : Fin (r + 1)) : ((k.rev : ℕ) : ℝ) = r - k := by
  have h1 : (k.rev : ℕ) + k = r := by rw [Fin.val_rev]; omega
  have h2 : ((k.rev : ℕ) : ℝ) + k = r := by exact_mod_cast h1
  linarith

theorem goodScales_rev (ρ C₀ h : ℝ) {r : ℕ} (l : Fin (r + 1) → Plane) (k : Fin (r + 1)) :
    goodScales ρ C₀ h (fun k => l k.rev) true k.rev = goodScales ρ C₀ h l false k := by
  unfold goodScales
  refine Finset.filter_congr fun i _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine (Fin.revPerm.forall_congr_right (q := fun k' : Fin (r + 1) => (if true then k.rev ≤ k' else
    k' ≤ k.rev) → |(k' : ℝ) - k.rev| * h ≤ 4 * 2 ^ i → ‖l k'.rev - l k.rev.rev‖ ≤
      C₀ * √(2 ^ i))).symm.trans (forall_congr' fun k' => ?_)
  have h1 : |((k'.rev : ℕ) : ℝ) - (k.rev : ℕ)| = |(k' : ℝ) - k| := by
    rw [val_rev_cast, val_rev_cast, sub_sub_sub_cancel_left, abs_sub_comm]
  simp only [Fin.revPerm_apply, Fin.rev_rev, h1, Fin.rev_le_rev, if_true, Bool.false_eq_true,
    if_false]

/-- A path that is not regular fails a forward test, or its reversal does. -/
theorem isForwardBad_or_rev {ρ ε c₀ C₀ h : ℝ} (hg : 0 ≤ guardRadius ρ) {r : ℕ}
    {l : Fin (r + 1) → Plane} (hl : ¬IsRegularArm ρ ε c₀ C₀ h l) :
    IsForwardBad ρ ε c₀ C₀ h l ∨ IsForwardBad ρ ε c₀ C₀ h fun k => l k.rev := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [IsForwardBad, not_or, not_exists, not_and, not_lt] at h1 h2
  have key : ∀ k k' : Fin (r + 1), k ≤ k' → ((k' : ℝ) - k) * h ≤ ρ ^ (-1 + ε) →
      ‖l k' - l k‖ ≤ guardRadius ρ / 10 := by
    intro k k' hkk hw
    by_cases hk : 2 * (k : ℕ) ≤ r
    · exact h1.1 k k' hk hkk hw
    · have hk' : 2 * (k'.rev : ℕ) ≤ r := by
        have : (k : ℕ) ≤ k' := hkk
        rw [Fin.val_rev]; omega
      have h3 := h2.1 k'.rev k.rev hk' (Fin.rev_le_rev.2 hkk)
        (by rw [val_rev_cast, val_rev_cast, sub_sub_sub_cancel_left]; exact hw)
      rwa [Fin.rev_rev, Fin.rev_rev, norm_sub_rev] at h3
  refine hl ⟨fun k k' hw => ?_, h1.2, fun k hk => ?_⟩
  · rcases le_total k k' with hkk | hkk
    · have h4 : (k : ℝ) ≤ k' := by exact_mod_cast hkk
      rw [abs_of_nonneg (by linarith)] at hw
      exact key k k' hkk hw
    · have h4 : (k' : ℝ) ≤ k := by exact_mod_cast hkk
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hw
      rw [norm_sub_rev]
      exact key k' k hkk hw
  · have h5 := h2.2 k.rev (by rw [Fin.val_rev]; omega)
    rwa [goodScales_rev] at h5

end BoseGas2D.Gas.FreePaths
