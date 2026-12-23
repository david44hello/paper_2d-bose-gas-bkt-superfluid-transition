-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundSmall

/-!
# The two halves of the time

A contact during the second half of the time is a contact of the reversed arm with the reversed
obstacle
during the first half. A regular obstacle stays regular under the reversal.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

variable {h : ℝ} {j : ℕ}

/-- The obstacle as a sequence. -/
def forwardPath (l : Fin (j + 2) → Plane) (k : ℕ) : Plane := l ⟨min k (j + 1), by omega⟩

/-- The reversed obstacle as a sequence. -/
def backwardPath (l : Fin (j + 2) → Plane) (k : ℕ) : Plane := l ⟨j + 1 - k, by omega⟩

theorem forwardPath_val (l : Fin (j + 2) → Plane) (k : Fin (j + 2)) : forwardPath l k = l k := by
  unfold forwardPath
  congr 1
  exact Fin.ext (by simp only; omega)

theorem backwardPath_rev (l : Fin (j + 2) → Plane) (k : Fin (j + 2)) :
    backwardPath l (Fin.rev k) = l k := by
  unfold backwardPath
  congr 1
  refine Fin.ext ?_
  simp only [Fin.val_rev]
  omega

section Regular

variable {ρ ε c₀ C₀ : ℝ} {l : Fin (j + 2) → Plane}

theorem forward_window (hl : IsRegularArm ρ ε c₀ C₀ h l) (m : ℕ) (hm : m ≤ j + 1)
    (hmt : (m : ℝ) * h ≤ ρ ^ (-1 + ε)) :
    ‖forwardPath l m - forwardPath l 0‖ ≤ guardRadius ρ / 10 := by
  have h1 := hl.small_windows ⟨0, by omega⟩ ⟨m, by omega⟩ (by simpa using hmt)
  convert! h1 using 3
  · exact forwardPath_val l ⟨m, by omega⟩

theorem backward_window (hl : IsRegularArm ρ ε c₀ C₀ h l) (m : ℕ) (hm : m ≤ j + 1)
    (hmt : (m : ℝ) * h ≤ ρ ^ (-1 + ε)) :
    ‖backwardPath l m - backwardPath l 0‖ ≤ guardRadius ρ / 10 := by
  refine hl.small_windows ⟨j + 1 - 0, by omega⟩ ⟨j + 1 - m, by omega⟩ ?_
  simp only [Nat.sub_zero]
  rw [Nat.cast_sub hm, sub_sub_cancel_left, abs_neg, Nat.abs_cast]
  exact hmt

theorem forward_scales (hl : IsRegularArm ρ ε c₀ C₀ h l) (q : ℕ) (hq : 2 * q ≤ j + 1) :
    ∃ G : Finset ℕ, c₀ * Real.log (1 / ρ) ≤ G.card ∧ ∀ i ∈ G,
      ρ ^ (-(1 / 4) : ℝ) ≤ 2 ^ i ∧ (2 : ℝ) ^ i ≤ ρ ^ (-(1 / 2) : ℝ) ∧
        ∀ m : ℕ, q + m ≤ j + 1 → (m : ℝ) * h ≤ 4 * 2 ^ i →
          ‖forwardPath l (q + m) - forwardPath l q‖ ≤ C₀ * √(2 ^ i) := by
  refine ⟨goodScales ρ C₀ h l true ⟨q, by omega⟩, hl.forward ⟨q, by omega⟩ hq, fun i hi => ?_⟩
  unfold goodScales at hi
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hi
  refine ⟨h1, h2, fun m hm hmt => ?_⟩
  have h4 := h3 ⟨q + m, by omega⟩ (by simp [Fin.le_def]) (by
    simp only [Nat.cast_add, add_sub_cancel_left, Nat.abs_cast]
    exact hmt)
  rwa [← forwardPath_val l ⟨q + m, by omega⟩, ← forwardPath_val l ⟨q, by omega⟩] at h4

theorem backward_scales (hl : IsRegularArm ρ ε c₀ C₀ h l) (q : ℕ) (hq : 2 * q ≤ j + 1) :
    ∃ G : Finset ℕ, c₀ * Real.log (1 / ρ) ≤ G.card ∧ ∀ i ∈ G,
      ρ ^ (-(1 / 4) : ℝ) ≤ 2 ^ i ∧ (2 : ℝ) ^ i ≤ ρ ^ (-(1 / 2) : ℝ) ∧
        ∀ m : ℕ, q + m ≤ j + 1 → (m : ℝ) * h ≤ 4 * 2 ^ i →
          ‖backwardPath l (q + m) - backwardPath l q‖ ≤ C₀ * √(2 ^ i) := by
  refine ⟨goodScales ρ C₀ h l false ⟨j + 1 - q, by omega⟩,
    hl.backward ⟨j + 1 - q, by omega⟩ (by simp only; omega), fun i hi => ?_⟩
  unfold goodScales at hi
  obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hi
  refine ⟨h1, h2, fun m hm hmt => ?_⟩
  refine h3 ⟨j + 1 - (q + m), by omega⟩ (by simp [Fin.le_def]; omega) ?_
  simp only
  rw [Nat.cast_sub hm, Nat.cast_sub (by omega : q ≤ j + 1)]
  have h5 : (((j + 1 : ℕ) : ℝ) - ((q + m : ℕ) : ℝ)) - (((j + 1 : ℕ) : ℝ) - (q : ℝ)) = -(m : ℝ) := by
    push_cast
    ring
  rw [h5, abs_neg, Nat.abs_cast]
  exact hmt

end Regular

/-! ### Reversal of the contacts -/

/-- The paths with a late contact. -/
def lateSet (L R h b t₁ : ℝ) (z : Plane) (l : Fin (j + 2) → Plane) : Set (Fin (j + 1) → Plane) :=
  {w | ∃ i : Fin j, t₁ ≤ (((i : ℕ) : ℝ) + 1) * h ∧ ‖w i.succ - z‖ ≤ b ∧
    torusNorm L (w i.succ - l i.succ.castSucc) ≤ R}

theorem measurableSet_lateSet (L R h b t₁ : ℝ) (z : Plane) (l : Fin (j + 2) → Plane) :
    MeasurableSet (lateSet L R h b t₁ z l) := by
  unfold lateSet
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  rw [ofPred_and, ofPred_and (p := fun w : Fin (j + 1) → Plane => ‖w i.succ - z‖ ≤ b)]
  exact (MeasurableSet.const _).inter ((measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le ((Unfold.measurable_torusNorm L).comp
      ((measurable_pi_apply i.succ).sub_const _)) measurable_const))

/-- A late contact is an early contact of the reversed arm. -/
theorem late_le {L R b : ℝ} (a z : Plane) (l : Fin (j + 2) → Plane) :
    armIntegral h a z ((lateSet L R h b ((j + 1) * h / 2) z l).indicator 1) ≤
      armIntegral h z a
        ((contactSet L R h b 0 ((j + 1) * h / 2) j z (backwardPath l)).indicator 1) := by
  by_cases hh : 0 ≤ h
  · have hm := measurable_one.indicator (β := ℝ≥0∞)
      (measurableSet_lateSet L R h b ((j + 1) * h / 2) z l)
    rw [arm_reverse h a z hm]
    refine arm_mono h z a (hm.comp (measurable_reverseArm a))
      (measurable_one.indicator (measurableSet_contactSet _ _ _ _ _ _ _ _ _)) fun w _ => ?_
    by_cases hw : reverseArm a w ∈ lateSet L R h b ((j + 1) * h / 2) z l
    · have hw' : w ∈ contactSet L R h b 0 ((j + 1) * h / 2) j z (backwardPath l) := by
        obtain ⟨i, h1, h2, h3⟩ := hw
        have h4 : reverseArm a w i.succ = w (Fin.rev i).succ := by
          unfold reverseArm
          rw [Fin.cons_succ]
        rw [h4] at h2 h3
        have h5 : (((Fin.rev i).succ : Fin (j + 1)) : ℕ) = j - i := by
          rw [Fin.val_succ, Fin.val_rev]; omega
        have h6 : backwardPath l ((Fin.rev i).succ : Fin (j + 1)) = l i.succ.castSucc := by
          unfold backwardPath
          congr 1
          refine Fin.ext ?_
          simp only [h5, Fin.val_castSucc, Fin.val_succ]
          omega
        refine ⟨(Fin.rev i).succ, ⟨by positivity, ?_⟩, h2, ?_⟩
        · rw [h5, Nat.cast_sub i.isLt.le]
          linarith
        · rw [h6]
          exact h3
      rw [indicator_of_mem hw']
      exact indicator_le_self' (fun _ _ => zero_le) _
    · rw [indicator_of_notMem hw]
      exact zero_le
  · push Not at hh
    have h0 : ∀ y : Plane, ENNReal.ofReal (heat h y) = 0 := fun y => by
      refine ENNReal.ofReal_of_nonpos ?_
      unfold heat
      refine mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ?_) (Real.exp_pos _).le
      nlinarith [Real.pi_pos]
    unfold armIntegral
    simp_rw [Unfold.legKernel_split, h0]
    simp

/-- A confined arm with a contact has an early or a late contact. -/
theorem contact_le_halves {L R s : ℝ} (hh : 0 < h) (a z : Plane) (hz : ‖z - a‖ ≤ 6 * s)
    (l : Fin (j + 2) → Plane) :
    armIntegral h a z ({w | Confined (10 * s) w ∧
        Contact L R w fun i => l i.castSucc}.indicator 1) ≤
      armIntegral h a z
          ((contactSet L R h (16 * s) 0 ((j + 1) * h / 2) j a (forwardPath l)).indicator 1) +
        armIntegral h z a
          ((contactSet L R h (16 * s) 0 ((j + 1) * h / 2) j z (backwardPath l)).indicator 1) := by
  have hs : 0 ≤ s := by linarith [norm_nonneg (z - a)]
  have hE : MeasurableSet {w : Fin (j + 1) → Plane | Confined (10 * s) w ∧
      Contact L R w fun i => l i.castSucc} := by
    rw [ofPred_and]
    refine (measurableSet_confined _ _).inter ?_
    unfold Contact
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun k => measurableSet_le
      ((Unfold.measurable_torusNorm L).comp ((measurable_pi_apply k).sub_const _)) measurable_const
  have h1 := arm_union_le h a z (Finset.univ : Finset Bool) hE
    (F := fun p => if p then contactSet L R h (16 * s) 0 ((j + 1) * h / 2) j a (forwardPath l)
      else lateSet L R h (16 * s) ((j + 1) * h / 2) z l)
    (fun p => by
      split_ifs
      · exact measurableSet_contactSet _ _ _ _ _ _ _ _ _
      · exact measurableSet_lateSet _ _ _ _ _ _ _) fun w hw hwE => by
      obtain ⟨hconf, k, hk⟩ := hwE
      have hka : ‖w k - a‖ ≤ 10 * s := hw ▸ hconf k
      rcases le_total (((k : ℕ) : ℝ) * h) ((j + 1) * h / 2) with h2 | h2
      · refine ⟨true, Finset.mem_univ _, ?_⟩
        rw [ite_eq_left rfl]
        refine ⟨k, ⟨by positivity, h2⟩, by linarith, ?_⟩
        have h3 := forwardPath_val l k.castSucc
        rw [Fin.val_castSucc] at h3
        rw [h3]
        exact hk
      · refine ⟨false, Finset.mem_univ _, ?_⟩
        rw [ite_eq_right (by simp)]
        induction k using Fin.cases with
        | zero =>
          exfalso
          have : 0 < ((j : ℝ) + 1) * h := by positivity
          simp only [Fin.val_zero, Nat.cast_zero, zero_mul] at h2
          linarith
        | succ i =>
          refine ⟨i, by simpa using h2, ?_, hk⟩
          rw [show w i.succ - z = (w i.succ - a) - (z - a) by abel]
          exact (norm_sub_le _ _).trans (by linarith)
  refine h1.trans ?_
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact add_le_add le_rfl (late_le a z l)

end BoseGas2D.Gas.ContactBound
