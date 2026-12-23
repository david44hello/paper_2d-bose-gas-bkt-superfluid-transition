-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FreePathsScales

/-!
# Irregular free paths

The probability of the bad events of the free walk, and the bound for the irregular arms with a fixed
end.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoseGas2D.Gas.FreePaths

open Sausage (walkPos shiftSteps)

variable {ρ ε h : ℝ} {r : ℕ}

/-! ### The bad event for one start -/

theorem measurableSet_badSet (ρ ε h : ℝ) : MeasurableSet (badSet ρ ε h) :=
  (measurableSet_le measurable_const (measurable_maxDisp _)).union
    (measurableSet_le measurable_const (measurable_blockSum _ _))

theorem dependsOnFirst_badSet (H : IsSetup ρ ε h r) : DependsOnFirst (r / 4) (badSet ρ ε h) := by
  intro ω ω' hω
  have h1 : ⌊2 * ρ ^ (-1 + ε) / h⌋₊ ≤ r / 4 := by
    refine floor_le_quarter H.step_pos (by linarith [H.window_ge]) ?_
    linarith [H.window_le, H.time_ge]
  have h2 := gridIdx_scaleCount_le H
  have h3 := maxDisp_congr (n := ⌊2 * ρ ^ (-1 + ε) / h⌋₊) fun i hi => hω i (hi.trans_le h1)
  have h4 := blockSum_congr (monotone_gridIdx H.step_pos) (n := scaleCount ρ)
    fun i hi => hω i (hi.trans_le h2)
  simp only [badSet, mem_union, mem_setOf_eq, h3, h4]

theorem freeWalk_badSet_le [Fact (0 < h)] (H : IsSetup ρ ε h r) :
    freeWalk h (badSet ρ ε h) ≤ ENNReal.ofReal (5 * Real.exp (-(42 * Real.log (1 / ρ)))) := by
  have hh := H.step_pos
  have hℓ := H.log_ge
  have hwin := H.window_ge
  have h1 : freeWalk h {ω | guardRadius ρ / 20 ≤ maxDisp ⌊2 * ρ ^ (-1 + ε) / h⌋₊ ω} ≤
      ENNReal.ofReal (4 * Real.exp (-(42 * Real.log (1 / ρ)))) := by
    refine (freeWalk_le_maxDisp (t := 2 * ρ ^ (-1 + ε)) (by linarith)
      (floor_div_mul_le hh (by linarith)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · unfold guardRadius; positivity
    · have h2 := H.guard
      have h3 : (8 : ℝ) * (2 * ρ ^ (-1 + ε)) = 16 * ρ ^ (-1 + ε) := by ring
      rw [h3]
      gcongr
  have h4 : freeWalk h {ω | 768 * Real.log (1 / ρ) ≤ blockSum (gridIdx h) (scaleCount ρ) ω} ≤
      ENNReal.ofReal (Real.exp (-(42 * Real.log (1 / ρ)))) := by
    refine (freeWalk_le_blockSum (monotone_gridIdx hh) (gridIdx_sub_mul_le hh) _ _).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have h5 : (scaleCount ρ : ℝ) ≤ Real.log (1 / ρ) + 4 := by
      unfold scaleCount
      push_cast
      linarith [Nat.floor_le (a := Real.log (1 / ρ)) (by linarith)]
    linarith
  refine (measure_union_le _ _).trans ((add_le_add h1 h4).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### All starts -/

/-- The bad event for one of the starts in the first half of the time. -/
def startSet (ρ ε h : ℝ) (r : ℕ) : Set (ℕ → Plane) :=
  ⋃ i ∈ Finset.range (r / (2 * startStep h) + 1), shiftSteps (i * startStep h) ⁻¹' badSet ρ ε h

theorem measurableSet_startSet (ρ ε h : ℝ) (r : ℕ) : MeasurableSet (startSet ρ ε h r) :=
  Finset.measurableSet_biUnion _ fun _ _ =>
    (measurableSet_badSet ρ ε h).preimage (Sausage.measurable_shiftSteps _)

theorem dependsOnFirst_startSet (H : IsSetup ρ ε h r) :
    DependsOnFirst (3 * r / 4) (startSet ρ ε h r) := by
  intro ω ω' hω
  have hN := startStep_pos H.step_pos H.step_le
  simp only [startSet, mem_iUnion, exists_prop]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have h1 : i ≤ r / (2 * startStep h) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.le_div_iff_mul_le (by omega)] at h1
  have h2 : 2 * (i * startStep h) ≤ r := by
    calc 2 * (i * startStep h) = i * (2 * startStep h) := by ring
      _ ≤ r := h1
  exact ((dependsOnFirst_badSet H).shift (i * startStep h)).mono (by omega) ω ω' hω

theorem startCount_le (H : IsSetup ρ ε h r) :
    ((r / (2 * startStep h) + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (2 * Real.log (1 / ρ)) := by
  have hh := H.step_pos
  have hℓ := H.log_ge
  have hN := startStep_pos hh H.step_le
  have h1 : (1 : ℝ) ≤ startStep h := by exact_mod_cast hN
  have h2 : 1 / h < startStep h + 1 := Nat.lt_floor_add_one _
  have h3 : 1 ≤ 2 * (startStep h : ℝ) * h := by
    rw [div_lt_iff₀ hh] at h2
    nlinarith
  have h4 : ((r / (2 * startStep h) : ℕ) : ℝ) ≤ r * h := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have h5 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc (r : ℝ) = r * 1 := by ring
      _ ≤ r * (2 * (startStep h : ℝ) * h) := by gcongr
      _ = _ := by ring
  have h6 := H.time_le
  have h7 : ρ⁻¹ ^ 2 = Real.exp (2 * Real.log (1 / ρ)) := by
    rw [inv_eq_exp H.pos, ← Real.exp_nat_mul]
    norm_num
  rw [h7] at h6
  have h8 : 1 ≤ Real.exp (2 * Real.log (1 / ρ)) := Real.one_le_exp (by linarith)
  push_cast
  linarith

theorem freeWalk_startSet_le [Fact (0 < h)] (H : IsSetup ρ ε h r) :
    freeWalk h (startSet ρ ε h r) ≤
      ENNReal.ofReal ((4 * Real.exp (-(20 * Real.log (1 / ρ)))) ^ 2) := by
  calc freeWalk h (startSet ρ ε h r)
      ≤ ∑ i ∈ Finset.range (r / (2 * startStep h) + 1),
          freeWalk h (shiftSteps (i * startStep h) ⁻¹' badSet ρ ε h) :=
        measure_biUnion_finset_le _ _
    _ = (r / (2 * startStep h) + 1 : ℕ) * freeWalk h (badSet ρ ε h) := by
        simp_rw [freeWalk_preimage_shift _ (measurableSet_badSet ρ ε h)]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (2 * Real.exp (2 * Real.log (1 / ρ))) *
          ENNReal.ofReal (5 * Real.exp (-(42 * Real.log (1 / ρ)))) := by
        gcongr
        · rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (startCount_le H)
        · exact freeWalk_badSet_le H
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 2 * Real.exp (2 * Real.log (1 / ρ)) *
            (5 * Real.exp (-(42 * Real.log (1 / ρ)))) =
              10 * Real.exp (-(20 * Real.log (1 / ρ))) ^ 2 := by
          rw [← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add]
          congr 1
          · norm_num
          · congr 1; push_cast; ring
        rw [h1, mul_pow]
        have h2 : 0 ≤ Real.exp (-(20 * Real.log (1 / ρ))) ^ 2 := by positivity
        linarith

/-! ### Irregular arms with a fixed end -/

theorem isForwardBad_indicator_le {j : ℕ} (H : IsSetup ρ ε h (j + 1)) (a x : Plane)
    (ω : ℕ → Plane) :
    {l : Fin (j + 1 + 1) → Plane | IsForwardBad ρ ε (1 / 20) 1280 h l}.indicator
      (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)
        (withEnd (fun k : Fin (j + 1) => a + walkPos ω k) x) ≤
          (startSet ρ ε h (j + 1)).indicator 1 ω := by
  refine indicator_one_le fun hl => ?_
  obtain ⟨i, hi, hω⟩ := exists_start_of_isForwardBad H a x ω hl
  have h1 : ω ∈ startSet ρ ε h (j + 1) := by
    simp only [startSet, mem_iUnion, exists_prop]
    exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hω⟩
  rw [indicator_of_mem h1, Pi.one_apply]

theorem armIntegral_irregular_le [hh : Fact (0 < h)] {j : ℕ} (H : IsSetup ρ ε h (j + 1))
    (a z : Plane) :
    armIntegral h a z ({w : Fin (j + 1) → Plane |
      ¬IsRegularArm ρ ε (1 / 20) 1280 h (withEnd w z)}.indicator 1) ≤
        ENNReal.ofReal (ρ ^ 8 * heat (2 * ((j + 1) * h)) (z - a)) := by
  have hpos := hh.out
  have hℓ := H.log_ge
  have hg : 0 ≤ guardRadius ρ := by unfold guardRadius; positivity
  set B : Set (Fin (j + 1 + 1) → Plane) := {l | IsForwardBad ρ ε (1 / 20) 1280 h l} with hB
  have hF : Measurable (B.indicator (1 : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_isForwardBad _ _ _ _ _ _)
  have hrev : Measurable fun (l : Fin (j + 2) → Plane) (k : Fin (j + 2)) => l k.rev :=
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  set θ := 4 * Real.exp (-(20 * Real.log (1 / ρ))) with hθ
  have hAm := measurableSet_startSet ρ ε h (j + 1)
  have hAd := dependsOnFirst_startSet H
  have hAP := freeWalk_startSet_le H
  have b1 := armIntegral_le_of_first (h := h) (j := j) (p := 3 * (j + 1) / 4) (by omega)
    (θ := θ) (by positivity) hAm hAd hAP a z (f := fun w => B.indicator 1 (withEnd w z))
    (by fun_prop) fun ω => isForwardBad_indicator_le H a z ω
  have b2 := armIntegral_le_of_last (h := h) (j := j) (p := 3 * (j + 1) / 4) (by omega)
    (θ := θ) (by positivity) hAm hAd hAP a z (F := fun l => B.indicator 1 fun k => l k.rev)
    (hF.comp hrev) fun ω => by
      simp only [Fin.rev_rev]
      exact isForwardBad_indicator_le H z a ω
  refine (armIntegral_le_add a z (f := fun w => B.indicator 1 (withEnd w z))
    (g := fun w => B.indicator 1 fun k => withEnd w z k.rev)
    (by fun_prop) fun w => ?_).trans ((add_le_add b1 b2).trans ?_)
  · refine indicator_one_le fun hw => ?_
    rcases isForwardBad_or_rev hg hw with h1 | h1
    · rw [indicator_of_mem (show withEnd w z ∈ B from h1)]; exact le_self_add
    · rw [indicator_of_mem (show (fun k => withEnd w z k.rev) ∈ B from h1)]; exact le_add_self
  · have hH := Unfold.heat_nonneg (t := 2 * ((j + 1) * h)) (by positivity) (z - a)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : ρ ^ 8 = Real.exp (-(8 * Real.log (1 / ρ))) := by
      rw [← Real.rpow_natCast, rpow_eq_exp H.pos]
      congr 1
      push_cast
      ring
    have h3 : 32 * Real.exp (-(20 * Real.log (1 / ρ))) ≤ ρ ^ 8 := by
      have h4 : (32 : ℝ) ≤ Real.exp (12 * Real.log (1 / ρ)) := by
        linarith [Real.add_one_le_exp (12 * Real.log (1 / ρ))]
      calc 32 * Real.exp (-(20 * Real.log (1 / ρ)))
          ≤ Real.exp (12 * Real.log (1 / ρ)) * Real.exp (-(20 * Real.log (1 / ρ))) := by gcongr
        _ = ρ ^ 8 := by rw [h2, ← Real.exp_add]; congr 1; ring
    calc 4 * θ * heat (2 * ((j + 1) * h)) (z - a) + 4 * θ * heat (2 * ((j + 1) * h)) (z - a)
        = 32 * Real.exp (-(20 * Real.log (1 / ρ))) * heat (2 * ((j + 1) * h)) (z - a) := by
          rw [hθ]; ring
      _ ≤ _ := by gcongr

/-! ### The choice of the density -/

theorem exists_small_density {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 8) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → ∀ (h : ℝ) (r : ℕ), 0 < h → h ≤ 1 →
      ρ⁻¹ ≤ r * h → r * h ≤ ρ⁻¹ ^ 2 → IsSetup ρ ε h r := by
  have hev := ((isLittleO_pow_exp_pos_mul_atTop (k := 5) hε).def
    (c := 1 / 268800) (by norm_num)).and (eventually_ge_atTop (200 : ℝ))
  obtain ⟨ℓ₀, hℓ₀⟩ := eventually_atTop.1 hev
  have h200 := (hℓ₀ ℓ₀ le_rfl).2
  refine ⟨Real.exp (-ℓ₀), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), ?_⟩
  intro ρ hρ hρ1 h r hh hh1 hr1 hr2
  have hlog : ℓ₀ ≤ Real.log (1 / ρ) := by
    have h1 : Real.log ρ < -ℓ₀ := (Real.log_lt_iff_lt_exp hρ).2 hρ1
    rw [one_div, Real.log_inv]
    linarith
  obtain ⟨h2, h3⟩ := hℓ₀ _ hlog
  have hinv := inv_eq_exp hρ
  have hwin := rpow_eq_exp hρ (-1 + ε)
  have hρe : ρ * ρ ^ (-1 + ε) = Real.exp (-(ε * Real.log (1 / ρ))) := by
    have h4 : ρ * ρ ^ (-1 + ε) = ρ ^ ε := by
      rw [← Real.rpow_one_add' hρ.le (by linarith)]
      congr 1
      ring
    rw [h4, rpow_eq_exp hρ]
    congr 1
    ring
  have hguard : (guardRadius ρ / 20) ^ 2 / (16 * ρ ^ (-1 + ε)) =
      1 / (6400 * (ρ * ρ ^ (-1 + ε)) * Real.log (1 / ρ) ^ 4) := by
    unfold guardRadius
    have h5 : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
    have h6 : 0 < Real.log (1 / ρ) := by linarith
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hρ.le]
    field_simp
    norm_num
  set ℓ := Real.log (1 / ρ) with hℓ
  have hℓ0 : 0 < ℓ := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  have h7 : 268800 * ℓ ^ 5 ≤ Real.exp (ε * ℓ) := by linarith
  refine ⟨hρ, hh, hh1, h3, ?_, ?_, hr1, hr2, ?_⟩
  · rw [hwin]
    refine Real.one_le_exp ?_
    have : 0 ≤ (1 - ε) * ℓ := mul_nonneg (by linarith) hℓ0.le
    linarith
  · rw [hwin, hinv]
    have h8 : (8 : ℝ) ≤ Real.exp (ε * ℓ) := by
      have : (1 : ℝ) ≤ ℓ ^ 5 := one_le_pow₀ (by linarith)
      linarith
    calc 8 * Real.exp (-(-1 + ε) * ℓ) ≤ Real.exp (ε * ℓ) * Real.exp (-(-1 + ε) * ℓ) := by gcongr
      _ = Real.exp ℓ := by rw [← Real.exp_add]; congr 1; ring
  · rw [hguard, hρe, Real.exp_neg, le_div_iff₀ (by positivity)]
    have h9 := Real.exp_pos (ε * ℓ)
    calc 42 * ℓ * (6400 * (Real.exp (ε * ℓ))⁻¹ * ℓ ^ 4)
        = 268800 * ℓ ^ 5 * (Real.exp (ε * ℓ))⁻¹ := by ring
      _ ≤ Real.exp (ε * ℓ) * (Real.exp (ε * ℓ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h9.ne'

theorem isRareTest_irregular {L : ℝ} (H : IsSetup ρ ε h r) :
    IsRareTest L h (8 * Real.log (1 / ρ))
      {l : Fin (r + 1) → Plane | ¬IsRegularArm ρ ε (1 / 20) 1280 h l} := by
  haveI : Fact (0 < h) := ⟨H.step_pos⟩
  have hr : r ≠ 0 := by
    rintro rfl
    have h1 := H.time_ge
    have h2 := inv_pos.2 H.pos
    simp only [Nat.cast_zero, zero_mul] at h1
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  refine isRareTest_of_armIntegral (measurableSet_isRegularArm _ _ _ _ _ _).compl
    (fun w u => not_congr (isRegularArm_add _ _ _ _ _ w (period L u))) fun a z => ?_
  have h1 := armIntegral_irregular_le H a z
  have h2 : Real.exp (-(8 * Real.log (1 / ρ))) = ρ ^ 8 := by
    rw [← Real.rpow_natCast, rpow_eq_exp H.pos]
    congr 1
    push_cast
    ring
  rw [h2]
  exact h1

end BoseGas2D.Gas.FreePaths
