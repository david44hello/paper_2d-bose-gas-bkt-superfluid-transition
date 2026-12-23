-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.DefectBoundArm
import BoseGas2D.Gas.DefectBoundSum
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.UnfoldChain

/-!
# The mean occupation near a random arm

The obstacle of an arm from `a` to `z` is itself a free arm from `a'` to `z'`. The mean of the
occupation is bounded by the sum of the Gaussian factors along the two segments, which stay at a
distance of at least half of the initial one during short times.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.DefectBound

/-! ### Two segments -/

/-- The distance of two points that move along segments, seen from the starting points. -/
theorem le_torusNorm_line {L s r θ : ℝ} (hθ : 0 ≤ θ) {a a' z z' : Plane} (hz : ‖z - a‖ ≤ 6 * s)
    (hz' : ‖z' - a'‖ ≤ 6 * s) (hr : r < torusNorm L (a - a')) :
    r - 12 * s * θ ≤ torusNorm L (a' + θ • (z' - a') - (a + θ • (z - a))) := by
  have h1 := torusNorm_add_le L (a' + θ • (z' - a') - (a + θ • (z - a)))
    (θ • (z - a) - θ • (z' - a'))
  have h2 : a' + θ • (z' - a') - (a + θ • (z - a)) + (θ • (z - a) - θ • (z' - a')) = -(a - a') := by
    abel
  rw [h2, torusNorm_neg] at h1
  have h3 : ‖θ • (z - a) - θ • (z' - a')‖ ≤ θ * (6 * s) + θ * (6 * s) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ]
    gcongr
  linarith

theorem linePoint_rev {j k : ℕ} (hk : k ≤ j + 1) (a z : Plane) :
    linePoint j a z (j + 1 - k) = linePoint j z a k := by
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((j + 1 - k : ℕ) : ℝ) / (j + 1) = 1 - (k : ℝ) / (j + 1) := by
    rw [Nat.cast_sub hk, sub_div]; push_cast; rw [div_self h1]
  unfold linePoint
  rw [h2]
  module

/-- During short times the two segments keep half of the distance. -/
theorem half_le_torusNorm_linePoint {L s r h : ℝ} {j k : ℕ} (hh : 0 < h) (hr0 : 0 < r) (hs : 0 < s)
    (hsr : 24 * s * r ≤ (j + 1) * h) {a a' z z' : Plane} (hz : ‖z - a‖ ≤ 6 * s)
    (hz' : ‖z' - a'‖ ≤ 6 * s) (hr : r < torusNorm L (a - a')) (hk : k * h ≤ r ^ 2) :
    r / 2 ≤ torusNorm L (linePoint j a' z' k - linePoint j a z k) := by
  have h1 := le_torusNorm_line (L := L) (θ := (k : ℝ) / (j + 1)) (by positivity) hz hz' hr
  refine le_trans ?_ h1
  have h2 : (k : ℝ) / (j + 1) = k * h / ((j + 1) * h) := by field_simp
  have h3 : 12 * s * ((k : ℝ) / (j + 1)) ≤ r / 2 := by
    rw [h2, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc 12 * s * (k * h) ≤ 12 * s * r ^ 2 := by gcongr
      _ = r / 2 * (24 * s * r) := by ring
      _ ≤ _ := by gcongr
  linarith

/-! ### One time -/

theorem withEnd_inner {j : ℕ} (w : Fin (j + 1) → Plane) (z : Plane) (i : Fin j) :
    withEnd w z i.succ.castSucc = w i.succ := by
  unfold withEnd
  exact Fin.snoc_castSucc (α := fun _ => Plane) z w i.succ

theorem measurable_withEnd {j : ℕ} (z : Plane) (k : Fin (j + 2)) :
    Measurable fun w : Fin (j + 1) → Plane => withEnd w z k := by
  have h1 : Measurable fun w : Fin (j + 1) → Plane => (Fin.snoc w z : Fin (j + 1 + 1) → Plane) :=
    Unfold.measurable_snoc measurable_const measurable_id
  exact (measurable_pi_apply k).comp h1

/-- The mean of one Gaussian factor of the occupation. -/
theorem armIntegral_exp_le {h τ C D : ℝ} (hh : 0 < h) (hC : 0 < C) (hCD : C ≤ D) (hD : 8 ≤ D)
    (L : ℝ) {j : ℕ} (a z p : Plane) (k : Fin (j + 2)) (hk1 : 1 ≤ (k : ℕ)) (hk2 : (k : ℕ) ≤ j)
    (hτ : k * h ≤ τ ∨ ((j : ℝ) + 1 - k) * h ≤ τ) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane =>
        ENNReal.ofReal (Real.exp (-torusNorm L (withEnd w z k - p) ^ 2 / (C * τ)))) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * ENNReal.ofReal (2 *
        Real.exp (-torusNorm L (linePoint j a z k - p) ^ 2 / (2 * D * τ))) := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin j, k = i.succ.castSucc :=
    ⟨⟨k - 1, by omega⟩, Fin.ext (by simp; omega)⟩
  have hij : (i : ℕ) < j := i.isLt
  have hij' : ((i : ℕ) : ℝ) < j := by exact_mod_cast hij
  have hval : ((i.succ.castSucc : Fin (j + 2)) : ℕ) = i + 1 := by simp
  rw [hval] at hτ
  push_cast at hτ
  simp_rw [withEnd_inner]
  have hs : 0 < ((i : ℕ) + 1 : ℝ) * h := by positivity
  have ht : 0 < ((j : ℝ) - (i : ℕ)) * h := mul_pos (by linarith) hh
  have hst : ((i : ℕ) + 1 : ℝ) * h + ((j : ℝ) - (i : ℕ)) * h = (j + 1) * h := by ring
  have hφ : Measurable fun y : Plane =>
      ENNReal.ofReal (Real.exp (-torusNorm L (y - p) ^ 2 / (C * τ))) := by
    have := measurable_torusNorm L
    fun_prop
  rw [armIntegral_apply hh a z hφ i]
  have hτ' : ((i : ℕ) + 1 : ℝ) * h * (((j : ℝ) - (i : ℕ)) * h) /
      (((i : ℕ) + 1 : ℝ) * h + ((j : ℝ) - (i : ℕ)) * h) ≤ τ := by
    rw [div_le_iff₀ (by positivity)]
    rcases hτ with hτ | hτ
    · have : 0 < τ := hs.trans_le hτ
      nlinarith
    · have h1 : ((j : ℝ) - (i : ℕ)) * h ≤ τ := by linarith
      have : 0 < τ := ht.trans_le h1
      nlinarith
  refine (lintegral_bridge_exp_le hs ht hτ' hC hCD hD L a z p).trans (le_of_eq ?_)
  have hline : (((i : ℕ) + 1 : ℝ) * h + ((j : ℝ) - (i : ℕ)) * h)⁻¹ •
      ((((j : ℝ) - (i : ℕ)) * h) • a + (((i : ℕ) + 1 : ℝ) * h) • z) =
        linePoint j a z (i.succ.castSucc : Fin (j + 2)) := by
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    have e1 : ((j + 1 : ℝ) * h)⁻¹ * (((j : ℝ) - (i : ℕ)) * h) = 1 - ((i : ℕ) + 1 : ℝ) / (j + 1) := by
      field_simp; ring
    have e2 : ((j + 1 : ℝ) * h)⁻¹ * (((i : ℕ) + 1 : ℝ) * h) = ((i : ℕ) + 1 : ℝ) / (j + 1) := by
      field_simp
    unfold linePoint
    rw [hst, hval, smul_add, smul_smul, smul_smul, e1, e2]
    push_cast
    module
  rw [hline, hst]

/-- The same with a condition on the time and a factor. -/
theorem armIntegral_term_le {h τ c C D : ℝ} (hh : 0 < h) (hC : 0 < C) (hCD : C ≤ D) (hD : 8 ≤ D)
    (L : ℝ) {j : ℕ} (a z p : Plane) (k : Fin (j + 2)) (P : Prop) [Decidable P]
    (hP : P → 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ j) (hc : 0 ≤ c)
    (hτ : k * h ≤ τ ∨ ((j : ℝ) + 1 - k) * h ≤ τ) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane => ENNReal.ofReal
        (if P then c * Real.exp (-torusNorm L (withEnd w z k - p) ^ 2 / (C * τ)) else 0)) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * ENNReal.ofReal (2 *
        if P then c * Real.exp (-torusNorm L (linePoint j a z k - p) ^ 2 / (2 * D * τ)) else 0) := by
  by_cases hp : P
  · simp only [if_pos hp]
    simp_rw [ENNReal.ofReal_mul hc]
    rw [armIntegral_const_mul a z ENNReal.ofReal_ne_top]
    have h1 := armIntegral_exp_le hh hC hCD hD L a z p k (hP hp).1 (hP hp).2 hτ
    refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
    rw [mul_left_comm, ← ENNReal.ofReal_mul hc]
    congr 2
    ring
  · simp only [if_neg hp]
    rw [ENNReal.ofReal_zero, armIntegral_const hh]
    simp

/-! ### The sum over the times -/

section Occupation

variable {ρ ε L h C D r s : ℝ} {j : ℕ}

/-- The sum counted from the start. -/
theorem sum_line_le (hρ : 0 < ρ) (hh : 0 < h) (hD : 0 < D) (hr0 : 0 < r) (hs : 0 < s)
    (hsr : 24 * s * r ≤ (j + 1) * h) (hrδ : r ^ 2 ≤ (j + 1) * h) {a a' z z' : Plane}
    (hz : ‖z - a‖ ≤ 6 * s) (hz' : ‖z' - a'‖ ≤ 6 * s) (hr : r < torusNorm L (a - a')) :
    ∑ k ∈ Finset.range (j + 2),
        (if ρ ^ (-1 + ε) ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h) then
          (k : ℝ)⁻¹ * Real.exp (-torusNorm L (linePoint j a' z' k - linePoint j a z k) ^ 2 /
            (2 * D * (k * h))) else 0) ≤
      8 * D + 1 + Real.log ((j + 1) * h / r ^ 2) := by
  have h1 := sum_exp_le (E := 2 * D) (r := r) (h := h) (by positivity) hr0 hh (j + 1)
    (by push_cast; exact hrδ) (fun k : ℕ => ρ ^ (-1 + ε) ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h))
    (fun k hk => by
      by_contra hcon
      have hk0 : k = 0 := by omega
      have h2 : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
      have h3 := hk.1
      rw [hk0] at h3
      simp only [Nat.cast_zero, zero_mul] at h3
      linarith)
    (fun k => torusNorm L (linePoint j a' z' k - linePoint j a z k))
    (fun k _ hk => half_le_torusNorm_linePoint hh hr0 hs hsr hz hz' hr hk)
  push_cast at h1
  linarith

/-- The sum counted from the end. -/
theorem sum_line_rev_le (hρ : 0 < ρ) (hh : 0 < h) (hD : 0 < D) (hr0 : 0 < r) (hs : 0 < s)
    (hsr : 24 * s * r ≤ (j + 1) * h) (hrδ : r ^ 2 ≤ (j + 1) * h) {a a' z z' : Plane}
    (hz : ‖z - a‖ ≤ 6 * s) (hz' : ‖z' - a'‖ ≤ 6 * s) (hr : r < torusNorm L (z - z')) :
    ∑ k ∈ Finset.range (j + 2),
        (if ρ ^ (-1 + ε) ≤ ((j : ℝ) + 1 - k) * h ∧ ((j : ℝ) + 1 - k) * h ≤ 3 / 4 * ((j + 1) * h) then
          ((j : ℝ) + 1 - k)⁻¹ *
            Real.exp (-torusNorm L (linePoint j a' z' k - linePoint j a z k) ^ 2 /
              (2 * D * (((j : ℝ) + 1 - k) * h))) else 0) ≤
      8 * D + 1 + Real.log ((j + 1) * h / r ^ 2) := by
  rw [norm_sub_rev] at hz hz'
  refine le_trans (le_of_eq ?_) (sum_line_le (ε := ε) hρ hh hD hr0 hs hsr hrδ hz hz' hr)
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ j + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h1 : j + 2 - 1 - k = j + 1 - k := by omega
  have h2 : (j : ℝ) + 1 - ((j + 1 - k : ℕ) : ℝ) = k := by
    rw [Nat.cast_sub hk']; push_cast; ring
  rw [h1, h2, linePoint_rev hk', linePoint_rev hk']

/-- The mean of the occupation. -/
theorem armIntegral_occupation_le (hρ : 0 < ρ) (hh : 0 < h) (hC : 0 < C) (hCD : C ≤ D) (hD : 8 ≤ D)
    (hr0 : 0 < r) (hs : 0 < s) (hsr : 24 * s * r ≤ (j + 1) * h) (hrδ : r ^ 2 ≤ (j + 1) * h)
    {a a' z z' : Plane} (hz : ‖z - a‖ ≤ 6 * s) (hz' : ‖z' - a'‖ ≤ 6 * s)
    (hra : r < torusNorm L (a - a')) (hrz : r < torusNorm L (z - z')) :
    armIntegral h a' z' (fun w : Fin (j + 1) → Plane =>
        ENNReal.ofReal (occupation ρ ε L h C a z (withEnd w z'))) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) *
        ENNReal.ofReal (4 * (8 * D + 1 + Real.log ((j + 1) * h / r ^ 2))) := by
  have hD0 : 0 < D := by linarith
  have hpow : 0 < ρ ^ (-1 + ε) := Real.rpow_pos_of_pos hρ _
  have hδ : 0 < ((j : ℝ) + 1) * h := by positivity
  have hkj : ∀ k : Fin (j + 2), (0 : ℝ) ≤ (j : ℝ) + 1 - k := fun k => by
    have h1 : (k : ℕ) ≤ j + 1 := Nat.lt_succ_iff.1 k.isLt
    have h2 : ((k : ℕ) : ℝ) ≤ j + 1 := by exact_mod_cast h1
    linarith
  -- the terms of the occupation and their bounds
  set F : Fin (j + 2) → (Fin (j + 1) → Plane) → ℝ := fun k w =>
    if ρ ^ (-1 + ε) ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h) then
      (k : ℝ)⁻¹ * Real.exp (-torusNorm L (withEnd w z' k - linePoint j a z k) ^ 2 /
        (C * (k * h))) else 0 with hF
  set G : Fin (j + 2) → (Fin (j + 1) → Plane) → ℝ := fun k w =>
    if ρ ^ (-1 + ε) ≤ ((j : ℝ) + 1 - k) * h ∧ ((j : ℝ) + 1 - k) * h ≤ 3 / 4 * ((j + 1) * h) then
      ((j : ℝ) + 1 - k)⁻¹ * Real.exp (-torusNorm L (withEnd w z' k - linePoint j a z k) ^ 2 /
        (C * (((j : ℝ) + 1 - k) * h))) else 0 with hG
  set F' : ℕ → ℝ := fun k =>
    if ρ ^ (-1 + ε) ≤ k * h ∧ k * h ≤ 3 / 4 * ((j + 1) * h) then
      (k : ℝ)⁻¹ * Real.exp (-torusNorm L (linePoint j a' z' k - linePoint j a z k) ^ 2 /
        (2 * D * (k * h))) else 0 with hF'
  set G' : ℕ → ℝ := fun k =>
    if ρ ^ (-1 + ε) ≤ ((j : ℝ) + 1 - k) * h ∧ ((j : ℝ) + 1 - k) * h ≤ 3 / 4 * ((j + 1) * h) then
      ((j : ℝ) + 1 - k)⁻¹ * Real.exp (-torusNorm L (linePoint j a' z' k - linePoint j a z k) ^ 2 /
        (2 * D * (((j : ℝ) + 1 - k) * h))) else 0 with hG'
  have hF0 : ∀ k w, 0 ≤ F k w := fun k w => by
    simp only [hF]; split_ifs <;> positivity
  have hG0 : ∀ k w, 0 ≤ G k w := fun k w => by
    have := hkj k
    simp only [hG]; split_ifs <;> positivity
  have hFG' : ∀ k : Fin (j + 2), 0 ≤ F' k ∧ 0 ≤ G' k := fun k => by
    have := hkj k
    constructor
    · simp only [hF']; split_ifs <;> positivity
    · simp only [hG']; split_ifs <;> positivity
  have hgauss : ∀ (k : Fin (j + 2)) (c : ℝ), Measurable fun w : Fin (j + 1) → Plane =>
      Real.exp (-torusNorm L (withEnd w z' k - linePoint j a z k) ^ 2 / c) := fun k c => by
    have h1 := (measurable_torusNorm L).comp ((measurable_withEnd z' k).sub_const (linePoint j a z k))
    exact Real.measurable_exp.comp ((h1.pow_const 2).neg.div_const c)
  have hFm : ∀ k, Measurable (F k) := fun k => by
    simp only [hF]; split_ifs
    · exact (hgauss k _).const_mul _
    · exact measurable_const
  have hGm : ∀ k, Measurable (G k) := fun k => by
    simp only [hG]; split_ifs
    · exact (hgauss k _).const_mul _
    · exact measurable_const
  have hocc : ∀ w : Fin (j + 1) → Plane,
      ENNReal.ofReal (occupation ρ ε L h C a z (withEnd w z')) =
        ∑ k : Fin (j + 2), (ENNReal.ofReal (F k w) + ENNReal.ofReal (G k w)) := by
    intro w
    have h1 : occupation ρ ε L h C a z (withEnd w z') = ∑ k : Fin (j + 2), (F k w + G k w) := rfl
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun k _ => add_nonneg (hF0 k w) (hG0 k w)]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_add (hF0 k w) (hG0 k w)
  have hFk : ∀ k, armIntegral h a' z' (fun w => ENNReal.ofReal (F k w)) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) * ENNReal.ofReal (2 * F' k) := by
    intro k
    refine armIntegral_term_le hh hC hCD hD L a' z' (linePoint j a z k) k _ (fun hk => ?_)
      (by positivity) (Or.inl le_rfl)
    constructor
    · by_contra hcon
      have hk0 : (k : ℕ) = 0 := by omega
      have h3 := hk.1
      rw [hk0] at h3
      simp only [Nat.cast_zero, zero_mul] at h3
      linarith
    · by_contra hcon
      have hk0 : (k : ℕ) = j + 1 := by have := k.isLt; omega
      have h3 := hk.2
      rw [hk0] at h3
      push_cast at h3
      linarith
  have hGk : ∀ k, armIntegral h a' z' (fun w => ENNReal.ofReal (G k w)) ≤
      ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) * ENNReal.ofReal (2 * G' k) := by
    intro k
    refine armIntegral_term_le hh hC hCD hD L a' z' (linePoint j a z k) k _ (fun hk => ?_)
      (inv_nonneg.2 (hkj k)) (Or.inr le_rfl)
    constructor
    · by_contra hcon
      have hk0 : (k : ℕ) = 0 := by omega
      have h3 := hk.2
      rw [hk0] at h3
      simp only [Nat.cast_zero, sub_zero] at h3
      linarith
    · by_contra hcon
      have hk0 : (k : ℕ) = j + 1 := by have := k.isLt; omega
      have h3 := hk.1
      rw [hk0] at h3
      push_cast at h3
      simp only [sub_self, zero_mul] at h3
      linarith
  have hsum : ∑ k : Fin (j + 2), (2 * F' k + 2 * G' k) ≤
      4 * (8 * D + 1 + Real.log ((j + 1) * h / r ^ 2)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 * F' k + 2 * G' k) (j + 2), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := sum_line_le (ε := ε) hρ hh hD0 hr0 hs hsr hrδ hz hz' hra
    have h2 := sum_line_rev_le (ε := ε) hρ hh hD0 hr0 hs hsr hrδ hz hz' hrz
    linarith
  have hFGm : ∀ k, Measurable fun w => ENNReal.ofReal (F k w) + ENNReal.ofReal (G k w) := fun k =>
    (hFm k).ennreal_ofReal.add (hGm k).ennreal_ofReal
  simp_rw [hocc]
  rw [armIntegral_sum a' z' Finset.univ hFGm]
  calc ∑ k, armIntegral h a' z' (fun w => ENNReal.ofReal (F k w) + ENNReal.ofReal (G k w))
      ≤ ∑ k : Fin (j + 2), ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) *
          ENNReal.ofReal (2 * F' k + 2 * G' k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [armIntegral_add a' z' _ (hGm k).ennreal_ofReal,
          ENNReal.ofReal_add (by linarith [(hFG' k).1]) (by linarith [(hFG' k).2]), mul_add]
        exact add_le_add (hFk k) (hGk k)
    _ = ENNReal.ofReal (heat ((j + 1) * h) (z' - a')) *
          ENNReal.ofReal (∑ k : Fin (j + 2), (2 * F' k + 2 * G' k)) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => by
          linarith [(hFG' k).1, (hFG' k).2]]
    _ ≤ _ := by gcongr

theorem measurable_occupation (a z z' : Plane) : Measurable fun w : Fin (j + 1) → Plane =>
    occupation ρ ε L h C a z (withEnd w z') := by
  unfold occupation
  have hgauss : ∀ (k : Fin (j + 2)) (c : ℝ), Measurable fun w : Fin (j + 1) → Plane =>
      Real.exp (-torusNorm L (withEnd w z' k - linePoint j a z k) ^ 2 / c) := fun k c => by
    have h1 := (measurable_torusNorm L).comp ((measurable_withEnd z' k).sub_const (linePoint j a z k))
    exact Real.measurable_exp.comp ((h1.pow_const 2).neg.div_const c)
  refine Finset.measurable_fun_sum _ fun k _ => Measurable.add ?_ ?_
  · split_ifs
    · exact (hgauss k _).const_mul _
    · exact measurable_const
  · split_ifs
    · exact (hgauss k _).const_mul _
    · exact measurable_const

theorem occupation_nonneg (hh : 0 < h) (hC : 0 < C) (a z : Plane) (l : Fin (j + 2) → Plane) :
    0 ≤ occupation ρ ε L h C a z l := by
  unfold occupation
  refine Finset.sum_nonneg fun k _ => ?_
  have h1 : (k : ℕ) ≤ j + 1 := Nat.lt_succ_iff.1 k.isLt
  have h2 : ((k : ℕ) : ℝ) ≤ j + 1 := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ (j : ℝ) + 1 - k := by linarith
  refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

end Occupation

end BoseGas2D.Gas.DefectBound
