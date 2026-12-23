-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FreePathsWalk

/-!
# The maximal displacement of a free walk

Lévy's maximal inequality by reflection, a Gaussian tail and an exponential moment for the maximal
displacement, and the exponential moment for a sequence of independent blocks of steps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FreePaths

open Sausage (walkLaw heatLaw walkPos shiftSteps spliceSteps)

variable {h : ℝ} [hh : Fact (0 < h)]

theorem indicator_one_le {α : Type*} {A : Set α} {c : ℝ≥0∞} {ω : α} (hc : ω ∈ A → 1 ≤ c) :
    A.indicator 1 ω ≤ c := by
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]; exact hc hω
  · rw [indicator_of_notMem hω]; exact zero_le

/-! ### The maximal displacement -/

/-- The largest distance from the start during the first `n` steps. -/
def maxDisp (n : ℕ) (ω : ℕ → Plane) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k => ‖walkPos ω k‖

theorem norm_walkPos_le_maxDisp {k n : ℕ} (hk : k ≤ n) (ω : ℕ → Plane) :
    ‖walkPos ω k‖ ≤ maxDisp n ω :=
  Finset.le_sup' (fun k => ‖walkPos ω k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

theorem maxDisp_le_iff {n : ℕ} {ω : ℕ → Plane} {x : ℝ} :
    maxDisp n ω ≤ x ↔ ∀ k ≤ n, ‖walkPos ω k‖ ≤ x := by
  unfold maxDisp
  rw [Finset.sup'_le_iff]
  simp [Nat.lt_succ_iff]

theorem le_maxDisp_iff {n : ℕ} {ω : ℕ → Plane} {x : ℝ} :
    x ≤ maxDisp n ω ↔ ∃ k ≤ n, x ≤ ‖walkPos ω k‖ := by
  unfold maxDisp
  rw [Finset.le_sup'_iff]
  simp [Nat.lt_succ_iff]

theorem maxDisp_nonneg (n : ℕ) (ω : ℕ → Plane) : 0 ≤ maxDisp n ω :=
  (norm_nonneg _).trans (norm_walkPos_le_maxDisp (Nat.zero_le n) ω)

theorem maxDisp_mono {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → Plane) : maxDisp m ω ≤ maxDisp n ω :=
  maxDisp_le_iff.2 fun _ hk => norm_walkPos_le_maxDisp (hk.trans hmn) ω

theorem walkPos_congr {k : ℕ} {ω ω' : ℕ → Plane} (hω : ∀ i < k, ω i = ω' i) :
    walkPos ω k = walkPos ω' k :=
  Finset.sum_congr rfl fun i hi => hω i (Finset.mem_range.1 hi)

theorem maxDisp_congr {n : ℕ} {ω ω' : ℕ → Plane} (hω : ∀ i < n, ω i = ω' i) :
    maxDisp n ω = maxDisp n ω' := by
  refine le_antisymm (maxDisp_le_iff.2 fun k hk => ?_) (maxDisp_le_iff.2 fun k hk => ?_)
  · rw [walkPos_congr fun i hi => hω i (hi.trans_le hk)]
    exact norm_walkPos_le_maxDisp hk ω'
  · rw [← walkPos_congr fun i hi => hω i (hi.trans_le hk)]
    exact norm_walkPos_le_maxDisp hk ω

@[fun_prop]
theorem measurable_maxDisp (n : ℕ) : Measurable (maxDisp n) := by
  have h1 : maxDisp n = (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ω => ‖walkPos ω k‖ := by
    funext ω
    simp [maxDisp, Finset.sup'_apply]
  rw [h1]
  exact Finset.measurable_sup' _ fun k _ => (measurable_walkPos k).norm

/-- The displacement up to a later time is at most the sum of the displacements of the two parts. -/
theorem maxDisp_add_le (m n : ℕ) (ω : ℕ → Plane) :
    maxDisp (m + n) ω ≤ maxDisp m ω + maxDisp n (shiftSteps m ω) := by
  refine maxDisp_le_iff.2 fun k hk => ?_
  rcases le_or_gt k m with hkm | hkm
  · exact (norm_walkPos_le_maxDisp hkm ω).trans
      (le_add_of_nonneg_right (maxDisp_nonneg _ _))
  · obtain ⟨i, rfl⟩ : ∃ i, k = m + i := ⟨k - m, by omega⟩
    rw [Sausage.walkPos_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_walkPos_le_maxDisp le_rfl ω)
      (norm_walkPos_le_maxDisp (by omega) _))

/-! ### The law of one position -/

theorem lintegral_comp_walkPos (n : ℕ) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (walkPos ω (n + 1)) ∂freeWalk h =
      ∫⁻ v, ENNReal.ofReal (heat ((n + 1 : ℕ) * h) v) * g v := by
  have h1 := lintegral_map (μ := walkLaw (heatLaw h)) hg (measurable_walkPos (n + 1))
  unfold freeWalk
  rw [← h1, Sausage.map_walkPos_heat (heatLaw h) rfl hh.out n, lintegral_heatLaw hg]

/-- The law of a position is symmetric. -/
theorem lintegral_comp_neg_walkPos (n : ℕ) {g : Plane → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (-walkPos ω n) ∂freeWalk h = ∫⁻ ω, g (walkPos ω n) ∂freeWalk h := by
  cases n with
  | zero => simp [walkPos]
  | succ n =>
    rw [lintegral_comp_walkPos n hg, lintegral_comp_walkPos n (g := fun v => g (-v)) (by fun_prop),
      ← lintegral_neg_eq_self]
    simp [Unfold.heat_neg]

theorem lintegral_exp_walkPos_le {n : ℕ} {t : ℝ} (ht : 0 < t) (hn : n * h ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖walkPos ω n‖ ^ 2 / (8 * t))) ∂freeWalk h ≤ 2 := by
  have hpos := hh.out
  cases n with
  | zero => simp [walkPos]
  | succ n =>
    have hs : 0 < ((n + 1 : ℕ) : ℝ) * h := by positivity
    rw [lintegral_comp_walkPos n (g := fun v => ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / (8 * t))))
      (by fun_prop)]
    set s := ((n + 1 : ℕ) : ℝ) * h
    calc ∫⁻ v, ENNReal.ofReal (heat s v) * ENNReal.ofReal (Real.exp (‖v‖ ^ 2 / (8 * t)))
        ≤ ∫⁻ v, 2 * ENNReal.ofReal (heat (2 * s) v) := by
          refine lintegral_mono fun v => ?_
          have h0 : 2 * ENNReal.ofReal (heat (2 * s) v) = ENNReal.ofReal (2 * heat (2 * s) v) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          rw [← ENNReal.ofReal_mul (Unfold.heat_nonneg hs v), h0]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : heat s v * Real.exp (‖v‖ ^ 2 / (8 * s)) = 2 * heat (2 * s) v := by
            have hpi := Real.pi_pos
            unfold heat
            rw [mul_assoc, ← Real.exp_add]
            have h2 : -‖v‖ ^ 2 / (4 * s) + ‖v‖ ^ 2 / (8 * s) = -‖v‖ ^ 2 / (4 * (2 * s)) := by
              field_simp; ring
            rw [h2]
            field_simp
          rw [← h1]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Unfold.heat_nonneg hs v)
          gcongr
      _ = 2 := by
          rw [lintegral_const_mul _ (by fun_prop), Unfold.lintegral_heat (by positivity), mul_one]

/-! ### Lévy's inequality -/

open Classical in
/-- The indicator of `x ≤ y` with values in `[0,∞]`. -/
def oneLe (x y : ℝ) : ℝ≥0∞ := if x ≤ y then 1 else 0

theorem measurable_oneLe (x : ℝ) : Measurable (oneLe x) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem oneLe_le_one (x y : ℝ) : oneLe x y ≤ 1 := by unfold oneLe; split_ifs <;> simp

theorem oneLe_of_le {x y : ℝ} (hxy : x ≤ y) : oneLe x y = 1 := by unfold oneLe; simp [hxy]

/-- From a point outside of the ball the walk is outside again with probability at least `1/2`. -/
theorem one_le_two_mul_oneLe {x : ℝ} {y : Plane} (hy : x ≤ ‖y‖) (n : ℕ) :
    1 ≤ 2 * ∫⁻ ω, oneLe x ‖y + walkPos ω n‖ ∂freeWalk h := by
  have hm : Measurable fun v : Plane => oneLe x ‖y + v‖ :=
    (measurable_oneLe x).comp (by fun_prop)
  have hw := measurable_walkPos n
  have h1 := lintegral_comp_neg_walkPos (h := h) n hm
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂freeWalk h := by simp
    _ ≤ ∫⁻ ω, (oneLe x ‖y + walkPos ω n‖ + oneLe x ‖y + -walkPos ω n‖) ∂freeWalk h := by
        refine lintegral_mono fun ω => ?_
        by_cases h2 : x ≤ ‖y + walkPos ω n‖
        · simp [oneLe_of_le h2]
        · have h3 : x ≤ ‖y + -walkPos ω n‖ := by
            push Not at h2
            have h4 := norm_add_le (y + walkPos ω n) (y + -walkPos ω n)
            have h5 : y + walkPos ω n + (y + -walkPos ω n) = (2 : ℝ) • y := by
              rw [two_smul]; abel
            rw [h5, norm_smul, Real.norm_of_nonneg (by norm_num)] at h4
            linarith
          simp [oneLe_of_le h3]
    _ = _ := by rw [lintegral_add_left (f := fun ω => oneLe x ‖y + walkPos ω n‖) (hm.comp hw), h1, two_mul]

/-- **Lévy's inequality** for the walk from any point `y`. -/
theorem levy (x : ℝ) : ∀ (n : ℕ) (y : Plane),
    ∫⁻ ω, (⨆ k ∈ Finset.range (n + 1), oneLe x ‖y + walkPos ω k‖) ∂freeWalk h ≤
      2 * ∫⁻ ω, oneLe x ‖y + walkPos ω n‖ ∂freeWalk h := by
  have hm : ∀ (n : ℕ) (y : Plane), Measurable fun ω : ℕ → Plane =>
      (⨆ k ∈ Finset.range (n + 1), oneLe x ‖y + walkPos ω k‖) := fun n y =>
    Measurable.iSup fun k => Measurable.iSup fun _ => (measurable_oneLe x).comp
      ((measurable_const.add (measurable_walkPos k)).norm)
  intro n
  induction n with
  | zero =>
    intro y
    have h1 : ∀ ω : ℕ → Plane, (⨆ k ∈ Finset.range (0 + 1), oneLe x ‖y + walkPos ω k‖) =
        oneLe x ‖y + walkPos ω 0‖ := by intro ω; simp
    simp_rw [h1]
    exact le_mul_of_one_le_left' (by norm_num)
  | succ n ih =>
    intro y
    by_cases hy : x ≤ ‖y‖
    · refine le_trans ?_ (one_le_two_mul_oneLe hy (n + 1))
      calc _ ≤ ∫⁻ _, 1 ∂freeWalk h :=
            lintegral_mono fun ω => iSup₂_le fun k _ => oneLe_le_one _ _
        _ = 1 := by simp
    · have hR : Measurable fun ω : ℕ → Plane => oneLe x ‖y + walkPos ω (n + 1)‖ :=
        (measurable_oneLe x).comp ((measurable_const.add (measurable_walkPos _)).norm)
      rw [lintegral_consSteps (hm (n + 1) y), lintegral_consSteps hR, ← lintegral_const_mul']
      · refine lintegral_mono fun u => ?_
        rw [mul_left_comm]
        gcongr
        refine le_trans (lintegral_mono fun ω => ?_) ((ih (y + u)).trans (le_of_eq ?_))
        · refine iSup₂_le fun k hk => ?_
          cases k with
          | zero => simp [walkPos, oneLe, hy]
          | succ k =>
            rw [walkPos_consSteps, ← add_assoc]
            refine le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
              oneLe x ‖y + u + walkPos ω k‖) k ?_
            rw [Finset.mem_range] at hk ⊢
            omega
        · simp_rw [walkPos_consSteps, ← add_assoc]
      · norm_num

/-- The Gaussian tail of the maximal displacement. -/
theorem freeWalk_le_maxDisp {n : ℕ} {t x : ℝ} (ht : 0 < t) (hn : n * h ≤ t) (hx : 0 ≤ x) :
    freeWalk h {ω | x ≤ maxDisp n ω} ≤ ENNReal.ofReal (4 * Real.exp (-(x ^ 2 / (8 * t)))) := by
  have hm : MeasurableSet {ω : ℕ → Plane | x ≤ maxDisp n ω} :=
    measurableSet_le measurable_const (measurable_maxDisp n)
  have hw := measurable_walkPos n
  calc freeWalk h {ω | x ≤ maxDisp n ω}
      = ∫⁻ ω, {ω | x ≤ maxDisp n ω}.indicator 1 ω ∂freeWalk h := (lintegral_indicator_one hm).symm
    _ ≤ ∫⁻ ω, (⨆ k ∈ Finset.range (n + 1), oneLe x ‖(0 : Plane) + walkPos ω k‖) ∂freeWalk h := by
        refine lintegral_mono fun ω => indicator_one_le fun hω => ?_
        obtain ⟨k, hk, hxk⟩ := le_maxDisp_iff.1 hω
        refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ Finset.range (n + 1)) =>
          oneLe x ‖(0 : Plane) + walkPos ω k‖) k (Finset.mem_range.2 (by omega)))
        rw [zero_add, oneLe_of_le hxk]
    _ ≤ 2 * ∫⁻ ω, oneLe x ‖(0 : Plane) + walkPos ω n‖ ∂freeWalk h := levy x n 0
    _ ≤ 2 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(x ^ 2 / (8 * t)))) *
          ENNReal.ofReal (Real.exp (‖walkPos ω n‖ ^ 2 / (8 * t))) ∂freeWalk h := by
        gcongr with ω
        rw [zero_add]
        by_cases h1 : x ≤ ‖walkPos ω n‖
        · rw [oneLe_of_le h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            ENNReal.one_le_ofReal, Real.one_le_exp_iff]
          have : x ^ 2 / (8 * t) ≤ ‖walkPos ω n‖ ^ 2 / (8 * t) := by gcongr
          linarith
        · simp [oneLe, h1]
    _ ≤ 2 * (ENNReal.ofReal (Real.exp (-(x ^ 2 / (8 * t)))) * 2) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact lintegral_exp_walkPos_le ht hn
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 2 * 2 by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num]
        ring

/-- **The exponential moment of the maximal displacement.** -/
theorem lintegral_exp_maxDisp_le {n : ℕ} {t : ℝ} (ht : 0 < t) (hn : n * h ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (maxDisp n ω ^ 2 / (16 * t))) ∂freeWalk h ≤
      ENNReal.ofReal (Real.exp 3) := by
  have he := Real.exp_one_gt_d9
  have hsum : ∀ ω : ℕ → Plane, ENNReal.ofReal (Real.exp (maxDisp n ω ^ 2 / (16 * t))) ≤
      ∑' m : ℕ, ENNReal.ofReal (Real.exp (m + 1)) *
        {ω | 4 * √(t * m) ≤ maxDisp n ω}.indicator 1 ω := by
    intro ω
    set W := maxDisp n ω ^ 2 / (16 * t) with hW
    have hW0 : 0 ≤ W := by positivity
    refine le_trans ?_ (ENNReal.le_tsum ⌊W⌋₊)
    have hmem : ω ∈ {ω | 4 * √(t * ⌊W⌋₊) ≤ maxDisp n ω} := by
      have h1 : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le hW0
      have h2 : t * ⌊W⌋₊ ≤ (maxDisp n ω / 4) ^ 2 := by
        calc t * ⌊W⌋₊ ≤ t * W := by gcongr
          _ = _ := by rw [hW]; field_simp; norm_num
      have h3 := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by have := maxDisp_nonneg n ω; positivity)] at h3
      change 4 * √(t * ⌊W⌋₊) ≤ maxDisp n ω
      linarith
    rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Nat.lt_floor_add_one W).le)
  have hms : ∀ m : ℕ, MeasurableSet {ω : ℕ → Plane | 4 * √(t * m) ≤ maxDisp n ω} := fun m =>
    measurableSet_le measurable_const (measurable_maxDisp n)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (maxDisp n ω ^ 2 / (16 * t))) ∂freeWalk h
      ≤ ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (Real.exp (m + 1)) *
          {ω | 4 * √(t * m) ≤ maxDisp n ω}.indicator 1 ω ∂freeWalk h := lintegral_mono hsum
    _ = ∑' m : ℕ, ENNReal.ofReal (Real.exp (m + 1)) *
          freeWalk h {ω | 4 * √(t * m) ≤ maxDisp n ω} := by
        rw [lintegral_tsum fun m => ((measurable_one.indicator (hms m)).const_mul _).aemeasurable]
        refine tsum_congr fun m => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hms m)), lintegral_indicator_one (hms m)]
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (4 * Real.exp 1 * Real.exp (-1) ^ m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        refine (mul_le_mul_right (freeWalk_le_maxDisp ht hn (by positivity)) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        have h1 : (4 : ℝ) ^ 2 * (t * m) / (8 * t) = 2 * m := by field_simp; ring
        rw [h1, mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ = ENNReal.ofReal (4 * Real.exp 1 * (1 - Real.exp (-1))⁻¹) := by
        have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
          ((summable_geometric_of_lt_one (Real.exp_pos _).le h1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one (Real.exp_pos _).le h1]
    _ ≤ ENNReal.ofReal (Real.exp 3) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3, Real.exp_neg]
        set e := Real.exp 1
        have h4 : (1 - e⁻¹)⁻¹ = e / (e - 1) := by
          have : e - 1 ≠ 0 := by linarith
          field_simp
        rw [h4, mul_div_assoc', div_le_iff₀ (by linarith)]
        have h5 : 0 ≤ e * e * (e * (e - 1) - 4) := by
          have : 4 ≤ e * (e - 1) := by nlinarith
          have : 0 ≤ e * (e - 1) - 4 := by linarith
          positivity
        nlinarith

/-! ### Independent blocks -/

/-- The sum of the squares of the normalized displacements in the blocks `[m i, m (i+1)]`. -/
def blockSum (m : ℕ → ℕ) (n : ℕ) (ω : ℕ → Plane) : ℝ :=
  ∑ i ∈ Finset.range n, maxDisp (m (i + 1) - m i) (shiftSteps (m i) ω) ^ 2 / 2 ^ i

theorem measurable_blockSum (m : ℕ → ℕ) (n : ℕ) : Measurable (blockSum m n) := by
  unfold blockSum
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (((measurable_maxDisp _).comp (Sausage.measurable_shiftSteps _)).pow_const 2).div_const _

theorem blockSum_congr {m : ℕ → ℕ} (hm : Monotone m) {n : ℕ} {ω ω' : ℕ → Plane}
    (hω : ∀ i < m n, ω i = ω' i) : blockSum m n ω = blockSum m n ω' := by
  unfold blockSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : m (i + 1) ≤ m n := hm (Finset.mem_range.1 hi)
  rw [maxDisp_congr (ω := shiftSteps (m i) ω) (ω' := shiftSteps (m i) ω')
    fun k hk => hω (m i + k) (by omega)]

/-- **The exponential moment for independent blocks.** -/
theorem lintegral_exp_blockSum_le {m : ℕ → ℕ} (hm : Monotone m)
    (ht : ∀ i, ((m (i + 1) - m i : ℕ) : ℝ) * h ≤ 2 ^ i) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (blockSum m n ω / 16)) ∂freeWalk h ≤
      ENNReal.ofReal (Real.exp (3 * n)) := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    have hF : Measurable fun ω => ENNReal.ofReal (Real.exp (blockSum m n ω / 16)) := by
      have := measurable_blockSum m n
      fun_prop
    have hG : Measurable fun ω : ℕ → Plane =>
        ENNReal.ofReal (Real.exp (maxDisp (m (n + 1) - m n) ω ^ 2 / (16 * 2 ^ n))) := by fun_prop
    have h1 : ∀ ω, ENNReal.ofReal (Real.exp (blockSum m (n + 1) ω / 16)) =
        ENNReal.ofReal (Real.exp (blockSum m n ω / 16)) * ENNReal.ofReal (Real.exp
          (maxDisp (m (n + 1) - m n) (shiftSteps (m n) ω) ^ 2 / (16 * 2 ^ n))) := by
      intro ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, blockSum, Finset.sum_range_succ,
        add_div, div_div, mul_comm ((2 : ℝ) ^ n)]
      rfl
    simp_rw [h1]
    unfold freeWalk at ih ⊢
    rw [Sausage.lintegral_mul_shiftSteps (heatLaw h) (m n) hF hG fun p => ?_]
    · calc _ ≤ ENNReal.ofReal (Real.exp (3 * n)) * ENNReal.ofReal (Real.exp 3) := by
            gcongr
            exact lintegral_exp_maxDisp_le (h := h) (by positivity) (ht n)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            push_cast
            ring
    · rw [blockSum_congr hm fun i hi => ?_]
      simp [spliceSteps, hi]

/-- The tail of the sum over the blocks. -/
theorem freeWalk_le_blockSum {m : ℕ → ℕ} (hm : Monotone m)
    (ht : ∀ i, ((m (i + 1) - m i : ℕ) : ℝ) * h ≤ 2 ^ i) (n : ℕ) (y : ℝ) :
    freeWalk h {ω | y ≤ blockSum m n ω} ≤ ENNReal.ofReal (Real.exp (3 * n - y / 16)) := by
  have hb := measurable_blockSum m n
  have hms : MeasurableSet {ω : ℕ → Plane | y ≤ blockSum m n ω} :=
    measurableSet_le measurable_const hb
  calc freeWalk h {ω | y ≤ blockSum m n ω}
      = ∫⁻ ω, {ω | y ≤ blockSum m n ω}.indicator 1 ω ∂freeWalk h := (lintegral_indicator_one hms).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(y / 16))) *
          ENNReal.ofReal (Real.exp (blockSum m n ω / 16)) ∂freeWalk h := by
        refine lintegral_mono fun ω => indicator_one_le fun hω => ?_
        have h1 : y ≤ blockSum m n ω := hω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ENNReal.one_le_ofReal, Real.one_le_exp_iff]
        linarith
    _ ≤ ENNReal.ofReal (Real.exp (-(y / 16))) * ENNReal.ofReal (Real.exp (3 * n)) := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact lintegral_exp_blockSum_le hm ht n
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

/-- The displacements up to the times `m (i+1)`, normalized and summed, are bounded by the sum over
the blocks. -/
theorem sum_maxDisp_le_blockSum {m : ℕ → ℕ} (hm : Monotone m) (hm0 : m 0 = 0) (n : ℕ)
    (ω : ℕ → Plane) :
    ∑ i ∈ Finset.range n, maxDisp (m (i + 1)) ω ^ 2 / 2 ^ i ≤ 12 * blockSum m n ω := by
  have key : ∀ n, ∑ i ∈ Finset.range (n + 1), maxDisp (m (i + 1)) ω ^ 2 / 2 ^ i +
      3 * (maxDisp (m (n + 1)) ω ^ 2 / 2 ^ n) ≤ 12 * blockSum m (n + 1) ω := by
    intro n
    induction n with
    | zero =>
      have h1 : shiftSteps 0 ω = ω := by funext i; simp [shiftSteps]
      simp only [blockSum, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, div_one, hm0,
        Nat.sub_zero, h1]
      nlinarith [sq_nonneg (maxDisp (m 1) ω)]
    | succ n ih =>
      have h1 : maxDisp (m (n + 1 + 1)) ω ≤ maxDisp (m (n + 1)) ω +
          maxDisp (m (n + 1 + 1) - m (n + 1)) (shiftSteps (m (n + 1)) ω) := by
        have h2 := maxDisp_add_le (m (n + 1)) (m (n + 1 + 1) - m (n + 1)) ω
        rwa [Nat.add_sub_cancel' (hm (Nat.le_succ _))] at h2
      have h8 : blockSum m (n + 1 + 1) ω = blockSum m (n + 1) ω +
          maxDisp (m (n + 1 + 1) - m (n + 1)) (shiftSteps (m (n + 1)) ω) ^ 2 / 2 ^ (n + 1) := by
        unfold blockSum
        rw [Finset.sum_range_succ]
      rw [Finset.sum_range_succ, h8]
      set S := ∑ i ∈ Finset.range (n + 1), maxDisp (m (i + 1)) ω ^ 2 / 2 ^ i
      set T := maxDisp (m (n + 1)) ω
      set T' := maxDisp (m (n + 1 + 1)) ω with hT'
      set Z := maxDisp (m (n + 1 + 1) - m (n + 1)) (shiftSteps (m (n + 1)) ω)
      have hT0 : 0 ≤ T' := maxDisp_nonneg _ _
      have h3 : T' ^ 2 ≤ 3 / 2 * T ^ 2 + 3 * Z ^ 2 := by
        have h4 : T' ^ 2 ≤ (T + Z) ^ 2 := by gcongr
        nlinarith [sq_nonneg (T - 2 * Z)]
      have h5 : 4 * (T' ^ 2 / 2 ^ (n + 1)) ≤ 3 * (T ^ 2 / 2 ^ n) + 12 * (Z ^ 2 / 2 ^ (n + 1)) := by
        rw [pow_succ (2 : ℝ) n]
        have h6 : (0 : ℝ) < 2 ^ n := by positivity
        rw [← sub_nonneg]
        have h7 : 3 * (T ^ 2 / 2 ^ n) + 12 * (Z ^ 2 / (2 ^ n * 2)) - 4 * (T' ^ 2 / (2 ^ n * 2)) =
            2 * (3 / 2 * T ^ 2 + 3 * Z ^ 2 - T' ^ 2) / 2 ^ n := by field_simp; ring
        rw [h7]
        exact div_nonneg (by linarith) h6.le
      linarith
  cases n with
  | zero => simp [blockSum]
  | succ n =>
    have h1 := key n
    have h2 : 0 ≤ 3 * (maxDisp (m (n + 1)) ω ^ 2 / 2 ^ n) := by positivity
    linarith

end BoseGas2D.Gas.FreePaths
