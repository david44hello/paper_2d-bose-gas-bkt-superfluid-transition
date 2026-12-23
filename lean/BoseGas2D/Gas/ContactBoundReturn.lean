-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundTube
import BoseGas2D.Gas.InsertionPeriodic

/-!
# Returns to a regular obstacle

The time that an arm spends near the obstacle is a supersolution for the maximum principle. After a
contact
its expectation is at least a constant for every good scale of the obstacle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

variable {h : ℝ}

/-! ### The expected time near the obstacle -/

/-- The time `h` if the position `y` at the time `k h ∈ [t₀, t₁]` is near the obstacle `l`. -/
def nearTime (L h : ℝ) (l : ℕ → Plane) (t₀ t₁ : ℝ) (k : ℕ) (y : Plane) : ℝ≥0∞ :=
  if t₀ ≤ k * h ∧ k * h ≤ t₁ then ENNReal.ofReal h * (unitDisk L (l k)).indicator 1 y else 0

theorem measurable_nearTime (L h : ℝ) (l : ℕ → Plane) (t₀ t₁ : ℝ) (k : ℕ) :
    Measurable (nearTime L h l t₀ t₁ k) := by
  unfold nearTime
  split_ifs
  · exact (measurable_indicator_unitDisk L _).const_mul _
  · exact measurable_const

/-- The expected time near the obstacle for an arm of `n + 1` steps that starts at `x` at the time
`k h`. -/
def expectedTime (h : ℝ) (g : ℕ → Plane → ℝ≥0∞) (z : Plane) (n k : ℕ) (x : Plane) : ℝ≥0∞ :=
  armIntegral h x z fun w : Fin (n + 1) → Plane => ∑ i : Fin (n + 1), g (k + i) (w i)

/-- The mean of `g` at the position of an arm of `n + 1` steps after `i + 1` steps. -/
def bridgeMean (h : ℝ) (n i : ℕ) (x z : Plane) (g : Plane → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (heat ((i + 1) * h * ((n - i) * h) / ((n + 1) * h))
    (y - meanPoint n x z (i + 1))) * g y

theorem measurable_sum_positions {g : ℕ → Plane → ℝ≥0∞} (hg : ∀ k, Measurable (g k)) (n k : ℕ) :
    Measurable fun w : Fin (n + 1) → Plane => ∑ i : Fin (n + 1), g (k + i) (w i) :=
  Finset.measurable_fun_sum _ fun i _ => (hg _).comp (measurable_pi_apply i)

theorem expectedTime_eq (hh : 0 < h) {g : ℕ → Plane → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (z : Plane) (n k : ℕ) (x : Plane) :
    expectedTime h g z n k x = ENNReal.ofReal (heat ((n + 1) * h) (z - x)) *
      (g k x + ∑ i ∈ Finset.range n, bridgeMean h n i x z (g (k + (i + 1)))) := by
  unfold expectedTime
  rw [arm_sum h x z Finset.univ (f := fun (i : Fin (n + 1)) w => g (k + i) (w i))
    fun i => (hg _).comp (measurable_pi_apply i), Fin.sum_univ_succ, mul_add, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun i => ENNReal.ofReal (heat ((n + 1) * h) (z - x)) *
        bridgeMean h n i x z (g (k + (i + 1))))]
  congr 1
  · exact arm_start hh x z (hg k)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := arm_point hh z (hg (k + (i + 1))) i n (by omega) x
    refine Eq.trans ?_ (h1.trans (lintegral_bridge hh n i i.isLt x z (hg _)))
    rfl

theorem expectedTime_super {g : ℕ → Plane → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (z : Plane) (n k : ℕ) (x : Plane) :
    ∫⁻ y, ENNReal.ofReal (heat h (y - x)) * expectedTime h g z n (k + 1) y ≤
      expectedTime h g z (n + 1) k x := by
  unfold expectedTime
  rw [arm_succ h x z (measurable_sum_positions hg (n + 1) k)]
  refine lintegral_mono fun y => mul_le_mul_right ?_ _
  refine arm_mono h y z (measurable_sum_positions hg n (k + 1))
    ((measurable_sum_positions hg (n + 1) k).comp (measurable_consPoint x _)) fun w _ => ?_
  rw [Fin.sum_univ_succ (n := n + 1)
    (fun i => g (k + i) ((Fin.cons x w : Fin (n + 1 + 1) → Plane) i))]
  refine le_trans (le_of_eq ?_) le_add_self
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.cons_succ, Fin.val_succ, add_right_comm, add_assoc]

/-! ### The harmonic sum over one scale -/

theorem quarter_le_sum {N : ℝ} (hN : 2 ≤ N) :
    1 / 4 ≤ ∑ m ∈ Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊, (1 : ℝ) / m := by
  have h1 : ∀ m ∈ Finset.Ico ⌈N⌉₊ ⌈2 * N⌉₊, 1 / (2 * N) ≤ (1 : ℝ) / m := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    have hm1 : N ≤ m := Nat.ceil_le.1 hm.1
    have hm2 : (m : ℝ) < 2 * N := Nat.lt_ceil.1 hm.2
    exact one_div_le_one_div_of_le (by linarith) hm2.le
  refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ _ h1)
  rw [Nat.card_Ico, nsmul_eq_mul]
  have h2 : (⌈N⌉₊ : ℝ) < N + 1 := Nat.ceil_lt_add_one (by linarith)
  have h3 : 2 * N ≤ (⌈2 * N⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : ⌈N⌉₊ ≤ ⌈2 * N⌉₊ := Nat.ceil_le_ceil (by linarith)
  rw [Nat.cast_sub h4, mul_one_div, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-! ### The lower bound after a contact -/

/-- The expected time in the unit disk about the obstacle at the time `m h` after a contact. -/
theorem one_step_lower {L R C₀ D δ t₀ : ℝ} (hh : 0 < h) (hL : 0 < L) (hR : 0 ≤ R) {x z : Plane}
    {l : ℕ → Plane} {n k i m : ℕ} (hT : δ / 2 ≤ (n + 1) * h) (hTδ : k * h + (n + 1) * h = δ)
    (ht₀ : t₀ ≤ k * h) (hxz : ‖z - x‖ ≤ D) (hx : torusNorm L (x - l k) ≤ R)
    (hi1 : (R + 1) ^ 2 ≤ 2 ^ i) (hi2 : 2 * 2 ^ i ≤ δ / 4) (hi3 : √(2 * 2 ^ i) * D ≤ δ)
    (hl : ‖l (k + (m + 1)) - l k‖ ≤ C₀ * √(2 ^ i)) (hC₀ : 0 ≤ C₀) (hm1 : 2 ^ i ≤ ((m : ℝ) + 1) * h)
    (hm2 : ((m : ℝ) + 1) * h < 2 * 2 ^ i) :
    ENNReal.ofReal (Real.exp (-((C₀ + 3) ^ 2 / 2)) / 4 * (1 / (m + 1 : ℕ))) ≤
      bridgeMean h n m x z (nearTime L h l t₀ (3 / 4 * δ) (k + (m + 1))) := by
  set t : ℝ := ((m : ℝ) + 1) * h with ht
  set T : ℝ := ((n : ℝ) + 1) * h with hT'
  have ht0 : 0 < t := by positivity
  have hT0 : 0 < T := by positivity
  have htT : t ≤ T / 2 := by linarith
  have hσ : t * (((n : ℝ) - m) * h) / T = t * (1 - t / T) := by
    have : ((n : ℝ) - m) * h = T - t := by rw [ht, hT']; ring
    rw [this]
    field_simp
  have htT' : t / T ≤ 1 / 2 := by rw [div_le_iff₀ hT0]; linarith
  have htT0 : 0 ≤ t / T := by positivity
  have hJ : t₀ ≤ ((k + (m + 1) : ℕ) : ℝ) * h ∧ ((k + (m + 1) : ℕ) : ℝ) * h ≤ 3 / 4 * δ := by
    have h1 : ((k + (m + 1) : ℕ) : ℝ) * h = k * h + t := by rw [ht]; push_cast; ring
    rw [h1]
    constructor <;> linarith
  obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL (x - l k)
  have hs1 : √(2 ^ i) ≤ √t := Real.sqrt_le_sqrt hm1
  have hs2 : R + 1 ≤ √t := Real.le_sqrt_of_sq_le (hi1.trans hm1)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hxz
  have hs3 : t / T * ‖z - x‖ ≤ 2 * √t := by
    have h1 : √t * D ≤ δ :=
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hm2.le) hD0).trans hi3
    have h2 : t / T * ‖z - x‖ ≤ t / T * D := mul_le_mul_of_nonneg_left hxz htT0
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    calc t * D = √t * (√t * D) := by rw [← mul_assoc, Real.mul_self_sqrt ht0.le]
      _ ≤ √t * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = 2 * √t * T := by ring
  have hdist : ‖l (k + (m + 1)) - period L u - meanPoint n x z (m + 1)‖ + 1 ≤ (C₀ + 3) * √t := by
    have h1 : meanPoint n x z (m + 1) = x + (t / T) • (z - x) := by
      unfold meanPoint
      congr 2
      rw [ht, hT']
      push_cast
      field_simp
    have h2 : l (k + (m + 1)) - period L u - meanPoint n x z (m + 1) =
        (l (k + (m + 1)) - l k) - (x - l k + period L u) - (t / T) • (z - x) := by
      rw [h1]; abel
    rw [h2]
    have h3 := norm_sub_le ((l (k + (m + 1)) - l k) - (x - l k + period L u)) ((t / T) • (z - x))
    have h4 := norm_sub_le (l (k + (m + 1)) - l k) (x - l k + period L u)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htT0] at h3
    rw [← hu] at h4
    have h5 : C₀ * √(2 ^ i) ≤ C₀ * √t := mul_le_mul_of_nonneg_left hs1 hC₀
    linarith
  have hlow := disk_lower (L := L) (σ := t * (((n : ℝ) - m) * h) / T) ht0
    (by rw [hσ]; nlinarith) (by rw [hσ]; nlinarith) _ _ u hdist
  have hn : nearTime L h l t₀ (3 / 4 * δ) (k + (m + 1)) =
      fun y => ENNReal.ofReal h * (unitDisk L (l (k + (m + 1)))).indicator 1 y := by
    funext y
    unfold nearTime
    rw [ite_eq_left hJ]
  rw [hn]
  unfold bridgeMean
  simp_rw [mul_left_comm _ (ENNReal.ofReal h)]
  rw [lintegral_const_mul _
    (Unfold.measurable_mul (by fun_prop) (measurable_indicator_unitDisk L _))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hlow _)
  rw [← ENNReal.ofReal_mul hh.le]
  congr 1
  rw [ht]
  push_cast
  field_simp

/-- **Returns.** After a contact at the time `k h` the expected time near the obstacle is at least of
the
order of the number of the good scales. -/
theorem return_lower {L R C₀ D δ t₀ : ℝ} (hh : 0 < h) (hL : 0 < L) (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀)
    {x z : Plane} {l : ℕ → Plane} {n k : ℕ} (hT : δ / 2 ≤ (n + 1) * h)
    (hTδ : k * h + (n + 1) * h = δ) (ht₀ : t₀ ≤ k * h) (hxz : ‖z - x‖ ≤ D)
    (hx : torusNorm L (x - l k) ≤ R) (G : Finset ℕ)
    (hG : ∀ i ∈ G, 2 * h ≤ 2 ^ i ∧ (R + 1) ^ 2 ≤ 2 ^ i ∧ 2 * 2 ^ i ≤ δ / 4 ∧
      √(2 * 2 ^ i) * D ≤ δ ∧ ∀ m : ℕ, m ≤ n → (m : ℝ) * h ≤ 4 * 2 ^ i →
        ‖l (k + m) - l k‖ ≤ C₀ * √(2 ^ i)) :
    ENNReal.ofReal (G.card * (Real.exp (-((C₀ + 3) ^ 2 / 2)) / 16)) ≤
      ∑ i ∈ Finset.range n, bridgeMean h n i x z (nearTime L h l t₀ (3 / 4 * δ) (k + (i + 1))) := by
  set c : ℝ := Real.exp (-((C₀ + 3) ^ 2 / 2)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  let F : ℕ → ℝ≥0∞ := fun m =>
    bridgeMean h n (m - 1) x z (nearTime L h l t₀ (3 / 4 * δ) (k + (m - 1 + 1)))
  let block : ℕ → Finset ℕ := fun i => Finset.Ico ⌈2 ^ i / h⌉₊ ⌈2 * (2 ^ i / h)⌉₊
  have hblock : ∀ i, ∀ m ∈ block i, 2 ^ i ≤ (m : ℝ) * h ∧ (m : ℝ) * h < 2 * 2 ^ i := by
    intro i m hm
    rw [Finset.mem_Ico] at hm
    have h1 := Nat.ceil_le.1 hm.1
    have h2 := Nat.lt_ceil.1 hm.2
    rw [div_le_iff₀ hh] at h1
    rw [← mul_div_assoc, lt_div_iff₀ hh] at h2
    exact ⟨h1, h2⟩
  have hdisj : (G : Set ℕ).PairwiseDisjoint block := by
    have key : ∀ i i', i < i' → Disjoint (block i) (block i') := by
      intro i i' hii
      rw [Finset.disjoint_left]
      intro m hm hm'
      have h1 := (hblock i m hm).2
      have h2 := (hblock i' m hm').1
      have h3 : (2 : ℝ) * 2 ^ i ≤ 2 ^ i' := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by norm_num) hii
      linarith
    intro i _ i' _ hii
    rcases lt_or_gt_of_ne hii with h1 | h1
    · exact key i i' h1
    · exact (key i' i h1).symm
  have hsub : G.biUnion block ⊆ Finset.Ico 1 (n + 1) := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨i, hi, hm⟩ := hm
    obtain ⟨h1, h2⟩ := hblock i m hm
    obtain ⟨-, -, h3, -⟩ := hG i hi
    have hp : (0 : ℝ) < 2 ^ i := by positivity
    rw [Finset.mem_Ico]
    constructor
    · have : 0 < (m : ℝ) := by
        by_contra hcon
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hh.le
        linarith
      exact_mod_cast this
    · have h4 : (m : ℝ) * h < (n + 1) * h := by linarith
      have h5 : (m : ℝ) < n + 1 := lt_of_mul_lt_mul_right h4 hh.le
      exact_mod_cast h5
  have hsum : ∑ i ∈ Finset.range n, bridgeMean h n i x z
      (nearTime L h l t₀ (3 / 4 * δ) (k + (i + 1))) = ∑ m ∈ Finset.Ico 1 (n + 1), F m := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F]
    rw [Nat.add_sub_cancel_left]
  have hone : ∀ i ∈ G, ENNReal.ofReal (c / 16) ≤ ∑ m ∈ block i, F m := by
    intro i hi
    obtain ⟨hi0, hi1, hi2, hi3, hi4⟩ := hG i hi
    have hterm : ∀ m ∈ block i, ENNReal.ofReal (c / 4 * (1 / m)) ≤ F m := by
      intro m hm
      obtain ⟨h1, h2⟩ := hblock i m hm
      have hm1 := (Finset.mem_Ico.1 (hsub (Finset.mem_biUnion.2 ⟨i, hi, hm⟩)))
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      push_cast at h1 h2
      have hp : (0 : ℝ) < 2 ^ i := by positivity
      exact one_step_lower hh hL hR hT hTδ ht₀ hxz hx hi1 hi2 hi3
        (hi4 (m + 1) (by omega) (by push_cast; linarith)) hC₀ h1 h2
    refine le_trans ?_ (Finset.sum_le_sum hterm)
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN : (2 : ℝ) ≤ 2 ^ i / h := by rwa [le_div_iff₀ hh]
    have := mul_le_mul_of_nonneg_left (quarter_le_sum hN) (show 0 ≤ c / 4 by positivity)
    refine le_trans (le_of_eq ?_) this
    ring
  rw [hsum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_biUnion hdisj]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hone)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end BoseGas2D.Gas.ContactBound
