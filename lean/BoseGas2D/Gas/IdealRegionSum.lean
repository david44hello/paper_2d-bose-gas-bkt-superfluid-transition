-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopGas
public import BoseGas2D.Gas.LoopBoundsBlocks

/-!
# The free gas of loops in a region

The free partition functions satisfy a recursion in the number of particles. The sum over all numbers
with the fugacity `1/e` is bounded by a differential inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.IdealRegion

open LoopBounds

/-! ### A recursion and its generating function -/

theorem exp_neg_one_le : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le two_pos ?_
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem sum_exp_neg_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, Real.exp (-k) ≤ 1 - Real.exp (-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h : Real.exp (-((n + 1 : ℕ) : ℝ)) = Real.exp (-n) * Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h1 := exp_neg_one_le
    have h2 := Real.exp_pos (-(n : ℝ))
    rw [h]
    nlinarith

/-- The double sum in the derivative of the generating function. -/
theorem sum_recursion_le {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) {b : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hbA : ∀ k, 1 ≤ k → b k ≤ A * Real.exp (-k)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 i, b k * r ^ (k - 1) * (y (i - k) * r ^ (i - k)) ≤
      A * ∑ i ∈ Finset.range n, y i * r ^ i := by
  set S := ∑ i ∈ Finset.range n, y i * r ^ i with hS
  have hterm : ∀ i, 0 ≤ y i * r ^ i := fun i => mul_nonneg (hy i) (pow_nonneg hr0 i)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hterm i
  rw [Finset.sum_comm' (t' := Finset.Icc 1 n) (s' := fun k => Finset.Ico k n) (by
    intro i k
    simp only [Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico]
    omega)]
  calc ∑ k ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Ico k n,
        b k * r ^ (k - 1) * (y (i - k) * r ^ (i - k))
      ≤ ∑ k ∈ Finset.Icc 1 n, A * Real.exp (-k) * S := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 := (Finset.mem_Icc.1 hk).1
        have h1 : ∑ i ∈ Finset.Ico k n, y (i - k) * r ^ (i - k) ≤ S := by
          rw [Finset.sum_Ico_eq_sum_range]
          simp only [Nat.add_sub_cancel_left]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.sub_le n k)) fun i _ _ => hterm i
        have h0 : 0 ≤ ∑ i ∈ Finset.Ico k n, y (i - k) * r ^ (i - k) :=
          Finset.sum_nonneg fun i _ => hterm _
        have hp : r ^ (k - 1) ≤ 1 := pow_le_one₀ hr0 hr1
        have hp0 : 0 ≤ r ^ (k - 1) := pow_nonneg hr0 _
        have he : 0 ≤ A * Real.exp (-k) := by positivity
        rw [← Finset.mul_sum]
        have h2 : b k * r ^ (k - 1) ≤ A * Real.exp (-k) :=
          (mul_le_mul_of_nonneg_right (hbA k hk1) hp0).trans (mul_le_of_le_one_right he hp)
        exact (mul_le_mul_of_nonneg_right h2 h0).trans (mul_le_mul_of_nonneg_left h1 he)
    _ = A * S * ∑ k ∈ Finset.Icc 1 n, Real.exp (-k) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ A * S * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [sum_exp_neg_le n, Real.exp_pos (-(n : ℝ))]
    _ = A * S := mul_one _

/-- **The generating function.** A sequence with the recursion of the free partition functions. -/
theorem sum_le_exp_of_recursion {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) (hy0 : y 0 = 1) {b : ℕ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hbA : ∀ k, 1 ≤ k → b k ≤ A * Real.exp (-k))
    (hrec : ∀ i : ℕ, i * y i = ∑ k ∈ Finset.Icc 1 i, b k * y (i - k)) (n : ℕ) :
    ∑ i ∈ Finset.range n, y i ≤ Real.exp A := by
  set S : ℝ → ℝ := fun r => ∑ i ∈ Finset.range n, y i * r ^ i with hS
  have hd : ∀ r, HasDerivAt S (∑ i ∈ Finset.range n, y i * (i * r ^ (i - 1))) r := fun r =>
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow i r).const_mul (y i)
  have hbound : ∀ r, 0 ≤ r → r ≤ 1 →
      ∑ i ∈ Finset.range n, y i * (i * r ^ (i - 1)) ≤ A * S r := by
    intro r hr0 hr1
    refine le_trans (le_of_eq ?_) (sum_recursion_le hy hA hbA hr0 hr1 n)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show y i * (i * r ^ (i - 1)) = i * y i * r ^ (i - 1) by ring, hrec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    rw [show i - 1 = (k - 1) + (i - k) by omega, pow_add]
    ring
  have hg : ∀ r, HasDerivAt (fun r => S r * Real.exp (-(A * r)))
      ((∑ i ∈ Finset.range n, y i * (i * r ^ (i - 1))) * Real.exp (-(A * r)) +
        S r * (Real.exp (-(A * r)) * -(A * 1))) r := fun r =>
    (hd r).mul (((hasDerivAt_id r).const_mul A).neg.exp)
  have hanti : AntitoneOn (fun r => S r * Real.exp (-(A * r))) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun r _ => (hg r).continuousAt.continuousWithinAt)
      (fun r _ => (hg r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hg r).deriv]
    have h1 := hbound r hr.1.le hr.2.le
    have h2 := Real.exp_pos (-(A * r))
    nlinarith
  have h := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  have h0 : S 0 ≤ 1 := by
    simp only [hS]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hn) fun i _ hi => by simp [hi]]
      simp [hy0]
  have h1 : S 1 = ∑ i ∈ Finset.range n, y i := by simp [hS]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  rw [h1, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos A)] at h
  refine h.trans ?_
  exact mul_le_of_le_one_left (Real.exp_pos A).le h0

/-! ### Free partition functions -/

section Free

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}

theorem freePart_zero (f : S → ℝ≥0∞) : freePart ν M f 0 = 1 := by
  simp [freePart, links]

theorem freePart_ne_top (hM : Measurable (Function.uncurry M)) {f : S → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ k, 1 ≤ k → loopTrace ν M f k ≠ ∞) (n : ℕ) : freePart ν M f n ≠ ∞ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [freePart_zero]; exact ENNReal.one_ne_top
    intro htop
    have hr := freePart_recursion (ν := ν) hM hf n
    rw [htop, ENNReal.mul_top (by exact_mod_cast hn.ne')] at hr
    refine ENNReal.sum_ne_top.2 (fun k hk => ?_) hr.symm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    exact ENNReal.mul_ne_top (h k h1) (ih _ (by omega))

/-- **The free gas at the fugacity `1/e`.** -/
theorem sum_freePart_le (hM : Measurable (Function.uncurry M)) {f : S → ℝ≥0∞} (hf : Measurable f)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k, 1 ≤ k → loopTrace ν M f k ≤ ENNReal.ofReal A) (n : ℕ) :
    ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * freePart ν M f i ≤
      ENNReal.ofReal (Real.exp A) := by
  have hl : ∀ k, 1 ≤ k → loopTrace ν M f k ≠ ∞ := fun k hk =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h k hk)
  have hZ := freePart_ne_top hM hf hl
  have key := sum_le_exp_of_recursion (y := fun i => Real.exp (-i) * (freePart ν M f i).toReal)
    (b := fun k => Real.exp (-k) * (loopTrace ν M f k).toReal) (A := A)
    (fun i => by positivity) (by simp [freePart_zero]) hA (fun k hk => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hA (h k hk))
        (Real.exp_pos _).le) (fun i => ?_) n
  · refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal key)
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hZ i)]
  · have hr := congrArg ENNReal.toReal (freePart_recursion (ν := ν) hM hf i)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun k hk =>
      ENNReal.mul_ne_top (hl k (Finset.mem_Icc.1 hk).1) (hZ _)] at hr
    simp only [ENNReal.toReal_mul] at hr
    rw [mul_left_comm, hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
    have he : Real.exp (-i) = Real.exp (-k) * Real.exp (-((i - k : ℕ) : ℝ)) := by
      rw [← Real.exp_add, Nat.cast_sub h2]; congr 1; ring
    rw [he]
    ring

end Free

/-! ### Loops in a region of the torus -/

theorem steps_mono_measure {S : Type*} [MeasurableSpace S] {ν ν' : Measure S} (h : ν ≤ ν')
    (M : ℕ → S → S → ℝ≥0∞) (n : ℕ) (f : S → ℝ≥0∞) (x : S) :
    steps ν M n f x ≤ steps ν' M n f x := by
  induction n generalizing M x with
  | zero => exact le_rfl
  | succ n ih => exact lintegral_mono' h fun y => mul_le_mul_right (ih _ y) _

/-- The loops that start in the region, without a restriction for the other points. -/
theorem loopTrace_region_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D : Set Plane) {k : ℕ}
    (hk : 1 ≤ k) : loopTrace (volume.restrict (D ∩ cell L)) (hop L t) (fun _ => 1) k ≤
      volume (D ∩ cell L) * pheat L (k * t) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hm : Measurable fun p : Plane × Plane × Plane => hop L t p.2.1 p.2.2 := by fun_prop
  have h := lintegral_loop (ν := volume.restrict (D ∩ cell L)) (M := fun _ _ => hop L t)
    (fun _ => hm) (E := fun _ => 1) measurable_const n
  simp only [one_mul] at h
  unfold loopTrace links
  simp only [Finset.prod_const_one, mul_one]
  rw [h]
  calc _ ≤ ∫⁻ _ in D ∩ cell L, pheat L ((n + 1 : ℕ) * t) 0 := by
        refine lintegral_mono fun x => ?_
        refine (steps_mono_measure (Measure.restrict_mono inter_subset_right le_rfl) _ n _ x).trans
          (le_of_eq ?_)
        rw [steps_hop hL ht ht, hop_self]
        congr 1
        push_cast; ring
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- **The free gas in a region.** -/
theorem sum_region_freePart_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D : Set Plane) (n : ℕ) :
    ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) *
        freePart (volume.restrict (D ∩ cell L)) (hop L t) (fun _ => 1) i ≤
      ENNReal.ofReal (Real.exp (4 * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2))) := by
  have hV : volume (D ∩ cell L) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [volume_cell hL]; exact ENNReal.ofReal_ne_top
  have hM : Measurable (Function.uncurry (hop L t)) :=
    (measurable_hop L t measurable_fst measurable_snd)
  refine sum_freePart_le hM measurable_const (by positivity) (fun k hk => ?_) n
  refine (loopTrace_region_le hL ht D hk).trans ?_
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k * t)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (le_mul_of_one_le_left ht.le hk')
  calc volume (D ∩ cell L) * pheat L (k * t) 0
      ≤ ENNReal.ofReal (volume (D ∩ cell L)).toReal * ENNReal.ofReal (4 * (t⁻¹ + (L ^ 2)⁻¹)) := by
        rw [ENNReal.ofReal_toReal hV]
        gcongr
        refine (pheat_zero_le' hL (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        congr 1
        rw [one_div, one_div]
        ring

end BoseGas2D.Gas.IdealRegion
