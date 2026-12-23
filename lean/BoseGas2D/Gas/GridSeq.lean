-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs
import BoseGas2D.Gas.LoopGas
import BoseGas2D.Gas.LegsBasic

/-!
# The gas of loops in real numbers

The partition functions of a gas of loops are finite when the weights of the free loops are finite.
The renewal inequality and Jensen's inequality are then statements about real numbers.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.GridSeq

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}
  {E : S → S → ℝ}

omit [SigmaFinite ν] in
theorem freePart_zero (f : S → ℝ≥0∞) : freePart ν M f 0 = 1 := by
  simp [freePart, links]

/-- The free partition functions are finite. -/
theorem freePart_one_ne_top (hM : Measurable (Function.uncurry M))
    (ht : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k ≠ ∞) (n : ℕ) :
    freePart ν M (fun _ => 1) n ≠ ∞ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [freePart_zero]; exact ENNReal.one_ne_top
    · have h := freePart_recursion (ν := ν) hM (f := fun _ => 1) measurable_const n
      have hs : ∑ k ∈ Finset.Icc 1 n, loopTrace ν M (fun _ => 1) k *
          freePart ν M (fun _ => 1) (n - k) ≠ ∞ := by
        refine ENNReal.sum_ne_top.2 fun k hk => ?_
        have hk' := Finset.mem_Icc.1 hk
        exact ENNReal.mul_ne_top (ht k hk'.1) (ih _ (by omega))
      rw [← h] at hs
      intro htop
      rw [htop] at hs
      exact hs (ENNReal.mul_top (Nat.cast_ne_zero.2 hn.ne'))

theorem measurable_links {ι : Type*} [Fintype ι] (hM : Measurable (Function.uncurry M))
    (π : Equiv.Perm ι) : Measurable fun w : ι → S => links M π w := by
  unfold links
  refine Finset.measurable_prod _ fun i _ => ?_
  have h : Measurable fun w : ι → S => (w i, w (π i)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (π i))
  exact hM.comp h

omit [SigmaFinite ν] in
/-- The mean of `A` is controlled by an exponential moment of the free gas. -/
theorem partMean_le_freePart (hE0 : ∀ w w', 0 ≤ E w w') {A : S → ℝ} {r : ℝ} (hr : 0 < r) (n : ℕ) :
    partMean ν M E A n ≤
      ENNReal.ofReal r⁻¹ * freePart ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) n := by
  unfold partMean freePart
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun w => ?_
  have h1 : ENNReal.ofReal (Real.exp (-pairSum E w)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (pairSum_nonneg hE0 w)
  have h2 : ENNReal.ofReal (∑ i, A (w i)) ≤
      ENNReal.ofReal r⁻¹ * ∏ i, ENNReal.ofReal (Real.exp (r * A (w i))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le), ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.add_one_le_exp (r * ∑ i, A (w i))
    rw [← div_eq_inv_mul, le_div_iff₀ hr]
    linarith
  calc (∑ π : Equiv.Perm (Fin n), links M π w) * ENNReal.ofReal (Real.exp (-pairSum E w)) *
        ENNReal.ofReal (∑ i, A (w i))
      ≤ (∑ π : Equiv.Perm (Fin n), links M π w) * 1 *
        (ENNReal.ofReal r⁻¹ * ∏ i, ENNReal.ofReal (Real.exp (r * A (w i)))) := by gcongr
    _ = _ := by ring

omit [SigmaFinite ν] in
/-- Without particles in the interacting gas there is no mean. -/
theorem partMean_eq_zero (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (A : S → ℝ) {n : ℕ} (h0 : part ν M E n = 0) :
    partMean ν M E A n = 0 := by
  have hfac : ((n ! : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hmeas : Measurable fun w : Fin n → S => (∑ π : Equiv.Perm (Fin n), links M π w) *
      ENNReal.ofReal (Real.exp (-pairSum E w)) :=
    (Finset.measurable_sum _ fun π _ => measurable_links hM π).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pairSum hE).neg))
  unfold part at h0
  have h1 := (lintegral_eq_zero_iff hmeas).1 ((mul_eq_zero.1 h0).resolve_left hfac)
  unfold partMean
  refine mul_eq_zero_of_right _ ?_
  rw [← lintegral_zero (μ := Measure.pi fun _ : Fin n => ν)]
  refine lintegral_congr_ae (h1.mono fun w hw => ?_)
  have hw' : (∑ π : Equiv.Perm (Fin n), links M π w) *
      ENNReal.ofReal (Real.exp (-pairSum E w)) = 0 := hw
  simp only [hw', zero_mul]

omit [SigmaFinite ν] in
/-- The mean of `A` is its normalized mean times the partition function. -/
theorem partMean_eq_ofReal (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (A : S → ℝ) {n : ℕ} (hZ : part ν M E n ≠ ∞)
    (hP : partMean ν M E A n ≠ ∞) :
    partMean ν M E A n =
      ENNReal.ofReal ((partMean ν M E A n / part ν M E n).toReal * (part ν M E n).toReal) := by
  rcases eq_or_ne (part ν M E n) 0 with h0 | h0
  · rw [h0, partMean_eq_zero hM hE A h0]; simp
  · rw [← ENNReal.toReal_mul, ENNReal.div_mul_cancel h0 hZ, ENNReal.ofReal_toReal hP]

/-- The renewal inequality in real numbers. -/
theorem renewal_inequality_real (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w')
    (hEs : ∀ w w', E w w' = E w' w)
    {d : S → S → ℝ≥0∞} (hd : Measurable (Function.uncurry d))
    (hd1 : ∀ w w', 1 ≤ ENNReal.ofReal (Real.exp (-E w w')) + d w w')
    {A : S → ℝ} (hA : Measurable A) (hA0 : ∀ w, 0 ≤ A w) {t σ : ℕ → ℝ} {K : ℕ}
    (ht : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k = ENNReal.ofReal (t k))
    (ht0 : ∀ k, 1 ≤ k → 0 ≤ t k) (hσ : ∀ k, 0 ≤ σ k)
    (hZ : ∀ n, part ν M E n ≠ ∞) (hP : ∀ n, partMean ν M E A n ≠ ∞)
    (hold : ∀ k, 1 ≤ k → k ≤ K → ∀ (a : Fin k) (w' : S),
      ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) w' ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (A w'))
    (hself : ∀ k, 1 ≤ k → k ≤ K →
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) (w b) ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (σ k)) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (min n K), t k * (part ν M E (n - k)).toReal *
        (1 - k * (partMean ν M E A (n - k) / part ν M E (n - k)).toReal - σ k) ≤
      n * (part ν M E n).toReal := by
  have h := renewal_inequality hM hE hE0 hEs hd hd1 hA hA0 (s := fun k => ENNReal.ofReal (σ k))
    hold hself n
  set Z : ℕ → ℝ := fun n => (part ν M E n).toReal with hZdef
  set q : ℕ → ℝ := fun n => (partMean ν M E A n / part ν M E n).toReal with hqdef
  have hZ0 : ∀ n, 0 ≤ Z n := fun n => ENNReal.toReal_nonneg
  have hq0 : ∀ n, 0 ≤ q n := fun n => ENNReal.toReal_nonneg
  have hZe : ∀ n, part ν M E n = ENNReal.ofReal (Z n) := fun n =>
    (ENNReal.ofReal_toReal (hZ n)).symm
  have hPe : ∀ n, partMean ν M E A n = ENNReal.ofReal (q n * Z n) := fun n =>
    partMean_eq_ofReal hM hE A (hZ n) (hP n)
  have hl : ∑ k ∈ Finset.Icc 1 (min n K), loopTrace ν M (fun _ => 1) k * part ν M E (n - k) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (min n K), t k * Z (n - k)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk =>
      mul_nonneg (ht0 k (Finset.mem_Icc.1 hk).1) (hZ0 _)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    rw [ht k hk1, hZe, ENNReal.ofReal_mul (ht0 k hk1)]
  have hin : ∀ k, 0 ≤ k * (q (n - k) * Z (n - k)) + σ k * Z (n - k) := fun k =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (hq0 _) (hZ0 _)))
      (mul_nonneg (hσ k) (hZ0 _))
  have hr : ∑ k ∈ Finset.Icc 1 (min n K), loopTrace ν M (fun _ => 1) k *
        (k * partMean ν M E A (n - k) + ENNReal.ofReal (σ k) * part ν M E (n - k)) =
      ENNReal.ofReal (∑ k ∈ Finset.Icc 1 (min n K),
        t k * (k * (q (n - k) * Z (n - k)) + σ k * Z (n - k))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k hk =>
      mul_nonneg (ht0 k (Finset.mem_Icc.1 hk).1) (hin k)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    rw [ht k hk1, hPe, hZe, ENNReal.ofReal_mul (ht0 k hk1),
      ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (hq0 _) (hZ0 _)))
        (mul_nonneg (hσ k) (hZ0 _)), ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (hσ k)]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc 1 (min n K),
      t k * (k * (q (n - k) * Z (n - k)) + σ k * Z (n - k)) :=
    Finset.sum_nonneg fun k hk => mul_nonneg (ht0 k (Finset.mem_Icc.1 hk).1) (hin k)
  have hn0 : (0 : ℝ) ≤ n * Z n := mul_nonneg (Nat.cast_nonneg n) (hZ0 n)
  have hnZ : (n : ℝ≥0∞) * part ν M E n = ENNReal.ofReal (n * Z n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, hZe]
  rw [hl, hr, hnZ, ← ENNReal.ofReal_add hn0 hsum0,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hn0 hsum0)] at h
  have hsplit : ∑ k ∈ Finset.Icc 1 (min n K), t k * Z (n - k) * (1 - k * q (n - k) - σ k) =
      ∑ k ∈ Finset.Icc 1 (min n K), t k * Z (n - k) -
        ∑ k ∈ Finset.Icc 1 (min n K), t k * (k * (q (n - k) * Z (n - k)) + σ k * Z (n - k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  change ∑ k ∈ Finset.Icc 1 (min n K), t k * Z (n - k) * (1 - k * q (n - k) - σ k) ≤ n * Z n
  rw [hsplit]
  linarith

/-- The recursion of the free gas in real numbers. -/
theorem freePart_recursion_real (hM : Measurable (Function.uncurry M)) {t : ℕ → ℝ}
    (ht : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k = ENNReal.ofReal (t k))
    (ht0 : ∀ k, 1 ≤ k → 0 ≤ t k) (n : ℕ) :
    n * (freePart ν M (fun _ => 1) n).toReal =
      ∑ k ∈ Finset.Icc 1 n, t k * (freePart ν M (fun _ => 1) (n - k)).toReal := by
  have htop : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k ≠ ∞ := fun k hk => by
    rw [ht k hk]; exact ENNReal.ofReal_ne_top
  have h := congrArg ENNReal.toReal
    (freePart_recursion (ν := ν) hM (f := fun _ => 1) measurable_const n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun k hk =>
    ENNReal.mul_ne_top (htop k (Finset.mem_Icc.1 hk).1) (freePart_one_ne_top hM htop _)] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Finset.mem_Icc.1 hk).1
  rw [ENNReal.toReal_mul, ht k hk1, ENNReal.toReal_ofReal (ht0 k hk1)]

/-- Jensen's inequality and the bound for the free gas with factors, in real numbers. -/
theorem exp_mean_mul_part_real_le (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w')
    {A : S → ℝ} (hA : Measurable A) (hA0 : ∀ w, 0 ≤ A w) {r C : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C)
    (htop : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k ≠ ∞)
    (h : ∀ k, 1 ≤ k → loopTrace ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) k ≤
      ENNReal.ofReal C ^ k * loopTrace ν M (fun _ => 1) k) {n : ℕ}
    (hZ : 0 < (part ν M E n).toReal) :
    Real.exp (r * (partMean ν M E A n / part ν M E n).toReal) * (part ν M E n).toReal ≤
      C ^ n * (freePart ν M (fun _ => 1) n).toReal := by
  have hf : Measurable fun w => ENNReal.ofReal (Real.exp (r * A w)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hA.const_mul r))
  have hfree := freePart_le_pow_mul (ν := ν) hM hf ENNReal.ofReal_ne_top h n
  have hb : ENNReal.ofReal C ^ n * freePart ν M (fun _ => 1) n ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (freePart_one_ne_top hM htop n)
  have hpos := ENNReal.toReal_pos_iff.1 hZ
  have hj := (exp_mean_mul_part_le hM hE hE0 hA hA0 hr hpos.1.ne' hpos.2.ne
    (ne_top_of_le_ne_top hb hfree)).trans hfree
  have hj' := ENNReal.toReal_mono hb hj
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at hj'

/-- The mean of `A` is finite when the free loops have an exponential moment. -/
theorem partMean_ne_top (hM : Measurable (Function.uncurry M)) (hE0 : ∀ w w', 0 ≤ E w w')
    {A : S → ℝ} (hA : Measurable A) {r C : ℝ} (hr : 0 < r)
    (htop : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k ≠ ∞)
    (h : ∀ k, 1 ≤ k → loopTrace ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) k ≤
      ENNReal.ofReal C ^ k * loopTrace ν M (fun _ => 1) k) (n : ℕ) :
    partMean ν M E A n ≠ ∞ := by
  have hf : Measurable fun w => ENNReal.ofReal (Real.exp (r * A w)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hA.const_mul r))
  have hfree := freePart_le_pow_mul (ν := ν) hM hf ENNReal.ofReal_ne_top h n
  have hb : ENNReal.ofReal C ^ n * freePart ν M (fun _ => 1) n ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (freePart_one_ne_top hM htop n)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top hb hfree))
    (partMean_le_freePart hE0 hr n)

/-- The partition functions are finite. -/
theorem part_ne_top (hM : Measurable (Function.uncurry M)) (hE0 : ∀ w w', 0 ≤ E w w')
    (htop : ∀ k, 1 ≤ k → loopTrace ν M (fun _ => 1) k ≠ ∞) (n : ℕ) : part ν M E n ≠ ∞ :=
  ne_top_of_le_ne_top (freePart_one_ne_top hM htop n) (part_le_freePart hE0 n)

end BoseGas2D.Gas.GridSeq
