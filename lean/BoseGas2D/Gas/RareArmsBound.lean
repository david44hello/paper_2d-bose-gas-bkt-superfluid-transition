-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsSlab

/-!
# The mean over the paths as a power of a ratio of partition functions
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

open LoopBounds Chessboard

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem freeStep_comm (L h : ℝ) (ξ η : Site σ) : freeStep L h ξ η = freeStep L h η ξ := by
  unfold freeStep
  rw [pheat_sub_comm, mul_comm (onPlane ξ)]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem mixStep_comm (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (c : σ → ℝ≥0∞) (ξ η : Site σ) :
    mixStep L h G c ξ η = mixStep L h G c η ξ := by
  unfold mixStep
  rw [freeStep_comm]
  congr 1
  exact Finset.sum_congr rfl fun s _ => mul_comm _ _

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem windowStep_comm (L h : ℝ) (G : σ → Plane → ℝ≥0∞) (c : σ → ℝ≥0∞) (K k : ℕ) (ξ η : Site σ) :
    windowStep L h G c K k ξ η = windowStep L h G c K k η ξ := by
  unfold windowStep
  split_ifs
  · exact mixStep_comm L h G c ξ η
  · exact freeStep_comm L h ξ η

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
/-- Steps with bounded amplitudes are bounded. -/
theorem exists_mixStep_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {G : σ → Plane → ℝ≥0∞} {c : σ → ℝ≥0∞}
    {g : ℝ≥0∞} (hg : g ≠ ∞) (hGg : ∀ s x, G s x ≤ g) (hc : ∀ s, c s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ η, mixStep L h G c ξ η ≤ C := by
  obtain ⟨P, hP, hPle⟩ : ∃ P : ℝ≥0∞, P ≠ ∞ ∧ ∀ z, pheat L h z ≤ P :=
    ⟨pheat L h 0, pheat_ne_top hL hh _, pheat_le_zero hL hh⟩
  refine ⟨P + ∑ _s : σ, (g + 1) * (g + 1), ?_, fun ξ η => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨hP, ENNReal.sum_ne_top.2 fun _ _ => ?_⟩
    have : g + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hg, ENNReal.one_ne_top⟩
    exact ENNReal.mul_ne_top this this
  have hon : ∀ ξ : Site σ, onPlane ξ ≤ 1 := by rintro (x | s) <;> simp [onPlane]
  have hamp : ∀ s ξ, amp G c s ξ ≤ g + 1 := by
    rintro s (x | s')
    · exact (hGg s x).trans le_self_add
    · simp only [amp, Sum.elim_inr]
      split_ifs
      · exact (hc s).trans le_add_self
      · exact zero_le
  unfold mixStep freeStep
  refine add_le_add ?_ (Finset.sum_le_sum fun s _ => mul_le_mul' (hamp s ξ) (hamp s η))
  calc _ ≤ 1 * 1 * P := mul_le_mul' (mul_le_mul' (hon ξ) (hon η)) (hPle _)
    _ = P := by ring

/-- **The mean over the tested paths.** `J = 2 ^ (p + 2)` is the number of steps of the period and
`K` the number of steps with mixing. -/
theorem gridMean_tested_pow_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m n p : ℕ) {j : ℕ} (hj : j + 1 = 2 ^ (p + 2)) {G : σ → Plane → ℝ≥0∞}
    (hG : ∀ s, Measurable (G s)) (hGp : ∀ s, Periodic L (G s)) {g : ℝ≥0∞} (hg : g ≠ ∞)
    (hGg : ∀ s x, G s x ≤ g) {c : σ → ℝ≥0∞} (hc : ∀ s, c s ≤ 1)
    {K r r₀ : ℕ} (hr : 0 < r) (hrK : 4 * r + r₀ ≤ K) (hKj : K ≤ j)
    {f : (Fin (r₀ + 1) → Plane) → ℝ≥0∞} (hf : Measurable f)
    (hB : ∀ i i' : ℕ, r ≤ i → i ≤ 2 * r → r ≤ i' → i' ≤ 2 * r → ∀ F : Plane → ℝ≥0∞, Measurable F →
      Periodic L F → ∀ q, ∫⁻ x', bridgeIntegral (1 / T / (j + 1)) (i * (1 / T / (j + 1)))
        (i' * (1 / T / (j + 1))) r₀ f q x' * F x' ≤
        (r : ℝ≥0∞) ^ 2 * ∑ s, G s q * (c s ^ (2 * K) * ∫⁻ x' in cell L, G s x' * F x'))
    {ω : Plane → ℝ≥0∞} (hω : Measurable ω) {ρ ρ' b : σ → ℝ≥0∞} (hρ : ∀ s, ρ s * ρ' s = 1)
    (hω2 : ∀ x, 1 + ∑ s, ρ s ^ 2 * G s x ≤ ω x ^ 2)
    (hab : ∀ s, c s ^ 2 + (ρ' s ^ 2 * (∫⁻ x in cell L, G s x) +
      2 * Fintype.card σ * ∫⁻ x in cell L, G s x ^ 2) ≤ b s ^ 2)
    {X : ℝ≥0∞} (hX : part (siteLegs L σ j) (legProd fun _ => fieldStep L (1 / T / (j + 1)) ω b)
      (sitePair v L (1 / T / (j + 1)) m) n ≤ X * gridPart v L T m j n)
    (hZ0 : gridPart v L T m j n ≠ 0) (hZt : gridPart v L T m j n ≠ ∞) :
    gridMean v L T m (fun w : Legs n j => ∏ i, (1 + f fun k => w i ⟨2 * r + k, by omega⟩)) ^ (j + 1) ≤
      X ^ K := by
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  set h := 1 / T / ((j : ℝ) + 1) with hhdef
  set Z := gridPart v L T m j n with hZ
  have he := isWeight_halfBoltz (σ := σ) hv L h m n
  have hwm := measurable_windowStep (L := L) (h := h) hG c K
  have hmm : Measurable (Function.uncurry (mixStep L h G c)) :=
    measurable_mixStep hG measurable_fst measurable_snd
  have hfm : Measurable (Function.uncurry (fieldStep L h ω b)) :=
    measurable_fieldStep hω measurable_fst measurable_snd
  have h0m : Measurable (Function.uncurry (freeStep L h : Site σ → Site σ → ℝ≥0∞)) :=
    measurable_freeStep measurable_fst measurable_snd
  let A : ℕ → ConfKer (siteM L σ) n := fun k => stepKer (siteM L σ) he (hwm k)
  have hj' : j = 2 ^ (p + 2) - 1 := by omega
  have hpow : ∀ {q : Site σ → Site σ → ℝ≥0∞} (hq : Measurable (Function.uncurry q)),
      symTr (dyadicPow (p + 2) (stepKer (siteM L σ) he hq)) =
        part (siteLegs L σ j) (legProd fun _ => q) (sitePair v L h m) n := by
    intro q hq
    rw [← symTr_steps_eq_part hv L h m n (fun _ => hq) j, rightProd_const, dyadicPow_eq_pw, hj']
  -- the two traces
  have hX1 : symTr (dyadicPow (p + 2) (stepKer (siteM L σ) he hmm)) ≤ X * Z := by
    obtain ⟨C, hC, hCle⟩ := exists_mixStep_le hL hh hg hGg hc
    have hr1 : Measurable (Function.uncurry (mixRoot L (h / 2) G c)) :=
      measurable_mixRoot hG measurable_fst measurable_snd
    have hr2 : Measurable (Function.uncurry (fieldRoot L (h / 2) ω b)) :=
      measurable_fieldRoot hω measurable_fst measurable_snd
    refine le_trans (symTr_step_mono he hr1 hr2 hmm hfm
      (lintegral_mixRoot hL hh hG) (lintegral_fieldRoot hL hh hω)
      (root_mono hG hω hρ hω2 hab) (isLoose_halfBoltz v L hh.le m) p
      (symTr_step_ne_top he (halfBoltz_le_one v L hh.le m) hmm hC hCle _)) ?_
    rw [hpow hfm]
    exact hX
  have hX0 : symTr (dyadicPow (p + 2) (stepKer (siteM L σ) he h0m)) = Z := by
    rw [hpow h0m, part_free_eq hv hL hT m j n]
  -- the chessboard estimate
  have hstar : ∀ k, star (A k) = A k := fun k =>
    star_stepKer he (hwm k) fun ξ η => windowStep_comm L h G c K k ξ η
  have hch := trace_prod_pow_le (K := ConfKer (siteM L σ) n) symTr symTr_comm symTr_sq_le (p + 1) hstar
  rw [show p + 1 + 1 = p + 2 from rfl, dyadicProd_eq_rightProd, ← hj', ← hj] at hch
  have hprod : ∏ i ∈ Finset.range (j + 1), symTr (dyadicPow (p + 2) (A i)) ≤
      (X * Z) ^ K * Z ^ (j + 1 - K) := by
    rw [← Finset.prod_range_mul_prod_Ico _ (show K ≤ j + 1 by omega)]
    refine mul_le_mul' ?_ ?_
    · calc ∏ i ∈ Finset.range K, symTr (dyadicPow (p + 2) (A i)) ≤ ∏ _i ∈ Finset.range K, X * Z := by
            refine Finset.prod_le_prod fun i hi => ?_
            have h1 : A i = stepKer (siteM L σ) he hmm := by
              refine ConfKer.ext fun Y Y' => ?_
              simp only [A, stepKer_val, windowStep, Finset.mem_range.1 hi, ite_true]
            rw [h1]; exact hX1
        _ = _ := by rw [Finset.prod_const, Finset.card_range]
    · calc ∏ i ∈ Finset.Ico K (j + 1), symTr (dyadicPow (p + 2) (A i)) ≤
            ∏ _i ∈ Finset.Ico K (j + 1), Z := by
            refine Finset.prod_le_prod fun i hi => ?_
            have h1 : A i = stepKer (siteM L σ) he h0m := by
              refine ConfKer.ext fun Y Y' => ?_
              simp only [A, stepKer_val, windowStep, not_lt.2 (Finset.mem_Ico.1 hi).1, ite_false]
            rw [h1, hX0]
        _ = _ := by rw [Finset.prod_const, Nat.card_Ico]
  -- the mean
  have hmean := lintegral_tested_le_symTr hv hL hT m n hG hGp hc hr hrK hKj hf hB
  have hfac0 : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hfact : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hle : gridMean v L T m (fun w : Legs n j =>
      ∏ i, (1 + f fun k => w i ⟨2 * r + k, by omega⟩)) ≤ Z⁻¹ * symTr (rightProd j A) := by
    unfold gridMean
    calc _ ≤ ((n.factorial : ℝ≥0∞) * Z)⁻¹ * ((n.factorial : ℝ≥0∞) * symTr (rightProd j A)) :=
          mul_le_mul_right hmean _
      _ = _ := by
          rw [ENNReal.mul_inv (Or.inl hfac0) (Or.inl hfact), mul_mul_mul_comm,
            ENNReal.inv_mul_cancel hfac0 hfact, one_mul]
  calc _ ≤ (Z⁻¹ * symTr (rightProd j A)) ^ (j + 1) := pow_le_pow_left' hle _
    _ ≤ Z⁻¹ ^ (j + 1) * ((X * Z) ^ K * Z ^ (j + 1 - K)) := by
        rw [mul_pow]
        exact mul_le_mul_right (hch.trans hprod) _
    _ = X ^ K * (Z⁻¹ ^ (j + 1) * Z ^ (j + 1)) := by
        have h1 : Z ^ (j + 1) = Z ^ K * Z ^ (j + 1 - K) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, mul_pow]; ring
    _ = X ^ K := by rw [← mul_pow, ENNReal.inv_mul_cancel hZ0 hZt, one_pow, mul_one]

end BoseGas2D.Gas.RareArms
