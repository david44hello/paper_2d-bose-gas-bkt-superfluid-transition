-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitUpperGas

/-!
# From the step with a tilt to a symmetric step

The step `V` with the tilt is not symmetric. Hölder's inequality bounds the trace of `V ^ (2 J)` by the
trace of `(V V⋆) ^ J`, and there the passage between the torus and the waiting state is removed by
completion of the square, one particle at a time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds RareArms Chessboard

/-! ### The weights of the configurations -/

theorem pairPot_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (ξ η : Site Unit) : pairPot v L m ξ η ≤ m := by
  rcases ξ with x | s
  · rcases η with y | s'
    · rw [pairPot_inl]
      exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg m) (by
        rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)
    · rw [pairPot_inr_right]; exact Nat.cast_nonneg m
  · rw [pairPot_inr_left]; exact Nat.cast_nonneg m

theorem pairSum_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (Z : Fin n → Site Unit) :
    pairSum (pairPot v L m) Z ≤ n ^ 2 * m := by
  have h1 : ∑ i, ∑ k, (if i = k then 0 else pairPot v L m (Z i) (Z k)) ≤ (n : ℝ) ^ 2 * m := by
    calc _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, (m : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
            split_ifs
            · exact Nat.cast_nonneg m
            · exact pairPot_le v L m _ _
      _ = _ := by simp; ring
  have h2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * m := by positivity
  unfold pairSum
  linarith

/-- For a short step the weights of a configuration are admitted. -/
theorem isTight_halfBoltz (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {n : ℕ}
    (hB : Real.exp (h * (n ^ 2 * m)) ≤ 2) (i : Fin n) (Z : Fin n → Site Unit) :
    IsTight fun z => halfBoltz v L h m (Function.update Z i z) ^ 2 := by
  constructor
  · intro x
    beta_reduce
    rw [halfBoltz_sq, halfBoltz_sq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left (pairSum_update_inr_le v L m i Z () _) hh
  · intro x
    beta_reduce
    rw [halfBoltz_sq, halfBoltz_sq, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    set p₀ := pairSum (pairPot v L m) (Function.update Z i (Sum.inr ()))
    set p₁ := pairSum (pairPot v L m) (Function.update Z i (Sum.inl x))
    have h0 : 0 ≤ h * p₀ := mul_nonneg hh (pairSum_nonneg (pairPot_nonneg v L m) _)
    have h1 : h * p₁ ≤ h * (n ^ 2 * m) := mul_le_mul_of_nonneg_left (pairSum_le v L m _) hh
    calc Real.exp (-(h * p₀)) ≤ Real.exp (h * (n ^ 2 * m)) * Real.exp (-(h * p₁)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 * Real.exp (-(h * p₁)) := by gcongr

/-! ### Bounded kernels -/

theorem exists_waitStep_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (θ : ℝ) {G₁ G₂ : Plane → ℝ≥0∞}
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hG₁ : ∀ x, G₁ x ≤ B) (hG₂ : ∀ x, G₂ x ≤ B) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ η : Site Unit, waitStep L h θ G₁ G₂ ξ η ≤ C := by
  set P := pheat L h 0 with hP
  have hP' : P ≠ ∞ := pheat_ne_top hL hh 0
  have hvol : volume (cell L) ≠ ∞ := by rw [volume_cell hL]; exact ENNReal.ofReal_ne_top
  set C₁ := P
  set C₂ := B * ENNReal.ofReal θ
  set C₃ := B * P * volume (cell L)
  set C₄ := ENNReal.ofReal θ
  refine ⟨C₁ + C₂ + C₃ + C₄, ?_, ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hP',
      ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top⟩, ENNReal.mul_ne_top (ENNReal.mul_ne_top hB hP') hvol⟩,
      ENNReal.ofReal_ne_top⟩
  · have e1 : C₁ ≤ C₁ + C₂ + C₃ + C₄ := by
      rw [add_assoc, add_assoc]; exact le_self_add
    have e2 : C₂ ≤ C₁ + C₂ + C₃ + C₄ :=
      le_add_self.trans (le_self_add.trans le_self_add)
    have e3 : C₃ ≤ C₁ + C₂ + C₃ + C₄ := le_add_self.trans le_self_add
    have e4 : C₄ ≤ C₁ + C₂ + C₃ + C₄ := le_add_self
    rintro (x | s) (y | s')
    · refine le_trans ?_ e1
      simp only [waitStep, ofReal_periodicHeat hL hh]
      exact pheat_le_zero hL hh _
    · exact le_trans (mul_le_mul_left (hG₁ x) _) e2
    · refine le_trans ?_ e3
      simp only [waitStep, ofReal_periodicHeat hL hh]
      calc ∫⁻ y' in cell L, G₂ y' * pheat L h (y - y') ≤ ∫⁻ _y' in cell L, B * P :=
            lintegral_mono fun y' => mul_le_mul' (hG₂ y') (pheat_le_zero hL hh _)
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
    · exact e4

theorem exists_tiltedStep_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (θ : ℝ) {G₁ G₂ : Plane → ℝ≥0∞}
    {B : ℝ≥0∞} (hB : B ≠ ∞) (hG₁ : ∀ x, G₁ x ≤ B) (hG₂ : ∀ x, G₂ x ≤ B) {f : Plane → ℝ} {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ ξ η : Site Unit, tiltedStep L h θ G₁ G₂ f ξ η ≤ C := by
  obtain ⟨C, hC, hle⟩ := exists_waitStep_le hL hh θ hB hG₁ hG₂
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have ht : ∀ ξ : Site Unit, |tilt f ξ| ≤ M := by
    rintro (x | s)
    · exact hM x
    · simpa [tilt] using hM0
  refine ⟨ENNReal.ofReal (Real.exp M) * C * ENNReal.ofReal (Real.exp M),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC) ENNReal.ofReal_ne_top,
    fun ξ η => ?_⟩
  unfold tiltedStep
  refine mul_le_mul' (mul_le_mul' ?_ (hle ξ η)) ?_
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (ht ξ)).2)
  · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (ht η)).1]))

/-! ### The two inequalities -/

/-- **Hölder's inequality** for a power of a kernel that is not symmetric. -/
theorem symTr_pow_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}
    (V : ConfKer ν n) (p : ℕ) :
    symTr (dyadicPow (p + 1) V) ≤ symTr (dyadicPow p (V * star V)) := by
  have h1 := trace_dyadicProd_pow_le (K := ConfKer ν n) (symTr (ν := ν) (n := n))
    (symTr_comm (ν := ν) (n := n)) (symTr_sq_le (ν := ν) (n := n)) p fun _ => V
  rw [dyadicProd_const, Finset.prod_const, Finset.card_range] at h1
  refine (le_of_pow_le_pow (by positivity) h1).trans_eq ?_
  exact trace_dyadicPow_mul_comm (K := ConfKer ν n) (symTr (ν := ν) (n := n))
    (symTr_comm (ν := ν) (n := n)) p (star V) V

/-- **The gas with a waiting state is bounded by the gas without a passage** between the torus and the
state, with a field on the two boxes. -/
theorem waitTrace_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {θ : ℝ}
    {G₁ G₂ : Plane → ℝ≥0∞} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hB₁ : ∀ x, G₁ x ≤ B) (hB₂ : ∀ x, G₂ x ≤ B) {f : Plane → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) {ω : Plane → ℝ≥0∞} (hω : Measurable ω) {A A' : Set Plane}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') {a S : ℝ≥0∞}
    (hGA : ∀ x, ENNReal.ofReal (Real.exp (f x)) * G₁ x = a * ind A x)
    (hGA' : ∀ x, G₂ x = a * ind A' x * ENNReal.ofReal (Real.exp (f x)))
    (ha : a ≤ 1) (haS : a * S ≤ 1) (hS : (volume.restrict (cell L)) A ≤ S)
    (hS' : (volume.restrict (cell L)) A' ≤ S)
    (hω2 : ∀ x, 1 + a * ind A x + 4 * a * ind A' x ≤ ω x ^ 2) {b : ℝ≥0∞} (hb : 1 + 3 * a * S ≤ b ^ 2)
    (m n : ℕ) (hmn : Real.exp (2 * h * (n ^ 2 * m)) ≤ 2) (q : ℕ) :
    waitTrace v L h θ G₁ G₂ m n (2 ^ (q + 3) - 1) ≤
      symTr (dyadicPow (q + 2) (stepKer (siteM L Unit) (isWeight_halfBoltz hv L (2 * h) m n)
        (measurable_freeStep₂ L h hf hω (b * ENNReal.ofReal θ)))) := by
  have hv₁ := measurable_tiltedStep hL hh θ hG₁ hG₂ hf
  have hv₂ := measurable_freeRoot L h hf hω (b * ENNReal.ofReal θ)
  have he := isWeight_halfBoltz (σ := Unit) hv L (2 * h) m n
  rw [waitTrace_eq hv hL hh θ hG₁ hG₂ hf, rightProd_const, ← dyadicPow_eq_pw]
  refine (symTr_pow_le _ (q + 2)).trans ?_
  -- two steps with the tilt
  let g : Site Unit → Site Unit → ℝ≥0∞ := fun ξ η =>
    ∫⁻ ζ, tiltedStep L h θ G₁ G₂ f ξ ζ * tiltedStep L h θ G₁ G₂ f η ζ ∂siteM L Unit
  have hg : Measurable (Function.uncurry g) := by
    refine Measurable.lintegral_prod_right' (f := fun r : (Site Unit × Site Unit) × Site Unit =>
      tiltedStep L h θ G₁ G₂ f r.1.1 r.2 * tiltedStep L h θ G₁ G₂ f r.1.2 r.2) ?_
    exact (hv₁.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hv₁.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨C, hC, hle⟩ := exists_tiltedStep_le hL hh θ hB hB₁ hB₂ hM
  have hgC : ∀ ξ η, g ξ η ≤ C * C * siteM L Unit univ := fun ξ η =>
    (lintegral_mono fun ζ => mul_le_mul' (hle ξ ζ) (hle η ζ)).trans (by rw [lintegral_const])
  have hfin : symTr (dyadicPow (q + 2) (stepKer (siteM L Unit) he hg)) ≠ ∞ :=
    symTr_step_ne_top he (halfBoltz_le_one v L (by positivity) m) hg
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC) (measure_ne_top (siteM L Unit) univ)) hgC (q + 2)
  rw [rootKer_mul_star he hv₁ hg fun _ _ => rfl]
  exact symTr_step_mono he hv₁ hv₂ hg (measurable_freeStep₂ L h hf hω _) (fun _ _ => rfl)
    (lintegral_freeRoot hf hω _) (𝓔 := IsTight)
    (fun e hem het Φ hΦ => tilted_mono hL hh hG₁ hG₂ hf hω hA hA' hGA hGA' ha haS hS hS' hω2 hb e hem
      het Φ hΦ) (isTight_halfBoltz v L (by positivity) m hmn) q hfin

end BoseGas2D.Gas.WaitUpper
