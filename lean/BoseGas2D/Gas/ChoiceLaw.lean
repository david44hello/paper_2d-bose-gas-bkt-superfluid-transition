-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceErase

/-!
# The law of the mask

The masses of the masks are divided by the total mass, and the constants are chosen.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Choice

open Planar

/-! ### Masses and probabilities -/

section Law

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A finite family of masses with a positive total mass gives a probability measure. -/
theorem exists_probability {ρ : A → ℝ≥0∞} {W : ℝ≥0∞} (hW : ∑ m, ρ m = W) (h0 : W ≠ 0) (ht : W ≠ ⊤) :
    ∃ μ : Measure A, IsProbabilityMeasure μ ∧
      (∀ (S : Set A) [DecidablePred (· ∈ S)], μ S * W = ∑ m, ρ m * if m ∈ S then 1 else 0) ∧
      ∀ F : A → ℝ, (∀ m, 0 ≤ F m) →
        ENNReal.ofReal (∫ m, F m ∂μ) * W = ∑ m, ρ m * ENNReal.ofReal (F m) := by
  classical
  have h1 : ∑ m, ρ m / W = 1 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, hW, ENNReal.mul_inv_cancel h0 ht]
  let P := PMF.ofFintype (fun m => ρ m / W) h1
  have h2 : ∀ x : ℝ≥0∞, x / W * W = x := fun x => ENNReal.div_mul_cancel h0 ht
  have h3 : ∀ m, P.toMeasure {m} = ρ m / W := fun m => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]; rfl
  have h4 : ∀ m, ρ m / W ≠ ⊤ := fun m => ENNReal.div_ne_top (ne_top_of_le_ne_top ht
    (hW ▸ Finset.single_le_sum (f := ρ) (fun _ _ => zero_le) (Finset.mem_univ m))) h0
  refine ⟨P.toMeasure, PMF.toMeasure.isProbabilityMeasure P, fun S _ => ?_, fun F hF => ?_⟩
  · rw [PMF.toMeasure_apply_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m ∈ S
    · rw [indicator_of_mem hm, if_pos hm, mul_one]; exact h2 _
    · rw [indicator_of_notMem hm, if_neg hm, mul_zero, zero_mul]
  · have : IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P
    rw [integral_fintype Integrable.of_finite,
      ENNReal.ofReal_sum_of_nonneg fun m _ => smul_nonneg measureReal_nonneg (hF m), Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_eq_mul, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, h3,
      ENNReal.ofReal_toReal (h4 m), mul_right_comm, h2]

end Law

theorem condVariance_nonneg {N : ℕ} [NeZero N] (M : ℕ) (m : Mask N) : 0 ≤ condVariance M m := by
  unfold condVariance coinMean
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem currentAffinity_nonneg {N : ℕ} [NeZero N] (M : ℕ) (m : Mask N) (b b' : Vertex N) :
    0 ≤ currentAffinity M m b b' := by
  unfold currentAffinity
  exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-! ### The constants -/

/-- The bound for the weights of the cells. -/
theorem weight_loss_le {M : ℕ} {η θ : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (hθ : 0 ≤ θ)
    (h : 4 * M * η ≤ θ ^ 4) :
    1 - ENNReal.ofReal (1 - η) ^ (4 * M) ≤ ENNReal.ofReal θ ^ 4 := by
  have h1 : 1 - (4 * M : ℕ) * η ≤ (1 - η) ^ (4 * M) := by
    have := one_add_mul_le_pow (a := -η) (by linarith) (4 * M)
    calc _ = 1 + (4 * M : ℕ) * -η := by ring
      _ ≤ _ := this
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow hθ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast at h1
  linarith

/-- The sum of the three bounds for the erased edges. -/
theorem erasure_sum_le {M M₁ : ℕ} {lam' τ θ p : ℝ} (hl0 : 0 < lam') (hl1 : lam' ≤ 1) (hτ : 0 ≤ τ)
    (hθ : 0 ≤ θ) (h : 2 ^ M * (1 - lam' / 2) ^ M₁ + (2 * θ + M * (2 * τ)) ≤ p) :
    2 ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ +
      (2 * ENNReal.ofReal θ + M * ENNReal.ofReal (2 * τ)) ≤ ENNReal.ofReal p := by
  have c1 : (2 : ℝ≥0∞) ^ M * ENNReal.ofReal (1 - lam' / 2) ^ M₁ =
      ENNReal.ofReal (2 ^ M * (1 - lam' / 2) ^ M₁) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_ofNat]
  have c2 : (2 : ℝ≥0∞) * ENNReal.ofReal θ = ENNReal.ofReal (2 * θ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have c3 : (M : ℝ≥0∞) * ENNReal.ofReal (2 * τ) = ENNReal.ofReal (M * (2 * τ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have c4 : 0 ≤ 2 ^ M * (1 - lam' / 2) ^ M₁ :=
    mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  rw [c1, c2, c3, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add c4 (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

section Setup

variable {n N : ℕ} [NeZero N] {M K M₁ : ℕ} {s r₀ ν lam lam' τ η θ p : ℝ}
  {h : Fin (n + 1) → Plane → ℝ≥0∞} {a : Fin (n + 1) → Fin 2 → ℤ} {J : Edge N → Finset (Fin (n + 1))}

/-- The three properties of the law of the mask. -/
def IsLaw (M : ℕ) (p s r₀ : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (J : Edge N → Finset (Fin (n + 1)))
    (μ : Measure (Mask N)) : Prop :=
  (∀ S : Finset (Edge N), (∀ e ∈ S, J e ≠ ∅) → μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card) ∧
  (∀ g : (Fin (n + 1) → Plane) → ℝ, Measurable g → (∀ y (σ : Equiv.Perm (Fin (n + 1)))
    (u : Fin (n + 1) → Fin 2 → ℤ), g (fun i => y (σ i) + period (N * s) (u i)) = g y) →
    ENNReal.ofReal (∫ m, condVariance M m ∂μ) * ∫⁻ y, exclusionDensity (N * s) r₀ h y ≤
      ∫⁻ y, exclusionDensity (N * s) r₀ h y *
        ENNReal.ofReal ((∑ i, y i 0 / (N * s) - g y) ^ 2)) ∧
  ∀ (b b' : Vertex N) (z : Plane), ENNReal.ofReal (s ^ 2 / 4) ≤ volume (region N s b b' z) →
    ENNReal.ofReal ((if b = b' then μ.real {m | m (b, .east) = false} else
        ∫ m, currentAffinity M m b b' ∂μ) / 32) *
      (n ! * ∫⁻ y, exclusionDensity (N * s) r₀ h y) ≤
    selfOverlap N s b b' z (exclusionDensity (N * s) r₀ h)

/-- Without mass every law with few erased edges is admitted. -/
theorem isLaw_dirac (hp : 0 < p) (hW : ∫⁻ y, exclusionDensity (N * s) r₀ h y = 0) :
    IsLaw M p s r₀ h J (Measure.dirac fun _ => false) := by
  refine ⟨fun S _ => ?_, fun g _ _ => ?_, fun b b' z _ => ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · simp
    · have : Measure.real (Measure.dirac fun _ : Edge N => false) {m | ∀ e ∈ S, m e = true} = 0 := by
        rw [measureReal_def, Measure.dirac_apply, indicator_of_notMem]
        · rfl
        · intro hc
          simpa using hc e he
      rw [this]; positivity
  · rw [hW, mul_zero]; exact zero_le
  · rw [hW, mul_zero, mul_zero]; exact zero_le

/-- The law of the mask for given constants. -/
theorem IsSetup.exists_law (H : IsSetup M K M₁ s r₀ ν lam lam' τ η h a J) (hp : 0 < p) (hη : 0 ≤ η)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hMη : 4 * M * η ≤ θ ^ 4)
    (hsum : 2 ^ M * (1 - lam' / 2) ^ M₁ + (2 * θ + M * (2 * τ)) ≤ p) :
    ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ IsLaw M p s r₀ h J μ := by
  classical
  by_cases hW0 : ∫⁻ y, exclusionDensity (N * s) r₀ h y = 0
  · exact ⟨Measure.dirac fun _ => false, inferInstance, isLaw_dirac hp hW0⟩
  have hWt : ∫⁻ y, exclusionDensity (N * s) r₀ h y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (lintegral_exclusionDensity_le_one _ _ H.data.measurable H.data.finite)
  have G := H.isGood
  obtain ⟨μ, hμ, h1, h2⟩ := exists_probability G.mass hW0 hWt
  refine ⟨μ, hμ, fun S hS => ?_, fun g hg hgp => ?_, fun b b' z hz => ?_⟩
  · have e1 := H.sum_erased_le (θ := ENNReal.ofReal θ) (ENNReal.ofReal_le_one.2 hθ1)
      (weight_loss_le hη (H.small.trans (by norm_num)) hθ hMη) S hS
    have e2 := erasure_sum_le H.lam_pos H.lam_one H.tau_nonneg hθ hsum
    have e3 := (le_of_eq (h1 {m | ∀ e ∈ S, m e = true})).trans
      (e1.trans (mul_le_mul_left (pow_le_pow_left' e2 S.card) _))
    have e4 : μ {m | ∀ e ∈ S, m e = true} ≤ ENNReal.ofReal p ^ S.card :=
      (ENNReal.mul_le_mul_iff_left hW0 hWt).1 e3
    rw [← ENNReal.ofReal_pow hp.le] at e4
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) e4
  · rw [h2 _ fun m => condVariance_nonneg M m]
    exact G.wind g hg hgp
  · refine le_trans (le_of_eq ?_) (G.overlap b b' z hz)
    rw [div_eq_mul_one_div, mul_comm _ (1 / 32 : ℝ), ENNReal.ofReal_mul (by norm_num), mul_assoc]
    congr 1
    rw [mul_left_comm]
    congr 1
    by_cases hb : b = b'
    · simp only [overlapWeight, hb, if_true]
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), h1]
      exact Finset.sum_congr rfl fun m _ => rfl
    · simp only [overlapWeight, hb, if_false]
      exact h2 _ fun m => currentAffinity_nonneg M m b b'

/-- The assumptions hold for a small ratio `r₀/s`. -/
theorem isSetup_of_small (hD : IsChoiceData N K M₁ s r₀ (τ / (8 * M)) lam h a J) (hN : 4 ≤ N)
    (hM : 1 ≤ M) (hs : 0 < s) (hr : 0 < r₀) (hl0 : 0 < lam') (hl : lam' ≤ lam) (hl1 : lam' ≤ 1)
    (hτ : 0 < τ) (hη : η = 2 * τ) (hη1 : η ≤ 1 / 16) (hrs : r₀ ≤ τ / (16 * (K + 1)) * s) :
    IsSetup M K M₁ s r₀ (τ / (8 * M)) lam lam' τ η h a J := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  set ε : ℝ := τ / (16 * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεK : ε * (16 * (K + 1)) = τ := by rw [hε]; field_simp
  have hε1 : 16 * ε ≤ τ := by nlinarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hrs' : r₀ * s ≤ ε * s ^ 2 := by nlinarith
  have hr1 : r₀ ≤ s := by nlinarith
  have hr2 : r₀ ^ 2 ≤ ε * s ^ 2 := by nlinarith
  exact
    { data := hD
      four_le := hN
      one_le := hM
      side := hs
      range := hr
      range_le := by nlinarith
      nu_nonneg := by positivity
      lam_pos := hl0
      lam_le := hl
      lam_one := hl1
      loss := by
        have e1 : 4 * (M : ℝ) * (τ / (8 * M) * s ^ 2) = τ / 2 * s ^ 2 := by field_simp; ring
        rw [e1]
        nlinarith
      total := by
        have e1 : (K : ℝ) * (16 * r₀ ^ 2) ≤ K * (16 * (ε * s ^ 2)) := by gcongr
        have e2 : (K : ℝ) * (16 * ε) ≤ τ := by nlinarith
        have e4 : (K : ℝ) * (16 * ε) * s ^ 2 ≤ τ * s ^ 2 := by gcongr
        rw [hη]
        linarith
      small := hη1 }

end Setup

/-- The choice lemma with the region and the folded density of this folder. -/
theorem exists_law (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ lam : ℝ, 0 < lam → ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ K : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (N n : ℕ) [NeZero N] (s r₀ : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞)
        (a : Fin (n + 1) → Fin 2 → ℤ) (J : Edge N → Finset (Fin (n + 1))), 4 ≤ N → 0 < s → 0 < r₀ →
        r₀ ≤ ε * s → IsChoiceData N K M₁ s r₀ ν lam h a J →
          ∃ μ : Measure (Mask N), IsProbabilityMeasure μ ∧ IsLaw M p s r₀ h J μ := by
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  set θ : ℝ := p / 6 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 6 := by rw [hθ]; linarith
  have hθ4 : θ ^ 4 ≤ θ / 6 ^ 3 := by
    calc θ ^ 4 = θ * θ ^ 3 := by ring
      _ ≤ θ * (1 / 6) ^ 3 := by gcongr
      _ = _ := by ring
  set τ : ℝ := θ ^ 4 / (8 * M) with hτ
  have hτ0 : 0 < τ := by positivity
  have hMτ : 8 * M * τ = θ ^ 4 := by rw [hτ]; field_simp
  have hτ1 : 2 * τ ≤ 1 / 16 := by nlinarith
  refine ⟨τ / (8 * M), by positivity, fun lam hlam => ?_⟩
  have hl0 : 0 < min lam 1 := lt_min hlam one_pos
  have hl1 : min lam 1 ≤ 1 := min_le_right _ _
  obtain ⟨M₂, hM₂⟩ := exists_pow_lt_of_lt_one (show 0 < p / 3 / 2 ^ M by positivity)
    (show 1 - min lam 1 / 2 < 1 by linarith)
  obtain ⟨M₁, hM₁1, hM₁⟩ : ∃ M₁ : ℕ, 1 ≤ M₁ ∧ (1 - min lam 1 / 2) ^ M₁ < p / 3 / 2 ^ M :=
    ⟨M₂ + 1, by omega, lt_of_le_of_lt
      (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ M₂)) hM₂⟩
  refine ⟨M₁, hM₁1, fun K => ⟨τ / (16 * (K + 1)), by positivity,
    fun N n _ s r₀ h a J hN hs hr hrs hD => ?_⟩⟩
  have H := isSetup_of_small (η := 2 * τ) hD hN hM hs hr hl0 (min_le_left _ _) hl1 hτ0 rfl hτ1 hrs
  refine H.exists_law hp (by positivity) hθ0.le (by linarith) (by linarith) ?_
  have d1 : 2 ^ M * (1 - min lam 1 / 2) ^ M₁ ≤ p / 3 := by
    have := mul_le_mul_of_nonneg_left hM₁.le (show (0 : ℝ) ≤ 2 ^ M by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have d2 : M * (2 * τ) = θ ^ 4 / 4 := by rw [← hMτ]; ring
  rw [d2]
  linarith

end BoseGas2D.Gas.Choice
