-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FlagProbabilityMarks
public import BoseGas2D.Gas.FlagProbabilityMeasurable

/-!
# The mean value of the bound for the flags

The bound for the flags is at most a finite sum over pairs `V'' ⊆ V' ⊆ V` of measurable functions, the
indicators of the events that all boxes in `V''` fail. The binomial formula gives the sum of their means.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FlagProbability

open Planar (Vertex)

/-- The binomial formula for pairs of subsets. -/
theorem sum_pairs {κ : Type*} [DecidableEq κ] (V : Finset κ) (q₁ q₂ q₃ : ℝ) :
    ∑ p ∈ V.powerset.sigma fun V' => V'.powerset,
      q₁ ^ (V.card - p.1.card) * q₂ ^ (p.1.card - p.2.card) * q₃ ^ p.2.card =
        (q₃ + q₂ + q₁) ^ V.card := by
  rw [Finset.sum_sigma, ← Finset.sum_pow_mul_eq_add_pow]
  refine Finset.sum_congr rfl fun V' _ => ?_
  rw [← Finset.sum_pow_mul_eq_add_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun V'' _ => by ring

variable {v : ℝ → ℝ≥0∞} {ρ L ν ν' c₁ C₂ J q₁ q₂ : ℝ} {m K M₁ k n j : ℕ} [NeZero k]

open Classical in
theorem flagBound_le {h : ℝ} (P Q : Fin n → Fin (j + 1) → Plane) (b : Fin n → Plane)
    (hM : MarkBound c₁ C₂ q₂ (121 ^ 2) (2 * M₁) J K) (hL : 0 < L) (hν : ν' ≤ ν) (hν' : ν' < 1)
    (hJ : 0 < J) (hμ : J ≤ ρ * (L / k) ^ 2) (hq₁ : 0 ≤ q₁) (V : Finset (Vertex k)) :
    flagBound v k (L / k) h (guardRadius ρ) ν (J / (ρ * (L / k) ^ 2)) q₁ m K M₁ V P Q b ≤
      ∑ p ∈ V.powerset.sigma fun V' => V'.powerset,
        ENNReal.ofReal (q₁ ^ (V.card - p.1.card) * q₂ ^ (p.1.card - p.2.card)) *
          if ∀ x ∈ p.2.image vertexBox, ¬IsReserved v ρ L h ν' c₁ C₂ m P Q b x then 1 else 0 := by
  unfold flagBound
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_sigma]
  refine Finset.sum_le_sum fun V' hV' => ?_
  refine (Finset.sum_congr rfl fun σ _ => (?_ : _ = ENNReal.ofReal (q₁ ^ (V.card - V'.card)) *
      (ENNReal.ofReal (markWeight (J / (ρ * (L / k) ^ 2)) σ) *
        if ∀ x ∈ V', (strongMarked v k (L / k) h (guardRadius ρ) ν m K P Q b σ x).card < 2 * M₁ then 1
          else 0))).trans_le ?_
  · by_cases hσ : ∀ x ∈ V', (strongMarked v k (L / k) h (guardRadius ρ) ν m K P Q b σ x).card < 2 * M₁
    · rw [ite_eq_left hσ, ite_eq_left hσ, mul_one, mul_comm]
    · rw [ite_eq_right hσ, ite_eq_right hσ, mul_zero, mul_zero]
  rw [← Finset.mul_sum]
  set W := V'.filter fun x => IsReserved v ρ L h ν' c₁ C₂ m P Q b (vertexBox x) with hW
  have hWV : W ⊆ V' := Finset.filter_subset _ _
  have hcard : V'.card - (V' \ W).card = W.card := by
    have h2 := Finset.card_sdiff_add_card_eq_card hWV
    omega
  have hfail : ∀ x ∈ (V' \ W).image vertexBox, ¬IsReserved v ρ L h ν' c₁ C₂ m P Q b x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_sdiff, hW, Finset.mem_filter, not_and] at hy
    exact hy.2 hy.1
  calc _ ≤ ENNReal.ofReal (q₁ ^ (V.card - V'.card)) * ENNReal.ofReal (q₂ ^ W.card) := by
        gcongr
        exact sum_marks_le P Q b hM hL hν hν' hJ hμ V'
    _ = ENNReal.ofReal (q₁ ^ (V.card - V'.card) * q₂ ^ (V'.card - (V' \ W).card)) *
          if ∀ x ∈ (V' \ W).image vertexBox, ¬IsReserved v ρ L h ν' c₁ C₂ m P Q b x then 1 else 0 := by
        rw [ite_eq_left hfail, mul_one, hcard, ENNReal.ofReal_mul (pow_nonneg hq₁ _)]
    _ ≤ _ := Finset.single_le_sum (f := fun V'' : Finset (Vertex k) =>
          ENNReal.ofReal (q₁ ^ (V.card - V'.card) * q₂ ^ (V'.card - V''.card)) *
            if ∀ x ∈ V''.image vertexBox, ¬IsReserved v ρ L h ν' c₁ C₂ m P Q b x then 1 else 0)
        (fun _ _ => zero_le) (Finset.mem_powerset.2 Finset.sdiff_subset)

open Classical in
theorem measurable_allFail (hv : Measurable v) (h : ℝ) {r : ℕ} (hr : 2 * (j + 1) ≤ r)
    (U : Finset (Fin 2 → ZMod k)) : Measurable fun w : Legs n r => (if ∀ x ∈ U,
      ¬IsReserved v ρ L h ν' c₁ C₂ m (fun i => firstArm hr (w i)) (fun i => secondArm hr (w i))
        (fun i => secondAnchor hr (w i)) x then 1 else 0 : ℝ≥0∞) := by
  have hP : Measurable fun (w : Legs n r) (i : Fin n) => firstArm hr (w i) := by
    unfold firstArm; fun_prop
  have hQ : Measurable fun (w : Legs n r) (i : Fin n) => secondArm hr (w i) := by
    unfold secondArm; fun_prop
  have hb : Measurable fun (w : Legs n r) (i : Fin n) => secondAnchor hr (w i) := by
    unfold secondAnchor; fun_prop
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [ofPred_forall]
  exact MeasurableSet.biInter (Finset.countable_toSet U) fun x _ =>
    (measurableSet_isReserved hv ρ L h ν' c₁ C₂ m x hP hQ hb).compl

open Classical in
/-- **The mean value of the bound for the flags.** -/
theorem gridMean_flagBound_le (hv : Measurable v) {T h q₃ : ℝ} {r : ℕ} (hr : 2 * (j + 1) ≤ r)
    (hM : MarkBound c₁ C₂ q₂ (121 ^ 2) (2 * M₁) J K) (hL : 0 < L) (hν : ν' ≤ ν) (hν' : ν' < 1)
    (hJ : 0 < J) (hμ : J ≤ ρ * (L / k) ^ 2) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃)
    (hE : ∀ U : Finset (Fin 2 → ZMod k), gridMean v L T m (fun w : Legs n r => if ∀ x ∈ U,
      ¬IsReserved v ρ L h ν' c₁ C₂ m (fun i => firstArm hr (w i)) (fun i => secondArm hr (w i))
        (fun i => secondAnchor hr (w i)) x then 1 else 0) ≤ ENNReal.ofReal (q₃ ^ U.card))
    (V : Finset (Vertex k)) :
    gridMean v L T m (fun w : Legs n r =>
      flagBound v k (L / k) h (guardRadius ρ) ν (J / (ρ * (L / k) ^ 2)) q₁ m K M₁ V
        (fun i => firstArm hr (w i)) (fun i => secondArm hr (w i)) fun i => secondAnchor hr (w i)) ≤
      ENNReal.ofReal ((q₃ + q₂ + q₁) ^ V.card) := by
  refine (gridMean_mono v L T m fun w => flagBound_le (fun i => firstArm hr (w i))
    (fun i => secondArm hr (w i)) (fun i => secondAnchor hr (w i)) hM hL hν hν' hJ hμ hq₁ V).trans ?_
  rw [gridMean_sum hv L T m _ (fun p : (_ : Finset (Vertex k)) × Finset (Vertex k) =>
      ENNReal.ofReal (q₁ ^ (V.card - p.1.card) * q₂ ^ (p.1.card - p.2.card)))
    fun p _ => measurable_allFail hv h hr _, ← sum_pairs V q₁ q₂ q₃,
    ENNReal.ofReal_sum_of_nonneg fun p _ => by positivity]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ q₁ ^ (V.card - p.1.card) * q₂ ^ (p.1.card - p.2.card)),
    ← Finset.card_image_of_injective p.2 (vertexBox_injective k)]
  gcongr
  exact hE _

end BoseGas2D.Gas.FlagProbability
