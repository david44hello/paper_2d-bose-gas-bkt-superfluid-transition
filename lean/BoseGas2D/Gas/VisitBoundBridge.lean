-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.UnfoldLegs

/-!
# Bridges through a rare test

A bound on the density of the end point of the free walks in a set `S` gives a bound on the bridges
whose middle part lies in `S`, by the semigroup property of the heat kernel.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.VisitBound

open Unfold

theorem measurable_steps (h : ℝ) (r : ℕ) : Measurable fun w : Fin (r + 1) → Plane =>
    ∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc)) :=
  Finset.measurable_prod _ fun k _ => by fun_prop

/-- The bridge as an integral over the start of its middle part. -/
theorem bridgeIntegral_eq (h σ₁ σ₂ : ℝ) (r : ℕ) {f : (Fin (r + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) (x x' : Plane) :
    bridgeIntegral h σ₁ σ₂ r f x x' = ∫⁻ a, ENNReal.ofReal (heat σ₁ (a - x)) *
      walkIntegral h a fun w : Fin (r + 1) → Plane =>
        ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * f w := by
  have h1 := measurable_steps h r
  have h2 : Measurable fun w : Fin (r + 1) → Plane =>
      ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) := by fun_prop
  have h3 : Measurable fun w : Fin (r + 1) → Plane => ENNReal.ofReal (heat σ₁ (w 0 - x)) := by
    fun_prop
  unfold bridgeIntegral walkIntegral
  have h4 : Measurable fun w : Fin (r + 1) → Plane => ENNReal.ofReal (heat σ₁ (w 0 - x)) *
      (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
        ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * f w := ((h3.mul h1).mul h2).mul hf
  have h5 : Measurable fun w : Fin (r + 1) → Plane =>
      (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
        (ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * f w) := h1.mul (h2.mul hf)
  rw [volume_pi, lintegral_pi_cons _ h4]
  refine lintegral_congr fun a => ?_
  have h6 : Measurable fun Q : Fin r → Plane => (Fin.cons a Q : Fin (r + 1) → Plane) := by
    fun_prop
  have h7 : Measurable fun Q : Fin r → Plane =>
      (∏ k : Fin r, ENNReal.ofReal (heat h ((Fin.cons a Q : Fin (r + 1) → Plane) k.succ -
        (Fin.cons a Q : Fin (r + 1) → Plane) k.castSucc))) *
        (ENNReal.ofReal (heat σ₂ (x' - (Fin.cons a Q : Fin (r + 1) → Plane) (Fin.last r))) *
          f (Fin.cons a Q)) := h5.comp h6
  rw [lintegral_startLegs a r h5, ← lintegral_const_mul _ h7, ← volume_pi]
  refine lintegral_congr fun Q => ?_
  simp only [Fin.cons_zero]
  ring

/-- **Bridges through a rare test.** -/
theorem bridgeIntegral_rare_le {L h g σ₁ σ₂ : ℝ} {r : ℕ} {S : Set (Fin (r + 1) → Plane)}
    (hS : IsRareTest L h g S) (hh : 0 < h) (hr : 1 ≤ r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x x' : Plane) :
    bridgeIntegral h σ₁ σ₂ r (S.indicator 1) x x' ≤
      ENNReal.ofReal (Real.exp (-g) * heat (σ₁ + 2 * (r * h) + σ₂) (x' - x)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht : 0 < 2 * (r * h) := by positivity
  have hg : 0 ≤ Real.exp (-g) := (Real.exp_pos _).le
  rw [bridgeIntegral_eq h σ₁ σ₂ r (measurable_one.indicator hS.measurable)]
  have h1 : ∀ a, walkIntegral h a (fun w : Fin (r + 1) → Plane =>
      ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * S.indicator 1 w) ≤
        ENNReal.ofReal (Real.exp (-g)) * ENNReal.ofReal (heat (2 * (r * h) + σ₂) (x' - a)) := by
    intro a
    have h2 := hS.rare a (fun z => ENNReal.ofReal (heat σ₂ (x' - z))) (by fun_prop)
    have h3 : (fun w : Fin (r + 1) → Plane =>
        ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * S.indicator 1 w) =
        fun w => S.indicator (fun w => ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r)))) w := by
      funext w
      by_cases hw : w ∈ S <;> simp [hw]
    rw [h3]
    refine h2.trans (le_of_eq ?_)
    rw [← lintegral_heat_mul_heat ht hσ₂, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul hg, mul_assoc]
  calc _ ≤ ∫⁻ a, ENNReal.ofReal (heat σ₁ (a - x)) * (ENNReal.ofReal (Real.exp (-g)) *
        ENNReal.ofReal (heat (2 * (r * h) + σ₂) (x' - a))) := by
        gcongr with a
        exact h1 a
    _ = ENNReal.ofReal (Real.exp (-g)) * ∫⁻ a, ENNReal.ofReal (heat σ₁ (a - x)) *
        ENNReal.ofReal (heat (2 * (r * h) + σ₂) (x' - a)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        exact lintegral_congr fun a => by ring
    _ = _ := by
        rw [lintegral_heat_mul_heat hσ₁ (by positivity), ← ENNReal.ofReal_mul hg, add_assoc]

theorem bridgeIntegral_mono {h σ₁ σ₂ : ℝ} {r : ℕ} {f f' : (Fin (r + 1) → Plane) → ℝ≥0∞}
    (hf : ∀ w, f w ≤ f' w) (x x' : Plane) :
    bridgeIntegral h σ₁ σ₂ r f x x' ≤ bridgeIntegral h σ₁ σ₂ r f' x x' := by
  unfold bridgeIntegral
  gcongr with w
  exact hf w

/-- A bridge integral bounded by a series of bridge integrals of tests with other end times. -/
theorem bridgeIntegral_le_tsum {h σ₁ σ₂ σ₁' σ₂' : ℝ} {r : ℕ} {f : (Fin (r + 1) → Plane) → ℝ≥0∞}
    {c : ℕ → ℝ≥0∞} {S : ℕ → Set (Fin (r + 1) → Plane)} (hS : ∀ i, MeasurableSet (S i))
    {x x' : Plane}
    (hf : ∀ w, ENNReal.ofReal (heat σ₁ (w 0 - x)) *
      ENNReal.ofReal (heat σ₂ (x' - w (Fin.last r))) * f w ≤
        ∑' i, c i * (ENNReal.ofReal (heat σ₁' (w 0 - x)) *
          ENNReal.ofReal (heat σ₂' (x' - w (Fin.last r))) * (S i).indicator 1 w)) :
    bridgeIntegral h σ₁ σ₂ r f x x' ≤
      ∑' i, c i * bridgeIntegral h σ₁' σ₂' r ((S i).indicator 1) x x' := by
  have h1 := measurable_steps h r
  have h2 : Measurable fun w : Fin (r + 1) → Plane =>
      ENNReal.ofReal (heat σ₂' (x' - w (Fin.last r))) := by fun_prop
  have h3 : Measurable fun w : Fin (r + 1) → Plane => ENNReal.ofReal (heat σ₁' (w 0 - x)) := by
    fun_prop
  have h4 : ∀ i, Measurable fun w : Fin (r + 1) → Plane => ENNReal.ofReal (heat σ₁' (w 0 - x)) *
      (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
        ENNReal.ofReal (heat σ₂' (x' - w (Fin.last r))) * (S i).indicator 1 w := fun i =>
    ((h3.mul h1).mul h2).mul (measurable_one.indicator (hS i))
  unfold bridgeIntegral
  calc _ ≤ ∫⁻ w : Fin (r + 1) → Plane, ∑' i, c i * (ENNReal.ofReal (heat σ₁' (w 0 - x)) *
        (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
          ENNReal.ofReal (heat σ₂' (x' - w (Fin.last r))) * (S i).indicator 1 w) := by
        refine lintegral_mono fun w => ?_
        have h5 := mul_le_mul_right (hf w)
          (∏ k : Fin r, ENNReal.ofReal (heat h (w k.succ - w k.castSucc)))
        rw [← ENNReal.tsum_mul_left] at h5
        refine (le_of_eq ?_).trans (h5.trans (le_of_eq ?_))
        · ring
        · exact tsum_congr fun i => by ring
    _ = _ := by
        rw [lintegral_tsum fun i => ((h4 i).const_mul _).aemeasurable]
        exact tsum_congr fun i => lintegral_const_mul _ (h4 i)

/-- The paths of diameter larger than `i √δ`, for `i = 0` all paths. -/
def longSet (δ : ℝ) (r i : ℕ) : Set (Fin (r + 1) → Plane) := {w | i = 0 ∨ IsLong (i * √δ) w}

theorem measurableSet_longSet {δ : ℝ} {r i : ℕ}
    (h : MeasurableSet {w : Fin (r + 1) → Plane | IsLong (i * √δ) w}) :
    MeasurableSet (longSet δ r i) :=
  (MeasurableSet.const (i = 0)).union h

/-- Two bounds at once, for the paths of a class that are long. -/
theorem bridgeIntegral_bin_le {L h g κ C σ₁ σ₂ : ℝ} {r : ℕ} {S : Set (Fin (r + 1) → Plane)}
    (hS : IsRareTest L h g S) (hg : 0 ≤ g) (hC : 0 ≤ C) (i : ℕ)
    (hl : IsRareTest L h (κ * (i : ℝ) ^ 2 - C) {w : Fin (r + 1) → Plane | IsLong (i * √(r * h)) w})
    (hh : 0 < h) (hr : 1 ≤ r) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (x x' : Plane) :
    bridgeIntegral h σ₁ σ₂ r ((S ∩ longSet (r * h) r i).indicator 1) x x' ≤
      ENNReal.ofReal (Real.exp (-((g + κ * (i : ℝ) ^ 2 - C) / 2)) *
        heat (σ₁ + 2 * (r * h) + σ₂) (x' - x)) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hheat : 0 ≤ heat (σ₁ + 2 * (r * h) + σ₂) (x' - x) := heat_nonneg (by positivity) _
  have h1 : bridgeIntegral h σ₁ σ₂ r ((S ∩ longSet (r * h) r i).indicator 1) x x' ≤
      ENNReal.ofReal (Real.exp (-g) * heat (σ₁ + 2 * (r * h) + σ₂) (x' - x)) :=
    (bridgeIntegral_mono (fun w => indicator_le_indicator_of_subset inter_subset_left
      (fun _ => zero_le) w) x x').trans (bridgeIntegral_rare_le hS hh hr hσ₁ hσ₂ x x')
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    push_cast
    linarith
  · have h2 : bridgeIntegral h σ₁ σ₂ r ((S ∩ longSet (r * h) r i).indicator 1) x x' ≤
        ENNReal.ofReal (Real.exp (-(κ * (i : ℝ) ^ 2 - C)) *
          heat (σ₁ + 2 * (r * h) + σ₂) (x' - x)) := by
      refine (bridgeIntegral_mono (fun w => indicator_le_indicator_of_subset ?_
        (fun _ => zero_le) w) x x').trans (bridgeIntegral_rare_le hl hh hr hσ₁ hσ₂ x x')
      intro w hw
      exact hw.2.resolve_left hi.ne'
    rcases le_total g (κ * (i : ℝ) ^ 2 - C) with h3 | h3
    · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      linarith
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      linarith

theorem exists_bin {δ : ℝ} (hδ : 0 < δ) {r : ℕ} (w : Fin (r + 1) → Plane) :
    ∃ i : ℕ, w ∈ longSet δ r i ∧ ∀ k k', ‖w k - w k'‖ ≤ (i + 1) * √δ := by
  classical
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have h : ∃ i : ℕ, ∀ k k', ‖w k - w k'‖ ≤ (i + 1) * √δ := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun p : Fin (r + 1) × Fin (r + 1) =>
      ‖w p.1 - w p.2‖).bddAbove
    obtain ⟨i, hi⟩ := exists_nat_ge (B / √δ)
    refine ⟨i, fun k k' => (hB ⟨(k, k'), rfl⟩).trans ?_⟩
    rw [div_le_iff₀ hs] at hi
    nlinarith
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
  · exact Or.inl h0
  · right
    have h1 := Nat.find_min h (Nat.sub_lt h0 one_pos)
    push Not at h1
    obtain ⟨k, k', h2⟩ := h1
    refine ⟨k, k', ?_⟩
    rwa [Nat.cast_pred h0, sub_add_cancel] at h2

end BoseGas2D.Gas.VisitBound
