-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
import BoseGas2D.Gas.TrialBasicRegions

/-!
# First properties of the partition functions

Comparison of the trace with the trial sums, Hölder's inequality in the field, products of regions.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The trace is at most the supremum over trial functions on the whole torus. -/
theorem boseTrace_le_region {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (boseTrace L n U t) ≤ boseRegion L n univ U t := by
  by_cases htop : boseRegion L n univ U t = ∞
  · rw [htop]; exact le_top
  refine ENNReal.ofReal_le_of_le_toReal (TrialBasic.boseTrace_le_of_family hL hU ht ?_)
  intro r φ hφ hG ho
  have hn := fun a => TrialBasic.isNice_of_isTrial (hφ a)
  refine (ENNReal.ofReal_le_iff_le_toReal htop).1 ?_
  refine le_trans (le_of_eq ?_) (TrialBasic.le_regionTrace (fun a => ⟨hφ a, hG a⟩)
    (TrialBasic.isBessel_of_orthonormal hL hn ho))
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  exact (TrialBasic.peierlsTerm_of_norm_one (by simpa using ho a a)).symm

/-- The trace is at least every trial sum. -/
theorem boseRegion_le_trace {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) (D : Set Plane) :
    boseRegion L n D U t ≤ ENNReal.ofReal (boseTrace L n U t) := by
  refine TrialBasic.regionTrace_le fun r ξ h hb => ENNReal.ofReal_le_ofReal ?_
  exact TrialBasic.sum_peierlsTerm_le hL hU ht (fun a => TrialBasic.isNice_of_isTrial (h a).1)
    (fun a => (h a).2) hb

theorem boseTrace_pos {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) : 0 < boseTrace L n U t :=
  TrialBasic.trace_pos hL hU ht

/-- The region partition function decreases in the potential, where the trial functions live. -/
theorem boseRegion_anti {L : ℝ} (hL : 0 < L) {n : ℕ} {U U' : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (hU' : IsPotential L U') {t : ℝ} (ht : 0 < t) {D : Set Plane}
    (h : ∀ X, (∀ i, X i ∈ D) → U X ≤ U' X) : boseRegion L n D U' t ≤ boseRegion L n D U t := by
  refine TrialBasic.regionTrace_le fun r ξ hξ hb => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (TrialBasic.le_regionTrace hξ hb)
  obtain ⟨B, hB⟩ := hU.bounded
  obtain ⟨B', hB'⟩ := hU'.bounded
  refine Finset.sum_le_sum fun a _ => TrialBasic.peierlsTerm_anti ht ?_
  refine TrialBasic.formEnergy_mono hL (TrialBasic.isNice_of_isTrial (hξ a).1) hU.measurable hB
    hU'.measurable hB' fun X hX => h X fun i => ?_
  by_contra hi
  exact hX (TrialBasic.isTrial_eq_zero (hξ a).1 hi)

/-- **Hölder's inequality in the field.** The logarithm of the partition function is convex in the
potential, for any number of potentials with weights that add up to one. -/
theorem boseTrace_convex {L : ℝ} (hL : 0 < L) {n : ℕ} {α : Type*} [Fintype α]
    {U : α → (Fin n → Plane) → ℝ} (hU : ∀ a, IsPotential L (U a)) {t : ℝ} (ht : 0 < t)
    {θ : α → ℝ} (hθ : ∀ a, 0 ≤ θ a) (hθ1 : ∑ a, θ a = 1) :
    boseTrace L n (fun X => ∑ a, θ a * U a X) t ≤ ∏ a, boseTrace L n (U a) t ^ θ a := by
  refine TrialBasic.boseTrace_le_of_family hL (TrialBasic.isPotential_convex hU θ) ht ?_
  intro r φ hφ hG ho
  have hn := fun a => TrialBasic.isNice_of_isTrial (hφ a)
  have h1 : ∀ x, Real.exp (-t * formEnergy L (fun X => ∑ a, θ a * U a X) (φ x)) =
      ∏ a, Real.exp (-t * formEnergy L (U a) (φ x)) ^ θ a := fun x => by
    rw [TrialBasic.formEnergy_convex hL (fun a => (hU a).measurable) (fun a => (hU a).bounded) hθ1
      (hn x), Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  simp_rw [h1]
  refine (TrialBasic.sum_prod_rpow_le (fun a x => Real.exp_pos _) hθ hθ1).trans ?_
  refine Finset.prod_le_prod₀ (fun a _ => Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le) _) fun a _ => ?_
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le)
    (TrialBasic.sum_exp_le hL (hU a) ht hn hG ho) (hθ a)

/-- The partition function does not change when the potential is translated. -/
theorem boseTrace_translate {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) (z : Plane) :
    boseTrace L n (fun X => U fun i => X i + z) t = boseTrace L n U t := by
  refine le_antisymm (TrialBasic.trace_translate_le hL hU ht z) ?_
  have h := TrialBasic.trace_translate_le hL (TrialBasic.isPotential_translate hU z) ht (-z)
  simpa only [neg_add_cancel_right] using h

/-- **Two regions at a positive distance.** Particles in disjoint regions form product states. Summed
over the number of particles in the first region they give at most the partition function of the whole
system, when the potential energies add up on such configurations. -/
theorem sum_region_mul_region_le {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) {D₁ D₂ : Set Plane} (hD : Disjoint D₁ D₂)
    (hm₁ : MeasurableSet D₁) (hm₂ : MeasurableSet D₂)
    (U₁ : ∀ i, (Fin i → Plane) → ℝ) (U₂ : ∀ i, (Fin i → Plane) → ℝ)
    (h₁ : ∀ i, IsPotential L (U₁ i)) (h₂ : ∀ i, IsPotential L (U₂ i))
    (hsum : ∀ (i j : ℕ) (hij : i + j = n) (X : Fin i → Plane) (Y : Fin j → Plane),
      (∀ a, X a ∈ D₁) → (∀ a, Y a ∈ D₂) →
        U (fun a => (Fin.append X Y : Fin (i + j) → Plane) (Fin.cast hij.symm a)) ≤ U₁ i X + U₂ j Y) :
    ∑ i ∈ Finset.range (n + 1), boseRegion L i D₁ (U₁ i) t * boseRegion L (n - i) D₂ (U₂ (n - i)) t ≤
      ENNReal.ofReal (boseTrace L n U t) := by
  have hij : ∀ i : Fin (n + 1), (i : ℕ) + (n - i) = n := fun i =>
    Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)
  rw [Finset.sum_range]
  refine TrialBasic.sum_boseRegion_mul_le hL ht hU hD Fin.val_injective
    (fun i => finSumFinEquiv.trans (finCongr (hij i))) (fun i => h₁ i) (fun i => h₂ (n - i)) ?_
  intro i X hX hY
  refine le_trans (le_of_eq (congrArg U (funext fun j => ?_))) (hsum i (n - i) (hij i) _ _ hX hY)
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.trans (finCongr (hij i))).surjective j
  rcases p with a | b
  · simp
  · simp

end BoseGas2D.Gas
