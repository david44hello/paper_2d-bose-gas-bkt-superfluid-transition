-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.TiltLimitFold
import BoseGas2D.Gas.TiltLimitSum

/-!
# Conjugation of the heat kernel with a real function

The kernel `∫ p_h(y - x) p_h(x' - y) exp(f(x) + f(x') - 2 f(y)) dy` is the product of the heat operator
conjugated with `exp f` and its adjoint. A product of many such steps acts, as the mesh tends to zero,
like the heat flow with the additional field `|∇f|²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas

/-- Two steps of the heat kernel of length `h` on the torus with the tilt `f`. -/
def tiltStep (L h : ℝ) (f : Plane → ℝ) (x x' : Plane) : ℝ≥0∞ :=
  ∫⁻ y in cell L, ENNReal.ofReal (periodicHeat L h (y - x) * periodicHeat L h (x' - y) *
    Real.exp (f x + f x' - 2 * f y))

/-- The weight of a closed or open leg with the step kernel `G`. -/
def stepLeg (G : Plane → Plane → ℝ≥0∞) {j : ℕ} (w w' : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  ∏ k, G (w k) (nextPoint w w' k)

/-- The partition function of `n` bosons on the time grid with `j + 1` double steps of length `2 h`, with
the tilt `f` and the potential energy `U`. -/
def tiltTrace (L h : ℝ) (n j : ℕ) (U : (Fin n → Plane) → ℝ) (f : Plane → ℝ) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → Fin (j + 1) → Plane,
    (∑ π : Equiv.Perm (Fin n), links (stepLeg (tiltStep L h f)) π w) *
      ENNReal.ofReal (Real.exp (-(2 * h) * ∑ k, U fun i => w i k)) ∂(Measure.pi fun _ => cellLegs L j)

namespace TiltLimit

open Unfold

/-- The step on the torus is the sum of the step in the plane over all shifts. -/
private theorem tiltStep_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {f : Plane → ℝ} (hf : Continuous f)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) (x x' : Plane) :
    tiltStep L h f x x' = ∑' u : Fin 2 → ℤ, planeStep f h x (x' + period L u) := by
  set g : Plane → ℝ≥0∞ := fun y => ENNReal.ofReal (periodicHeat L h (x' - y)) *
    ENNReal.ofReal (Real.exp (f x + f x' - 2 * f y)) with hg
  have hgm : Measurable g := by
    have h1 : Measurable fun y => ENNReal.ofReal (periodicHeat L h (x' - y)) :=
      (measurable_ofReal_periodicHeat hL hh).comp (by fun_prop)
    exact h1.mul (by fun_prop)
  have hgp : ∀ y u, g (y + period L u) = g y := by
    intro y u
    have h1 : x' - (y + period L u) = x' - y + period L (-u) := by
      rw [period_neg, sub_add_eq_sub_sub, sub_eq_add_neg (x' - y)]
    simp only [hg]
    rw [hfp, h1, periodicHeat_add_period]
  have h1 : tiltStep L h f x x' = ∫⁻ y in cell L, ENNReal.ofReal (periodicHeat L h (y - x)) * g y := by
    unfold tiltStep
    refine lintegral_congr fun y => ?_
    simp only [hg]
    rw [ENNReal.ofReal_mul (mul_nonneg (periodicHeat_nonneg hh L _) (periodicHeat_nonneg hh L _)),
      ENNReal.ofReal_mul (periodicHeat_nonneg hh L _), mul_assoc]
  rw [h1, ← lintegral_heat_fold hL hh x hgm hgp]
  unfold planeStep
  rw [← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun y => ?_
  simp only [hg]
  rw [ofReal_periodicHeat hL hh, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => ?_
  rw [hfp, add_sub_right_comm x' (period L u) y]

private theorem measurable_planeStep {h M : ℝ} (hh : 0 < h) {f : Plane → ℝ} (hf : IsSmooth f M) :
    Measurable (Function.uncurry (planeStep f h)) := by
  have h1 : Function.uncurry (planeStep f h) = fun p : Plane × Plane =>
      ENNReal.ofReal (heat (2 * h) (p.2 - p.1) * midMean f h p.1 p.2) :=
    funext fun p => planeStep_eq hf hh p.1 p.2
  rw [h1]
  have h2 : Measurable fun p : Plane × Plane => heat (2 * h) (p.2 - p.1) := by fun_prop
  exact (h2.mul (measurable_midMean hf h)).ennreal_ofReal

private theorem planeStep_add_period {L h M : ℝ} (hh : 0 < h) {f : Plane → ℝ} (hf : IsSmooth f M)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) (u : Fin 2 → ℤ) (x y : Plane) :
    planeStep f h (x + period L u) (y + period L u) = planeStep f h x y := by
  rw [planeStep_eq hf hh, planeStep_eq hf hh, add_sub_add_right_eq_sub]
  congr 2
  unfold midMean
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have h1 : (2⁻¹ : ℝ) • (x + period L u + (y + period L u)) + √(h / 2) • w =
      (2⁻¹ : ℝ) • (x + y) + √(h / 2) • w + period L u := by module
  simp only [h1, hfp]

/-- The trace on the torus in terms of the kernels of the plane. -/
private theorem tiltTrace_eq {L h M : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ}
    {U : (Fin n → Plane) → ℝ} (hU : IsPotential L U) {f : Plane → ℝ} (hf : IsSmooth f M)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) (j : ℕ) :
    tiltTrace L h n j U f = (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
      ∫⁻ X, iterK volume (tiltK f U h) j X (fun i => (X ∘ π) i + period L (u i))
        ∂Slab.cellConf L n := by
  have hmain := lintegral_links_eq (n := n) hL (T := tiltStep L h f) (G := planeStep f h)
    (measurable_planeStep hh hf) (planeStep_add_period hh hf hfp)
    (tiltStep_eq hL hh hf.contDiff.continuous hfp) (hU.measurable_exp (-(2 * h)))
    (fun u X => hU.isInv_exp (-(2 * h)) 1 u X) j
  unfold tiltTrace
  refine congrArg _ (Eq.trans (lintegral_congr fun w => ?_) hmain)
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  rfl

/-- A constant in the potential gives a factor. -/
private theorem tiltTrace_add_const (L h : ℝ) (n j : ℕ) (U : (Fin n → Plane) → ℝ) (f : Plane → ℝ)
    (c : ℝ) : tiltTrace L h n j U f =
      ENNReal.ofReal (Real.exp (2 * h * (j + 1) * c)) * tiltTrace L h n j (fun X => U X + c) f := by
  unfold tiltTrace
  rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr fun w => ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end TiltLimit

open TiltLimit in
/-- **Limit of the grid with a tilt.** -/
theorem tiltTrace_le_boseTrace {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {f : Plane → ℝ} (hf : ContDiff ℝ 3 f)
    (hfp : ∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) {t : ℝ} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, tiltTrace L (t / 2 ^ (p + 1)) n (2 ^ p - 1) U f ≤
      ENNReal.ofReal (boseTrace L n (fun X => U X - ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2) t + ε) := by
  obtain ⟨M, hM⟩ := exists_isSmooth hL hf hfp
  obtain ⟨B, hB⟩ := hU.bounded
  -- a constant makes the potential with the field nonnegative
  set c : ℝ := B + n * M ^ 2 with hc
  have hUc : IsPotential L fun X => U X + c := by
    have h1 := FieldBound.isPotential_sub hU (FieldBound.isPotential_const L n (-c))
    simpa only [sub_neg_eq_add] using h1
  have hVc : (tiltV f fun X => U X + c) = fun X => tiltV f U X + c := by
    funext X
    unfold tiltV
    ring
  have hV := isPotential_tiltV hM hfp hU
  have hV0 : ∀ X, 0 ≤ tiltV f (fun X => U X + c) X := fun X => by
    have h1 := abs_le.1 (hB X)
    have h2 := sum_gradSq_le hM X
    unfold tiltV
    linarith
  obtain ⟨p₀, hp₀⟩ := exists_trace_le hL hM hUc.measurable (isPotential_tiltV hM hfp hUc) hV0 ht
    (mul_pos (Real.exp_pos (-(c * t))) hε)
  refine ⟨p₀, fun p hp => ?_⟩
  have h1 := hp₀ p hp
  have hh := stepH_pos ht p
  rw [← tiltTrace_eq hL hh hUc hM hfp, hVc, Slab.boseTrace_add_const hV ht c] at h1
  have h2 : 2 * stepH t p * (((2 ^ p - 1 : ℕ) : ℝ) + 1) * c = c * t := by
    rw [two_mul_stepH, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    field_simp
    ring
  change tiltTrace L (stepH t p) n (2 ^ p - 1) U f ≤ _
  rw [tiltTrace_add_const L (stepH t p) n (2 ^ p - 1) U f c, h2]
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_add, ← mul_assoc, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end BoseGas2D.Gas
