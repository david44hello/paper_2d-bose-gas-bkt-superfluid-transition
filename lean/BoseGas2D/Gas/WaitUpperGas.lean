-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitUpperStep

/-!
# The gas with a waiting state as a trace

The partition function with a waiting state is the trace over the symmetric states of a power of the
step of all particles. The tilt does not change it, because its factors cancel along each loop.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds RareArms Chessboard

section General

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}

/-- The trace of a power of a step with the weight before the step, as a gas of legs. -/
theorem symTr_roots {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {g : Y → Y → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (j : ℕ) :
    symTr (rightProd j fun _ => rootKer ν he hg) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∫⁻ ξ : Fin n → Fin (j + 1) → Y,
        (∏ i, legProd (fun _ => g) (ξ i) (ξ (π i))) * ∏ k, e (fun i => ξ i k)
          ∂(Measure.pi fun _ => Measure.pi fun _ => ν) := by
  rw [symTr_rightProd]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hm : Measurable fun ξ : Fin n → Fin (j + 1) → Y =>
      (∏ i, legProd (fun _ => g) (ξ i) (ξ (π i))) * ∏ k, e (fun i => ξ i k) := by
    refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
      measurable_legProd (fun _ => hg) (measurable_pi_apply _) (measurable_pi_apply _))
      (Finset.measurable_fun_prod _ fun k _ => he.measurable.comp ?_)
    fun_prop
  rw [lintegral_swap n _ hm]
  refine lintegral_congr fun X => ?_
  simp only [rootKer_val, Finset.prod_mul_distrib, legProd]
  have h1 : ∏ k : Fin (j + 1), e (fun i => X k i) =
      (∏ k : Fin j, e (X k.castSucc)) * e (X (Fin.last j)) :=
    Fin.prod_univ_castSucc fun k => e (X k)
  rw [h1, Finset.prod_comm (s := Finset.univ (α := Fin n))]
  simp only [Function.comp_apply]
  ring

omit [MeasurableSpace Y] in
/-- A tilt changes the weight of a leg by factors at its positions. -/
theorem legProd_tilt (g : Y → Y → ℝ≥0∞) (u u' : Y → ℝ≥0∞) {j : ℕ} (ξ ξ' : Fin (j + 1) → Y) :
    legProd (fun _ => fun x y => u x * g x y * u' y) ξ ξ' =
      ((∏ k, u (ξ k)) * ((∏ k : Fin j, u' (ξ k.succ)) * u' (ξ' 0))) * legProd (fun _ => g) ξ ξ' := by
  rw [Fin.prod_univ_castSucc]
  simp only [legProd, Finset.prod_mul_distrib]
  ring

omit [MeasurableSpace Y] in
/-- The factors of a tilt cancel along the loops. -/
theorem prod_legProd_tilt (g : Y → Y → ℝ≥0∞) {u u' : Y → ℝ≥0∞} (hu : ∀ x, u x * u' x = 1) {j : ℕ}
    (π : Equiv.Perm (Fin n)) (ξ : Fin n → Fin (j + 1) → Y) :
    ∏ i, legProd (fun _ => fun x y => u x * g x y * u' y) (ξ i) (ξ (π i)) =
      ∏ i, legProd (fun _ => g) (ξ i) (ξ (π i)) := by
  simp_rw [legProd_tilt]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp π fun i => u' (ξ i 0), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have h1 : ∀ i, (∏ k, u (ξ i k)) * ((∏ k : Fin j, u' (ξ i k.succ)) * u' (ξ i 0)) = 1 := by
    intro i
    rw [mul_comm (∏ k : Fin j, u' (ξ i k.succ)), ← Fin.prod_univ_succ fun k => u' (ξ i k),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => hu _
  rw [Finset.prod_eq_one fun i _ => h1 i, one_mul]

end General

/-! ### The interaction -/

theorem sitePair_eq (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (ξ η : Site Unit) :
    Gas.sitePair v L m ξ η = pairPot v L m ξ η := by
  rcases ξ with x | s <;> rcases η with y | s' <;> simp [Gas.sitePair]

theorem siteEnergy_eq (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (Z : Fin n → Site Unit) :
    siteEnergy v L m Z = pairSum (pairPot v L m) Z := by
  unfold siteEnergy pairSum
  simp_rw [sitePair_eq]

theorem prod_nextSite (g : Site Unit → Site Unit → ℝ≥0∞) {j : ℕ} (z z' : Fin (j + 1) → Site Unit) :
    ∏ k, g (z k) (nextSite z z' k) = legProd (fun _ => g) z z' := by
  rw [Fin.prod_univ_castSucc, legProd]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hk : ((k.castSucc : Fin (j + 1)) : ℕ) < j := k.isLt
    rw [nextSite, dite_eq_left hk]
    rfl
  · have hj : ¬((Fin.last j : Fin (j + 1)) : ℕ) < j := by simp
    rw [nextSite, dite_eq_right hj]

/-- The Boltzmann factors of all times. -/
theorem prod_boltz (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n j : ℕ} (Z : Fin n → Fin (j + 1) → Site Unit) :
    ∏ k, halfBoltz v L (2 * h) m (fun i => Z i k) =
      ENNReal.ofReal (Real.exp (-h * ∑ k, siteEnergy v L m fun i => Z i k)) := by
  unfold halfBoltz
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [siteEnergy_eq]
  ring

theorem exp_tilt_mul (f : Plane → ℝ) (ξ : Site Unit) :
    ENNReal.ofReal (Real.exp (tilt f ξ)) * ENNReal.ofReal (Real.exp (-tilt f ξ)) = 1 := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]

/-- **The gas with a waiting state as the trace of a power**, with any tilt. -/
theorem waitTrace_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (θ : ℝ)
    {G₁ G₂ : Plane → ℝ≥0∞} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) {f : Plane → ℝ}
    (hf : Measurable f) (m n j : ℕ) : waitTrace v L h θ G₁ G₂ m n j =
      symTr (rightProd j fun _ => rootKer (siteM L Unit) (isWeight_halfBoltz hv L (2 * h) m n)
        (measurable_tiltedStep hL hh θ hG₁ hG₂ hf)) := by
  have hg := measurable_waitStep hL hh θ hG₁ hG₂
  rw [symTr_roots]
  unfold waitTrace
  congr 1
  rw [waitMeasure_eq, ← lintegral_finsetSum]
  · refine lintegral_congr fun Z => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [prod_boltz]
    congr 1
    refine Eq.trans ?_ (prod_legProd_tilt (waitStep L h θ G₁ G₂) (exp_tilt_mul f) π Z).symm
    unfold links
    exact Finset.prod_congr rfl fun i _ => prod_nextSite _ _ _
  · intro π _
    refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
      measurable_legProd (fun _ => measurable_tiltedStep hL hh θ hG₁ hG₂ hf) (measurable_pi_apply _)
        (measurable_pi_apply _)) (Finset.measurable_fun_prod _ fun k _ =>
          (isWeight_halfBoltz hv L (2 * h) m n).measurable.comp ?_)
    fun_prop

end BoseGas2D.Gas.WaitUpper
