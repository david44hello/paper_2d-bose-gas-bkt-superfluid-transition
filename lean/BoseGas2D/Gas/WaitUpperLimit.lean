-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.TiltLimit
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundStep
import BoseGas2D.Gas.TiltLimitSum
import BoseGas2D.Gas.TrialBasic

/-!
# The gas with a waiting state: from the time grid to the limit

A bound by the partition functions with a tilt on the time grid, one for each number of waiting
particles, gives in the limit a bound by the partition functions with the field `|∇f|²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.WaitUpper

/-- `W p` is a quantity on the grid with `2^p` steps, `w i` the weight of `i` waiting particles. The
function `g` stands for `f` or `-f`. -/
theorem exists_le_of_tilt {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)) (a : ℝ) {f g : Plane → ℝ} (hg : ContDiff ℝ 3 g)
    (hgp : ∀ x (u : Fin 2 → ℤ), g (x + period L u) = g x)
    (hfg : ∀ x, ‖fderiv ℝ g x‖ = ‖fderiv ℝ f x‖) {W : ℕ → ℝ≥0∞} {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : ∃ p₀ : ℕ, ∀ p ≥ p₀, W (p + 1) ≤ ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (w i) *
      tiltTrace L (1 / T / 2 ^ (p + 1)) (n - i) (2 ^ p - 1)
        (fun X => energy v L m X - a * boxCount L k B X) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, W p ≤ ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), w i *
      fieldTrace v L T m (n - i) (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X) + ε) := by
  obtain ⟨p₁, hp₁⟩ := hW
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hU : ∀ i, IsPotential L fun X : Fin (n - i) → Plane =>
      energy v L m X - a * boxCount L k B X := fun i =>
    FieldBound.isPotential_sub (FieldBound.isPotential_energy hv.measurable L m (n - i))
      (FieldBound.isPotential_const_mul (FieldBound.isPotential_boxCount hL k B (n - i)) a)
  set η : ℕ → ℝ := fun i => ε / ((n + 1) * (w i + 1)) with hη
  have hη0 : ∀ i, 0 < η i := fun i => by have := hw i; positivity
  choose q hq using fun i => tiltTrace_le_boseTrace hL (hU i) hg hgp ht (hη0 i)
  have hfield : ∀ i, boseTrace L (n - i) (fun X => energy v L m X - a * boxCount L k B X -
      ∑ l, ‖fderiv ℝ g (X l)‖ ^ 2) (1 / T) = fieldTrace v L T m (n - i)
        (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X) := fun i => by
    unfold fieldTrace
    congr 1
    funext X
    simp only [hfg]
    ring
  refine ⟨max p₁ ((Finset.range (n + 1)).sup q) + 1, fun p hp => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have hr1 : p₁ ≤ r := (le_max_left _ _).trans (Nat.le_of_succ_le_succ hp)
  have hr2 : ∀ i ∈ Finset.range (n + 1), q i ≤ r := fun i hi =>
    (Finset.le_sup hi).trans ((le_max_right _ _).trans (Nat.le_of_succ_le_succ hp))
  refine (hp₁ r hr1).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1), ENNReal.ofReal (w i) *
      tiltTrace L (1 / T / 2 ^ (r + 1)) (n - i) (2 ^ r - 1)
        (fun X => energy v L m X - a * boxCount L k B X) g ≤
      ENNReal.ofReal (w i * fieldTrace v L T m (n - i)
        (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X)) +
        ENNReal.ofReal (ε / (n + 1)) := fun i hi => by
    have h1 := hq i r (hr2 i hi)
    rw [hfield i] at h1
    have h2 : w i * η i ≤ ε / (n + 1) := by
      have h3 : 0 ≤ w i := hw i
      rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h3 hε.le, mul_pos hε (by positivity : (0 : ℝ) < n + 1)]
    calc _ ≤ ENNReal.ofReal (w i) * ENNReal.ofReal (fieldTrace v L T m (n - i)
          (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X) + η i) := by gcongr
      _ = ENNReal.ofReal (w i * fieldTrace v L T m (n - i)
          (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X) + w i * η i) := by
        rw [← ENNReal.ofReal_mul (hw i), mul_add]
      _ ≤ _ := ENNReal.ofReal_add_le.trans (by gcongr)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hnn : ∀ i ∈ Finset.range (n + 1), 0 ≤ w i * fieldTrace v L T m (n - i)
      (fun X => ∑ l, ‖fderiv ℝ f (X l)‖ ^ 2 + a * boxCount L k B X) := fun i _ => by
    obtain ⟨M, hM⟩ := TiltLimit.exists_isSmooth hL hg hgp
    rw [← hfield i]
    exact mul_nonneg (hw i) (boseTrace_pos hL (TiltLimit.isPotential_tiltV hM hgp (hU i)) ht).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.ofReal_add (Finset.sum_nonneg hnn) hε.le]
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  field_simp

end BoseGas2D.Gas.WaitUpper
