-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.FieldBoundScale
import BoseGas2D.Gas.TiltPriceSum

/-!
# The price of a logarithmic tilt
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The distance of two boxes on the torus, in units of the side. -/
def boxDist {k : ℕ} (c c' : Fin 2 → ZMod k) : ℕ := Finset.univ.sup fun i => (c i - c' i).valMinAbs.natAbs

/-- **Logarithmic tilt.** There is a smooth periodic function `f` with the values `F` on the box `c` and `0`
on the box `c'`, `F ≈ λ log(1 + dist)`, such that the field `|∇f|²` together with a field of the order `u`
on the two boxes changes the free energy by at most the order `1 + λ² log(1 + dist)`. -/
theorem exists_tilt_price {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ A C K ρ₁ : ℝ, 0 < A ∧ 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (k : ℕ) (c c' : Fin 2 → ZMod k) (lam : ℝ), L₁ ≤ L → 0 < k →
        K ≤ (L / k) ^ 2 * energyScale ρ → (L / k) ^ 2 * energyScale ρ ≤ 4 * K → 0 < lam → lam ≤ 1 / A →
          ∃ (f : Plane → ℝ) (F : ℝ), ContDiff ℝ 3 f ∧ (∀ x (u : Fin 2 → ℤ), f (x + period L u) = f x) ∧
            lam * Real.log (1 + boxDist c c') - A * lam ≤ F ∧ 0 ≤ F ∧
            (∀ x, boxOf L k x = c → f x = F) ∧ (∀ x, boxOf L k x = c' → f x = 0) ∧
            ∀ m n : ℕ, 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
              fieldTrace v L T m n (fun X => ∑ i, ‖fderiv ℝ f (X i)‖ ^ 2 +
                  energyScale ρ * boxCount L k {c, c'} X) ≤
                Real.exp (C * (ρ / T) * (1 + lam ^ 2 * Real.log (1 + boxDist c c'))) *
                  fieldTrace v L T m n 0 := by
  obtain ⟨C₀, K, ρa, hC₀, hK1, hρa, h⟩ := exists_field_bound hv 2 (by norm_num)
  refine ⟨30, C₀ * (4 * K + 1280), K, min (Real.exp (-3)) ρa, by norm_num, by positivity, hK1,
    by positivity, fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨hu, -, -⟩ := FieldBound.low_facts hρ (hρ1.trans_le (min_le_left _ _)) hT
  obtain ⟨L₁, hL₁, h⟩ := h ρ T hρ (hρ1.trans_le (min_le_right _ _)) hT
  refine ⟨L₁, hL₁, fun L k c c' lam hL hk hK hK4 hlam hlam1 => ?_⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le hL
  refine ⟨TiltPrice.tilt L lam (boxDist c c') c,
    lam * TiltPrice.cutoff (TiltPrice.level (boxDist c c')) 1, TiltPrice.contDiff_tilt _ _ _ _,
    TiltPrice.tilt_periodic hL0 _ _ _, ?_, mul_nonneg hlam.le (TiltPrice.cutoff_nonneg _ _),
    fun x hx => TiltPrice.tilt_of_mem _ _ _ _ hx, fun x hx => TiltPrice.tilt_of_far _ _ _ ?_,
    fun m n hm hn => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left
      (TiltPrice.cutoff_one_ge (TiltPrice.level (boxDist c c'))) hlam.le
    unfold TiltPrice.level at h1 ⊢
    linarith
  · rw [hx, TiltPrice.sep_comm]
    exact le_rfl
  · exact TiltPrice.tilt_price hv.measurable hL0 hT.1 hρ hu hC₀ hK1 hK hK4 hlam hlam1 m n _ c c'
      fun B hB => h L m n k B hL hm hn hk hK hB

end BoseGas2D.Gas
