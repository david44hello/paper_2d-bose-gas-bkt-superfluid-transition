-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions
import BoseGas2D.Gas.LoopBoundsHeat
import BoseGas2D.Gas.IdealRegionForm
import BoseGas2D.Gas.InsertionCutoff
import BoseGas2D.Gas.SausageHeat
import BoseGas2D.Gas.Transition

/-!
# The occupation of the constant orbital in the superfluid phase

The occupation of the constant orbital is `L⁻² ∫∫ γ(x,y) dx dy` over the cell. The upper power bound for
`γ` makes it smaller than every fixed fraction of the number of particles in large samples.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas

namespace ConstantOrbital

open LoopBounds

/-- A decreasing power of the distance is at most a small constant plus a multiple of a heat kernel. -/
private theorem rpow_le {L C ν R : ℝ} (hL : 0 < L) (hC : 0 < C) (hν : 0 < ν) (hR : 0 < R) (z : Plane) :
    ENNReal.ofReal (C * (1 + torusNorm L z) ^ (-ν)) ≤ ENNReal.ofReal (C * (1 + R) ^ (-ν)) +
      ENNReal.ofReal (C * (4 * Real.pi * R ^ 2 * Real.exp (1 / 4))) * pheat L (R ^ 2) z := by
  have h0 : 0 ≤ torusNorm L z := Real.iInf_nonneg fun u => norm_nonneg _
  rcases le_total R (torusNorm L z) with h | h
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    gcongr C * ?_
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  · refine le_add_left ?_
    obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL z
    have h1 : ENNReal.ofReal (heat (R ^ 2) (z + period L u)) ≤ pheat L (R ^ 2) z := by
      unfold pheat
      exact ENNReal.le_tsum (f := fun u => ENNReal.ofReal (heat (R ^ 2) (z + period L u))) u
    refine le_trans ?_ (mul_le_mul_right h1 _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 + torusNorm L z) ^ (-ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h3 : 1 ≤ 4 * Real.pi * R ^ 2 * Real.exp (1 / 4) * heat (R ^ 2) (z + period L u) := by
      unfold heat
      rw [show 4 * Real.pi * R ^ 2 * Real.exp (1 / 4) * ((4 * Real.pi * R ^ 2)⁻¹ *
          Real.exp (-‖z + period L u‖ ^ 2 / (4 * R ^ 2))) =
          Real.exp (1 / 4) * Real.exp (-‖z + period L u‖ ^ 2 / (4 * R ^ 2)) by
        field_simp, ← Real.exp_add, Real.one_le_exp_iff, ← hu]
      have h4 : torusNorm L z ^ 2 / (4 * R ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      rw [neg_div]
      linarith
    calc C * (1 + torusNorm L z) ^ (-ν) ≤ C * 1 := by gcongr
      _ ≤ C * (4 * Real.pi * R ^ 2 * Real.exp (1 / 4) * heat (R ^ 2) (z + period L u)) := by gcongr
      _ = _ := by ring

private theorem lintegral_pheat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (x : Plane) :
    ∫⁻ y in cell L, pheat L t (y - x) = 1 := by
  have := Sausage.isProbabilityMeasure_heatLaw ht
  have h := IdealRegion.lintegral_cell_pheat_eq hL t x (F := fun _ => 1) measurable_const fun _ _ => rfl
  simpa using h

end ConstantOrbital

open ConstantOrbital LoopBounds

/-- Where the low-temperature estimates hold, the occupation `L⁻² ∫∫ γ` of the constant orbital is at most
`ε N` in all large samples of density close to `ρ`. -/
theorem IsSuperfluidPhase.constant_orbital {v : ℝ → ℝ≥0∞} {ρ T : ℝ} (hρ : 0 < ρ) (h : IsSuperfluidPhase v ρ T) :
    ∀ ε : ℝ, 0 < ε → ∃ δ L₀ : ℝ, 0 < δ ∧ 0 < L₀ ∧
      ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
        ∫⁻ x in cell L, ∫⁻ y in cell L, ENNReal.ofReal (densityMatrix v L T n x y).re ≤
          ENNReal.ofReal (ε * (n + 1 : ℕ) * L ^ 2) := by
  intro ε hε
  obtain ⟨_, _, C, _, ν, δ, L₁, _, _, hC, _, hν, hδ, hL₁, H⟩ := h
  -- the radius
  have hlim : Tendsto (fun R : ℝ => C * (1 + R) ^ (-ν)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hν).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul C
  obtain ⟨R, hR, hRC⟩ := ((eventually_gt_atTop 0).and
    (hlim.eventually_le_const (by positivity : 0 < ε * ρ / 4))).exists
  set A := C * (4 * Real.pi * R ^ 2 * Real.exp (1 / 4)) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min δ (ρ / 2), max L₁ (√(4 * A / (ε * ρ))), by positivity, lt_max_of_lt_left hL₁,
    fun n L hL hn => ?_⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  have hLsq : 0 < L ^ 2 := by positivity
  have hAL : A ≤ ε * ρ / 4 * L ^ 2 := by
    have h1 : 4 * A / (ε * ρ) ≤ L ^ 2 := (Real.sqrt_le_left hL0.le).1 ((le_max_right _ _).trans hL)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hN : ρ / 2 * L ^ 2 ≤ (n + 1 : ℕ) := by
    have h1 := (abs_le.1 (hn.trans (min_le_right _ _))).1
    have h2 : ρ / 2 ≤ ((n + 1 : ℕ) : ℝ) / L ^ 2 := by linarith
    exact (le_div_iff₀ hLsq).1 h2
  obtain ⟨-, -, hγ⟩ := H n L ((le_max_left _ _).trans hL) (hn.trans (min_le_left _ _))
  have hpoint : ∀ x y, ENNReal.ofReal (densityMatrix v L T n x y).re ≤
      ENNReal.ofReal (ε * ρ / 4) + ENNReal.ofReal A * pheat L (R ^ 2) (y - x) := fun x y => by
    have h1 := (hγ x (y - x)).2.2
    rw [add_sub_cancel] at h1
    exact (ENNReal.ofReal_le_ofReal h1).trans ((rpow_le hL0 hC hν hR _).trans (by gcongr))
  have hinner : ∀ x, ∫⁻ y in cell L, ENNReal.ofReal (densityMatrix v L T n x y).re ≤
      ENNReal.ofReal (ε * ρ / 2 * L ^ 2) := fun x => by
    calc _ ≤ ∫⁻ y in cell L, (ENNReal.ofReal (ε * ρ / 4) + ENNReal.ofReal A * pheat L (R ^ 2) (y - x)) :=
          lintegral_mono (hpoint x)
      _ = ENNReal.ofReal (ε * ρ / 4) * ENNReal.ofReal (L ^ 2) + ENNReal.ofReal A := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, LoopBounds.volume_cell hL0,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pheat hL0 (by positivity), mul_one]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hA0.le]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ ∫⁻ _ in cell L, ENNReal.ofReal (ε * ρ / 2 * L ^ 2) := lintegral_mono hinner
    _ = ENNReal.ofReal (ε * ρ / 2 * L ^ 2 * L ^ 2) := by
      rw [setLIntegral_const, LoopBounds.volume_cell hL0, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hN hε.le])

/-- **The constant orbital.** Let `v` be as in Theorem 1.1. There is `ρ₀ > 0`, depending on `v` only, such
that for every density `0 < ρ < ρ₀` and every temperature `0 < T ≤ ρ / (ℓ log ℓ)`, `ℓ = log (1/ρ)`, the
occupation `L⁻² ∫∫ γ(x,y) dx dy` of the constant orbital is `o(N)`: for every `ε > 0` it is at most `ε N` in
all samples with `L ≥ L₀` and `|N / L² - ρ| ≤ δ`. Here `δ` and `L₀` may depend on `v`, `ρ`, `T` and `ε`. -/
theorem constant_orbital {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ < ρ₀ →
      ∀ T, 0 < T → T ≤ ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ))) →
        ∀ ε : ℝ, 0 < ε → ∃ δ L₀ : ℝ, 0 < δ ∧ 0 < L₀ ∧
          ∀ (n : ℕ) (L : ℝ), L₀ ≤ L → |((n + 1 : ℕ) : ℝ) / L ^ 2 - ρ| ≤ δ →
            ∫⁻ x in cell L, ∫⁻ y in cell L, ENNReal.ofReal (densityMatrix v L T n x y).re ≤
              ENNReal.ofReal (ε * (n + 1 : ℕ) * L ^ 2) := by
  obtain ⟨ρ₀, _, c, hρ₀, -, -, hc, H⟩ := two_phases hv
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ0 T hT hTle => IsSuperfluidPhase.constant_orbital hρ ?_⟩
  obtain ⟨c', C, ν, δ, L₀, hc', hC, hν, hδ, hL₀, h⟩ := (H ρ hρ hρ0).2.1 T hT hTle
  exact ⟨c * T / ρ, c', C, 1 / 2, ν, δ, L₀, by positivity, hc', hC, by norm_num, hν, hδ, hL₀, h⟩

end BoseGas2D.Gas
