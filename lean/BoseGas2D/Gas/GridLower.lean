-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Extraction
import BoseGas2D.Gas.FlagProbability
import BoseGas2D.Gas.FlagMix
import BoseGas2D.Gas.Defect
import BoseGas2D.Gas.GridLowerScales
import BoseGas2D.Gas.GridLowerAssembly

/-!
# Lower bounds on the time grid at low temperature

Proposition 8.1 and Proposition 6.1 together, on the time grid and for the truncated interaction.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- **Lower bounds on the grid.** For the winding with an absolute constant, for the one-particle
density matrix with the power `1/2`. -/
theorem exists_grid_lower {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c ρ₁ : ℝ, 0 < c ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T → ∃ c' L₁ : ℝ, 0 < c' ∧ 0 < L₁ ∧
      ∀ (L : ℝ) (m n : ℕ), L₁ ≤ L → 1 ≤ m → ρ * L ^ 2 / 2 ≤ n + 1 → (n + 1 : ℝ) ≤ 2 * ρ * L ^ 2 →
        ∃ p₀ : ℕ, ∀ p ≥ p₀,
          ENNReal.ofReal c * gridPart v L T m (2 ^ p - 1) (n + 1) ≤ gridSecond v L T m (2 ^ p - 1) (n + 1) ∧
          ∀ x z : Plane, ENNReal.ofReal (c' * (1 + torusNorm L z) ^ (-(1 / 2) : ℝ)) *
              gridPart v L T m (2 ^ p - 1) (n + 1) ≤ gridOpen v L T m (2 ^ p - 1) n x (x + z) := by
  -- the constants
  obtain ⟨M, pe, q, c, k₀, hM, hpe, hpe1, hq, hc, hmix⟩ := exists_flag_bounds (1 / 2) (by norm_num)
  obtain ⟨ν, hν, hext⟩ := exists_extraction M hM pe hpe hpe1
  obtain ⟨K, B, hK, hB, hprob⟩ := exists_flag_probability hv (ν / 2) q (half_pos hν) hq
  obtain ⟨M₁, -, hext⟩ := hext B hB
  obtain ⟨J, K₁, q₁, ρa, hJ, hq₁, hρa, hprob⟩ := hprob M₁
  obtain ⟨ε, η, hε, hη, hext⟩ := hext K₁ q₁ hq₁
  obtain ⟨R, hR⟩ := hv.finite_range
  have hR' : ∀ r, max R 1 < r → v r = 0 := fun r hr => hR r ((le_max_left _ _).trans_lt hr)
  have hR0 : 0 < max R 1 := lt_max_of_lt_right one_pos
  obtain ⟨ρb, hρb, -, hdef⟩ := exists_defect_bound (max R 1) K B η hR0 hK hB hη
  obtain ⟨ρc, hρc, hsmall⟩ := GridLower.exists_small_density K B ε (max R 1) hK hB hε
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  refine ⟨c, min ρa (min ρb ρc), hc, lt_min hρa (lt_min hρb hρc), fun ρ T hρ hρ1 hT => ?_⟩
  obtain ⟨h1, h2, h3⟩ : ρ < ρa ∧ ρ < ρb ∧ ρ < ρc := by simpa only [lt_min_iff] using hρ1
  have hsm := hsmall ρ hρ h3
  have hu := hsm.energy
  obtain ⟨L₁, hL₁, hprob⟩ := hprob ρ T hρ h1 hT
  obtain ⟨L₂, hL₂, hcells⟩ := GridLower.exists_cells hu hK0 (max 100 k₀)
  refine ⟨c * energyScale ρ / (512 * K), max L₁ L₂, by positivity, lt_max_of_lt_left hL₁,
    fun L m n hL hm hn1 hn2 => ?_⟩
  -- the cells
  obtain ⟨k, hk0, hk, hKs, hKs'⟩ := hcells L ((le_max_right _ _).trans hL)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have : NeZero k := ⟨hk.ne'⟩
  have hL0 : 0 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  obtain ⟨s, rfl⟩ : ∃ s, L = k * s := ⟨L / k, by field_simp⟩
  have hLk : (k : ℝ) * s / k = s := mul_div_cancel_left₀ _ hkR.ne'
  have hs0 : 0 < s := pos_of_mul_pos_right hL0 hkR.le
  rw [hLk] at hKs hKs'
  have hs1 : 1 ≤ s := hsm.one_le s hs0 hKs
  -- the time grid
  obtain ⟨q₀, hq₀, hlow, hup⟩ := GridLower.exists_dyadic (by positivity : 0 < s ^ 2 / B)
    (hsm.time s T hKs' hT)
  have hscale : IsScale ρ (k * s) K B k (1 / T / 2 ^ q₀) := by
    refine ⟨hk, ?_, ?_, ?_, ?_⟩ <;> rw [hLk]
    · exact hKs
    · exact hKs'
    · exact hlow
    · rwa [mul_div_assoc]
  obtain ⟨hJμ, p₁, hprob⟩ := hprob (k * s) m (n + 1) k q₀ ((le_max_left _ _).trans hL) hm
    (by exact_mod_cast hn1) (by exact_mod_cast hn2) hscale
  rw [hLk] at hJμ
  have hT0 : 0 < 1 / T := one_div_pos.2 hT.1
  obtain ⟨p₂, hfine⟩ := GridLower.exists_fine hT0 n m
  refine ⟨max q₀ (max p₁ p₂), fun P hP => ?_⟩
  obtain ⟨hP0, hP1, hP2⟩ : q₀ ≤ P ∧ p₁ ≤ P ∧ p₂ ≤ P := by simpa only [max_le_iff] using hP
  obtain ⟨hstep1, hfine⟩ := hfine P hP2
  obtain ⟨j', hj', hj, hstep⟩ := GridLower.steps_eq hq₀ hP0
  have hcast : (((2 ^ P - 1 : ℕ) : ℝ) + 1) = 2 ^ P := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    simp
  -- the weights
  have harm : IsArmScale v k s (1 / T / 2 ^ P) (guardRadius ρ) B ε η m j' := by
    refine GridLower.isArmScale_of hR' ((le_max_left _ _).trans hk0) hs0 (by positivity) hKs hsm
      ?_ ?_ fun a a' z z' ha ha' hz hz' => ?_
    · rw [hstep]
      exact hlow
    · rw [hstep, mul_div_assoc]
      exact hup
    · have h4 := hdef ρ hρ h2 (k * s) (1 / T / 2 ^ P) k j' hL0 (by positivity) hstep1
        ((le_max_left _ _).trans hk0) (by rw [hstep]; exact hscale) a a' z z'
      rw [hLk] at h4
      exact h4 ha ha' hz hz'
  have hμ : 0 < ρ * s ^ 2 := by positivity
  obtain ⟨w, hw1, hw2⟩ := hext v k n m j' s (1 / T / 2 ^ P) (guardRadius ρ) (J / (ρ * s ^ 2)) hv harm
    (by positivity) ((div_le_one hμ).2 hJμ)
  have hw : GridLower.IsExtraction v k s (1 / T / (((2 ^ P - 1 : ℕ) : ℝ) + 1)) (guardRadius ρ)
      (ν / 2) (J / (ρ * s ^ 2)) q₁ pe m j' n M K₁ M₁ w := by
    rw [hcast]
    exact ⟨hw1, fun A b => (hw2 A b).1, fun A b => (hw2 A b).2.1, fun A b => (hw2 A b).2.2.1,
      fun A b => (hw2 A b).2.2.2⟩
  have hrare := hprob P hP1 hP0 j' hj' hj
  rw [hLk, ← hcast] at hrare
  obtain ⟨h5, h6⟩ := GridLower.lower_bounds hv hs1 hT.1 hj (by rw [hcast]; exact hfine) hc
    (hmix k ((le_max_right _ _).trans hk0)) hw hrare
  refine ⟨h5, fun x z => le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (h6 x z)⟩
  have h7 : 0 ≤ torusNorm (k * s) z := Real.iInf_nonneg fun _ => norm_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end BoseGas2D.Gas
