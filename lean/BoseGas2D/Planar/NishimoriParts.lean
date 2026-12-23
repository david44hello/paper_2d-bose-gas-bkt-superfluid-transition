-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.NishimoriLower
public import BoseGas2D.Planar.NishimoriLimit
public import BoseGas2D.Planar.SpinHighTemp
public import BoseGas2D.Planar.SpinPower

/-!
# The parts of Corollary 10.1

One theorem for each part, with the correlation of the whole plane given as `planeCorr`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace BoseGas2D.Planar

namespace Nishimori

/-! ### Comparison of powers and exponentials -/

/-- A power of a distance increases with the constant and with the exponent. -/
lemma power_le {C C' c c' : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C') (hc : c' ≤ c) (d : ℕ) :
    C * (1 + (d : ℝ)) ^ (-c) ≤ C' * (1 + (d : ℝ)) ^ (-c') := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact mul_le_mul hCC' (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
    (by positivity) (hC.trans hCC')

/-- An exponential of a distance increases with the constant and with the exponent. -/
lemma exponential_le {C C' c c' : ℝ} (hC : 0 ≤ C) (hCC' : C ≤ C') (hc : c' ≤ c) (d : ℕ) :
    C * Real.exp (-c * d) ≤ C' * Real.exp (-c' * d) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact mul_le_mul hCC' (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (hC.trans hCC')

/-! ### The parts -/

/-- On every torus the correlation is real, nonnegative and nondecreasing in `β`. -/
theorem torus_signs (n : ℕ) [NeZero n] (a b : Vertex n) :
    (∀ β, 0 ≤ β → (averageCorr torusSrc target (vonMises β) a b).im = 0 ∧
      0 ≤ (averageCorr torusSrc target (vonMises β) a b).re) ∧
    MonotoneOn (fun β => (averageCorr torusSrc target (vonMises β) a b).re) (Ici 0) := by
  refine ⟨fun β _ => ⟨averageCorr_im (isNoise_vonMises β) a b, ?_⟩, fun β₁ h₁ β₂ _ h => ?_⟩
  · rw [averageCorr_re (isNoise_vonMises β)]
    exact corr_nonneg (isNoise_vonMises β) a b
  · simp only [averageCorr_re (isNoise_vonMises _)]
    exact corr_mono h₁ h a b

/-- The upper power bounds hold at every positive `β`. -/
theorem upper_power {β : ℝ} (hβ : 0 < β) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ (n : ℕ) [NeZero n] (a b : Vertex n),
      corr torusSrc target (vonMises β) a b ≤ C * (1 + (supDist a b : ℝ)) ^ (-c)) ∧
    ∀ a b : Site, planeCorr (vonMises β) a b ≤ C * (1 + (siteDist a b : ℝ)) ^ (-c) := by
  have hw := isNoise_vonMises β
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := torus_gibbsCorr_power hβ
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := box_gibbsCorr_power hβ
  refine ⟨max C₁ C₂, min c₁ c₂, lt_max_of_lt_left hC₁, lt_min hc₁ hc₂, fun n _ a b => ?_,
    fun a b => ?_⟩
  · exact (corr_le_of_gibbsCorr_le hw (h₁ n a b)).trans
      (power_le hC₁.le (le_max_left _ _) (min_le_left _ _) _)
  · refine planeCorr_le (by positivity) fun Λ ha hb => ?_
    exact (corr_le_of_gibbsCorr_le hw (h₂ Λ ⟨a, ha⟩ ⟨b, hb⟩)).trans
      (power_le hC₂.le (le_max_right _ _) (min_le_right _ _) _)

/-- At large `β` the correlations lie between two powers of the distance. -/
theorem power_bounds {ε : ℝ} (hε : 0 < ε) : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ β, β₀ ≤ β →
    ∃ (C c' : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c' ∧
      (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
        c * (1 + (supDist a b : ℝ)) ^ (-ε) ≤ (averageCorr torusSrc target (vonMises β) a b).re ∧
        (averageCorr torusSrc target (vonMises β) a b).re ≤
          C * (1 + (supDist a b : ℝ)) ^ (-c')) ∧
      ∀ a b : Site, c * (1 + (siteDist a b : ℝ)) ^ (-ε) ≤ planeCorr (vonMises β) a b ∧
        planeCorr (vonMises β) a b ≤ C * (1 + (siteDist a b : ℝ)) ^ (-c') := by
  obtain ⟨β₀, c, hβ₀, hc, n₀, H⟩ := exists_corr_ge hε
  refine ⟨β₀, c, hβ₀, hc, fun β hβ => ?_⟩
  have hw := isNoise_vonMises β
  obtain ⟨C, c', hC, hc', h₁, h₂⟩ := upper_power (hβ₀.trans_le hβ)
  refine ⟨C, c', n₀, hC, hc', fun n _ hn a b => ?_, fun a b => ⟨?_, h₂ a b⟩⟩
  · rw [averageCorr_re hw]
    exact ⟨(H β hβ).1 n hn a b, h₁ n a b⟩
  · obtain ⟨Λ, hΛ⟩ := (H β hβ).2 a b
    exact hΛ.trans (boxCorr_le_planeCorr hw Λ a b)

/-- The curvature is nonnegative and nondecreasing in `β`. -/
theorem curvature_signs (n : ℕ) [NeZero n] :
    (∀ β, 0 ≤ β → 0 ≤ curvature torusSrc target (vonMises β) (twist n)) ∧
    MonotoneOn (fun β => curvature torusSrc target (vonMises β) (twist n)) (Ici 0) :=
  ⟨fun β _ => curvature_nonneg (isNoise_vonMises β) _, fun _ h₁ _ _ h => curvature_mono h₁ h _⟩

/-- At large `β` the curvature is at least `π²` on all large tori. -/
theorem curvature_lower : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∃ (c : ℝ) (n₀ : ℕ), 0 < c ∧
    ∀ (n : ℕ) [NeZero n], n₀ ≤ n → c ≤ curvature torusSrc target (vonMises β) (twist n) := by
  obtain ⟨β₀, _, _, hβ₀, _, n₀, H⟩ := exists_tests one_pos
  exact ⟨β₀, hβ₀, fun β hβ => ⟨Real.pi ^ 2, n₀, by positivity, fun n _ hn =>
    torus_curvature_ge (isNoise_vonMises β) (H β hβ n hn).1⟩⟩

/-- At small `β` the correlations and the curvature decay exponentially. -/
theorem exponential_bounds : ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
    ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
      (∀ (n : ℕ) [NeZero n], n₀ ≤ n → ∀ a b : Vertex n,
        (averageCorr torusSrc target (vonMises β) a b).re ≤ C * Real.exp (-c * supDist a b)) ∧
      (∀ a b : Site, planeCorr (vonMises β) a b ≤ C * Real.exp (-c * siteDist a b)) ∧
      ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
        curvature torusSrc target (vonMises β) (twist n) ≤ C * Real.exp (-c * n) := by
  obtain ⟨β₁, hβ₁, H₁⟩ := torus_corr_exponential
  obtain ⟨β₂, hβ₂, H₂⟩ := box_corr_exponential
  obtain ⟨β₃, hβ₃, H₃⟩ := torus_curvature_exponential
  refine ⟨min β₁ (min β₂ β₃), by positivity, fun β h₀ hβ => ?_⟩
  simp only [le_min_iff] at hβ
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := H₁ β h₀ hβ.1
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := H₂ β h₀ hβ.2.1
  obtain ⟨C₃, c₃, n₀, hC₃, hc₃, h₃⟩ := H₃ β h₀ hβ.2.2
  have hC : 0 < C₁ + C₂ + C₃ := by positivity
  refine ⟨C₁ + C₂ + C₃, min c₁ (min c₂ c₃), n₀, hC, by positivity, fun n _ _ a b => ?_,
    fun a b => ?_, fun n _ hn => ?_⟩
  · rw [averageCorr_re (isNoise_vonMises β)]
    exact (h₁ n a b).trans (exponential_le hC₁.le (by linarith) (min_le_left _ _) _)
  · refine planeCorr_le (by positivity) fun Λ ha hb => ?_
    exact (h₂ Λ ⟨a, ha⟩ ⟨b, hb⟩).trans (exponential_le hC₂.le (by linarith)
      ((min_le_right _ _).trans (min_le_left _ _)) _)
  · exact (h₃ n hn).trans (exponential_le hC₃.le (by linarith)
      ((min_le_right _ _).trans (min_le_right _ _)) _)

end Nishimori

end BoseGas2D.Planar
