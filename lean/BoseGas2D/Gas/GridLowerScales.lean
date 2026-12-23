-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.Contact
import BoseGas2D.Gas.UnfoldLegs

/-!
# The scales of the grid of cells and of the time grid

For small densities, large volumes and fine time grids there are cells of side `s` with `s² u ≈ K` and
arms of a dyadic part of the period with a length `≈ s²/B`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.GridLower

/-! ### Small densities -/

/-- All conditions that hold for small densities. -/
structure IsSmallDensity (K B ε R ρ : ℝ) : Prop where
  energy : 0 < energyScale ρ
  guard : 0 < guardRadius ρ
  one_le : ∀ s, 0 < s → K ≤ s ^ 2 * energyScale ρ → 1 ≤ s
  range : ∀ s, 0 < s → K ≤ s ^ 2 * energyScale ρ → R ≤ s
  guard_le : ∀ s, 0 < s → K ≤ s ^ 2 * energyScale ρ → guardRadius ρ ≤ ε * s
  time : ∀ s T, s ^ 2 * energyScale ρ ≤ 4 * K → IsLow ρ T → 4 * (s ^ 2 / B) ≤ 1 / T

theorem isSmallDensity_of_log {K B ε R ρ : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hε : 0 < ε) (hρ : 0 < ρ)
    (hl : 1 + 1 / ε + R ^ 2 + Real.exp (16 * K) < Real.log (1 / ρ)) : IsSmallDensity K B ε R ρ := by
  have hε' : 0 < 1 / ε := by positivity
  have hexp := Real.exp_pos (16 * K)
  have hR := sq_nonneg R
  set l := Real.log (1 / ρ) with hldef
  have hl1 : 1 < l := by linarith
  have hl0 : 0 < l := by linarith
  have hlε : 1 ≤ ε * l := by
    have h1 : 1 / ε ≤ l := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at h1
  have hll : 16 * K ≤ Real.log l := (Real.le_log_iff_exp_le hl0).2 (by linarith)
  have hρ1 : ρ < 1 := by
    by_contra h
    have h1 : l ≤ 0 := Real.log_nonpos (by positivity) ((div_le_one hρ).2 (not_lt.1 h))
    linarith
  have hu : energyScale ρ = ρ / l := rfl
  have hu0 : 0 < energyScale ρ := by rw [hu]; positivity
  -- `s² ρ ≥ ℓ`
  have hs1 : ∀ s : ℝ, K ≤ s ^ 2 * energyScale ρ → l ≤ s ^ 2 * ρ := fun s hs => by
    rw [hu, ← mul_div_assoc, le_div_iff₀ hl0] at hs
    nlinarith
  have hs2 : ∀ s : ℝ, K ≤ s ^ 2 * energyScale ρ → l ≤ s ^ 2 := fun s hs =>
    (hs1 s hs).trans (by nlinarith [sq_nonneg s])
  have hsq := Real.sqrt_pos.2 hρ
  refine ⟨hu0, ?_, fun s hs h => ?_, fun s hs h => ?_, fun s hs h => ?_, fun s T h hT => ?_⟩
  · unfold guardRadius
    rw [← hldef]
    positivity
  · have := hs2 s h
    nlinarith
  · have := hs2 s h
    exact le_of_sq_le_sq (by linarith) hs.le
  · unfold guardRadius
    rw [← hldef, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ s * √ρ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hρ.le]
      linarith [hs1 s h]
    calc (1 : ℝ) ≤ s * √ρ * (ε * l * l) :=
          one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le hlε hl1.le)
      _ = _ := by ring
  · obtain ⟨hT0, hT1⟩ := hT
    rw [← hldef] at hT1
    have hll0 : 0 < Real.log l := by linarith
    have h1 : l * Real.log l / ρ ≤ 1 / T := by
      rw [le_div_iff₀ hT0]
      calc l * Real.log l / ρ * T ≤ l * Real.log l / ρ * (ρ / (l * Real.log l)) := by gcongr
        _ = 1 := by field_simp
    refine le_trans ?_ h1
    rw [hu, ← mul_div_assoc, div_le_iff₀ hl0] at h
    have h2 : s ^ 2 / B ≤ s ^ 2 := div_le_self (sq_nonneg s) hB
    rw [le_div_iff₀ hρ]
    calc 4 * (s ^ 2 / B) * ρ ≤ 4 * s ^ 2 * ρ := by gcongr
      _ ≤ 4 * (4 * K * l) := by linarith
      _ = l * (16 * K) := by ring
      _ ≤ _ := by gcongr

theorem exists_small_density (K B ε R : ℝ) (hK : 1 ≤ K) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → IsSmallDensity K B ε R ρ := by
  refine ⟨Real.exp (-(1 + 1 / ε + R ^ 2 + Real.exp (16 * K))), Real.exp_pos _, fun ρ hρ h => ?_⟩
  refine isSmallDensity_of_log hK hB hε hρ ?_
  rw [one_div ρ, Real.log_inv, lt_neg]
  exact (Real.log_lt_iff_lt_exp hρ).2 h

/-! ### Large volumes -/

theorem exists_cells {u K : ℝ} (hu : 0 < u) (hK : 0 < K) (k₀ : ℕ) :
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → ∃ k : ℕ, k₀ ≤ k ∧ 0 < k ∧
      K ≤ (L / k) ^ 2 * u ∧ (L / k) ^ 2 * u ≤ 4 * K := by
  set θ := √(u / K) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθ2 : θ ^ 2 = u / K := Real.sq_sqrt (by positivity)
  refine ⟨(k₀ + 2) / θ, by positivity, fun L hL => ?_⟩
  rw [div_le_iff₀ hθ0] at hL
  have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
  have h1 : (⌊L * θ⌋₊ : ℝ) ≤ L * θ := Nat.floor_le (by linarith)
  have h2 : L * θ < ⌊L * θ⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : k₀ + 1 ≤ ⌊L * θ⌋₊ := Nat.le_floor (by push_cast; linarith)
  generalize ⌊L * θ⌋₊ = k at h1 h2 h3
  have h4 : ((k₀ : ℝ) + 1) ≤ k := by exact_mod_cast h3
  have hk : (0 : ℝ) < k := by linarith
  have h5 : (L * θ) ^ 2 = L ^ 2 * u / K := by rw [mul_pow, hθ2, mul_div_assoc]
  have h6 : (k : ℝ) ^ 2 * K ≤ L ^ 2 * u := by
    rw [← le_div_iff₀ hK, ← h5]
    gcongr
  have h7 : L ^ 2 * u ≤ 4 * k ^ 2 * K := by
    rw [← div_le_iff₀ hK, ← h5]
    nlinarith
  refine ⟨k, by omega, by omega, ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-! ### The time grid -/

theorem exists_dyadic {a x : ℝ} (ha : 0 < a) (h : 4 * a ≤ x) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ a ≤ x / 2 ^ q₀ ∧ x / 2 ^ q₀ ≤ 2 * a := by
  have h1 : 4 ≤ x / a := (le_div_iff₀ ha).2 h
  obtain ⟨q₀, h2, h3⟩ := exists_nat_pow_near (by linarith : 1 ≤ x / a) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨q₀, ?_, ?_, ?_⟩
  · by_contra hq
    have h4 : (2 : ℝ) ^ (q₀ + 1) ≤ 2 ^ 2 := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  · rw [le_div_iff₀ ha] at h2
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ ha, pow_succ] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem exists_fine {b : ℝ} (hb : 0 < b) (n m : ℕ) : ∃ p₀ : ℕ, ∀ p ≥ p₀,
    b / 2 ^ p ≤ 1 ∧ b / 2 ^ p * ((n : ℝ) + 1) ^ 2 * m ≤ 1 / 2 := by
  obtain ⟨p₀, hp₀⟩ := pow_unbounded_of_one_lt (b + 2 * (b * ((n : ℝ) + 1) ^ 2 * m))
    (one_lt_two : (1 : ℝ) < 2)
  refine ⟨p₀, fun p hp => ?_⟩
  have h1 : (2 : ℝ) ^ p₀ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
  have h2 : 0 ≤ b * ((n : ℝ) + 1) ^ 2 * m := by positivity
  constructor
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- The numbers of steps. -/
theorem steps_eq {q₀ p : ℕ} (hq : 2 ≤ q₀) (hp : q₀ ≤ p) : ∃ j' : ℕ, j' + 1 = 2 ^ (p - q₀) ∧
    2 * (j' + 1) ≤ 2 ^ p - 1 ∧ ∀ b : ℝ, ((j' : ℝ) + 1) * (b / 2 ^ p) = b / 2 ^ q₀ := by
  have h0 : 0 < 2 ^ (p - q₀) := by positivity
  have h1 : 2 ^ p = 2 ^ (p - q₀) * 2 ^ q₀ := by rw [← pow_add, Nat.sub_add_cancel hp]
  have h2 : 2 ^ 2 ≤ 2 ^ q₀ := Nat.pow_le_pow_right (by norm_num) hq
  refine ⟨2 ^ (p - q₀) - 1, by omega, ?_, fun b => ?_⟩
  · have h3 : 2 ^ (p - q₀) * 2 ^ 2 ≤ 2 ^ p := h1 ▸ Nat.mul_le_mul_left _ h2
    omega
  · have h3 : (((2 ^ (p - q₀) - 1 : ℕ) : ℝ) + 1) = 2 ^ (p - q₀) := by
      rw [Nat.cast_sub h0]
      simp
    have h4 : (2 : ℝ) ^ p = 2 ^ (p - q₀) * 2 ^ q₀ := by exact_mod_cast h1
    rw [h3, h4]
    field_simp

/-! ### The conditions for the arms -/

theorem armIntegral_mono (h : ℝ) {j : ℕ} (a z : Plane) {f g : (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hfg : ∀ w, f w ≤ g w) : armIntegral h a z f ≤ armIntegral h a z g :=
  lintegral_mono fun w => mul_le_mul_right (hfg w) _

/-- Without a contact there is no interaction. -/
theorem legEnergy_eq_zero {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L h : ℝ) (m : ℕ)
    {j : ℕ} {w w' : Fin (j + 1) → Plane} (hw : ¬Contact L R w w') : legEnergy v L h m w w' = 0 := by
  unfold Contact at hw
  push Not at hw
  unfold legEnergy
  rw [Finset.sum_eq_zero fun k _ => ?_, mul_zero]
  rw [hR _ (hw k), zero_min, ENNReal.toReal_zero]

theorem defect_le {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) (L h s : ℝ) (m : ℕ)
    {j : ℕ} (a a' z z' : Plane) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane => armIntegral h a' z' fun w' =>
        {w' | Confined (10 * s) w ∧ Confined (10 * s) w'}.indicator (fun w' =>
          ENNReal.ofReal (1 - Real.exp (-legEnergy v L h m w w'))) w') ≤
      armIntegral h a z (fun w : Fin (j + 1) → Plane => armIntegral h a' z'
        ({w' | Confined (10 * s) w ∧ Contact L R w w'}.indicator 1)) := by
  classical
  refine armIntegral_mono h a z fun w => armIntegral_mono h a' z' fun w' => ?_
  rw [indicator_apply]
  split_ifs with h1
  · by_cases h2 : Contact L R w w'
    · rw [indicator_of_mem (show w' ∈ {w' | Confined (10 * s) w ∧ Contact L R w w'} from ⟨h1.1, h2⟩),
        Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-legEnergy v L h m w w')])
    · rw [legEnergy_eq_zero hR L h m h2]
      simp
  · exact zero_le

/-- The conditions for the arms from the bound for two free arms. -/
theorem isArmScale_of {v : ℝ → ℝ≥0∞} {R : ℝ} (hR : ∀ r, R < r → v r = 0) {k : ℕ}
    {ρ s h K B ε η : ℝ} {m j' : ℕ} (hk : 100 ≤ k) (hs : 0 < s) (hh : 0 < h)
    (hKs : K ≤ s ^ 2 * energyScale ρ) (hsmall : IsSmallDensity K B ε R ρ)
    (hlow : s ^ 2 / B ≤ (j' + 1) * h) (hup : (j' + 1) * h ≤ 2 * s ^ 2 / B)
    (hdef : ∀ a a' z z' : Plane, ‖z - a‖ ≤ 6 * s → ‖z' - a'‖ ≤ 6 * s →
      guardRadius ρ < torusNorm (k * s) (a - a') → guardRadius ρ < torusNorm (k * s) (z - z') →
        armIntegral h a z (fun w : Fin (j' + 1) → Plane => armIntegral h a' z'
          ({w' | Confined (10 * s) w ∧ Contact (k * s) R w w'}.indicator 1)) ≤
          ENNReal.ofReal (η * (heat ((j' + 1) * h) (z - a) * heat ((j' + 1) * h) (z' - a')))) :
    IsArmScale v k s h (guardRadius ρ) B ε η m j' where
  cells := hk
  side := hs
  step := hh
  guard := hsmall.guard
  guard_le := hsmall.guard_le s hs hKs
  time_lower := hlow
  time_upper := hup
  range r hr := hR r ((hsmall.range s hs hKs).trans_lt hr)
  defect a a' z z' h1 h2 h3 h4 := (defect_le hR (k * s) h s m a a' z z').trans (hdef a a' z z' h1 h2 h3 h4)

end BoseGas2D.Gas.GridLower
