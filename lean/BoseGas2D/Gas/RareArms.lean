-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Insertion
import BoseGas2D.Gas.RareArmsConst

/-!
# Rare arms

An arm is the path of a particle during a part `τ` of the period. If a free path from `x` to `x'` passes a
test only at a cost `exp(-2 b_d)` that depends on a region `Ω_d` with `x, x' ∈ Ω_d`, then the number of
particles that pass the test has exponential moments, in spite of the interaction.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The region covered by a set of boxes. -/
def boxRegion (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) : Set Plane := {x | boxOf L k x ∈ B}

open RareArms in
/-- **Rare arms.** `y` is a nonnegative function of the path during the time `τ = β/2^q`. The hypothesis
concerns free paths that begin before and end after this time by an amount between `τ'` and `2τ'`, where
`τ' = β/2^{q'} ≥ τ` is of the order `1/u`. -/
theorem exists_rare_arms {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) (c₁ : ℝ) (hc₁ : 1 ≤ c₁) :
    ∃ C K ρ₁ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < ρ₁ ∧ ∀ ρ T, 0 < ρ → ρ < ρ₁ → IsLow ρ T →
      ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ (L : ℝ) (m n k q q' D : ℕ), L₁ ≤ L → 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 →
        0 < k → K ≤ (L / k) ^ 2 * energyScale ρ → 3 ≤ q' → q' ≤ q →
        1 ≤ 1 / T / 2 ^ q' * energyScale ρ → 1 / T / 2 ^ q' * energyScale ρ ≤ 2 →
        ∀ (b : Fin D → ℝ) (Ω : Fin D → Finset (Fin 2 → ZMod k)), (∀ d, C ≤ b d) → ∑ d, Real.exp (-b d) ≤ 1 →
          ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p → ∀ y : (Fin (2 ^ (p - q) + 1) → Plane) → ℝ, Measurable y →
            (∀ w, 0 ≤ y w) → (∀ w (u : Fin 2 → ℤ), y (fun i => w i + period L u) = y w) →
            (∀ σ₁ σ₂ x x', 1 / T / 2 ^ q' ≤ σ₁ → σ₁ ≤ 2 * (1 / T / 2 ^ q') →
              1 / T / 2 ^ q' ≤ σ₂ → σ₂ ≤ 2 * (1 / T / 2 ^ q') →
              bridgeIntegral (1 / T / 2 ^ p) σ₁ σ₂ (2 ^ (p - q))
                (fun w => ENNReal.ofReal (Real.exp (y w) - 1)) x x' ≤
              ENNReal.ofReal (∑ d, Real.exp (-2 * b d) *
                (boxRegion L k (Ω d)).indicator 1 x * (boxRegion L k (Ω d)).indicator 1 x' *
                  heat (c₁ * (σ₁ + 1 / T / 2 ^ q + σ₂)) (x' - x))) →
            gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
              (∑ i, y fun k => w i ⟨min k (2 ^ p - 1), by omega⟩))) ≤
              ENNReal.ofReal (2 * Real.exp (C * ∑ d, ρ * (Ω d).card * (L / k) ^ 2 *
                Real.exp (-b d))) := by
  obtain ⟨C₃, hC₃, hheat⟩ := exists_pheat_box_le hc₁
  have hls := lineSum_pos
  obtain ⟨C_F, K_F, ρ_F, hC_F, hK_F, hρ_F, hF⟩ :=
    exists_field_bound hv (640 * C₃ * lineSum ^ 2) (by positivity)
  obtain ⟨C_I, ρ_I, hC_I, hρ_I, hI⟩ := exists_insertion_bound hv
  refine ⟨10 * C_F + 8 * lineSum ^ 2 + 160 * C_I + 1, max K_F 2,
    min (min ρ_F ρ_I) (Real.exp (-Real.exp 160)), by positivity, le_max_of_le_left hK_F,
    lt_min (lt_min hρ_F hρ_I) (Real.exp_pos _), ?_⟩
  intro ρ T hρ hρ1 hlow
  obtain ⟨hu, huρ, huT⟩ := scales_of_isLow hρ (hρ1.trans_le (min_le_right _ _)) hlow
  have hT := hlow.1
  obtain ⟨L_F, hL_F, hF⟩ := hF ρ T hρ (hρ1.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hlow
  obtain ⟨L_I, hL_I, hI⟩ := hI ρ T hρ (hρ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hlow
  refine ⟨max L_F L_I, lt_max_of_lt_left hL_F, ?_⟩
  intro L m n k q q' D hLL hm hn hk hK hq' hqq hτ1 hτ2 b Ω hbC hbs
  have hL : 0 < L := hL_F.trans_le ((le_max_left _ _).trans hLL)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  generalize energyScale ρ = u at *
  have hτ : 0 < 1 / T / 2 ^ q' := by positivity
  have hRτ : (2 : ℝ) ^ q' * (1 / T / 2 ^ q') = 1 / T := by field_simp
  have hRu : u / T = 2 ^ q' * (1 / T / 2 ^ q' * u) := by rw [← mul_assoc, hRτ]; ring
  have hR80 : (80 : ℝ) ≤ 2 ^ q' := by
    have h1 : (160 : ℝ) ≤ 2 ^ q' * (1 / T / 2 ^ q' * u) := by rw [← hRu]; exact huT
    have h2 := mul_le_mul_of_nonneg_left hτ2 (by positivity : (0 : ℝ) ≤ 2 ^ q')
    linarith
  have hb1 : ∀ d, 1 ≤ b d := fun d => by
    have h1 := hbC d; have h2 := sq_nonneg lineSum; linarith
  have hbI : ∀ d, 160 * C_I ≤ b d := fun d => by
    have h1 := hbC d; have h2 := sq_nonneg lineSum; linarith
  have hτs : 1 / T / 2 ^ q' ≤ (L / k) ^ 2 :=
    le_of_mul_le_mul_right (hτ2.trans ((le_max_right _ _).trans hK)) hu
  obtain ⟨M, hM, hl, hl', hM2⟩ := exists_fine_boxes (by positivity : 0 < L / k) hτ hτs
  have : NeZero (k * M) := ⟨(Nat.mul_pos hk hM).ne'⟩
  have hside : L / (k * M : ℕ) = L / k / M := by push_cast; rw [div_div]
  have hWf : IsField L fun x => ∑ d, Real.exp (-b d) *
      boxField L k (Ω d) (640 * C₃ * lineSum ^ 2 * u) x :=
    IsField.sum Finset.univ (fun d => Real.exp (-b d)) fun d => isField_boxField hL k (Ω d) _
  have hW0 : ∀ x, 0 ≤ ∑ d, Real.exp (-b d) * boxField L k (Ω d) (640 * C₃ * lineSum ^ 2 * u) x :=
    fun x => Finset.sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (by
      unfold boxField; split_ifs <;> positivity)
  have hfield := boseTrace_states_le hv.measurable hL hT hm hk hn ((le_max_left _ _).trans hK)
    (Ω := Ω) hbs fun m n k B => hF L m n k B ((le_max_left _ _).trans hLL)
  have hins : ∀ i < n, fieldTrace v L T m i 0 ≤
      Real.exp (C_I * u / T) * fieldTrace v L T m (i + 1) 0 := by
    intro i hi
    refine hI L m i ((le_max_right _ _).trans hLL) ?_
    have h1 : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have h2 : 0 < ρ * L ^ 2 := by positivity
    linarith
  have hz : ∀ d, C_I * u / T ≤ 2 ^ q' * b d / 80 := by
    intro d
    rw [mul_div_assoc, hRu]
    have h1 : C_I * (2 ^ q' * (1 / T / 2 ^ q' * u)) ≤ C_I * (2 ^ q' * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2 (by positivity)) hC_I.le
    have h2 := mul_le_mul_of_nonneg_left (hbI d) (by positivity : (0 : ℝ) ≤ 2 ^ q')
    linarith
  obtain ⟨p₀, hp₀2, hp₀⟩ := exists_fine_grid (D := D) (k := k) (M := M) (C := C₃) hv.measurable hL hT
    hτ hb1 m n hWf
  refine ⟨p₀, fun p hp hqp y hy hy0 hyp hyb => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp₀ p hp
  have hmain := gridMean_le_of_scales (Ω := Ω) hk hM hv hc₁ hC₃ hheat hL hT hb1 (by rw [hside]; exact hl)
    (by rw [hside]; exact hl') hq' hqq hqp (hp₀2.trans hp) rfl hR80
    (stateW_le_fields hk hM L hτ hC₃ hb1 hτ1) hW0 hWf hz hins hfield h1 h2 h3 h4 h5 hy hy0 hyp hyb
  have h8r : 5 * 2 ^ (p - q') ≤ 2 ^ p := by
    calc 5 * 2 ^ (p - q') ≤ 2 ^ 3 * 2 ^ (p - q') := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (3 + (p - q')) := (pow_add _ _ _).symm
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKR : ((5 * 2 ^ (p - q') : ℕ) : ℝ) * 2 ^ q' = 5 * ((2 ^ p : ℕ) : ℝ) := by
    have h6 : (2 : ℝ) ^ p = 2 ^ (p - q') * 2 ^ q' := by rw [← pow_add]; congr 1; omega
    push_cast
    rw [h6]
    ring
  have hexp := exponent_le (ℓ := lineSum) (C_F := C_F) (C_I := C_I)
    (N := ∑ d, Real.exp (-b d) * ((Ω d).card : ℝ)) (Nat.cast_nonneg (5 * 2 ^ (p - q')))
    (Nat.cast_le.2 h8r) hKR hτ hρ hτ1 hτ2 huρ hM2
    (Finset.sum_nonneg fun d _ => mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) hC_F.le hC_I.le
  have hQ : ∑ d, ρ * (Ω d).card * (L / k) ^ 2 * Real.exp (-b d) =
      ρ * (L / k) ^ 2 * ∑ d, Real.exp (-b d) * ((Ω d).card : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hQ]
  refine le_of_pow_le_scaled (by positivity) h8r hmain ?_
  rw [mul_div_assoc, hRu]
  exact hexp

end BoseGas2D.Gas
