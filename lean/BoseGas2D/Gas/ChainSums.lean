-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs
public import BoseGas2D.Gas.ChainSumsAux

/-!
# Sums over chains and loops

The factor `exp(-c k)` for the length of a chain turns the Gaussian weights into exponential decay.
-/

public section

open MeasureTheory Set

namespace BoseGas2D.Gas

/-! ### Chains -/

theorem exp_mul_heat_image_le {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 1 ≤ s) (L : ℝ)
    (z : Plane) (u : Fin 2 → ℤ) :
    Real.exp (-c * s) * heat (s * b) (z + period L u) ≤
      (4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
        Real.exp (-(chainRate b c / 2) * torusNorm L z) *
          Real.exp (-(chainRate b c / 2) * ‖z + period L u‖) := by
  have ha := chainRate_pos hb hc
  have hpi := Real.pi_pos
  have hexp : Real.exp (-chainRate b c * ‖z + period L u‖) ≤
      Real.exp (-(chainRate b c / 2) * torusNorm L z) *
        Real.exp (-(chainRate b c / 2) * ‖z + period L u‖) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [torusNorm_le L z u]
  calc _ ≤ _ := exp_mul_heat_le hb hc hs _
    _ = (4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
        Real.exp (-chainRate b c * ‖z + period L u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- One term of the sum over the length of a chain. -/
theorem exists_chain_term_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ ∀ (L s : ℝ) (z : Plane), 1 ≤ L → 1 ≤ s →
      Real.exp (-c * s) * periodicHeat L (s * b) z ≤
        S * Real.exp (-(chainRate b c / 2) * torusNorm L z) * Real.exp (-(c / 2) * s) := by
  obtain ⟨S, hS, himage⟩ := exists_image_sum_le (half_pos (chainRate_pos hb hc))
  have hpi := Real.pi_pos
  refine ⟨(4 * Real.pi * b)⁻¹ * S, by positivity, fun L s z hL hs => ?_⟩
  obtain ⟨hsum, hle⟩ := himage L z hL
  have hs0 : 0 ≤ s * b := by nlinarith
  have hmaj := hsum.mul_left ((4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
    Real.exp (-(chainRate b c / 2) * torusNorm L z))
  have hterm := exp_mul_heat_image_le hb hc hs L z
  have hs1 : Summable fun u => Real.exp (-c * s) * heat (s * b) (z + period L u) :=
    hmaj.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (heat_nonneg hs0 _)) hterm
  rw [periodicHeat, ← tsum_mul_left]
  refine (hs1.tsum_le_tsum hterm hmaj).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- Decay in the distance of the end points of a chain. -/
theorem exists_chain_sum_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ (L : ℝ) (n : ℕ) (z : Plane), 1 ≤ L →
      ∑ k ∈ Finset.range (n + 1), Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * b) z ≤
        C' * Real.exp (-c' * torusNorm L z) := by
  obtain ⟨S, hS, hterm⟩ := exists_chain_term_le hb hc
  obtain ⟨G, hG, hgeom⟩ := exists_geom_le (half_pos hc)
  refine ⟨S * G, chainRate b c / 2, by positivity, half_pos (chainRate_pos hb hc),
    fun L n z hL => ?_⟩
  have hle : ∀ k ∈ Finset.range (n + 1),
      Real.exp (-c * (k + 1 : ℕ)) * periodicHeat L ((k + 1) * b) z ≤
        S * Real.exp (-(chainRate b c / 2) * torusNorm L z) * Real.exp (-(c / 2) * k) := by
    intro k _
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := hterm L (k + 1) z hL hk
    push_cast
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.exp_le_exp]
    linarith
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hgeom _) (by positivity)).trans_eq (by ring)

/-! ### Windings -/

theorem mul_abs_le_norm_period {L : ℝ} (hL : 0 ≤ L) (u : Fin 2 → ℤ) :
    L * |(u 0 : ℝ)| ≤ ‖period L u‖ := by
  have h := abs_apply_le_norm (period L u) 0
  rwa [period_coord, abs_mul, abs_of_nonneg hL] at h

/-- The square of the winding and the decay in `L` cost two thirds of the exponential. -/
theorem sq_mul_exp_norm_le {β L : ℝ} (hβ : 0 < β) (hL : 1 ≤ L) (u : Fin 2 → ℤ) :
    (u 0 : ℝ) ^ 2 * Real.exp (-(3 * β) * ‖period L u‖) ≤
      2 / β ^ 2 * Real.exp (-β * L) * Real.exp (-β * ‖(0 : Plane) + period L u‖) := by
  rw [zero_add]
  rcases eq_or_ne (u 0) 0 with h0 | h0
  · rw [h0]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  have h1 : (1 : ℝ) ≤ |(u 0 : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  have hn := mul_abs_le_norm_period (by linarith : 0 ≤ L) u
  have hnL : L ≤ ‖period L u‖ := by nlinarith
  have hnu : |(u 0 : ℝ)| ≤ ‖period L u‖ := by nlinarith
  have hsq := pow_mul_exp_le hβ (abs_nonneg (u 0 : ℝ)) 2
  rw [sq_abs, Nat.factorial_two, Nat.cast_ofNat] at hsq
  have hexp : Real.exp (-(3 * β) * ‖period L u‖) ≤
      Real.exp (-β * |(u 0 : ℝ)|) * (Real.exp (-β * L) * Real.exp (-β * ‖period L u‖)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc _ ≤ (u 0 : ℝ) ^ 2 * (Real.exp (-β * |(u 0 : ℝ)|) *
        (Real.exp (-β * L) * Real.exp (-β * ‖period L u‖))) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = (u 0 : ℝ) ^ 2 * Real.exp (-β * |(u 0 : ℝ)|) *
        (Real.exp (-β * L) * Real.exp (-β * ‖period L u‖)) := by ring
    _ ≤ 2 / β ^ 2 * (Real.exp (-β * L) * Real.exp (-β * ‖period L u‖)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = _ := by ring

/-- One term of the sum over the length of a loop. -/
theorem exists_winding_term_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ ∀ L s : ℝ, 1 ≤ L → 1 ≤ s →
      Real.exp (-c * s) * ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (s * b) (period L u) ≤
        S * Real.exp (-(chainRate b c / 3) * L) * Real.exp (-(c / 2) * s) := by
  have hβ : 0 < chainRate b c / 3 := div_pos (chainRate_pos hb hc) three_pos
  obtain ⟨S, hS, himage⟩ := exists_image_sum_le hβ
  have hpi := Real.pi_pos
  refine ⟨(4 * Real.pi * b)⁻¹ * (2 / (chainRate b c / 3) ^ 2) * S, by positivity,
    fun L s hL hs => ?_⟩
  obtain ⟨hsum, hle⟩ := himage L 0 hL
  have hs0 : 0 ≤ s * b := by nlinarith
  have hmaj := hsum.mul_left ((4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
    (2 / (chainRate b c / 3) ^ 2 * Real.exp (-(chainRate b c / 3) * L)))
  have hterm : ∀ u : Fin 2 → ℤ,
      Real.exp (-c * s) * ((u 0 : ℝ) ^ 2 * heat (s * b) (period L u)) ≤
        (4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
          (2 / (chainRate b c / 3) ^ 2 * Real.exp (-(chainRate b c / 3) * L)) *
            Real.exp (-(chainRate b c / 3) * ‖(0 : Plane) + period L u‖) := by
    intro u
    have h1 := mul_le_mul_of_nonneg_left (exp_mul_heat_le hb hc hs (period L u))
      (sq_nonneg (u 0 : ℝ))
    have h2 := sq_mul_exp_norm_le hβ hL u
    rw [mul_div_cancel₀ _ (three_ne_zero' ℝ)] at h2
    calc _ = (u 0 : ℝ) ^ 2 * (Real.exp (-c * s) * heat (s * b) (period L u)) := by ring
      _ ≤ _ := h1
      _ = (4 * Real.pi * b)⁻¹ * Real.exp (-(c / 2) * s) *
          ((u 0 : ℝ) ^ 2 * Real.exp (-chainRate b c * ‖period L u‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hs1 : Summable fun u : Fin 2 → ℤ =>
      Real.exp (-c * s) * ((u 0 : ℝ) ^ 2 * heat (s * b) (period L u)) :=
    hmaj.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (sq_nonneg _) (heat_nonneg hs0 _))) hterm
  rw [← tsum_mul_left]
  refine (hs1.tsum_le_tsum hterm hmaj).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- Half of the rate absorbs the fourth power of the side. -/
theorem pow_four_mul_exp_le {β L : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) :
    L ^ 4 * Real.exp (-β * L) ≤
      ((4 : ℕ).factorial : ℝ) / (β / 2) ^ 4 * Real.exp (-(β / 2) * L) := by
  have h := mul_le_mul_of_nonneg_right (pow_mul_exp_le (half_pos hβ) hL 4)
    (Real.exp_pos (-(β / 2) * L)).le
  refine le_trans (le_of_eq ?_) h
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Decay in the size of the torus for loops with a nonzero winding. -/
theorem exists_winding_sum_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ (L : ℝ) (n : ℕ), 1 ≤ L →
      L ^ 4 * ∑ k ∈ Finset.Icc 1 n, Real.exp (-c * k) *
        ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * b) (period L u) ≤ C' * Real.exp (-c' * L) := by
  have hβ : 0 < chainRate b c / 3 := div_pos (chainRate_pos hb hc) three_pos
  obtain ⟨S, hS, hterm⟩ := exists_winding_term_le hb hc
  obtain ⟨G, hG, hgeom⟩ := exists_geom_le (half_pos hc)
  refine ⟨S * G * (((4 : ℕ).factorial : ℝ) / (chainRate b c / 3 / 2) ^ 4),
    chainRate b c / 3 / 2, by positivity, half_pos hβ, fun L n hL => ?_⟩
  have hle : ∀ k ∈ Finset.Icc 1 n, Real.exp (-c * k) *
      ∑' u : Fin 2 → ℤ, (u 0 : ℝ) ^ 2 * heat (k * b) (period L u) ≤
        S * Real.exp (-(chainRate b c / 3) * L) * Real.exp (-(c / 2) * k) := fun k hk =>
    hterm L k hL (by exact_mod_cast (Finset.mem_Icc.1 hk).1)
  have hL0 : 0 ≤ L := by linarith
  have hsum := (Finset.sum_le_sum hle).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_left (hgeom (Finset.Icc 1 n)) (by positivity))
  calc _ ≤ L ^ 4 * (S * Real.exp (-(chainRate b c / 3) * L) * G) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = S * G * (L ^ 4 * Real.exp (-(chainRate b c / 3) * L)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_four_mul_exp_le hβ hL0) (by positivity)
    _ = _ := by ring

/-! ### Convergence -/

theorem abs_intCast_le_sq (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with h0 | h0
  · simp [h0]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  rw [← sq_abs]
  nlinarith

/-- A Gaussian on the lattice is at most the product exponential. -/
theorem sq_mul_exp_sq_le {β : ℝ} (hβ : 0 < β) (u : Fin 2 → ℤ) :
    (u 0 : ℝ) ^ 2 * Real.exp (-(2 * β) * ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2)) ≤
      ((2 : ℕ).factorial : ℝ) / β ^ 2 * latticeExp β u := by
  have hsq := pow_mul_exp_le hβ (abs_nonneg (u 0 : ℝ)) 2
  rw [sq_abs] at hsq
  have hexp : Real.exp (-(2 * β) * ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2)) ≤
      Real.exp (-β * |(u 0 : ℝ)|) * latticeExp β u := by
    unfold latticeExp
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [abs_intCast_le_sq (u 0), abs_intCast_le_sq (u 1), sq_nonneg (u 1 : ℝ)]
  calc _ ≤ (u 0 : ℝ) ^ 2 * (Real.exp (-β * |(u 0 : ℝ)|) * latticeExp β u) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
    _ = (u 0 : ℝ) ^ 2 * Real.exp (-β * |(u 0 : ℝ)|) * latticeExp β u := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (latticeExp_pos β u).le

/-- The sums over the windings converge. -/
theorem summable_sq_mul_heat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Summable fun u : Fin 2 → ℤ => (u 0 : ℝ) ^ 2 * heat t (period L u) := by
  have hβ : 0 < L ^ 2 / (8 * t) := by positivity
  have hpi := Real.pi_pos
  refine ((summable_latticeExp hβ).mul_left ((4 * Real.pi * t)⁻¹ *
    (((2 : ℕ).factorial : ℝ) / (L ^ 2 / (8 * t)) ^ 2))).of_nonneg_of_le
      (fun u => mul_nonneg (sq_nonneg _) (heat_nonneg ht.le _)) fun u => ?_
  have hexp : -‖period L u‖ ^ 2 / (4 * t) =
      -(2 * (L ^ 2 / (8 * t))) * ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2) := by
    rw [norm_sq_period]
    field_simp
    ring
  unfold heat
  rw [hexp]
  have hconst : 0 ≤ (4 * Real.pi * t)⁻¹ := by positivity
  calc _ = (4 * Real.pi * t)⁻¹ * ((u 0 : ℝ) ^ 2 *
        Real.exp (-(2 * (L ^ 2 / (8 * t))) * ((u 0 : ℝ) ^ 2 + (u 1 : ℝ) ^ 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_mul_exp_sq_le hβ u) hconst
    _ = _ := by ring

end BoseGas2D.Gas
