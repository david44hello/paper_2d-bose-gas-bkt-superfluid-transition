-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
import BoseGas2D.Gas.Chessboard
import BoseGas2D.Gas.SlabMean

/-!
# Exponential moments of time averages

The mean of `exp(∫_0^τ W(X_s) ds)` over a part `τ = β/2^q` of the period is at most the power `2^{-q}` of
the ratio of the partition functions with and without the field `W`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas

theorem gridMean_one {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n j : ℕ) : gridMean v L T m (fun _ : Legs n j => 1) = 1 := by
  have hpos := ENNReal.ofReal_pos.2 (Slab.gridTrace_energy_pos (n := n) hv.measurable hL hT m j)
  unfold gridMean
  simp_rw [mul_one]
  rw [Slab.factorial_mul_gridPart, Slab.lintegral_legsWeight hv.measurable hL hT]
  exact ENNReal.inv_mul_cancel (mul_ne_zero (Slab.factorial_ne_zero' n) hpos.ne')
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)

set_option linter.unusedVariables false in
/-- **Rotation of the time.** The law of the paths does not depend on the beginning of the period. -/
theorem gridMean_rotate {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {j r : ℕ} (a : ℕ) (har : a + r ≤ j) (F : (Fin n → Fin (r + 1) → Plane) → ℝ≥0∞)
    (hF : Measurable F)
    (hper : ∀ w (u : Fin n → Fin 2 → ℤ), F (fun i k => w i k + period L (u i)) = F w)
    (hsymm : ∀ w (π : Equiv.Perm (Fin n)), F (fun i => w (π i)) = F w) :
    gridMean v L T m (fun w : Legs n j => F fun i k => w i ⟨a + k, by omega⟩) =
      gridMean v L T m (fun w : Legs n j => F fun i k => w i ⟨k, by omega⟩) := by
  unfold gridMean
  rw [Slab.lintegral_legsWeight_rotate hv.measurable hL hT m hF hper a har]

/-- **Slabs.** For a bounded symmetric field `W` and all sufficiently fine time grids. -/
theorem exists_gridMean_slab_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m n q : ℕ) {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p →
      gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
        (1 / T / 2 ^ p * ∑ k : Fin (2 ^ p - 1 + 1), if (k : ℕ) < 2 ^ (p - q) then
          W (fun i => w i k) else 0))) ≤
        ENNReal.ofReal (2 * (fieldTrace v L T m n W / fieldTrace v L T m n 0) ^ ((2 : ℝ) ^ (-(q : ℝ)))) := by
  obtain ⟨B, hB⟩ := hW.bounded
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hU := Slab.isPotential_energy (n := n) hvm L m
  have hU0 := Limit.energy_nonneg (ι := Fin n) v L m
  have hV := Slab.isPotential_fieldV hvm L m hW B
  have hV0 := Slab.fieldV_nonneg v L m hB
  have hcast : ∀ p : ℕ, ((2 ^ p - 1 : ℕ) : ℝ) + 1 = 2 ^ p := fun p => by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hθ : (2 : ℝ) ^ (-(q : ℝ)) = ((2 ^ q : ℕ) : ℝ)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  set θ : ℝ := (2 : ℝ) ^ (-(q : ℝ)) with hθdef
  -- the partition functions in the limit
  have hR₀ : boseTrace L n (energy v L m) (1 / T) = fieldTrace v L T m n 0 := by
    unfold fieldTrace
    simp only [Pi.zero_apply, sub_zero]
  have hR₁ : boseTrace L n (Slab.fieldV v L m W B) (1 / T) =
      Real.exp (-(B * (1 / T))) * fieldTrace v L T m n W := by
    have h0 : Slab.fieldV v L m W 0 = fun X => energy v L m X - W X :=
      funext fun X => add_zero _
    have h1 := Slab.isPotential_fieldV hvm L m hW 0
    rw [h0] at h1
    exact Slab.boseTrace_add_const h1 ht B
  have hpos₀ : 0 < fieldTrace v L T m n 0 := hR₀ ▸ Slab.boseTrace_pos_of_nonneg hL hU hU0 ht
  have hpos₁ : 0 < fieldTrace v L T m n W := by
    have h1 := Slab.boseTrace_pos_of_nonneg hL hV hV0 ht
    rw [hR₁] at h1
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have hRpos : 0 < fieldTrace v L T m n W / fieldTrace v L T m n 0 := div_pos hpos₁ hpos₀
  -- the limit of the bounds on the time grids
  have hj : Tendsto (fun p : ℕ => 2 ^ p - 1) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  have h₁ := (Slab.tendsto_gridTrace hL hV hV0 ht).comp hj
  have h₀ := (Slab.tendsto_gridTrace hL hU hU0 ht).comp hj
  have hstep : Tendsto (fun p : ℕ => 1 / T / 2 ^ p * (2 * B)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).mul_const (2 * B)
  have hratio := (h₁.div h₀ (hR₀ ▸ hpos₀.ne')).rpow_const (p := θ)
    (Or.inl (div_pos (Slab.boseTrace_pos_of_nonneg hL hV hV0 ht)
      (Slab.boseTrace_pos_of_nonneg hL hU hU0 ht)).ne')
  have hlim := (hstep.rexp.mul hratio).const_mul (Real.exp (1 / T * θ * B))
  have hval : Real.exp (1 / T * θ * B) * (Real.exp 0 * (boseTrace L n (Slab.fieldV v L m W B) (1 / T) /
      boseTrace L n (energy v L m) (1 / T)) ^ θ) =
        (fieldTrace v L T m n W / fieldTrace v L T m n 0) ^ θ := by
    rw [hR₀, hR₁, mul_div_assoc, Real.mul_rpow (Real.exp_pos _).le hRpos.le, ← Real.exp_mul,
      Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add]
    rw [show 1 / T * θ * B + -(B * (1 / T)) * θ = 0 by ring, Real.exp_zero, one_mul]
  rw [hval] at hlim
  have hlt : (fieldTrace v L T m n W / fieldTrace v L T m n 0) ^ θ <
      2 * (fieldTrace v L T m n W / fieldTrace v L T m n 0) ^ θ := by
    have h1 := Real.rpow_pos_of_pos hRpos θ
    linarith
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hlt))
  refine ⟨p₀, fun p hp hqp => ?_⟩
  have hmain := Slab.gridMean_slab_le hvm hL hT m hqp (Nat.sub_add_cancel Nat.one_le_two_pow) hW hB
  simp only [hcast] at hmain
  refine hmain.trans (ENNReal.ofReal_le_ofReal ((le_of_eq ?_).trans (hp₀ p hp).le))
  have hexp : 1 / T / 2 ^ p * (((2 ^ (p - q) : ℕ) : ℝ) * B) = 1 / T * θ * B := by
    have h2 : (2 : ℝ) ^ p = 2 ^ q * 2 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
    rw [hθ, h2]
    push_cast
    field_simp
  rw [hexp, ← hθ]
  rfl

end BoseGas2D.Gas
