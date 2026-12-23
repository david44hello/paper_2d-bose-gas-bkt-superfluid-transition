-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBoundScale

/-!
# Scales for the isolation of particles

The choice of the test time `t = β/2^q` of the order `ζ²/ρ` and of the constants.
-/

public section

open scoped ENNReal

namespace BoseGas2D.Gas.IsolationBound

/-! ### Times -/

/-- The size of the inverse temperature and of the energy scale for small densities. -/
theorem scale_facts {ρ T : ℝ} (hρ : 0 < ρ) (h : ρ < Real.exp (-Real.exp 8)) (hT : IsLow ρ T) :
    0 < energyScale ρ ∧ energyScale ρ ≤ ρ ∧ 8 < 1 / T * energyScale ρ := by
  have h1 := FieldBound.lt_log_inv hρ h
  have h2 : 1 ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have h3 : 0 < Real.log (1 / ρ) := by linarith
  have h4 : 8 < Real.log (Real.log (1 / ρ)) := by rwa [Real.lt_log_iff_exp_lt h3]
  have h5 : 0 < Real.log (Real.log (1 / ρ)) := by linarith
  have hu : 0 < energyScale ρ := by unfold energyScale; positivity
  refine ⟨hu, div_le_self hρ.le (by linarith), h4.trans_le ?_⟩
  have h6 := hT.2
  rw [← div_div, le_div_iff₀ h5] at h6
  change T * Real.log (Real.log (1 / ρ)) ≤ energyScale ρ at h6
  rw [show 1 / T * energyScale ρ = energyScale ρ / T by ring, le_div_iff₀ hT.1]
  linarith

/-- A dyadic part of `x` between `1` and `2`. -/
theorem exists_dyadic {x : ℝ} (hx : 1 ≤ x) : ∃ q : ℕ, 1 ≤ x / 2 ^ q ∧ x / 2 ^ q < 2 := by
  obtain ⟨q, h1, h2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  refine ⟨q, by rwa [le_div_iff₀ (by positivity), one_mul], ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rwa [pow_succ, mul_comm] at h2

/-- **The times.** `β/2^{q'}` is of the order `1/u`, and `β/2^q` of the order `τ ≤ 1/u`. -/
theorem exists_times {β u τ : ℝ} (hβ : 0 < β) (hu : 0 < u) (hβu : 8 < β * u) (hτ : 0 < τ)
    (hτu : τ * u ≤ 1) : ∃ q' q : ℕ, 3 ≤ q' ∧ q' ≤ q ∧ 1 ≤ β / 2 ^ q' * u ∧ β / 2 ^ q' * u ≤ 2 ∧
      β / 2 ^ q ≤ τ ∧ τ / 2 ≤ β / 2 ^ q := by
  obtain ⟨q', h1, h2⟩ := exists_dyadic (by linarith : 1 ≤ β * u)
  have hβτ : 1 ≤ β / τ := by
    rw [le_div_iff₀ hτ, one_mul]
    refine le_of_mul_le_mul_right ?_ hu
    linarith
  obtain ⟨q, h3, h4⟩ := exists_dyadic hβτ
  have e1 : β / 2 ^ q' * u = β * u / 2 ^ q' := by ring
  have hp : ∀ a : ℕ, (0 : ℝ) < 2 ^ a := fun a => by positivity
  rw [le_div_iff₀ (hp _), one_mul] at h1
  rw [div_lt_iff₀ (hp _)] at h2
  have h5 : τ * 2 ^ q ≤ β := by
    rw [le_div_iff₀ (hp _), one_mul, le_div_iff₀ hτ] at h3
    linarith
  have h6 : β < 2 * 2 ^ q * τ := by
    rwa [div_lt_iff₀ (hp _), div_lt_iff₀ hτ] at h4
  refine ⟨q', q + 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hq
    have h7 : (2 : ℝ) ^ q' ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · refine (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ?_
    rw [pow_succ]
    have h8 : β * u ≤ 2 * 2 ^ q * τ * u := by gcongr
    have h9 : 2 * 2 ^ q * τ * u = 2 * 2 ^ q * (τ * u) := by ring
    have h10 : 2 * (2 : ℝ) ^ q * (τ * u) ≤ 2 * 2 ^ q * 1 := by gcongr
    linarith
  · rw [e1, le_div_iff₀ (hp _), one_mul]
    exact h1
  · rw [e1, div_le_iff₀ (hp _)]
    exact h2.le
  · rw [div_le_iff₀ (hp _), pow_succ]
    linarith
  · rw [le_div_iff₀ (hp _), pow_succ]
    linarith

/-- During the time `t` a path that is not long moves by at most `r/4`, `r = ζ/√ρ`. -/
theorem mul_sqrt_le {ρ ζ D t : ℝ} (hρ : 0 < ρ) (hζ : 0 < ζ) (hD : 0 < D)
    (ht : t ≤ ζ ^ 2 / (16 * D ^ 2 * ρ)) : D * √t ≤ ζ / √ρ / 4 := by
  have h1 : √t ≤ ζ / (4 * D * √ρ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ht.trans (le_of_eq ?_)⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hρ.le]
    ring
  calc D * √t ≤ D * (ζ / (4 * D * √ρ)) := by gcongr
    _ = _ := by field_simp

/-! ### Constants -/

/-- The diameter of long paths. -/
theorem exists_diameter {κ₁ C₁ κ C g₀ e : ℝ} (hκ₁ : 0 < κ₁) (hC₁ : 0 < C₁) (hκ : 0 < κ) (hC : 0 < C)
    (hg₀ : 0 < g₀) (he : 0 < e) : ∃ D : ℝ, 1 ≤ D ∧ g₀ ≤ κ₁ * D ^ 2 - C₁ ∧
      1 ≤ κ * (κ₁ * D ^ 2 - C₁) ∧ C * Real.exp (-κ * (κ₁ * D ^ 2 - C₁)) ≤ e := by
  set g := g₀ + 1 / κ + C / (e * κ) with hg
  have h1 : 0 < 1 / κ := by positivity
  have h2 : 0 < C / (e * κ) := by positivity
  set D := 1 + (g + C₁) / κ₁ with hD
  have hD1 : 1 ≤ D := by
    have : 0 < (g + C₁) / κ₁ := by positivity
    linarith
  have h3 : g ≤ κ₁ * D ^ 2 - C₁ := by
    have h4 : κ₁ * D ≤ κ₁ * D ^ 2 := by
      gcongr
      nlinarith
    have h5 : κ₁ * D = κ₁ + (g + C₁) := by rw [hD]; field_simp
    linarith
  have h6 : κ * (1 / κ) ≤ κ * (κ₁ * D ^ 2 - C₁) := by gcongr; linarith
  have h7 : κ * (C / (e * κ)) ≤ κ * (κ₁ * D ^ 2 - C₁) := by gcongr; linarith
  rw [mul_one_div_cancel hκ.ne'] at h6
  rw [show κ * (C / (e * κ)) = C / e by field_simp] at h7
  refine ⟨D, hD1, by linarith, h6, ?_⟩
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h8 := Real.add_one_le_exp (κ * (κ₁ * D ^ 2 - C₁))
  rw [div_le_iff₀ he] at h7
  nlinarith

/-- The distance of close pairs. -/
theorem exists_distance {c C a₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (ha₀ : 0 < a₀) :
    ∃ ζ : ℝ, 0 < ζ ∧ 2 * ζ ≤ 1 ∧ 9 * C ≤ c * a₀ / (16 * ζ ^ 2) := by
  have h1 : 0 < c * a₀ / (144 * C) := by positivity
  refine ⟨min (1 / 2) (c * a₀ / (144 * C)), lt_min (by norm_num) h1, ?_, ?_⟩
  · linarith [min_le_left (1 / 2) (c * a₀ / (144 * C))]
  set ζ := min (1 / 2) (c * a₀ / (144 * C)) with hζ
  have h2 : 0 < ζ := lt_min (by norm_num) h1
  have h3 : ζ ≤ 1 / 2 := min_le_left _ _
  have h4 : ζ ≤ c * a₀ / (144 * C) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h4 ⊢
  have h5 : ζ ^ 2 ≤ ζ := by nlinarith
  calc 9 * C * (16 * ζ ^ 2) ≤ 9 * C * (16 * ζ) := by gcongr
    _ = ζ * (144 * C) := by ring
    _ ≤ _ := h4

/-- The size of the boxes. -/
theorem exists_large {c₁ q B : ℝ} (hc₁ : 0 < c₁) (hq : 0 < q) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ B ≤ K₀ ∧ ∀ K ≥ K₀, 4 * Real.exp (-(c₁ * K)) ≤ q := by
  refine ⟨max 1 (max B (4 / (c₁ * q))), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), fun K hK => ?_⟩
  have h1 : 4 / (c₁ * q) ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h2 := Real.add_one_le_exp (c₁ * K)
  nlinarith

/-- The root of a ratio of partition functions. -/
theorem ratio_rpow_le {Z₀ Z₁ E : ℝ} (h₀ : 0 < Z₀) (h₁ : 0 ≤ Z₁) (h : Z₁ ≤ Real.exp E * Z₀) (q : ℕ) :
    (Z₁ / Z₀) ^ ((2 : ℝ) ^ (-(q : ℝ))) ≤ Real.exp (E / 2 ^ q) := by
  have h2 : Z₁ / Z₀ ≤ Real.exp E := by rwa [div_le_iff₀ h₀]
  refine (Real.rpow_le_rpow (div_nonneg h₁ h₀.le) h2 (by positivity)).trans (le_of_eq ?_)
  rw [← Real.exp_mul, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_eq_mul_inv]

/-- **The final estimate.** `x = u t μ` is the size of the first exponent, `N` the number of boxes. -/
theorem final_estimate {c C a₀ ζ D K μ x e c₁ q : ℝ} {N : ℕ} (hc : 0 < c) (ha₀ : 0 < a₀)
    (hζ : 0 < ζ) (hD : 0 < D) (hζC : 9 * C ≤ c * a₀ / (16 * ζ ^ 2)) (hx : ζ ^ 2 / (32 * D ^ 2) * K ≤ x)
    (hx0 : 0 ≤ x) (hμ : K ≤ μ) (hμ0 : 0 ≤ μ) (he : e ≤ a₀ / 20) (hc₁ : c₁ ≤ c * a₀ / (512 * D ^ 2))
    (hc₁' : c₁ ≤ a₀ / 20) (hK0 : 0 ≤ K) (hK : 4 * Real.exp (-(c₁ * K)) ≤ q) (hN : 1 ≤ N) :
    Real.exp (-(c / (4 * ζ ^ 2) * x * a₀ * N / 2)) * (2 * Real.exp (9 * C * x * N)) +
      Real.exp (-(a₀ * μ * N / 10)) * (2 * Real.exp (e * μ * N)) ≤ q ^ N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : -(c / (4 * ζ ^ 2) * x * a₀ * N / 2) + 9 * C * x * N ≤ -(c₁ * K) * N := by
    have h2 : 9 * C * x * N ≤ c * a₀ / (16 * ζ ^ 2) * x * N := by gcongr
    have h3 : c * a₀ / (16 * ζ ^ 2) * (ζ ^ 2 / (32 * D ^ 2) * K) * N ≤
        c * a₀ / (16 * ζ ^ 2) * x * N := by gcongr
    have h4 : c * a₀ / (16 * ζ ^ 2) * (ζ ^ 2 / (32 * D ^ 2) * K) * N =
        c * a₀ / (512 * D ^ 2) * K * N := by field_simp; ring
    have h5 : c₁ * K * N ≤ c * a₀ / (512 * D ^ 2) * K * N := by gcongr
    have h6 : c / (4 * ζ ^ 2) * x * a₀ * N / 2 = 2 * (c * a₀ / (16 * ζ ^ 2) * x * N) := by
      field_simp; ring
    linarith
  have h7 : -(a₀ * μ * N / 10) + e * μ * N ≤ -(c₁ * K) * N := by
    have h8 : e * μ * N ≤ a₀ / 20 * μ * N := by gcongr
    have h9 : c₁ * K * N ≤ a₀ / 20 * K * N := by gcongr
    have h10 : a₀ / 20 * K * N ≤ a₀ / 20 * μ * N := by gcongr
    linarith
  have h11 : ∀ {y z : ℝ}, y + z ≤ -(c₁ * K) * N →
      Real.exp y * (2 * Real.exp z) ≤ 2 * Real.exp (-(c₁ * K)) ^ N := fun {y z} h => by
    rw [← Real.exp_nat_mul, mul_comm (N : ℝ), mul_left_comm, ← Real.exp_add]
    gcongr
  have h12 : (4 : ℝ) ≤ 4 ^ N := le_self_pow₀ (by norm_num) (by omega)
  calc _ ≤ 2 * Real.exp (-(c₁ * K)) ^ N + 2 * Real.exp (-(c₁ * K)) ^ N := add_le_add (h11 h1) (h11 h7)
    _ = 4 * Real.exp (-(c₁ * K)) ^ N := by ring
    _ ≤ 4 ^ N * Real.exp (-(c₁ * K)) ^ N := by gcongr
    _ = (4 * Real.exp (-(c₁ * K))) ^ N := (mul_pow _ _ _).symm
    _ ≤ q ^ N := by gcongr

end BoseGas2D.Gas.IsolationBound
