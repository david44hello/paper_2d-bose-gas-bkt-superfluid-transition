-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ContactBoundHalf

/-!
# The bound for the first half of the time at low density

For small `ρ` the time scales `ρ^{-1/4}`, `ρ^{-1/2}`, `ρ^{-1+ε}`, `r₀²`, `δ` are far apart. This gives
the
bound for all contacts during the first half of the time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace BoseGas2D.Gas.ContactBound

/-- What is needed from a small density `ρ`. -/
structure IsSmall (R ε B ρ : ℝ) : Prop where
  log_large : 968 * B ^ 2 ≤ Real.log (1 / ρ)
  radius : R ≤ 2 / 5 * guardRadius ρ
  exponent : 4 * Real.log (1 / ρ) + 4 * B + 10 ≤ (guardRadius ρ / 3) ^ 2 / (8 * ρ ^ (-1 + ε))
  scale : 2 ≤ ρ ^ (-(1 / 4) : ℝ)
  scale_radius : (R + 1) ^ 2 ≤ ρ ^ (-(1 / 4) : ℝ)

theorem rpow_eq_exp {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ) :
    ρ ^ p = Real.exp (-p * Real.log (1 / ρ)) := by
  rw [Real.rpow_def_of_pos hρ, one_div, Real.log_inv]
  congr 1
  ring

theorem eventually_le_exp_div_pow {b : ℝ} (hb : 0 < b) (n : ℕ) (M : ℝ) :
    ∀ᶠ x : ℝ in atTop, M ≤ Real.exp (b * x) / x ^ n := by
  have h1 := (tendsto_exp_mul_div_rpow_atTop n b hb).eventually_ge_atTop M
  filter_upwards [h1] with x hx
  rwa [Real.rpow_natCast] at hx

theorem exists_isSmall (R ε B : ℝ) (hε : 0 < ε) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → 1 ≤ Real.log (1 / ρ) ∧ IsSmall R ε B ρ := by
  have h1 : ∀ᶠ x : ℝ in atTop, 968 * B ^ 2 ≤ x := eventually_ge_atTop _
  have h2 := eventually_le_exp_div_pow (b := 1 / 2) (by norm_num) 2 (5 / 2 * R)
  have h3 := eventually_le_exp_div_pow hε 5 (72 * (4 * |B| + 14))
  have h4 := eventually_le_exp_div_pow (b := 1 / 4) (by norm_num) 0 2
  have h5 := eventually_le_exp_div_pow (b := 1 / 4) (by norm_num) 0 ((R + 1) ^ 2)
  obtain ⟨X, hX⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (h4.and h5))))
  refine ⟨Real.exp (-max X 1), Real.exp_pos _, ?_, fun ρ hρ hρ1 => ?_⟩
  · rw [Real.exp_lt_one_iff]
    linarith [le_max_right X 1]
  · set x := Real.log (1 / ρ) with hx
    have hlog : max X 1 < x := by
      have := Real.log_lt_log hρ hρ1
      rw [Real.log_exp] at this
      rw [hx, one_div, Real.log_inv]
      linarith
    have hx1 : 1 ≤ x := (le_max_right X 1).trans hlog.le
    have hx0 : 0 < x := by linarith
    obtain ⟨g1, g2, g3, g4, g5⟩ := hX x ((le_max_left X 1).trans hlog.le)
    rw [pow_zero, div_one] at g4 g5
    have hsqrt : √ρ = Real.exp (-(1 / 2) * x) := by
      rw [Real.sqrt_eq_rpow, rpow_eq_exp hρ]
    have hguard : guardRadius ρ = Real.exp (1 / 2 * x) / x ^ 2 := by
      unfold guardRadius
      rw [hsqrt, ← hx, neg_mul, Real.exp_neg]
      field_simp
    have hquarter : ρ ^ (-(1 / 4) : ℝ) = Real.exp (1 / 4 * x) := by
      rw [rpow_eq_exp hρ, neg_neg]
    refine ⟨hx1, g1, ?_, ?_, ?_, ?_⟩
    · rw [hguard]
      linarith
    · rw [← hx, hguard, rpow_eq_exp hρ, ← hx]
      have h6 : (Real.exp (1 / 2 * x) / x ^ 2 / 3) ^ 2 / (8 * Real.exp (-(-1 + ε) * x)) =
          Real.exp (ε * x) / (72 * x ^ 4) := by
        have h7 : Real.exp (1 / 2 * x) ^ 2 = Real.exp (ε * x) * Real.exp (-(-1 + ε) * x) := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [div_pow, div_pow, h7]
        field_simp
        ring
      rw [h6, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at g3
      refine le_trans ?_ g3
      have h8 : 4 * x + 4 * B + 10 ≤ (4 * |B| + 14) * x := by
        nlinarith [le_abs_self B, abs_nonneg B]
      calc (4 * x + 4 * B + 10) * (72 * x ^ 4) ≤ ((4 * |B| + 14) * x) * (72 * x ^ 4) := by gcongr
        _ = 72 * (4 * |B| + 14) * x ^ 5 := by ring
    · rwa [hquarter]
    · rwa [hquarter]

theorem guardRadius_sq_le {ρ : ℝ} (hρ : 0 < ρ) (hl : 1 ≤ Real.log (1 / ρ)) :
    guardRadius ρ ^ 2 ≤ Real.log (1 / ρ) / ρ := by
  unfold guardRadius
  set x := Real.log (1 / ρ) with hx
  have hx0 : 0 < x := by linarith
  rw [div_pow, mul_pow, Real.sq_sqrt hρ.le, one_pow, div_le_div_iff₀ (by positivity) hρ]
  have h1 : 1 ≤ x * (x ^ 2) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (one_le_pow₀ hl))
  calc 1 * ρ ≤ x * (x ^ 2) ^ 2 * ρ := mul_le_mul_of_nonneg_right h1 hρ.le
    _ = x * (ρ * (x ^ 2) ^ 2) := by ring

/-- The side of the boxes and the time `δ` in terms of `ρ`. -/
theorem scale_facts {R ε B ρ L K δ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hl : 1 ≤ Real.log (1 / ρ))
    (hs : IsSmall R ε B ρ) (hL : 0 < L) (hK : 1 ≤ K) (hB : 1 ≤ B) (hk : 100 ≤ k)
    (h : IsScale ρ L K B k δ) : Real.log (1 / ρ) / ρ ≤ (L / k) ^ 2 ∧ 968 * ρ⁻¹ ≤ δ ∧
      2 * δ ≤ L ^ 2 ∧ guardRadius ρ ≤ L / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h.pos
  have hLs : L = k * (L / k) := by field_simp
  have hs0 : 0 < L / k := by positivity
  set x := Real.log (1 / ρ) with hx
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hs2 : x / ρ ≤ (L / k) ^ 2 := by
    have h1 := h.side_lower
    unfold energyScale at h1
    rw [← hx, mul_div_assoc', le_div_iff₀ hx0] at h1
    rw [div_le_iff₀ hρ]
    refine le_trans ?_ h1
    exact le_mul_of_one_le_left hx0.le hK
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ
  refine ⟨hs2, ?_, ?_, ?_⟩
  · refine le_trans ?_ h.time_lower
    rw [le_div_iff₀ hB0]
    refine le_trans ?_ hs2
    rw [div_eq_mul_inv]
    have h1 := mul_le_mul_of_nonneg_right hs.log_large hρinv.le
    have h2 : 968 * ρ⁻¹ * B ≤ 968 * ρ⁻¹ * B ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ hB two_ne_zero) (by positivity)
    linarith
  · have hδ2 : δ ≤ 2 * (L / k) ^ 2 := h.time_upper.trans (div_le_self (by positivity) hB)
    have hk' : (100 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 100 * (L / k) ≤ L := by
      conv_rhs => rw [hLs]
      exact mul_le_mul_of_nonneg_right hk' hs0.le
    have h2 : (100 * (L / k)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow] at h2
    linarith [sq_nonneg (L / k)]
  · exact le_of_sq_le_sq ((guardRadius_sq_le hρ hl).trans hs2) hs0.le

/-- The weight of the contacts at early times. -/
theorem early_exp_le {R ε B ρ s δ : ℝ} (hρ : 0 < ρ) (hs : IsSmall R ε B ρ) (hB : 1 ≤ B)
    (hs0 : 0 < s) (hδ0 : 0 < δ) (hδ1 : s ^ 2 / B ≤ δ) (hr₀ : 0 < guardRadius ρ)
    (hr₀s : guardRadius ρ ≤ s) :
    4 * Real.exp (-((guardRadius ρ / 3) ^ 2 / (8 * ρ ^ (-1 + ε))) +
      guardRadius ρ / 3 * (guardRadius ρ / 3 + 6 * s) / (2 * δ)) ≤ ρ ^ 4 / 2 := by
  have hB0 : 0 < B := by linarith
  have h1 : guardRadius ρ / 3 * (guardRadius ρ / 3 + 6 * s) / (2 * δ) ≤ 4 * B := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : s ^ 2 ≤ B * δ := by rwa [div_le_iff₀' hB0] at hδ1
    have h3 : guardRadius ρ / 3 * (guardRadius ρ / 3 + 6 * s) ≤ s / 3 * (s / 3 + 6 * s) := by
      gcongr
    have h4 : s / 3 * (s / 3 + 6 * s) = 19 / 9 * s ^ 2 := by ring
    have h5 : 0 < s ^ 2 := by positivity
    linarith
  have h4 : Real.exp (-((guardRadius ρ / 3) ^ 2 / (8 * ρ ^ (-1 + ε))) +
      guardRadius ρ / 3 * (guardRadius ρ / 3 + 6 * s) / (2 * δ)) ≤ Real.exp (-10) * ρ ^ 4 := by
    have h5 : ρ ^ 4 = Real.exp (-4 * Real.log (1 / ρ)) := by
      have h6 := rpow_eq_exp hρ (4 : ℕ)
      rw [Real.rpow_natCast] at h6
      rw [h6]
      norm_num
    rw [h5, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [hs.exponent]
  have h7 : Real.exp (-10) ≤ 1 / 8 := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    linarith [Real.add_one_le_exp 10]
  have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ ρ ^ 4 by positivity)
  linarith

/-- **The first half.** -/
theorem exists_half_bound (R c₀ C₀ : ℝ) (hR : 0 < R) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε K B : ℝ, 0 < ε → ε ≤ 1 / 8 → 1 ≤ K → 1 ≤ B → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ < 1 ∧
      ∀ ρ, 0 < ρ → ρ < ρ₁ → 0 < Real.log (1 / ρ) ∧
        ∀ (L h : ℝ) (k j : ℕ), 0 < L → 0 < h → h ≤ 1 → 100 ≤ k →
        IsScale ρ L K B k ((j + 1) * h) → ∀ (a z : Plane) (l : ℕ → Plane), ‖z - a‖ ≤ 6 * (L / k) →
          (∀ m : ℕ, m ≤ j + 1 → (m : ℝ) * h ≤ ρ ^ (-1 + ε) → ‖l m - l 0‖ ≤ guardRadius ρ / 10) →
          (∀ q : ℕ, 2 * q ≤ j + 1 → ∃ G : Finset ℕ, c₀ * Real.log (1 / ρ) ≤ G.card ∧ ∀ i ∈ G,
            ρ ^ (-(1 / 4) : ℝ) ≤ 2 ^ i ∧ (2 : ℝ) ^ i ≤ ρ ^ (-(1 / 2) : ℝ) ∧
              ∀ m : ℕ, q + m ≤ j + 1 → (m : ℝ) * h ≤ 4 * 2 ^ i →
                ‖l (q + m) - l q‖ ≤ C₀ * √(2 ^ i)) →
          guardRadius ρ < torusNorm L (a - l 0) →
            armIntegral h a z
                ((contactSet L R h (16 * (L / k)) 0 ((j + 1) * h / 2) j a l).indicator 1) ≤
              ENNReal.ofReal (heat ((j + 1) * h) (z - a) *
                (C / Real.log (1 / ρ) * halfOcc L h (ρ ^ (-1 + ε)) C j a z l + ρ ^ 4 / 2)) := by
  have hpi := Real.pi_pos
  set C₁ : ℝ := 512 * Real.pi * Real.exp ((C₀ + 3) ^ 2 / 2) / c₀ with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨16 + C₁, by positivity, fun ε K B hε hε' hK hB => ?_⟩
  obtain ⟨ρ₁, hρ₁, hρ₁', hsmall⟩ := exists_isSmall R ε B hε
  refine ⟨ρ₁, hρ₁, hρ₁', fun ρ hρ hρρ => ?_⟩
  obtain ⟨hl1, hs⟩ := hsmall ρ hρ hρρ
  refine ⟨by linarith, fun L h k j hL hh hh1 hk hscale a z l hz hwin hgood hsep => ?_⟩
  set x := Real.log (1 / ρ) with hx
  have hx0 : 0 < x := by linarith
  have hρ1 : ρ < 1 := hρρ.trans hρ₁'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hscale.pos
  set s := L / k with hsdef
  have hs0 : 0 < s := by positivity
  set δ : ℝ := (j + 1) * h with hδ
  have hδ0 : 0 < δ := by positivity
  have hB0 : 0 < B := by linarith
  obtain ⟨hs2, hinv', hδL, hr₀s⟩ := scale_facts hρ hl1 hs hL hK hB hk hscale
  have hδ1 : s ^ 2 / B ≤ δ := hscale.time_lower
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hrpow : ∀ p : ℝ, -1 ≤ p → ρ ^ p ≤ ρ⁻¹ := by
    intro p hp
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hp
  set t₀ := ρ ^ (-1 + ε) with ht₀
  have ht₀1 : 1 ≤ t₀ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have ht₀2 : t₀ ≤ ρ⁻¹ := hrpow _ (by linarith)
  have hr₀ : 0 < guardRadius ρ := by unfold guardRadius; positivity
  refine (contactSet_split (t₀ := t₀) a z l).trans ?_
  have hearly := early_le (b := 16 * s) (R := R) (L := L) hh (by linarith : 0 < t₀)
    (by linarith) a z hz l hr₀ hs.radius hsep hwin
  have hmiddle := middle_le (R := R) (C₀ := C₀) (D := 22 * s) (b := 16 * s) (t₀ := t₀)
    (lam := c₀ * x) (j := j) hh hL hR.le hC₀.le ht₀1 hδL a z (by linarith) l (by positivity)
    fun q hq => by
      obtain ⟨G, hG1, hG2⟩ := hgood q hq
      refine ⟨G, hG1, fun i hi => ?_⟩
      obtain ⟨g1, g2, g3⟩ := hG2 i hi
      have g4 : (2 : ℝ) ^ i ≤ ρ⁻¹ := g2.trans (hrpow _ (by norm_num))
      refine ⟨by linarith [hs.scale], hs.scale_radius.trans g1, by linarith, ?_, g3⟩
      have h1 : √(2 * 2 ^ i) ≤ s / (22 * B) := by
        rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
        calc 2 * 2 ^ i * (22 * B) ^ 2 = 968 * B ^ 2 * 2 ^ i := by ring
          _ ≤ x * ρ⁻¹ := mul_le_mul hs.log_large g4 (by positivity) hx0.le
          _ ≤ s ^ 2 := by rwa [← div_eq_mul_inv]
      calc √(2 * 2 ^ i) * (22 * s) ≤ s / (22 * B) * (22 * s) := by gcongr
        _ = s ^ 2 / B := by field_simp
        _ ≤ δ := hδ1
  refine (add_le_add hearly hmiddle).trans ?_
  have hheat : 0 ≤ heat δ (z - a) := Unfold.heat_nonneg hδ0 _
  have hocc0 := halfOcc_nonneg L h t₀ 16 j a z l
  rw [← ENNReal.ofReal_add (mul_nonneg hheat (by positivity))
    (mul_nonneg hheat (by positivity)), ← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hheat)
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have h1 : 512 * Real.pi * Real.exp ((C₀ + 3) ^ 2 / 2) / (c₀ * x) = C₁ / x := by
      rw [hC₁, div_div]
    rw [h1]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hx0.le)
      (halfOcc_mono hh (by norm_num) (by linarith) j a z l) hocc0 (by positivity)
  · exact early_exp_le hρ hs hB hs0 hδ0 hδ1 hr₀ hr₀s

end BoseGas2D.Gas.ContactBound
