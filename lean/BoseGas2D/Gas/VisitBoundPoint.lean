-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.UnfoldHeat
import BoseGas2D.Gas.VisitBoundBoxes

/-!
# The weight of one visiting path

A path of the diameter bin `i` that visits the neighbourhood of a box of `U` carries a weight
`exp(lam N)`. The end points `x`, `x'` of the bridge are at the box distance `M` from `U`. Both
`exp(lam N)` and `exp(2 κ₂ M²)` are paid for with a small part of the exponents `g` and `κ₁ i²` and with a
widening of the Gaussians at the two ends.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.VisitBound

theorem heat_widen {σ : ℝ} (hσ : 0 < σ) (z : Plane) :
    heat σ z * Real.exp (‖z‖ ^ 2 / (8 * σ)) = 2 * heat (2 * σ) z := by
  have hpi := Real.pi_pos
  have h : -‖z‖ ^ 2 / (4 * σ) + ‖z‖ ^ 2 / (8 * σ) = -‖z‖ ^ 2 / (4 * (2 * σ)) := by
    field_simp
    ring
  unfold heat
  rw [mul_assoc, ← Real.exp_add, h]
  field_simp

theorem lam_count_le {A i N lam g κ κ₁ t : ℝ} (hlam : 0 ≤ lam) (hg : 0 ≤ g) (hκ : 0 ≤ κ)
    (hN : N ≤ 2 * (2 * A + 3) ^ 2 + 8 * ((i + 1) ^ 2 * t)) (h1 : lam ≤ κ * g) (h2 : lam * t ≤ κ)
    (h3 : 16 * (2 * A + 3) ^ 2 * κ ≤ 1) (h4 : 256 * κ ≤ κ₁) (h5 : κ ≤ 1) :
    lam * N ≤ g / 8 + κ₁ * i ^ 2 / 16 + 16 := by
  have e1 : lam * N ≤ lam * (2 * (2 * A + 3) ^ 2) + 8 * (i + 1) ^ 2 * (lam * t) := by
    calc _ ≤ lam * (2 * (2 * A + 3) ^ 2 + 8 * ((i + 1) ^ 2 * t)) := by gcongr
      _ = _ := by ring
  have e2 : lam * (2 * (2 * A + 3) ^ 2) ≤ g / 8 := by
    calc _ ≤ κ * g * (2 * (2 * A + 3) ^ 2) := by gcongr
      _ = 16 * (2 * A + 3) ^ 2 * κ * (g / 8) := by ring
      _ ≤ 1 * (g / 8) := by gcongr
      _ = _ := one_mul _
  have e3 : 8 * (i + 1) ^ 2 * (lam * t) ≤ 8 * (i + 1) ^ 2 * κ := by gcongr
  have e4 : 8 * (i + 1) ^ 2 * κ ≤ (16 * i ^ 2 + 16) * κ := by
    gcongr
    nlinarith [sq_nonneg (i - 1)]
  have e5 : 256 * κ * i ^ 2 ≤ κ₁ * i ^ 2 := by gcongr
  nlinarith

theorem colour_le {A i M κ₁ κ₂ t p₁ p₂ q₁ q₂ D : ℝ} (hM0 : 0 ≤ M) (hκ₂ : 0 ≤ κ₂)
    (hM : M ≤ A + 1 + D + p₁ + p₂) (hD : D ^ 2 = (i + 1) ^ 2 * t) (ht : t ≤ 2)
    (h1 : p₁ ^ 2 ≤ 32 * q₁) (h2 : p₂ ^ 2 ≤ 32 * q₂) (h3 : 256 * κ₂ ≤ 1) (h4 : 512 * κ₂ ≤ κ₁) :
    2 * κ₂ * M ^ 2 ≤ κ₁ * i ^ 2 / 16 + ((A + 1) ^ 2 + 1) + q₁ + q₂ := by
  have e1 : M ^ 2 ≤ 4 * ((A + 1) ^ 2 + D ^ 2 + p₁ ^ 2 + p₂ ^ 2) := by
    refine (pow_le_pow_left₀ hM0 hM 2).trans ?_
    nlinarith [sq_nonneg (A + 1 - D), sq_nonneg (A + 1 - p₁), sq_nonneg (A + 1 - p₂),
      sq_nonneg (D - p₁), sq_nonneg (D - p₂), sq_nonneg (p₁ - p₂)]
  have e2 : D ^ 2 ≤ 4 * i ^ 2 + 4 := by
    rw [hD]
    calc _ ≤ (i + 1) ^ 2 * 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (i - 1)]
  have hq₁ : 0 ≤ q₁ := by nlinarith [sq_nonneg p₁]
  have hq₂ : 0 ≤ q₂ := by nlinarith [sq_nonneg p₂]
  have e3 : 2 * κ₂ * M ^ 2 ≤
      2 * κ₂ * (4 * ((A + 1) ^ 2 + (4 * i ^ 2 + 4) + 32 * q₁ + 32 * q₂)) := by
    gcongr
    linarith
  have e4 : 256 * κ₂ * ((A + 1) ^ 2 + 1 + q₁ + q₂) ≤ 1 * ((A + 1) ^ 2 + 1 + q₁ + q₂) := by
    gcongr
  have e5 : 512 * κ₂ * i ^ 2 ≤ κ₁ * i ^ 2 := by gcongr
  nlinarith [mul_nonneg hκ₂ (sq_nonneg (A + 1))]

/-- The square of a displacement in units of the side `s`, for a Gaussian of time `σ ≤ 4 s²`. -/
theorem sq_div_side_le {s σ e : ℝ} (hs : 0 < s) (hσ : 0 < σ) (h : σ ≤ 4 * s ^ 2) :
    (e / s) ^ 2 ≤ 32 * (e ^ 2 / (8 * σ)) := by
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h1 : 32 * (e ^ 2 / (8 * σ)) * s ^ 2 = e ^ 2 * (4 * s ^ 2 / σ) := by field_simp; ring
  rw [h1]
  exact le_mul_of_one_le_right (sq_nonneg e) ((one_le_div hσ).2 h)

open Classical in
/-- **The weight of one path.** -/
theorem weight_le {L g lam κ κ₁ κ₂ σ₁ σ₂ δ : ℝ} {A k r M i : ℕ} [NeZero k]
    {U : Finset (Fin 2 → ZMod k)} {x x' : Plane} {w : Fin (r + 1) → Plane} (hL : 0 < L)
    (hM : ∀ n, boxOf L k x ∈ boxNear n U → boxOf L k x' ∈ boxNear n U → M ≤ n)
    (hd : ∀ j j', ‖w j - w j'‖ ≤ (i + 1) * √δ) (hvis : ∃ c ∈ U, Visits L A c w)
    (hδ : 0 < δ) (hδs : δ ≤ 2 * (L / k) ^ 2) (hσ₁ : 0 < σ₁) (hσ₁s : σ₁ ≤ 4 * (L / k) ^ 2)
    (hσ₂ : 0 < σ₂) (hσ₂s : σ₂ ≤ 4 * (L / k) ^ 2) (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (hlamg : lam ≤ κ * g) (hlamδ : lam * δ ≤ κ * (L / k) ^ 2)
    (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκA : 16 * (2 * (A : ℝ) + 3) ^ 2 * κ ≤ 1) (hκκ₁ : 256 * κ ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hκ₂1 : 256 * κ₂ ≤ 1) (hκ₂κ₁ : 512 * κ₂ ≤ κ₁) :
    Real.exp (lam * ((U.filter fun c => Visits L A c w).card : ℝ)) *
        (heat σ₁ (w 0 - x) * heat σ₂ (x' - w (Fin.last r))) ≤
      Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        (4 * Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17))) *
          (heat (2 * σ₁) (w 0 - x) * heat (2 * σ₂) (x' - w (Fin.last r))) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hs : 0 < L / k := div_pos hL hk
  set s := L / k with hsdef
  set N : ℝ := ((U.filter fun c => Visits L A c w).card : ℝ)
  set e₁ := ‖w 0 - x‖
  set e₂ := ‖x' - w (Fin.last r)‖
  set d := (i + 1 : ℝ) * √δ
  have he₁ : 0 ≤ e₁ := norm_nonneg _
  have he₂ : 0 ≤ e₂ := norm_nonneg _
  have hd0 : 0 ≤ d := by positivity
  have hD : (d / s) ^ 2 = ((i : ℝ) + 1) ^ 2 * (δ / s ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, mul_div_assoc]
  have hN : N ≤ 2 * (2 * (A : ℝ) + 3) ^ 2 + 8 * (((i : ℝ) + 1) ^ 2 * (δ / s ^ 2)) := by
    rw [← hD]
    exact card_visits_le hL A U hd0 hd
  have h1 : lam * N ≤ g / 8 + κ₁ * (i : ℝ) ^ 2 / 16 + 16 := by
    refine lam_count_le hlam hg hκ hN hlamg ?_ hκA hκκ₁ hκ1
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hlamδ
  have hMle : (M : ℝ) ≤ A + 1 + d / s + e₁ / s + e₂ / s := by
    obtain ⟨c, hc, hcw⟩ := hvis
    have h2 : M ≤ A + ⌈((e₁ + e₂) + d) / s⌉₊ := by
      refine hM _ (boxOf_mem_of_visits hL hc hcw hd (i := 0) ?_)
        (boxOf_mem_of_visits hL hc hcw hd (i := Fin.last r) ?_)
      · rw [norm_sub_rev]; linarith
      · linarith
    have h3 : (M : ℝ) ≤ A + (⌈((e₁ + e₂) + d) / s⌉₊ : ℝ) := by exact_mod_cast h2
    have h4 := Nat.ceil_lt_add_one (a := ((e₁ + e₂) + d) / s) (by positivity)
    rw [add_div, add_div] at h4 h3
    linarith
  have h2 := colour_le (κ₁ := κ₁) (Nat.cast_nonneg M) hκ₂ hMle hD
    ((div_le_iff₀ (by positivity)).2 hδs) (sq_div_side_le hs hσ₁ hσ₁s)
    (sq_div_side_le hs hσ₂ hσ₂s) hκ₂1 hκ₂κ₁
  have hh₁ : 0 ≤ heat σ₁ (w 0 - x) := Unfold.heat_nonneg hσ₁ _
  have hh₂ : 0 ≤ heat σ₂ (x' - w (Fin.last r)) := Unfold.heat_nonneg hσ₂ _
  have h3 : Real.exp (lam * N) ≤ Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
      Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
        (Real.exp (e₁ ^ 2 / (8 * σ₁)) * Real.exp (e₂ ^ 2 / (8 * σ₂))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  calc _ ≤ (Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
          (Real.exp (e₁ ^ 2 / (8 * σ₁)) * Real.exp (e₂ ^ 2 / (8 * σ₂)))) *
            (heat σ₁ (w 0 - x) * heat σ₂ (x' - w (Fin.last r))) := by gcongr
    _ = Real.exp (-2 * (g / 16 + κ₂ * (M : ℝ) ^ 2)) *
        Real.exp (g / 4 + κ₁ * (i : ℝ) ^ 2 / 8 + (((A : ℝ) + 1) ^ 2 + 17)) *
          ((heat σ₁ (w 0 - x) * Real.exp (e₁ ^ 2 / (8 * σ₁))) *
            (heat σ₂ (x' - w (Fin.last r)) * Real.exp (e₂ ^ 2 / (8 * σ₂)))) := by ring
    _ = _ := by
        rw [heat_widen hσ₁, heat_widen hσ₂]
        ring

end BoseGas2D.Gas.VisitBound
