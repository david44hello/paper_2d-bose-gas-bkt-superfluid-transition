-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# Sums over the lattice shifts of several particles

The free kernel between bounded configurations, one of them shifted by lattice vectors, is bounded
by a summable function of the shifts, also with a factor that grows quadratically in the shifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Limit

/-- A product of sums is a sum of products, for terms in `[0,∞]`. -/
theorem ennreal_prod_tsum {κ : Type*} : ∀ (n : ℕ) (f : Fin n → κ → ℝ≥0∞),
    ∏ i, ∑' k, f i k = ∑' u : Fin n → κ, ∏ i, f i (u i)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_succ, ennreal_prod_tsum n, ← (Fin.consEquiv (fun _ => κ)).tsum_eq,
      ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

/-- Products of summable functions are summable. -/
theorem summable_pi_prod {κ : Type*} {n : ℕ} {f : Fin n → κ → ℝ} (h0 : ∀ i k, 0 ≤ f i k)
    (hs : ∀ i, Summable (f i)) : Summable fun u : Fin n → κ => ∏ i, f i (u i) := by
  have hne : ∑' u : Fin n → κ, ∏ i, ENNReal.ofReal (f i (u i)) ≠ ∞ := by
    rw [← ennreal_prod_tsum n fun i k => ENNReal.ofReal (f i k)]
    exact ENNReal.prod_ne_top fun i _ => (hs i).tsum_ofReal_ne_top
  refine (ENNReal.summable_toReal hne).congr fun u => ?_
  rw [ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => ENNReal.toReal_ofReal (h0 i (u i))

theorem summable_int_gauss {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) := by
  have hnat : Summable fun k : ℕ => (1 + (k : ℝ) ^ 2) * Real.exp (-c * (k : ℝ) ^ 2) := by
    have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hc
    have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 hc
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h0.add h2)
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have hexp : Real.exp (-c * (k : ℝ) ^ 2) ≤ Real.exp (-c * k) :=
      Real.exp_le_exp.2 (by nlinarith)
    have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 1 + (k : ℝ) ^ 2)
    simpa [add_mul] using this
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

theorem norm_period_sq (L : ℝ) (u : Fin 2 → ℤ) :
    ‖period L u‖ ^ 2 = L ^ 2 * (u 0 : ℝ) ^ 2 + L ^ 2 * (u 1 : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [period, mul_pow]

theorem summable_heat_period {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Summable fun u : Fin 2 → ℤ => (1 + (u 0 : ℝ) ^ 2) * heat t (period L u) := by
  have hc : 0 < L ^ 2 / (4 * t) := by positivity
  have hsum := (summable_pi_prod (n := 2) (f := fun _ (k : ℤ) =>
    (1 + (k : ℝ) ^ 2) * Real.exp (-(L ^ 2 / (4 * t)) * (k : ℝ) ^ 2)) (fun _ k => by positivity)
    fun _ => summable_int_gauss hc).mul_left (4 * Real.pi * t)⁻¹
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) hsum
  · unfold heat; positivity
  · rw [Fin.prod_univ_two]
    have hexp : Real.exp (-‖period L u‖ ^ 2 / (4 * t)) =
        Real.exp (-(L ^ 2 / (4 * t)) * (u 0 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 1 : ℝ) ^ 2) := by
      rw [← Real.exp_add, norm_period_sq]
      congr 1; field_simp; ring
    unfold heat
    rw [hexp]
    have h1 : (1 : ℝ) ≤ 1 + (u 1 : ℝ) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hpos : 0 ≤ (4 * Real.pi * t)⁻¹ * ((1 + (u 0 : ℝ) ^ 2) *
        (Real.exp (-(L ^ 2 / (4 * t)) * (u 0 : ℝ) ^ 2) *
          Real.exp (-(L ^ 2 / (4 * t)) * (u 1 : ℝ) ^ 2))) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hpos
    linarith

/-- The heat kernel at a bounded distance from a lattice vector. -/
theorem heat_add_period_le {t D : ℝ} (ht : 0 < t) (L : ℝ) {z : Plane} (hz : ‖z‖ ≤ D)
    (u : Fin 2 → ℤ) :
    heat t (z + period L u) ≤
      2 * Real.exp (D ^ 2 / (4 * t)) * heat (2 * t) (period L u) := by
  have htri : ‖period L u‖ ≤ ‖z + period L u‖ + ‖z‖ := by
    have := norm_sub_le (z + period L u) z
    simpa using this
  have hsq : ‖period L u‖ ^ 2 ≤ 2 * ‖z + period L u‖ ^ 2 + 2 * D ^ 2 := by
    have h1 : ‖period L u‖ ^ 2 ≤ (‖z + period L u‖ + ‖z‖) ^ 2 := by gcongr
    have h2 : ‖z‖ ^ 2 ≤ D ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖z + period L u‖ - ‖z‖)]
  have hexp : Real.exp (-‖z + period L u‖ ^ 2 / (4 * t)) ≤
      Real.exp (D ^ 2 / (4 * t)) * Real.exp (-‖period L u‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← sub_nonneg]
    have : D ^ 2 / (4 * t) + -‖period L u‖ ^ 2 / (4 * (2 * t)) - -‖z + period L u‖ ^ 2 / (4 * t) =
        (2 * ‖z + period L u‖ ^ 2 + 2 * D ^ 2 - ‖period L u‖ ^ 2) / (8 * t) := by
      field_simp; ring
    rw [this]
    exact div_nonneg (by linarith) (by positivity)
  unfold heat
  calc (4 * Real.pi * t)⁻¹ * Real.exp (-‖z + period L u‖ ^ 2 / (4 * t))
      ≤ (4 * Real.pi * t)⁻¹ *
        (Real.exp (D ^ 2 / (4 * t)) * Real.exp (-‖period L u‖ ^ 2 / (4 * (2 * t)))) := by gcongr
    _ = _ := by field_simp

/-- The factor `∏_i (1 + (u_i)₁²)`, which dominates all weights of the shifts that occur. -/
def windFactor {n : ℕ} (u : Fin n → Fin 2 → ℤ) : ℝ := ∏ i, (1 + (u i 0 : ℝ) ^ 2)

/-- A summable bound for the free kernel between configurations at distance at most `D`. -/
def shiftBound (L t D : ℝ) {n : ℕ} (u : Fin n → Fin 2 → ℤ) : ℝ :=
  ∏ i, 2 * Real.exp (D ^ 2 / (4 * t)) * heat (2 * t) (period L (u i))

theorem shiftBound_nonneg {t : ℝ} (ht : 0 < t) (L D : ℝ) {n : ℕ} (u : Fin n → Fin 2 → ℤ) :
    0 ≤ shiftBound L t D u := by
  unfold shiftBound heat; positivity

theorem windFactor_nonneg {n : ℕ} (u : Fin n → Fin 2 → ℤ) : 0 ≤ windFactor u := by
  unfold windFactor; positivity

theorem one_le_windFactor {n : ℕ} (u : Fin n → Fin 2 → ℤ) : 1 ≤ windFactor u :=
  Finset.one_le_prod₀ fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

theorem sum_le_prod_one_add {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i _ => ha i
    nlinarith [ha i, mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (ha i)),
      mul_nonneg (ha i) h0]

theorem sq_sum_le_windFactor {n : ℕ} (u : Fin n → Fin 2 → ℤ) :
    (∑ i, (u i 0 : ℝ)) ^ 2 ≤ n * windFactor u := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (u i 0 : ℝ))
  have h2 := sum_le_prod_one_add Finset.univ fun i => sq_nonneg (u i 0 : ℝ)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  unfold windFactor; linarith

theorem summable_windFactor_mul_shiftBound {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D : ℝ) (n : ℕ) :
    Summable fun u : Fin n → Fin 2 → ℤ => windFactor u * shiftBound L t D u := by
  have hs := (summable_heat_period hL (by positivity : 0 < 2 * t)).mul_left
    (2 * Real.exp (D ^ 2 / (4 * t)))
  refine (summable_pi_prod (n := n) (f := fun _ => _) (fun _ u => ?_) fun _ => hs).congr fun u => ?_
  · unfold heat; positivity
  · unfold windFactor shiftBound
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring

theorem freeKernel_le_shiftBound {t D : ℝ} (ht : 0 < t) (L : ℝ) {n : ℕ} {X Y : Fin n → Plane}
    (hD : ∀ i, ‖Y i - X i‖ ≤ D) (u : Fin n → Fin 2 → ℤ) :
    freeKernel t X (fun i => Y i + period L (u i)) ≤ shiftBound L t D u := by
  unfold freeKernel shiftBound
  refine Finset.prod_le_prod₀ (fun i _ => by unfold heat; positivity) fun i _ => ?_
  rw [add_sub_right_comm]
  exact heat_add_period_le ht L (hD i) (u i)

end BoseGas2D.Gas.Limit
