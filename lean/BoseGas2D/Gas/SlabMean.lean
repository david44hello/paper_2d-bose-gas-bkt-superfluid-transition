-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SlabHolder
public import BoseGas2D.Gas.SlabLimit

/-!
# The mean over the paths in terms of traces

The normalization of the law of the paths, and the bound for a slab on a fixed time grid. The potential
in the slab is made nonnegative by a constant.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

open Chessboard

variable {n : ℕ} {L T : ℝ} {v : ℝ → ℝ≥0∞}

/-- The trace of the kernel on the time grid with `j + 1` steps and the potential `V`. -/
def gridTrace (L t : ℝ) (V : (Fin n → Plane) → ℝ) (j : ℕ) : ℝ :=
  Limit.closedSum L n (fun _ => 1) (gridKernel V (t / (j + 1)) j)

theorem swap_measurable (n j : ℕ) :
    Measurable fun (w : Legs n j) (k : Fin (j + 1)) (i : Fin n) => w i k := by fun_prop

/-- The total weight of the paths. -/
theorem lintegral_legsWeight (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ) :
    ∫⁻ w : Legs n j, legsWeight v L T m w ∂(Measure.pi fun _ => planeLegs L j) =
      (n ! : ℝ≥0∞) * ENNReal.ofReal (gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) j) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  have hU := isPotential_energy (n := n) hv L m
  have hE := fun _ : ℕ => hU.measurable_exp (-(1 / T / ((j : ℝ) + 1)))
  simp_rw [legsWeight_eq hL m hh]
  rw [gridTrace, ← cyclicTrace_const hL hU (Limit.energy_nonneg v L m) ht j hh,
    ← lintegral_pathWeight_eq hL hh j hE fun _ => hU.isInv_exp _]
  exact lintegral_legs L j ((measurable_pathWeight hL hh hE j).comp (swap_measurable n j))

theorem factorial_mul_gridPart (v : ℝ → ℝ≥0∞) (L T : ℝ) (m j n : ℕ) :
    (n ! : ℝ≥0∞) * gridPart v L T m j n =
      ∫⁻ w : Legs n j, legsWeight v L T m w ∂(Measure.pi fun _ => planeLegs L j) :=
  factorial_mul_inv n _

theorem gridTrace_energy_pos (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ) :
    0 < gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) j :=
  gridTrace_pos hL (isPotential_energy hv L m) (Limit.energy_nonneg v L m) (one_div_pos.2 hT) j

/-! ### Roots -/

theorem inv_mul_le_of_pow_le {N : ℕ} (hN : N ≠ 0) {x : ℝ≥0∞} {e r₀ r₁ : ℝ} (he : 0 ≤ e) (h₀ : 0 < r₀)
    (h₁ : 0 ≤ r₁) (hx : x ^ N ≤
      ENNReal.ofReal e ^ N * (ENNReal.ofReal r₁ * ENNReal.ofReal r₀ ^ (N - 1))) :
    (ENNReal.ofReal r₀)⁻¹ * x ≤ ENNReal.ofReal (e * (r₁ / r₀) ^ (N : ℝ)⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  refine le_of_pow_le_pow hN ?_
  have hdiv : 0 ≤ r₁ / r₀ := div_nonneg h₁ h₀.le
  have h1 : (e * (r₁ / r₀) ^ ((k.succ : ℕ) : ℝ)⁻¹) ^ k.succ =
      (r₀⁻¹) ^ k.succ * (e ^ k.succ * (r₁ * r₀ ^ k)) := by
    rw [mul_pow, Real.rpow_inv_natCast_pow hdiv hN, inv_pow, pow_succ r₀]
    field_simp
  rw [← ENNReal.ofReal_pow (mul_nonneg he (Real.rpow_nonneg hdiv _)), h1,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h₁,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow he, ENNReal.ofReal_pow h₀.le,
    ENNReal.ofReal_inv_of_pos h₀, mul_pow]
  gcongr
  exact hx

/-! ### The slab on a fixed grid -/

/-- The energy with the field `W`, shifted by a constant. -/
def fieldV (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (W : (Fin n → Plane) → ℝ) (B : ℝ) :
    (Fin n → Plane) → ℝ := fun X => energy v L m X - W X + B

theorem isPotential_fieldV (hv : Measurable v) (L : ℝ) (m : ℕ) {W : (Fin n → Plane) → ℝ}
    (hW : IsPotential L W) (B : ℝ) : IsPotential L (fieldV v L m W B) where
  measurable := ((isPotential_energy hv L m).measurable.sub hW.measurable).add_const B
  bounded := by
    obtain ⟨B₁, h₁⟩ := (isPotential_energy (n := n) hv L m).bounded
    obtain ⟨B₂, h₂⟩ := hW.bounded
    refine ⟨B₁ + B₂ + |B|, fun X => ?_⟩
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (h₁ X) (h₂ X))) le_rfl)
  periodic X u := by
    unfold fieldV
    rw [(isPotential_energy hv L m).periodic X u, hW.periodic X u]
  symm π X := by
    unfold fieldV
    rw [(isPotential_energy hv L m).symm π X, hW.symm π X]

theorem fieldV_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {W : (Fin n → Plane) → ℝ} {B : ℝ}
    (hB : ∀ X, |W X| ≤ B) (X : Fin n → Plane) : 0 ≤ fieldV v L m W B X := by
  have h1 := Limit.energy_nonneg v L m X
  have h2 := (abs_le.1 (hB X)).2
  unfold fieldV
  linarith

theorem sum_ite_lt {J M : ℕ} (hM : M ≤ J) (B : ℝ) :
    ∑ k : Fin J, (if (k : ℕ) < M then B else 0) = M * B := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < M then B else 0) J, ← Finset.sum_filter]
  have h4 : (Finset.range J).filter (fun k => k < M) = Finset.range M := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The weight with the exponential of the field in the slab. -/
theorem legsWeight_mul_exp (hL : 0 < L) (m : ℕ) {j M : ℕ} (hM : M ≤ j + 1)
    (hh : 0 < 1 / T / ((j : ℝ) + 1)) (W : (Fin n → Plane) → ℝ) (B : ℝ) (w : Legs n j) :
    legsWeight v L T m w * ENNReal.ofReal (Real.exp (1 / T / ((j : ℝ) + 1) *
        ∑ k : Fin (j + 1), if (k : ℕ) < M then W (fun i => w i k) else 0)) =
      ENNReal.ofReal (Real.exp (1 / T / ((j : ℝ) + 1) * (M * B))) *
        pathWeight L (1 / T / ((j : ℝ) + 1)) (fun k X => ENNReal.ofReal (Real.exp
          (-(1 / T / ((j : ℝ) + 1)) * slabV M (energy v L m) (fieldV v L m W B) k X)))
            fun k i => w i k := by
  rw [legsWeight_eq hL m hh]
  set h := 1 / T / ((j : ℝ) + 1)
  unfold pathWeight
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_sum,
    mul_assoc, mul_left_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 3
  rw [← sum_ite_lt hM B, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold slabV fieldV
  split_ifs <;> ring

/-- **The bound for a slab on a fixed grid.** -/
theorem gridMean_slab_le (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m : ℕ) {j p q : ℕ}
    (hq : q ≤ p) (hj : j + 1 = 2 ^ p) {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {B : ℝ}
    (hB : ∀ X, |W X| ≤ B) :
    gridMean v L T m (fun w : Legs n j => ENNReal.ofReal (Real.exp (1 / T / ((j : ℝ) + 1) *
        ∑ k : Fin (j + 1), if (k : ℕ) < 2 ^ (p - q) then W (fun i => w i k) else 0))) ≤
      ENNReal.ofReal (Real.exp (1 / T / ((j : ℝ) + 1) * (((2 ^ (p - q) : ℕ) : ℝ) * B)) *
        (Real.exp (1 / T / ((j : ℝ) + 1) * (2 * B)) *
          (gridTrace L (1 / T) (fieldV v L m W B) j /
            gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) j) ^
              ((2 ^ q : ℕ) : ℝ)⁻¹)) := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  have hU := isPotential_energy (n := n) hv L m
  have hU0 := Limit.energy_nonneg (ι := Fin n) v L m
  have hV := isPotential_fieldV hv L m hW B
  have hV0 := fieldV_nonneg v L m hB
  set M := 2 ^ (p - q) with hM
  have hMle : M ≤ j + 1 := by
    rw [hj]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le p q)
  have hslab : ∀ k, IsPotential L (slabV M (energy v L m) (fieldV v L m W B) k) := fun k => by
    unfold slabV; split_ifs <;> assumption
  have hE := fun k => (hslab k).measurable_exp (-(1 / T / ((j : ℝ) + 1)))
  have hEi := fun k => (hslab k).isInv_exp (-(1 / T / ((j : ℝ) + 1)))
  have hD : ∀ X, |energy v L m X - fieldV v L m W B X| ≤ 2 * B := fun X => by
    have h1 := abs_le.1 (hB X)
    unfold fieldV
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hr₀ : 0 < gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) j :=
    gridTrace_energy_pos hv hL hT m j
  have hr₁ : 0 < gridTrace L (1 / T) (fieldV v L m W B) j := gridTrace_pos hL hV hV0 ht j
  have hc₀ := cyclicTrace_const hL hU hU0 ht j hh
  have hc₁ := cyclicTrace_const hL hV hV0 ht j hh
  have hholder := cyclicTrace_slab_pow_le hL hh hq hj hU.measurable hV.measurable hD
    (hU.measurable_exp _) (hV.measurable_exp _) hE (by rw [hc₀]; exact ENNReal.ofReal_ne_top)
      (by rw [hc₁]; exact ENNReal.ofReal_ne_top)
  rw [hc₀, hc₁] at hholder
  have hroot := inv_mul_le_of_pow_le (by positivity) (Real.exp_pos _).le hr₀ hr₁.le hholder
  have hm : Measurable fun w : Legs n j => pathWeight L (1 / T / ((j : ℝ) + 1))
      (fun k X => ENNReal.ofReal (Real.exp (-(1 / T / ((j : ℝ) + 1)) *
        slabV M (energy v L m) (fieldV v L m W B) k X))) fun k i => w i k :=
    (measurable_pathWeight hL hh hE j).comp (swap_measurable n j)
  unfold gridMean
  rw [factorial_mul_gridPart, lintegral_legsWeight hv hL hT]
  simp_rw [legsWeight_mul_exp hL m hMle hh W B]
  rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hpath := (lintegral_legs L j hm).trans (lintegral_pathWeight_eq hL hh j hE hEi)
  rw [ENNReal.mul_inv (Or.inl (factorial_ne_zero' n)) (Or.inl (ENNReal.natCast_ne_top _)), hpath]
  refine le_of_eq_of_le ?_ (mul_le_mul_right hroot _)
  have h1 : ∀ a b c d : ℝ≥0∞, (n ! : ℝ≥0∞)⁻¹ * a * (b * ((n ! : ℝ≥0∞) * c)) =
      ((n ! : ℝ≥0∞) * ((n ! : ℝ≥0∞)⁻¹ * (b * (a * c)))) := fun a b c d => by ring
  rw [h1 _ _ _ 0, factorial_mul_inv]

end BoseGas2D.Gas.Slab
