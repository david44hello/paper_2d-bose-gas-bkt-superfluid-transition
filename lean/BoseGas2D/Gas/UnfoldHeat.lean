-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs

/-!
# Heat kernels and the unfolding of the cell

Elementary facts on the heat kernel of the plane, its periodic sum, and integrals over the cell.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Unfold

/-- Products of measurable functions, in the pointwise form. -/
theorem measurable_mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => f a * g a := hf.mul hg

/-! ### The heat kernel -/

theorem heat_nonneg {t : ℝ} (ht : 0 < t) (z : Plane) : 0 ≤ heat t z := by
  unfold heat; positivity

@[fun_prop]
theorem measurable_heat (t : ℝ) : Measurable (heat t) := by
  unfold heat; fun_prop

theorem norm_sq_plane (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp

theorem heat_neg (t : ℝ) (z : Plane) : heat t (-z) = heat t z := by simp [heat]

theorem heat_sub_comm (t : ℝ) (x y : Plane) : heat t (x - y) = heat t (y - x) := by
  rw [← heat_neg, neg_sub]

/-- Completing the square. -/
theorem heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a z x : Plane) :
    heat s (x - a) * heat t (z - x) =
      heat (s + t) (z - a) * heat (s * t / (s + t)) (x - (s + t)⁻¹ • (t • a + s • z)) := by
  have hst : 0 < s + t := by positivity
  unfold heat
  rw [mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm (4 * Real.pi * (s + t))⁻¹,
    ← Real.exp_add]
  congr 1
  · field_simp
  · congr 1
    simp only [norm_sq_plane, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp
    ring

theorem integral_heat {t : ℝ} (ht : 0 < t) : ∫ x, heat t x = 1 := by
  have h : (fun x : Plane => heat t x) =
      fun x => (4 * Real.pi * t)⁻¹ * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
    funext x; unfold heat; congr 2; ring
  rw [h, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  have := Real.pi_pos
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  norm_num
  field_simp

theorem integrable_heat {t : ℝ} (ht : 0 < t) : Integrable (heat t) := by
  by_contra h
  have := integral_heat ht
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem lintegral_heat {t : ℝ} (ht : 0 < t) : ∫⁻ x, ENNReal.ofReal (heat t x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heat ht)
    (Filter.Eventually.of_forall (heat_nonneg ht)), integral_heat ht, ENNReal.ofReal_one]

/-- The semigroup property of the heat kernel. -/
theorem lintegral_heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a z : Plane) :
    ∫⁻ x, ENNReal.ofReal (heat s (x - a)) * ENNReal.ofReal (heat t (z - x)) =
      ENNReal.ofReal (heat (s + t) (z - a)) := by
  have hst : 0 < s + t := by positivity
  simp_rw [← ENNReal.ofReal_mul (heat_nonneg hs _), heat_mul_heat hs ht,
    ENNReal.ofReal_mul (heat_nonneg hst _)]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (heat (s * t / (s + t)) x)),
    lintegral_heat (by positivity), mul_one]

/-! ### Lattice sums -/

theorem period_apply (L : ℝ) (u : Fin 2 → ℤ) (i : Fin 2) : period L u i = L * (u i : ℝ) := rfl

theorem period_add (L : ℝ) (u u' : Fin 2 → ℤ) : period L (u + u') = period L u + period L u' := by
  ext i; simp [period_apply, mul_add]

theorem period_neg (L : ℝ) (u : Fin 2 → ℤ) : period L (-u) = -period L u := by
  ext i; simp [period_apply]

theorem period_sub (L : ℝ) (u u' : Fin 2 → ℤ) : period L (u - u') = period L u - period L u' := by
  ext i; simp [period_apply, mul_sub]

theorem period_zero (L : ℝ) : period L 0 = 0 := by
  ext i; simp [period_apply]

theorem summable_line {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-(a + L * n) ^ 2 / (4 * t)) := by
  have hpi := Real.pi_pos
  have h := summable_pow_mul_jacobiTheta₂_term_bound (|a| * L / (4 * Real.pi * t))
    (T := L ^ 2 / (4 * Real.pi * t)) (by positivity) 0
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h
  rw [pow_zero, one_mul]
  refine Real.exp_le_exp.2 ?_
  have h1 : -Real.pi * (L ^ 2 / (4 * Real.pi * t) * (n : ℝ) ^ 2 -
      2 * (|a| * L / (4 * Real.pi * t)) * |(n : ℝ)|) =
      -(L ^ 2 * (n : ℝ) ^ 2 - 2 * L * (|a| * |(n : ℝ)|)) / (4 * t) := by
    field_simp
  have h2 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  push_cast at h1 ⊢
  rw [h1]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left h2 hL.le]

theorem summable_heat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    Summable fun u : Fin 2 → ℤ => heat t (z + period L u) := by
  have h := ((summable_line hL ht (z 0)).mul_of_nonneg (summable_line hL ht (z 1))
    (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).mul_left (4 * Real.pi * t)⁻¹
  refine ((finTwoArrowEquiv ℤ).summable_iff.2 h).congr fun u => ?_
  rw [Function.comp_apply, show finTwoArrowEquiv ℤ u = (u 0, u 1) from rfl]
  simp only [heat, norm_sq_plane, PiLp.add_apply, period_apply]
  rw [← Real.exp_add]
  congr 2
  ring

theorem periodicHeat_nonneg {t : ℝ} (ht : 0 < t) (L : ℝ) (z : Plane) : 0 ≤ periodicHeat L t z :=
  tsum_nonneg fun _ => heat_nonneg ht _

theorem ofReal_periodicHeat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    ENNReal.ofReal (periodicHeat L t z) = ∑' u, ENNReal.ofReal (heat t (z + period L u)) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => heat_nonneg ht _) (summable_heat hL ht z)

@[fun_prop]
theorem measurable_ofReal_periodicHeat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    Measurable fun z => ENNReal.ofReal (periodicHeat L t z) := by
  simp_rw [ofReal_periodicHeat hL ht]
  exact Measurable.tsum fun u => by fun_prop

theorem periodicHeat_add_period (L t : ℝ) (z : Plane) (u : Fin 2 → ℤ) :
    periodicHeat L t (z + period L u) = periodicHeat L t z := by
  unfold periodicHeat
  rw [← (Equiv.addLeft u).tsum_eq fun u' => heat t (z + period L u')]
  refine tsum_congr fun u' => ?_
  rw [Equiv.coe_addLeft, period_add, add_assoc]

/-! ### The cell -/

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell L) := by
  unfold cell
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

theorem volume_cell {L : ℝ} (hL : 0 < L) : volume (cell L) = ENNReal.ofReal (L ^ 2) := by
  have h : cell L = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (univ.pi fun _ => Ico 0 L) := by
    ext x; simp [cell]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow hL.le]

/-- The cell of the lattice that contains a point. -/
theorem sub_period_mem_cell_iff {L : ℝ} (hL : 0 < L) (x : Plane) (u : Fin 2 → ℤ) :
    x - period L u ∈ cell L ↔ (fun i => ⌊x i / L⌋) = u := by
  simp only [cell, mem_ofPred_eq, PiLp.sub_apply, period_apply, funext_iff, Int.floor_eq_iff, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- **Unfolding**: the plane is the union of the shifted cells. -/
theorem lintegral_plane_eq {L : ℝ} (hL : 0 < L) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' u, ∫⁻ x in cell L, f (x + period L u) := by
  have hm : ∀ u, MeasurableSet ((fun x : Plane => x - period L u) ⁻¹' cell L) := fun u =>
    (measurableSet_cell L).preimage (by fun_prop)
  have hd : Pairwise (Function.onFun Disjoint fun u => (fun x : Plane => x - period L u) ⁻¹' cell L) := by
    intro u u' huu
    refine Set.disjoint_left.2 fun x hx hx' => huu ?_
    rw [mem_preimage, sub_period_mem_cell_iff hL] at hx hx'
    exact hx.symm.trans hx'
  have hU : ⋃ u, (fun x : Plane => x - period L u) ⁻¹' cell L = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i / L⌋, ?_⟩
    rw [mem_preimage, sub_period_mem_cell_iff hL]
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun u => ?_
  have h := (measurePreserving_sub_right (volume : Measure Plane) (period L u)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subRight (period L u)).measurableEmbedding (fun x => f (x + period L u)) (cell L)
  simpa using h

/-- Folding of one position. -/
theorem lintegral_heat_fold {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (a : Plane) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) (hp : ∀ x u, g (x + period L u) = g x) :
    ∫⁻ x, ENNReal.ofReal (heat t (x - a)) * g x =
      ∫⁻ x in cell L, ENNReal.ofReal (periodicHeat L t (x - a)) * g x := by
  rw [lintegral_plane_eq hL, ← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun x => ?_
  rw [ofReal_periodicHeat hL ht, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [hp, add_sub_right_comm]

end BoseGas2D.Gas.Unfold
