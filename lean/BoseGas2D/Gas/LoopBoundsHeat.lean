-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs

/-!
# The heat kernel on the plane and on the torus

The periodic heat kernel is written as a sum over images with values in `[0,∞]`. Integrals over the
cell are unfolded to the plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LoopBounds

/-! ### The plane -/

theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (z : Plane) : 0 ≤ heat t z := by
  unfold heat; positivity

theorem continuous_heat (t : ℝ) : Continuous (heat t) := by
  unfold heat; fun_prop

@[fun_prop]
theorem measurable_heat (t : ℝ) : Measurable (heat t) := (continuous_heat t).measurable

theorem heat_neg (t : ℝ) (z : Plane) : heat t (-z) = heat t z := by simp [heat]

theorem heat_zero (t : ℝ) : heat t 0 = (4 * Real.pi * t)⁻¹ := by simp [heat]

theorem lintegral_exp_neg_norm_sq {b : ℝ} (hb : 0 < b) :
    ∫⁻ z : Plane, ENNReal.ofReal (Real.exp (-b * ‖z‖ ^ 2)) = ENNReal.ofReal (Real.pi / b) := by
  have h : ∫ z : Plane, Real.exp (-b * ‖z‖ ^ 2) = Real.pi / b := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    simp
  have hi : Integrable fun z : Plane => Real.exp (-b * ‖z‖ ^ 2) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h]
    have := Real.pi_pos
    positivity
  rw [← h, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => (Real.exp_pos _).le)]

/-- Completing the square in the product of two heat kernels. -/
theorem heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : Plane) :
    heat s (x - y) * heat t (z - x) = heat (s + t) (z - y) *
      ((s + t) / (4 * Real.pi * s * t) *
        Real.exp (-((s + t) / (4 * s * t)) * ‖x - (y + (s / (s + t)) • (z - y))‖ ^ 2)) := by
  have hst : 0 < s + t := by positivity
  have hpi := Real.pi_pos
  have key : -‖x - y‖ ^ 2 / (4 * s) + -‖z - x‖ ^ 2 / (4 * t) = -‖z - y‖ ^ 2 / (4 * (s + t)) +
      -((s + t) / (4 * s * t)) * ‖x - (y + (s / (s + t)) • (z - y))‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  unfold heat
  rw [mul_mul_mul_comm, ← Real.exp_add, key, Real.exp_add]
  field_simp

/-- The semigroup property on the plane. -/
theorem lintegral_heat_mul_heat {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (y z : Plane) :
    ∫⁻ x, ENNReal.ofReal (heat s (x - y)) * ENNReal.ofReal (heat t (z - x)) =
      ENNReal.ofReal (heat (s + t) (z - y)) := by
  have hst : 0 < s + t := by positivity
  have hpi := Real.pi_pos
  have hb : 0 < (s + t) / (4 * s * t) := by positivity
  simp_rw [← ENNReal.ofReal_mul (heat_nonneg hs.le _), heat_mul_heat hs ht,
    ENNReal.ofReal_mul (heat_nonneg hst.le _)]
  rw [lintegral_const_mul _ (by fun_prop)]
  have h1 : 0 ≤ (s + t) / (4 * Real.pi * s * t) := by positivity
  simp_rw [ENNReal.ofReal_mul h1]
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self
      (fun x : Plane => ENNReal.ofReal (Real.exp (-((s + t) / (4 * s * t)) * ‖x‖ ^ 2))),
    lintegral_exp_neg_norm_sq hb, ← ENNReal.ofReal_mul h1]
  have : (s + t) / (4 * Real.pi * s * t) * (Real.pi / ((s + t) / (4 * s * t))) = 1 := by
    field_simp
  rw [this]
  simp

theorem lintegral_heat {t : ℝ} (ht : 0 < t) : ∫⁻ x, ENNReal.ofReal (heat t x) = 1 := by
  have hpi := Real.pi_pos
  have h1 : 0 ≤ (4 * Real.pi * t)⁻¹ := by positivity
  have h2 : ∀ x : Plane, heat t x = (4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * ‖x‖ ^ 2) := by
    intro x
    unfold heat
    congr 2
    field_simp
  simp_rw [h2, ENNReal.ofReal_mul h1]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_norm_sq (by positivity),
    ← ENNReal.ofReal_mul h1]
  have : (4 * Real.pi * t)⁻¹ * (Real.pi / (4 * t)⁻¹) = 1 := by field_simp
  rw [this]
  simp

/-- A value of the heat kernel is controlled by the values of a wider one nearby. -/
theorem heat_le_heat_two_mul {t : ℝ} (ht : 0 < t) (x y : Plane) :
    heat t x ≤ 2 * Real.exp (‖y - x‖ ^ 2 / (4 * t)) * heat (2 * t) y := by
  have hpi := Real.pi_pos
  have h1 : ‖y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
    have h := norm_add_le x (y - x)
    rw [add_sub_cancel] at h
    nlinarith [norm_nonneg y, norm_nonneg x, norm_nonneg (y - x), sq_nonneg (‖x‖ - ‖y - x‖)]
  have h2 : -‖x‖ ^ 2 / (4 * t) ≤ ‖y - x‖ ^ 2 / (4 * t) + -‖y‖ ^ 2 / (4 * (2 * t)) := by
    have : ‖y - x‖ ^ 2 / (4 * t) + -‖y‖ ^ 2 / (4 * (2 * t)) - -‖x‖ ^ 2 / (4 * t) =
        (2 * ‖x‖ ^ 2 + 2 * ‖y - x‖ ^ 2 - ‖y‖ ^ 2) / (8 * t) := by field_simp; ring
    have h3 : 0 ≤ (2 * ‖x‖ ^ 2 + 2 * ‖y - x‖ ^ 2 - ‖y‖ ^ 2) / (8 * t) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  unfold heat
  calc (4 * Real.pi * t)⁻¹ * Real.exp (-‖x‖ ^ 2 / (4 * t))
      ≤ (4 * Real.pi * t)⁻¹ * Real.exp (‖y - x‖ ^ 2 / (4 * t) + -‖y‖ ^ 2 / (4 * (2 * t))) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; field_simp

/-! ### The lattice -/

theorem period_zero (L : ℝ) : period L 0 = 0 := by ext i; simp [period]

theorem period_add (L : ℝ) (u u' : Fin 2 → ℤ) : period L (u + u') = period L u + period L u' := by
  ext i; simp [period, mul_add]

theorem period_neg (L : ℝ) (u : Fin 2 → ℤ) : period L (-u) = -period L u := by
  ext i; simp [period]

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell L) := by
  have : cell L = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Ico 0 L := by ext; simp [cell]
  rw [this]
  exact .iInter fun i => measurableSet_Ico.preimage (by fun_prop)

theorem volume_cell {L : ℝ} (hL : 0 < L) : volume (cell L) = ENNReal.ofReal (L ^ 2) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    (s := Set.univ.pi fun _ : Fin 2 => Ico 0 L)
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet
  have h2 : cell L = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun _ : Fin 2 => Ico 0 L) := by
    ext x; simp [cell]
  rw [h2, h, Real.volume_pi_Ico]
  simp [ENNReal.ofReal_pow hL.le]

/-- The image of the cell under a lattice translation. -/
theorem mem_cell_sub_period_iff {L : ℝ} (hL : 0 < L) (x : Plane) (u : Fin 2 → ℤ) :
    x - period L u ∈ cell L ↔ ∀ i, ⌊x i / L⌋ = u i := by
  simp only [cell, mem_setOf_eq, mem_Ico, period, PiLp.sub_apply, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- The plane is the disjoint union of the translates of the cell. -/
theorem lintegral_eq_tsum_cell {L : ℝ} (hL : 0 < L) (f : Plane → ℝ≥0∞) :
    ∫⁻ x, f x = ∑' u : Fin 2 → ℤ, ∫⁻ x in cell L, f (x + period L u) := by
  have hm : ∀ u, MeasurableSet ((fun x : Plane => x - period L u) ⁻¹' cell L) := fun u =>
    (measurableSet_cell L).preimage (by fun_prop)
  have hU : ⋃ u : Fin 2 → ℤ, (fun x : Plane => x - period L u) ⁻¹' cell L = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨fun i => ⌊x i / L⌋, ?_⟩
    exact (mem_cell_sub_period_iff hL x _).2 fun i => rfl
  have hd : Pairwise (Function.onFun Disjoint
      fun u : Fin 2 → ℤ => (fun x : Plane => x - period L u) ⁻¹' cell L) := by
    intro u u' huu
    refine Set.disjoint_left.2 fun x h1 h2 => huu ?_
    have h1 := (mem_cell_sub_period_iff hL x u).1 h1
    have h2 := (mem_cell_sub_period_iff hL x u').1 h2
    exact funext fun i => (h1 i).symm.trans (h2 i)
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun u => ?_
  rw [← lintegral_indicator (hm u), ← lintegral_indicator (measurableSet_cell L),
    ← lintegral_add_right_eq_self _ (period L u)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ cell L <;> simp [indicator, hx]

/-- Invariance under the lattice. -/
def Periodic (L : ℝ) (F : Plane → ℝ≥0∞) : Prop := ∀ (u : Fin 2 → ℤ) (x), F (x + period L u) = F x

/-- Unfolding of an integral over the cell. -/
theorem lintegral_cell_unfold {L : ℝ} (hL : 0 < L) {g F : Plane → ℝ≥0∞} (hg : Measurable g)
    (hF : Measurable F) (hp : Periodic L F) :
    ∫⁻ x in cell L, (∑' u : Fin 2 → ℤ, g (x + period L u)) * F x = ∫⁻ x, g x * F x := by
  rw [lintegral_eq_tsum_cell hL, ← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun u => by rw [hp u x]

/-! ### The periodic heat kernel -/

/-- The periodic heat kernel with values in `[0,∞]`. -/
def pheat (L t : ℝ) (z : Plane) : ℝ≥0∞ := ∑' u : Fin 2 → ℤ, ENNReal.ofReal (heat t (z + period L u))

@[fun_prop]
theorem measurable_pheat (L t : ℝ) : Measurable (pheat L t) := by
  unfold pheat
  exact Measurable.ennreal_tsum fun u => by fun_prop

theorem pheat_neg (L t : ℝ) (z : Plane) : pheat L t (-z) = pheat L t z := by
  unfold pheat
  rw [← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, period_neg, ← neg_add, heat_neg]

theorem pheat_add_period (L t : ℝ) (z : Plane) (u : Fin 2 → ℤ) :
    pheat L t (z + period L u) = pheat L t z := by
  unfold pheat
  rw [← (Equiv.addLeft u).tsum_eq (fun u' => ENNReal.ofReal (heat t (z + period L u')))]
  refine tsum_congr fun u' => ?_
  rw [Equiv.coe_addLeft, period_add, add_assoc]

theorem pheat_sub_add_period (L t : ℝ) (z y : Plane) (u : Fin 2 → ℤ) :
    pheat L t (z + period L u - y) = pheat L t (z - y) := by
  rw [add_sub_right_comm, pheat_add_period]

theorem pheat_sub_comm (L t : ℝ) (z y : Plane) : pheat L t (z - y) = pheat L t (y - z) := by
  rw [← neg_sub, pheat_neg]

theorem periodic_pheat_sub (L t : ℝ) (z : Plane) : Periodic L fun x => pheat L t (z - x) := by
  intro u x
  change pheat L t _ = pheat L t _
  rw [pheat_sub_comm, pheat_sub_add_period, pheat_sub_comm]

/-- One step on the torus is one step in the plane. -/
theorem lintegral_cell_pheat_mul {L : ℝ} (hL : 0 < L) (t : ℝ) (y : Plane) {F : Plane → ℝ≥0∞}
    (hF : Measurable F) (hp : Periodic L F) :
    ∫⁻ x in cell L, pheat L t (x - y) * F x = ∫⁻ x, ENNReal.ofReal (heat t (x - y)) * F x := by
  rw [← lintegral_cell_unfold hL (by fun_prop) hF hp]
  refine lintegral_congr fun x => ?_
  unfold pheat
  simp_rw [add_sub_right_comm]

/-- The semigroup property on the torus. -/
theorem lintegral_pheat_mul_pheat {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t)
    (y z : Plane) :
    ∫⁻ x in cell L, pheat L s (x - y) * pheat L t (z - x) = pheat L (s + t) (z - y) := by
  rw [lintegral_cell_pheat_mul hL s y (by fun_prop) (periodic_pheat_sub L t z)]
  unfold pheat
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun u => by fun_prop]
  refine tsum_congr fun u => ?_
  simp_rw [← add_sub_right_comm]
  exact lintegral_heat_mul_heat hs ht y _

theorem lintegral_cell_pheat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (y : Plane) :
    ∫⁻ x in cell L, pheat L t (x - y) = 1 := by
  have h := lintegral_cell_pheat_mul hL t y (F := fun _ => 1) measurable_const fun _ _ => rfl
  simp only [mul_one] at h
  rw [h, lintegral_sub_right_eq_self (fun x : Plane => ENNReal.ofReal (heat t x)),
    lintegral_heat ht]

theorem two_mul_le_sq_add_sq (p q : ℝ≥0∞) : 2 * (p * q) ≤ p * p + q * q := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simp
  rcases eq_or_ne q ∞ with rfl | hq
  · simp
  lift p to NNReal using hp
  lift q to NNReal using hq
  norm_cast
  have h := two_mul_le_add_sq p q
  simpa [sq, mul_assoc] using h

/-- The periodic heat kernel is largest at the origin. -/
theorem pheat_le_zero {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    pheat L t z ≤ pheat L t 0 := by
  have h2 : 0 < t / 2 := by positivity
  have h3 : t = t / 2 + t / 2 := by ring
  have key : 2 * pheat L t z ≤ 2 * pheat L t 0 := by
    calc 2 * pheat L t z
        = ∫⁻ x in cell L, 2 * (pheat L (t / 2) (x - 0) * pheat L (t / 2) (z - x)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_pheat_mul_pheat hL h2 h2, ← h3,
            sub_zero]
      _ ≤ ∫⁻ x in cell L, (pheat L (t / 2) (x - 0) * pheat L (t / 2) (0 - x) +
            pheat L (t / 2) (x - z) * pheat L (t / 2) (z - x)) := by
          refine lintegral_mono fun x => ?_
          have := two_mul_le_sq_add_sq (pheat L (t / 2) (x - 0)) (pheat L (t / 2) (z - x))
          rwa [pheat_sub_comm L _ 0 x, pheat_sub_comm L _ x z]
      _ = 2 * pheat L t 0 := by
          rw [lintegral_add_left (by fun_prop), lintegral_pheat_mul_pheat hL h2 h2,
            lintegral_pheat_mul_pheat hL h2 h2, ← h3, sub_self, sub_self, two_mul]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- The periodic heat kernel at the origin decreases in time. -/
theorem pheat_zero_anti {L t t' : ℝ} (hL : 0 < L) (ht : 0 < t) (htt : t ≤ t') :
    pheat L t' 0 ≤ pheat L t 0 := by
  rcases htt.eq_or_lt with rfl | hlt
  · rfl
  have h1 : 0 < t' - t := by linarith
  calc pheat L t' 0 = ∫⁻ x in cell L, pheat L (t' - t) (x - 0) * pheat L t (0 - x) := by
        rw [lintegral_pheat_mul_pheat hL h1 ht]; simp
    _ ≤ ∫⁻ x in cell L, pheat L (t' - t) (x - 0) * pheat L t 0 := by
        gcongr; exact pheat_le_zero hL ht _
    _ = pheat L t 0 := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_cell_pheat hL h1, one_mul]

/-- The product of the time and the periodic heat kernel at the origin increases in time. -/
theorem mul_pheat_zero_mono {L t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') :
    ENNReal.ofReal t * pheat L t 0 ≤ ENNReal.ofReal t' * pheat L t' 0 := by
  have ht' : 0 < t' := ht.trans_le htt
  have hpi := Real.pi_pos
  unfold pheat
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul ht'.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∀ s : ℝ, 0 < s → ∀ z : Plane, s * heat s z =
      (4 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / (4 * s))) := by
    intro s hs z
    unfold heat
    rw [neg_div]
    field_simp
  rw [h t ht, h t' ht']
  gcongr

theorem norm_sq_le_of_mem_cell {L : ℝ} {x : Plane} (hx : x ∈ cell L) : ‖x‖ ^ 2 ≤ 2 * L ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have h0 := hx 0
  have h1 := hx 1
  simp only [mem_Ico] at h0 h1
  nlinarith

/-- A uniform bound for the periodic heat kernel. -/
theorem mul_pheat_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    ENNReal.ofReal (L ^ 2) * pheat L t z ≤ ENNReal.ofReal (2 * Real.exp (L ^ 2 / (2 * t))) := by
  have h2t : 0 < 2 * t := by positivity
  have hK : 0 ≤ 2 * Real.exp (L ^ 2 / (2 * t)) := by positivity
  unfold pheat
  rw [← ENNReal.tsum_mul_left]
  calc ∑' u : Fin 2 → ℤ, ENNReal.ofReal (L ^ 2) * ENNReal.ofReal (heat t (z + period L u))
      ≤ ∑' u : Fin 2 → ℤ, ∫⁻ x in cell L, ENNReal.ofReal (2 * Real.exp (L ^ 2 / (2 * t))) *
          ENNReal.ofReal (heat (2 * t) (x + period L u + z)) := by
        refine ENNReal.tsum_le_tsum fun u => ?_
        rw [mul_comm, ← volume_cell hL, ← setLIntegral_const]
        refine setLIntegral_mono (by fun_prop) fun x hx => ?_
        rw [← ENNReal.ofReal_mul hK]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (heat_le_heat_two_mul ht _ (x + period L u + z)).trans ?_
        have h1 : x + period L u + z - (z + period L u) = x := by abel
        rw [h1]
        have h3 : ‖x‖ ^ 2 / (4 * t) ≤ L ^ 2 / (2 * t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_sq_le_of_mem_cell hx]
        have := heat_nonneg h2t.le (x + period L u + z)
        gcongr
    _ = ENNReal.ofReal (2 * Real.exp (L ^ 2 / (2 * t))) := by
        rw [← lintegral_eq_tsum_cell hL (fun x => ENNReal.ofReal (2 * Real.exp (L ^ 2 / (2 * t))) *
          ENNReal.ofReal (heat (2 * t) (x + z))), lintegral_const_mul _ (by fun_prop),
          lintegral_add_right_eq_self (fun x : Plane => ENNReal.ofReal (heat (2 * t) x)),
          lintegral_heat h2t, mul_one]

theorem pheat_ne_top {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) : pheat L t z ≠ ∞ := by
  intro h
  have := mul_pheat_le hL ht z
  rw [h, ENNReal.mul_top (by simpa using by positivity)] at this
  exact ENNReal.ofReal_ne_top (top_le_iff.1 this)

theorem summable_heat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    Summable fun u : Fin 2 → ℤ => heat t (z + period L u) := by
  refine (ENNReal.summable_toReal (pheat_ne_top hL ht z)).congr fun u => ?_
  exact ENNReal.toReal_ofReal (heat_nonneg ht.le _)

theorem ofReal_periodicHeat {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    ENNReal.ofReal (periodicHeat L t z) = pheat L t z :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => heat_nonneg ht.le _) (summable_heat hL ht z)

theorem periodicHeat_nonneg {t : ℝ} (L : ℝ) (ht : 0 < t) (z : Plane) : 0 ≤ periodicHeat L t z :=
  tsum_nonneg fun _ => heat_nonneg ht.le _

theorem le_pheat_zero {L t : ℝ} : ENNReal.ofReal (4 * Real.pi * t)⁻¹ ≤ pheat L t 0 := by
  have := ENNReal.le_tsum (f := fun u : Fin 2 → ℤ => ENNReal.ofReal (heat t (0 + period L u))) 0
  rwa [period_zero, add_zero, heat_zero] at this

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

theorem mul_pheat_zero_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t ≤ L ^ 2) :
    ENNReal.ofReal t * pheat L t 0 ≤ ENNReal.ofReal 4 := by
  have hL2 : 0 < L ^ 2 := by positivity
  refine (mul_pheat_zero_mono ht htL).trans ((mul_pheat_le hL hL2 0).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have : L ^ 2 / (2 * L ^ 2) = 1 / 2 := by field_simp
  rw [this]
  linarith [exp_half_le_two]

/-- The bound `4/t` up to the time `L²`. -/
theorem pheat_zero_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (htL : t ≤ L ^ 2) :
    pheat L t 0 ≤ ENNReal.ofReal (4 / t) := by
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (by simp [ht]) (by simp), mul_comm]
  exact mul_pheat_zero_le hL ht htL

theorem pheat_zero_le' {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    pheat L t 0 ≤ ENNReal.ofReal (4 * (t⁻¹ + (L ^ 2)⁻¹)) := by
  have hL2 : 0 < L ^ 2 := by positivity
  have h1 : 0 < t⁻¹ := by positivity
  have h2 : 0 < (L ^ 2)⁻¹ := by positivity
  rcases le_total t (L ^ 2) with h | h
  · refine (pheat_zero_le hL ht h).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv]
    linarith
  · refine ((pheat_zero_anti hL hL2 h).trans (pheat_zero_le hL hL2 le_rfl)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [div_eq_mul_inv]
    linarith

/-- The periodic heat kernel at the origin loses at most a factor two from half the time on. -/
theorem pheat_zero_le_two_mul {L s t : ℝ} (hL : 0 < L) (ht : 0 < t) (hs : t / 2 ≤ s) :
    pheat L s 0 ≤ 2 * pheat L t 0 := by
  have h2 : 0 < t / 2 := by positivity
  refine (pheat_zero_anti hL h2 hs).trans ?_
  have h := mul_pheat_zero_mono (L := L) h2 (by linarith : t / 2 ≤ t)
  have h3 : ENNReal.ofReal t = ENNReal.ofReal (t / 2) * 2 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul h2.le]
    congr 1
    ring
  rw [h3, mul_assoc] at h
  exact (ENNReal.mul_le_mul_iff_right (by simpa using h2) ENNReal.ofReal_ne_top).1 h

/-- Bounds for the periodic heat kernel at the origin. -/
theorem periodicHeat_zero_bounds_aux {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    (4 * Real.pi * t)⁻¹ ≤ periodicHeat L t 0 ∧
      periodicHeat L t 0 ≤ 100 * (t⁻¹ + (L ^ 2)⁻¹) ∧
      ∀ t', t ≤ t' → periodicHeat L t' 0 ≤ periodicHeat L t 0 := by
  have h0 := periodicHeat_nonneg L ht 0
  have hs : 0 < t⁻¹ + (L ^ 2)⁻¹ := by positivity
  refine ⟨?_, ?_, fun t' htt => ?_⟩
  · refine (ENNReal.ofReal_le_ofReal_iff h0).1 ?_
    rw [ofReal_periodicHeat hL ht]
    exact le_pheat_zero
  · have : periodicHeat L t 0 ≤ 4 * (t⁻¹ + (L ^ 2)⁻¹) := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      rw [ofReal_periodicHeat hL ht]
      exact pheat_zero_le' hL ht
    linarith
  · refine (ENNReal.ofReal_le_ofReal_iff h0).1 ?_
    rw [ofReal_periodicHeat hL ht, ofReal_periodicHeat hL (ht.trans_le htt)]
    exact pheat_zero_anti hL ht htt

end BoseGas2D.Gas.LoopBounds
