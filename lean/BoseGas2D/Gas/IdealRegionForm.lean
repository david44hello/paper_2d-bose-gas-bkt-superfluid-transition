-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Variational
public import BoseGas2D.Gas.LoopBoundsBlocks
public import BoseGas2D.Gas.SausageHeat

/-!
# The Dirichlet form of the heat kernel on the torus

The mean square of the increments of a periodic function under the heat kernel at the time `h` is at
most `2 h` times the integral of the square of the gradient. The integrals over the end points are
unfolded to integrals over Gaussian displacements in the plane.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace BoseGas2D.Gas.IdealRegion

open LoopBounds Sausage

/-! ### Unfolding for several particles -/

/-- The uniform measure on the configurations in the cell. -/
def cellPi (L : ℝ) (n : ℕ) : Measure (Fin n → Plane) := Measure.pi fun _ => volume.restrict (cell L)

/-- The Gaussian displacements of `n` particles in the time `h`. -/
def shifts (h : ℝ) (n : ℕ) : Measure (Fin n → Plane) := Measure.pi fun _ => heatLaw h

theorem sigmaFinite_heatLaw {h : ℝ} (hh : 0 < h) : SigmaFinite (heatLaw h) := by
  have := isProbabilityMeasure_heatLaw hh
  infer_instance

theorem isProbabilityMeasure_shifts {h : ℝ} (hh : 0 < h) (n : ℕ) :
    IsProbabilityMeasure (shifts h n) := by
  have := isProbabilityMeasure_heatLaw hh
  unfold shifts; infer_instance

instance (L : ℝ) (n : ℕ) : SigmaFinite (cellPi L n) := by unfold cellPi; infer_instance

/-- Functions on the torus with values in `[0,∞]`. -/
def IsLattice (L : ℝ) {n : ℕ} (F : (Fin n → Plane) → ℝ≥0∞) : Prop :=
  ∀ (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ), F (fun i => X i + period L (u i)) = F X

theorem lintegral_heatLaw (h : ℝ) (x : Plane) {F : Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (x + z) ∂(heatLaw h) = ∫⁻ y, ENNReal.ofReal (heat h (y - x)) * F y := by
  rw [heatLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_ofReal_heat h) (by fun_prop),
    ← lintegral_add_left_eq_self (fun y => ENNReal.ofReal (heat h (y - x)) * F y) x]
  simp

/-- One particle: the end point on the torus is a Gaussian displacement in the plane. -/
theorem lintegral_cell_pheat_eq {L : ℝ} (hL : 0 < L) (h : ℝ) (x : Plane) {F : Plane → ℝ≥0∞}
    (hF : Measurable F) (hp : Periodic L F) :
    ∫⁻ y in cell L, pheat L h (y - x) * F y = ∫⁻ z, F (x + z) ∂(heatLaw h) := by
  rw [lintegral_cell_pheat_mul hL h x hF hp, lintegral_heatLaw h x hF]

theorem cons_add {n : ℕ} (X Z : Fin n → Plane) (x z : Plane) :
    (Fin.cons x X + Fin.cons z Z : Fin (n + 1) → Plane) = Fin.cons (x + z) (X + Z) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem isLattice_cons {L : ℝ} {n : ℕ} {F : (Fin (n + 1) → Plane) → ℝ≥0∞} (hp : IsLattice L F)
    (y : Plane) : IsLattice L fun w : Fin n → Plane => F (Fin.cons y w) := by
  intro w u
  refine Eq.trans (congrArg F ?_) (hp (Fin.cons y w) (Fin.cons 0 u))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [LoopBounds.period_zero]

theorem periodic_cons {L : ℝ} {n : ℕ} {F : (Fin (n + 1) → Plane) → ℝ≥0∞} (hp : IsLattice L F)
    (w : Fin n → Plane) : Periodic L fun y => F (Fin.cons y w) := by
  intro u y
  refine Eq.trans (congrArg F ?_) (hp (Fin.cons y w) (Fin.cons u 0))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [LoopBounds.period_zero]

theorem measurable_cons_right {n : ℕ} (y : Plane) :
    Measurable fun w : Fin n → Plane => (Fin.cons y w : Fin (n + 1) → Plane) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using measurable_pi_apply j

theorem measurable_cons_pair {n : ℕ} :
    Measurable fun p : Plane × (Fin n → Plane) => (Fin.cons p.1 p.2 : Fin (n + 1) → Plane) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- **Unfolding.** The end points on the torus are Gaussian displacements in the plane. -/
theorem lintegral_cellPi_pheat {L : ℝ} (hL : 0 < L) {h : ℝ} (hh : 0 < h) {n : ℕ}
    (X : Fin n → Plane) {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F) (hp : IsLattice L F) :
    ∫⁻ Y, (∏ i, pheat L h (Y i - X i)) * F Y ∂(cellPi L n) =
      ∫⁻ Z, F (X + Z) ∂(shifts h n) := by
  have := sigmaFinite_heatLaw hh
  induction n with
  | zero =>
    unfold cellPi shifts
    rw [lintegral_pi_zero, lintegral_pi_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    have hm : Measurable fun Y : Fin (n + 1) → Plane => (∏ i, pheat L h (Y i - X i)) * F Y := by
      fun_prop
    have hF' : ∀ y, Measurable fun w : Fin n → Plane => F (Fin.cons y w) := fun y =>
      hF.comp (measurable_cons_right y)
    unfold cellPi shifts at ih ⊢
    rw [lintegral_pi_succ hm]
    set G : Plane → ℝ≥0∞ := fun y =>
      ∫⁻ Z : Fin n → Plane, F (Fin.cons y (Fin.tail X + Z)) ∂(Measure.pi fun _ => heatLaw h) with hG
    have hGm : Measurable G := by
      have h0 : Measurable fun p : Plane × (Fin n → Plane) => (p.1, Fin.tail X + p.2) :=
        measurable_fst.prodMk (measurable_const.add measurable_snd)
      exact Measurable.lintegral_prod_right'
        (f := fun p : Plane × (Fin n → Plane) => F (Fin.cons p.1 (Fin.tail X + p.2)))
        (hF.comp (measurable_cons_pair.comp h0))
    have hGp : Periodic L G := fun u y => lintegral_congr fun Z => periodic_cons hp _ u y
    calc _ = ∫⁻ y in cell L, pheat L h (y - X 0) * G y := by
          refine lintegral_congr fun y => ?_
          rw [hG]
          simp only
          rw [← ih (Fin.tail X) (hF' y) (isLattice_cons hp y), ← lintegral_const_mul _ (by
            have := hF' y
            fun_prop)]
          refine lintegral_congr fun w => ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
          ring
      _ = ∫⁻ z, G (X 0 + z) ∂(heatLaw h) := lintegral_cell_pheat_eq hL h _ hGm hGp
      _ = _ := by
          rw [lintegral_pi_succ (by fun_prop)]
          refine lintegral_congr fun z => lintegral_congr fun Z => ?_
          rw [← cons_add, Fin.cons_self_tail]

/-! ### Translations -/

theorem tsum_indicator_cell {L : ℝ} (hL : 0 < L) (x : Plane) :
    ∑' u : Fin 2 → ℤ, (cell L).indicator (fun _ => (1 : ℝ≥0∞)) (x + period L u) = 1 := by
  have h : ∀ u : Fin 2 → ℤ, x + period L u ∈ cell L ↔ u = fun i => -⌊x i / L⌋ := by
    intro u
    have h1 := mem_cell_sub_period_iff hL x (-u)
    rw [period_neg, sub_neg_eq_add] at h1
    rw [h1, funext_iff]
    refine forall_congr' fun i => ?_
    simp only [Pi.neg_apply]
    omega
  rw [tsum_eq_single (fun i => -⌊x i / L⌋) fun u hu => indicator_of_notMem (mt (h u).1 hu) _,
    indicator_of_mem ((h _).2 rfl)]

theorem lintegral_cell_add {L : ℝ} (hL : 0 < L) {F : Plane → ℝ≥0∞} (hF : Measurable F)
    (hp : Periodic L F) (z : Plane) : ∫⁻ x in cell L, F (x + z) = ∫⁻ x in cell L, F x := by
  have hm : Measurable ((cell L).indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_cell L)
  calc ∫⁻ x in cell L, F (x + z)
      = ∫⁻ x, (cell L).indicator (fun _ => 1) x * F (x + z) := by
        rw [← lintegral_indicator (measurableSet_cell L)]
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ cell L <;> simp [hx]
    _ = ∫⁻ x, (cell L).indicator (fun _ => 1) (x - z) * F x := by
        rw [← lintegral_add_right_eq_self (fun x =>
          (cell L).indicator (fun _ => (1 : ℝ≥0∞)) (x - z) * F x) z]
        simp
    _ = ∫⁻ x in cell L, (∑' u : Fin 2 → ℤ,
          (cell L).indicator (fun _ => (1 : ℝ≥0∞)) (x + period L u - z)) * F x :=
        (lintegral_cell_unfold hL (g := fun x => (cell L).indicator (fun _ => (1 : ℝ≥0∞)) (x - z))
          (hm.comp (measurable_id.sub_const z)) hF hp).symm
    _ = ∫⁻ x in cell L, F x := by
        refine lintegral_congr fun x => ?_
        simp_rw [add_sub_right_comm]
        rw [tsum_indicator_cell hL, one_mul]

/-- The integral over the torus does not change when all points are moved. -/
theorem lintegral_cellPi_add {L : ℝ} (hL : 0 < L) {n : ℕ} {F : (Fin n → Plane) → ℝ≥0∞}
    (hF : Measurable F) (hp : IsLattice L F) (Z : Fin n → Plane) :
    ∫⁻ X, F (X + Z) ∂(cellPi L n) = ∫⁻ X, F X ∂(cellPi L n) := by
  induction n with
  | zero => exact lintegral_congr fun X => congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    unfold cellPi at ih ⊢
    rw [lintegral_pi_succ (by fun_prop), lintegral_pi_succ hF]
    have h1 : ∀ x (w : Fin n → Plane), (Fin.cons x w + Z : Fin (n + 1) → Plane) =
        Fin.cons (x + Z 0) (w + Fin.tail Z) := by
      intro x w
      rw [← cons_add, Fin.cons_self_tail]
    simp_rw [h1]
    have h2 : ∀ y, ∫⁻ w : Fin n → Plane, F (Fin.cons y (w + Fin.tail Z))
        ∂(Measure.pi fun _ => volume.restrict (cell L)) =
        ∫⁻ w : Fin n → Plane, F (Fin.cons y w) ∂(Measure.pi fun _ => volume.restrict (cell L)) :=
      fun y => ih (hF.comp (measurable_cons_right y)) (isLattice_cons hp y) (Fin.tail Z)
    simp_rw [h2]
    refine lintegral_cell_add hL (F := fun y => ∫⁻ w : Fin n → Plane, F (Fin.cons y w)
      ∂(Measure.pi fun _ => volume.restrict (cell L))) ?_ ?_ (Z 0)
    · exact Measurable.lintegral_prod_right'
        (f := fun p : Plane × (Fin n → Plane) => F (Fin.cons p.1 p.2)) (hF.comp measurable_cons_pair)
    · exact fun u y => lintegral_congr fun w => periodic_cons hp w u y

/-! ### Second moments of the displacements -/

theorem heatLaw_eq_map {h : ℝ} (hh : 0 < h) :
    heatLaw h = (stdGaussian Plane).map (fun z => √(2 * h) • z) := by
  have := isProbabilityMeasure_heatLaw hh
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_heatLaw hh, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h2 : ((√(2 * h) : ℝ) : ℂ) ^ 2 = 2 * h := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast; ring
  push_cast
  rw [mul_pow, h2]
  ring

theorem norm_sq_dual (φ : Plane →L[ℝ] ℝ) :
    ‖φ‖ ^ 2 = ∑ k : Fin 2, (φ (EuclideanSpace.single k 1)) ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual φ
  simp only [EuclideanSpace.basisFun_apply] at h
  exact h

theorem memLp_dual_stdGaussian (φ : Plane →L[ℝ] ℝ) : MemLp φ 2 (stdGaussian Plane) :=
  IsGaussian.memLp_dual _ φ 2 (by simp)

theorem memLp_heatLaw {h : ℝ} (hh : 0 < h) (φ : Plane →L[ℝ] ℝ) : MemLp φ 2 (heatLaw h) := by
  rw [heatLaw_eq_map hh, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  have : (φ ∘ fun z => √(2 * h) • z) = fun z => √(2 * h) * φ z := by ext z; simp
  rw [this]
  exact (memLp_dual_stdGaussian φ).const_mul _

theorem integral_dual_heatLaw {h : ℝ} (hh : 0 < h) (φ : Plane →L[ℝ] ℝ) :
    ∫ z, φ z ∂(heatLaw h) = 0 := by
  rw [heatLaw_eq_map hh, integral_map (by fun_prop) (by fun_prop)]
  simp only [map_smul, smul_eq_mul]
  rw [integral_const_mul, φ.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_stdGaussian, map_zero, mul_zero]

theorem variance_heatLaw {h : ℝ} (hh : 0 < h) (φ : Plane →L[ℝ] ℝ) :
    Var[φ; heatLaw h] = 2 * h * ∑ k : Fin 2, (φ (EuclideanSpace.single k 1)) ^ 2 := by
  rw [heatLaw_eq_map hh, variance_map (by fun_prop) (by fun_prop)]
  have : (φ ∘ fun z => √(2 * h) • z) = fun z => √(2 * h) * φ z := by ext z; simp
  rw [this, variance_const_mul, Real.sq_sqrt (by positivity), variance_dual_stdGaussian,
    norm_sq_dual]

/-- The part of a linear function that depends on one particle. -/
def part {n : ℕ} (ℓ : (Fin n → Plane) →L[ℝ] ℝ) (i : Fin n) : Plane →L[ℝ] ℝ :=
  ℓ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => Plane) i)

theorem part_apply {n : ℕ} (ℓ : (Fin n → Plane) →L[ℝ] ℝ) (i : Fin n) (z : Plane) :
    part ℓ i z = ℓ (Pi.single i z) := rfl

theorem sum_part {n : ℕ} (ℓ : (Fin n → Plane) →L[ℝ] ℝ) (Z : Fin n → Plane) :
    ℓ Z = ∑ i, part ℓ i (Z i) := by
  simp_rw [part_apply]
  rw [← map_sum, Finset.univ_sum_single]

/-- **Second moment** of a linear function of the displacements. -/
theorem lintegral_shifts_sq {h : ℝ} (hh : 0 < h) {n : ℕ} (ℓ : (Fin n → Plane) →L[ℝ] ℝ) :
    ∫⁻ Z, ENNReal.ofReal (ℓ Z ^ 2) ∂(shifts h n) = ENNReal.ofReal
      (2 * h * ∑ i, ∑ k : Fin 2, (ℓ (Pi.single i (EuclideanSpace.single k 1))) ^ 2) := by
  have := isProbabilityMeasure_heatLaw hh
  have := isProbabilityMeasure_shifts hh n
  have hmem : ∀ i, MemLp (fun Z : Fin n → Plane => part ℓ i (Z i)) 2 (shifts h n) := fun i =>
    (memLp_heatLaw hh (part ℓ i)).comp_measurePreserving (measurePreserving_eval _ i)
  have hfun : (ℓ : (Fin n → Plane) → ℝ) = ∑ i, fun Z : Fin n → Plane => part ℓ i (Z i) := by
    funext Z
    rw [Finset.sum_apply]
    exact sum_part ℓ Z
  have hL2 : MemLp ℓ 2 (shifts h n) := by
    rw [hfun]
    exact memLp_finsetSum' _ fun i _ => hmem i
  have hmean : ∫ Z, ℓ Z ∂(shifts h n) = 0 := by
    simp_rw [sum_part ℓ]
    rw [integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := (measurePreserving_eval (fun _ : Fin n => heatLaw h) i).map_eq
    have h2 : ∫ z, part ℓ i z ∂((shifts h n).map (Function.eval i)) =
        ∫ Z, part ℓ i (Z i) ∂(shifts h n) :=
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← h2]
    unfold shifts
    rw [h1, integral_dual_heatLaw hh]
  have hvar : ∫ Z, ℓ Z ^ 2 ∂(shifts h n) =
      2 * h * ∑ i, ∑ k : Fin 2, (ℓ (Pi.single i (EuclideanSpace.single k 1))) ^ 2 := by
    have h1 := variance_eq_sub hL2
    rw [hmean] at h1
    have h2 : Var[ℓ; shifts h n] = ∑ i, Var[part ℓ i; heatLaw h] := by
      rw [hfun]
      exact variance_sum_pi fun i => memLp_heatLaw hh (part ℓ i)
    simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
    rw [← h1, h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => variance_heatLaw hh _
  rw [← hvar, ofReal_integral_eq_lintegral_ofReal hL2.integrable_sq (.of_forall fun Z => sq_nonneg _)]

end BoseGas2D.Gas.IdealRegion
