-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GasLimitTrace
public import BoseGas2D.Gas.Legs
import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.Unfold

/-!
# The gas of legs in the plane as a sum of traces over all shifts
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Limit

/-- Lebesgue measure on the configurations of `n` points in the cell. -/
def cellVol (L : ℝ) (n : ℕ) : Measure (Fin n → Plane) :=
  volume.restrict {X : Fin n → Plane | ∀ i, X i ∈ cell L}

theorem norm_le_of_mem_cell {L : ℝ} (hL : 0 < L) {x : Plane} (hx : x ∈ cell L) : ‖x‖ ≤ 2 * L := by
  have h0 := hx 0
  have h1 := hx 1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem measurableSet_cells (L : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Plane | ∀ i, X i ∈ cell L} := by
  have hcell : MeasurableSet (cell L) := by
    unfold cell
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => hcell.preimage (measurable_pi_apply i)

theorem isFiniteMeasure_cellVol {L : ℝ} (hL : 0 < L) (n : ℕ) : IsFiniteMeasure (cellVol L n) := by
  refine isFiniteMeasure_restrict.2 (Bornology.IsBounded.measure_lt_top ?_).ne
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → Plane)) (r := 2 * L)).subset fun X hX => ?_
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => norm_le_of_mem_cell hL (hX i)

theorem ae_cellVol (L : ℝ) (n : ℕ) : ∀ᵐ X ∂cellVol L n, ∀ i, X i ∈ cell L :=
  ae_restrict_mem (measurableSet_cells L n)

/-- Closed configurations: the end points are a permutation of the starting points. -/
theorem isFrame_closed {L : ℝ} (hL : 0 < L) (n : ℕ) (π : Equiv.Perm (Fin n)) :
    IsFrame (cellVol L n) (fun X => X) (fun X => X ∘ π) (2 * L + 2 * L) where
  left := measurable_id
  right := measurable_pi_iff.2 fun i => measurable_pi_apply (π i)
  dist_le := by
    filter_upwards [ae_cellVol L n] with X hX i
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_le_of_mem_cell hL (hX (π i))) (norm_le_of_mem_cell hL (hX i)))

theorem measurable_cons (n : ℕ) (x : Plane) :
    Measurable fun X : Fin n → Plane => (Fin.cons x X : Fin (n + 1) → Plane) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · simpa using measurable_pi_apply k

theorem norm_cons_le {L : ℝ} (hL : 0 < L) {n : ℕ} (x : Plane) {X : Fin n → Plane}
    (hX : ∀ i, X i ∈ cell L) (i : Fin (n + 1)) :
    ‖(Fin.cons x X : Fin (n + 1) → Plane) i‖ ≤ ‖x‖ + 2 * L := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using hL.le
  · rw [Fin.cons_succ]
    exact (norm_le_of_mem_cell hL (hX k)).trans (le_add_of_nonneg_left (norm_nonneg x))

/-- Configurations with one free pair of end points. -/
theorem isFrame_open {L : ℝ} (hL : 0 < L) (n : ℕ) (x y : Plane) (π : Equiv.Perm (Fin (n + 1))) :
    IsFrame (cellVol L n) (fun X => (Fin.cons x X : Fin (n + 1) → Plane))
      (fun X => (Fin.cons y X : Fin (n + 1) → Plane) ∘ π) (‖y‖ + 2 * L + (‖x‖ + 2 * L)) where
  left := measurable_cons n x
  right := measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp (measurable_cons n y)
  dist_le := by
    filter_upwards [ae_cellVol L n] with X hX i
    exact (norm_sub_le _ _).trans (add_le_add (norm_cons_le hL y hX (π i)) (norm_cons_le hL x hX i))

/-- Two measurable maps inserted in a jointly measurable function. -/
theorem measurable_insert {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace S] {f : S → S → B} (hf : Measurable (Function.uncurry f)) {a b : A → S}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun w => f (a w) (b w) :=
  hf.comp (ha.prodMk hb)

theorem measurable_insert_left {A B S : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace S] {f : A × S → B} (hf : Measurable f) (a : A) :
    Measurable fun w => f (a, w) :=
  hf.comp measurable_prodMk_left

section Closed

variable {v : ℝ → ℝ≥0∞} {L h : ℝ}

theorem measurable_expPairSum (hv : Measurable v) (L h : ℝ) (m j n : ℕ) :
    Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  unfold pairSum
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun k _ => ?_) _
  split_ifs
  · exact measurable_const
  · exact measurable_insert (f := legEnergy v L h m) (measurable_legEnergy hv L h m j)
      (measurable_pi_apply i) (measurable_pi_apply k)

theorem measurable_prod_liftKernel (L h : ℝ) (j n : ℕ) (π : Equiv.Perm (Fin n))
    (u : Fin n → Fin 2 → ℤ) :
    Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      ∏ i, liftKernel L h (u i) (w i) (w (π i)) :=
  Finset.measurable_prod _ fun i _ => measurable_insert (f := liftKernel L h (u i))
    (measurable_liftKernel L h j (u i)) (measurable_pi_apply i) (measurable_pi_apply (π i))

/-- The gas of legs with a weight `φ` for the shifts, as a sum of traces. -/
theorem lintegral_closed_eq (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m j n : ℕ)
    (φ : (Fin n → Fin 2 → ℤ) → ℝ≥0∞) :
    ∫⁻ w : Fin n → Fin (j + 1) → Plane, (∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        (∏ i, liftKernel L h (u i) (w i) (w (π i))) * φ u) *
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w))
        ∂(Measure.pi fun _ => planeLegs L j) =
      ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ, (∫⁻ X, ENNReal.ofReal
        (gridKernel (energy v L m) h j X fun i => (X ∘ π) i + period L (u i)) ∂cellVol L n) *
          φ u := by
  have hmeas : ∀ (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ),
      Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        (∏ i, liftKernel L h (u i) (w i) (w (π i))) * φ u *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := fun π u =>
    ((measurable_prod_liftKernel L h j n π u).mul_const _).mul (measurable_expPairSum hv L h m j n)
  simp_rw [Finset.sum_mul, ← ENNReal.tsum_mul_right]
  rw [lintegral_finsetSum _ fun π _ => Measurable.ennreal_tsum fun u => hmeas π u]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_tsum fun u => (hmeas π u).aemeasurable]
  refine tsum_congr fun u => ?_
  have hsplit : ∀ w : Fin n → Fin (j + 1) → Plane,
      (∏ i, liftKernel L h (u i) (w i) (w (π i))) * φ u *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) =
      (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) * φ u := fun w => by ring
  have hprod : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) :=
    (measurable_prod_liftKernel L h j n π u).mul (measurable_expPairSum hv L h m j n)
  rw [lintegral_congr hsplit, lintegral_mul_const _ hprod,
    ← lintegral_gridKernel_eq hv hL hh m j n π u]
  rfl

theorem links_tsum_eq (L h : ℝ) (j n : ℕ) (π : Equiv.Perm (Fin n))
    (w : Fin n → Fin (j + 1) → Plane) :
    links (fun w w' => ∑' u, liftKernel L h u w w') π w =
      ∑' u : Fin n → Fin 2 → ℤ, (∏ i, liftKernel L h (u i) (w i) (w (π i))) * 1 := by
  unfold links
  rw [ennreal_prod_tsum n fun i u => liftKernel L h u (w i) (w (π i))]
  simp

end Closed

section Open

variable {v : ℝ → ℝ≥0∞} {L h : ℝ}

/-- The gas of legs with one free pair of end points, as a sum of traces. -/
theorem lintegral_open_eq (hv : Measurable v) (hL : 0 < L) (hh : 0 < h) (m j n : ℕ)
    (x y : Plane) :
    ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Plane,
      (∑ π : Equiv.Perm (Fin (n + 1)), ∏ i,
        if π i = 0 then endWeight L h y ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
        else ∑' u, liftKernel L h u ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
          ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane)))
          ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j) =
      ∑ π : Equiv.Perm (Fin (n + 1)), ∑' u : Fin (n + 1) → Fin 2 → ℤ, (∫⁻ X, ENNReal.ofReal
        (gridKernel (energy v L m) h j (Fin.cons x X : Fin (n + 1) → Plane)
          fun i => ((Fin.cons y X : Fin (n + 1) → Plane) ∘ π) i + period L (u i))
            ∂cellVol L n) * 1 := by
  have hcons : Measurable fun p : (Fin (j + 1) → Plane) × (Fin n → Fin (j + 1) → Plane) =>
      (Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using measurable_fst
    · simp only [Fin.cons_succ]
      exact (measurable_pi_apply k).comp measurable_snd
  have hterm : ∀ π : Equiv.Perm (Fin (n + 1)),
      Measurable fun W : Fin (n + 1) → Fin (j + 1) → Plane =>
        (∏ i, if π i = 0 then endWeight L h y (W i) else ∑' u, liftKernel L h u (W i) (W (π i))) *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) W)) := by
    intro π
    refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
      (measurable_expPairSum hv L h m j (n + 1))
    split_ifs
    · exact Measurable.comp (g := endWeight L h y) (f := fun W : Fin (n + 1) → _ => W i)
        (measurable_endWeight L h y j) (measurable_pi_apply i)
    · exact measurable_insert (f := fun w w' => ∑' u, liftKernel L h u w w')
        (measurable_tsum_liftKernel L h j) (measurable_pi_apply i) (measurable_pi_apply (π i))
  have hpair : ∀ π : Equiv.Perm (Fin (n + 1)),
      Measurable fun p : (Fin (j + 1) → Plane) × (Fin n → Fin (j + 1) → Plane) =>
        (∏ i, if π i = 0 then
            endWeight L h y ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) i)
          else ∑' u, liftKernel L h u ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) i)
            ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
          ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
            (Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane))) :=
    fun π => (hterm π).comp hcons
  simp_rw [Finset.sum_mul]
  have hinner := fun x' : Fin (j + 1) → Plane =>
    lintegral_finsetSum (μ := Measure.pi fun _ : Fin n => planeLegs L j) Finset.univ
      fun π _ => measurable_insert_left (hpair π) x'
  refine (lintegral_congr hinner).trans ?_
  refine (lintegral_finsetSum Finset.univ
    fun π _ => Measurable.lintegral_prod_right' (hpair π)).trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [mul_one]
  exact (lintegral_open_gridKernel_eq hv hL hh m j n π x y).symm

end Open

end BoseGas2D.Gas.Limit
