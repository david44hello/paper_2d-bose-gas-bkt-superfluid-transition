-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldLegs

/-!
# Free chains and free loops of legs

Without interaction the positions of a chain of legs are integrated one after the other with the
semigroup property of the heat kernel. The sum over the lifts of a link unfolds the cell to the
plane. The sum of all lifts in the chain is kept as the lift of the end point.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Unfold

/-- Integration over the inner positions of one leg. -/
theorem lintegral_free_leg {h : ℝ} (hh : 0 < h) (z : Plane) : ∀ (j : ℕ) (x : Plane),
    ∫⁻ Q : Fin j → Plane, legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane) (fun _ => z) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - x))
  | 0, x => by
    rw [volume_pi, lintegral_pi_isEmpty _ _ Fin.elim0, legKernel_split]
    simp [show Fin.last 0 = 0 from rfl]
  | j + 1, x => by
    have hm : Measurable fun Q : Fin (j + 1) → Plane =>
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1 + 1) → Plane) fun _ => z := by fun_prop
    rw [volume_pi, lintegral_pi_cons _ hm]
    have h1 : ∀ x₁ : Plane, ∫⁻ Q : Fin j → Plane, legKernel (heat h)
          (Fin.cons x (Fin.cons x₁ Q : Fin (j + 1) → Plane) : Fin (j + 1 + 1) → Plane) (fun _ => z) =
        ENNReal.ofReal (heat h (x₁ - x)) * ENNReal.ofReal (heat ((j + 1) * h) (z - x₁)) := by
      intro x₁
      simp_rw [fun Q : Fin j → Plane => legKernel_cons (heat h) x (Fin.cons x₁ Q : Fin (j + 1) → Plane)
        (fun _ => z) (fun _ => z) rfl, Fin.cons_zero]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_free_leg hh z j x₁]
    rw [← volume_pi]
    simp_rw [h1]
    rw [lintegral_heat_mul_heat hh (by positivity)]
    congr 2
    push_cast
    ring

/-! ### Chains with given lifts -/

/-- The weight of a chain of `k + 1` legs with given lifts of the links, which ends at a lift of the
point `y`. -/
@[expose] noncomputable def chainWeight (L h : ℝ) {j k : ℕ} (u : Fin (k + 1) → Fin 2 → ℤ)
    (w : Fin (k + 1) → Fin (j + 1) → Plane) (y : Plane) : ℝ≥0∞ :=
  (∏ i : Fin k, liftKernel L h (u i.castSucc) (w i.castSucc) (w i.succ)) *
    liftKernel L h (u (Fin.last k)) (w (Fin.last k)) fun _ => y

/-- The integral over a chain that starts at `x` and ends at a lift of the point `y`. -/
@[expose] noncomputable def chainIntegral (L h : ℝ) (j k : ℕ) (u : Fin (k + 1) → Fin 2 → ℤ)
    (x y : Plane) : ℝ≥0∞ :=
  ∫⁻ Q : Fin j → Plane, ∫⁻ w : Fin k → Fin (j + 1) → Plane,
    chainWeight L h u (Fin.cons (Fin.cons x Q : Fin (j + 1) → Plane) w) y
      ∂(Measure.pi fun _ => planeLegs L j)

@[fun_prop]
theorem measurable_chainWeight {γ : Type*} [MeasurableSpace γ] (L h : ℝ) {j k : ℕ}
    (u : Fin (k + 1) → Fin 2 → ℤ) {f : γ → Fin (k + 1) → Fin (j + 1) → Plane} {g : γ → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun c => chainWeight L h u (f c) (g c) := by
  unfold chainWeight
  exact measurable_mul (Finset.measurable_fun_prod _ fun i _ => by fun_prop) (by fun_prop)

theorem chainWeight_cons (L h : ℝ) {j k : ℕ} (u₀ : Fin 2 → ℤ) (u : Fin (k + 1) → Fin 2 → ℤ)
    (q : Fin (j + 1) → Plane) (w : Fin (k + 1) → Fin (j + 1) → Plane) (y : Plane) :
    chainWeight L h (Fin.cons u₀ u : Fin (k + 1 + 1) → Fin 2 → ℤ)
        (Fin.cons q w : Fin (k + 1 + 1) → Fin (j + 1) → Plane) y =
      legKernel (heat h) q (fun _ => w 0 0 + period L u₀) * chainWeight L h u w y := by
  unfold chainWeight
  rw [Fin.prod_univ_succ, ← liftKernel_eq, mul_assoc]
  simp [← Fin.succ_last]

theorem chainIntegral_zero (L : ℝ) {h : ℝ} (hh : 0 < h) (j : ℕ) (u : Fin (0 + 1) → Fin 2 → ℤ)
    (x y : Plane) : chainIntegral L h j 0 u x y =
      ENNReal.ofReal (heat ((j + 1) * h) (y + period L (u 0) - x)) := by
  unfold chainIntegral
  rw [← lintegral_free_leg hh]
  refine lintegral_congr fun Q => ?_
  rw [lintegral_pi_isEmpty _ _ Fin.elim0, chainWeight, liftKernel_eq]
  simp [show Fin.last 0 = 0 from rfl]

theorem chainIntegral_succ (L : ℝ) {h : ℝ} (hh : 0 < h) (j k : ℕ) (u₀ : Fin 2 → ℤ)
    (u : Fin (k + 1) → Fin 2 → ℤ) (x y : Plane) :
    chainIntegral L h j (k + 1) (Fin.cons u₀ u : Fin (k + 1 + 1) → Fin 2 → ℤ) x y =
      ∫⁻ x₁ in cell L, ENNReal.ofReal (heat ((j + 1) * h) (x₁ + period L u₀ - x)) *
        chainIntegral L h j k u x₁ y := by
  have hc : Measurable fun x₁ => chainIntegral L h j k u x₁ y := by
    unfold chainIntegral
    refine Measurable.lintegral_prod_right' (f := fun p : Plane × (Fin j → Plane) =>
      ∫⁻ w : Fin k → Fin (j + 1) → Plane,
        chainWeight L h u (Fin.cons (Fin.cons p.1 p.2 : Fin (j + 1) → Plane) w) y
          ∂(Measure.pi fun _ => planeLegs L j)) ?_
    refine Measurable.lintegral_prod_right' (f := fun p : (Plane × (Fin j → Plane)) ×
      (Fin k → Fin (j + 1) → Plane) =>
        chainWeight L h u (Fin.cons (Fin.cons p.1.1 p.1.2 : Fin (j + 1) → Plane) p.2) y) ?_
    fun_prop
  have h1 : ∀ Q : Fin j → Plane, ∫⁻ w : Fin (k + 1) → Fin (j + 1) → Plane,
      chainWeight L h (Fin.cons u₀ u : Fin (k + 1 + 1) → Fin 2 → ℤ)
        (Fin.cons (Fin.cons x Q : Fin (j + 1) → Plane) w) y ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ x₁ in cell L, legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane)
        (fun _ => x₁ + period L u₀) * chainIntegral L h j k u x₁ y := by
    intro Q
    have hm1 : Measurable fun w : Fin (k + 1) → Fin (j + 1) → Plane =>
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane) (fun _ => w 0 0 + period L u₀) *
          chainWeight L h u w y := measurable_mul (by fun_prop) (by fun_prop)
    have hm2 : Measurable fun q : Fin (j + 1) → Plane =>
        ∫⁻ w : Fin k → Fin (j + 1) → Plane, chainWeight L h u (Fin.cons q w) y
          ∂(Measure.pi fun _ => planeLegs L j) := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Fin (j + 1) → Plane) ×
        (Fin k → Fin (j + 1) → Plane) => chainWeight L h u (Fin.cons p.1 p.2) y) ?_
      fun_prop
    simp_rw [chainWeight_cons]
    rw [lintegral_pi_cons _ hm1]
    simp_rw [Fin.cons_zero]
    have h2 : ∀ q : Fin (j + 1) → Plane, ∫⁻ w : Fin k → Fin (j + 1) → Plane,
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane) (fun _ => q 0 + period L u₀) *
          chainWeight L h u (Fin.cons q w) y ∂(Measure.pi fun _ => planeLegs L j) =
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane) (fun _ => q 0 + period L u₀) *
          ∫⁻ w : Fin k → Fin (j + 1) → Plane, chainWeight L h u (Fin.cons q w) y
            ∂(Measure.pi fun _ => planeLegs L j) := fun q =>
      lintegral_const_mul _ (by fun_prop)
    simp_rw [h2]
    rw [lintegral_planeLegs L j (measurable_mul (by fun_prop) hm2)]
    refine lintegral_congr fun x₁ => ?_
    simp_rw [Fin.cons_zero]
    have hm3 : Measurable fun Q₁ : Fin j → Plane => ∫⁻ w : Fin k → Fin (j + 1) → Plane,
        chainWeight L h u (Fin.cons (Fin.cons x₁ Q₁ : Fin (j + 1) → Plane) w) y
          ∂(Measure.pi fun _ => planeLegs L j) :=
      hm2.comp (measurable_cons measurable_const measurable_id)
    rw [lintegral_const_mul _ hm3]
    rfl
  rw [chainIntegral]
  simp_rw [h1]
  have hmQ : Measurable fun p : (Fin j → Plane) × Plane =>
      legKernel (heat h) (Fin.cons x p.1 : Fin (j + 1) → Plane) fun _ => p.2 + period L u₀ := by
    fun_prop
  have hmc : Measurable fun p : (Fin j → Plane) × Plane => chainIntegral L h j k u p.2 y :=
    hc.comp measurable_snd
  rw [lintegral_lintegral_swap (measurable_mul hmQ hmc).aemeasurable]
  refine lintegral_congr fun x₁ => ?_
  rw [lintegral_mul_const _ (by fun_prop), lintegral_free_leg hh]

attribute [local irreducible] chainIntegral

theorem measurable_chainIntegral (L : ℝ) {h : ℝ} (hh : 0 < h) (j k : ℕ)
    (u : Fin (k + 1) → Fin 2 → ℤ) :
    Measurable fun p : Plane × Plane => chainIntegral L h j k u p.1 p.2 := by
  induction k with
  | zero =>
    simp_rw [chainIntegral_zero L hh]
    fun_prop
  | succ k ih =>
    obtain ⟨u₀, u', rfl⟩ : ∃ u₀ u', u = Fin.cons u₀ u' :=
      ⟨u 0, Fin.tail u, (Fin.cons_self_tail u).symm⟩
    simp_rw [chainIntegral_succ L hh]
    have h1 : Measurable fun p : (Plane × Plane) × Plane => chainIntegral L h j k u' p.2 p.1.2 :=
      (ih u').comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have h2 : Measurable fun p : (Plane × Plane) × Plane =>
        ENNReal.ofReal (heat ((j + 1) * h) (p.2 + period L u₀ - p.1.1)) *
          chainIntegral L h j k u' p.2 p.1.2 := measurable_mul (by fun_prop) h1
    exact h2.lintegral_prod_right'

/-- Summation over the lifts in a chain, when the total lift is weighted with a function `g`. -/
theorem tsum_chainIntegral {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j : ℕ) (y : Plane) (k : ℕ)
    (g : (Fin 2 → ℤ) → ℝ≥0∞) (x : Plane) :
    ∑' u : Fin (k + 1) → Fin 2 → ℤ, g (∑ i, u i) * chainIntegral L h j k u x y =
      ∑' U, g U * ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (y + period L U - x)) := by
  induction k generalizing g x with
  | zero =>
    refine ((Equiv.funUnique (Fin 1) (Fin 2 → ℤ)).symm.tsum_eq
      fun u : Fin 1 → Fin 2 → ℤ => g (∑ i, u i) * chainIntegral L h j 0 u x y).symm.trans ?_
    refine tsum_congr fun U => ?_
    rw [chainIntegral_zero L hh]
    simp
  | succ k ih =>
    have hb : 0 < ((j : ℝ) + 1) * h := by positivity
    have hkb : 0 < ((k : ℝ) + 1) * ((j + 1) * h) := by positivity
    set R : Plane → ℝ≥0∞ := fun z =>
      ∑' U, g U * ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (y + period L U - z)) with hR
    have hRm : Measurable R := Measurable.tsum fun U => by fun_prop
    have hch : ∀ u, Measurable fun x₁ => chainIntegral L h j k u x₁ y := fun u =>
      (measurable_chainIntegral L hh j k u).comp (measurable_id.prodMk measurable_const)
    -- the sum over the lifts of all links but the first
    have h1 : ∀ u₀ : Fin 2 → ℤ, ∑' u : Fin (k + 1) → Fin 2 → ℤ,
        g (∑ i, (Fin.cons u₀ u : Fin (k + 1 + 1) → Fin 2 → ℤ) i) *
          chainIntegral L h j (k + 1) (Fin.cons u₀ u : Fin (k + 1 + 1) → Fin 2 → ℤ) x y =
        ∫⁻ x₁ in cell L, ENNReal.ofReal (heat ((j + 1) * h) (x₁ + period L u₀ - x)) *
          R (x₁ + period L u₀) := by
      intro u₀
      have h2 : ∀ x₁, R (x₁ + period L u₀) =
          ∑' u : Fin (k + 1) → Fin 2 → ℤ, g (u₀ + ∑ i, u i) * chainIntegral L h j k u x₁ y := by
        intro x₁
        rw [ih (fun U => g (u₀ + U)) x₁, hR]
        simp only
        rw [← (Equiv.addLeft u₀).tsum_eq]
        refine tsum_congr fun U => ?_
        rw [Equiv.coe_addLeft, period_add,
          show y + (period L u₀ + period L U) - (x₁ + period L u₀) = y + period L U - x₁ by
            rw [add_comm x₁, sub_add_eq_sub_sub]; congr 1; rw [add_left_comm, add_sub_cancel_left]]
      simp_rw [h2, ← ENNReal.tsum_mul_left]
      rw [lintegral_tsum fun u => (measurable_mul (by fun_prop)
        ((hch u).const_mul _)).aemeasurable]
      refine tsum_congr fun u => ?_
      rw [Fin.sum_univ_succ, chainIntegral_succ L hh, ← lintegral_const_mul _
        (measurable_mul (by fun_prop) (hch u))]
      simp only [Fin.cons_zero, Fin.cons_succ]
      refine lintegral_congr fun x₁ => ?_
      ring
    rw [← (Fin.consEquiv fun _ => Fin 2 → ℤ).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    simp_rw [h1]
    -- the first link unfolds the cell
    rw [← lintegral_plane_eq hL fun z => ENNReal.ofReal (heat ((j + 1) * h) (z - x)) * R z, hR]
    simp only [← ENNReal.tsum_mul_left]
    rw [lintegral_tsum fun U => by fun_prop]
    refine tsum_congr fun U => ?_
    have h3 : ∀ z, ENNReal.ofReal (heat ((j + 1) * h) (z - x)) *
        (g U * ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (y + period L U - z))) =
        g U * (ENNReal.ofReal (heat ((j + 1) * h) (z - x)) *
          ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (y + period L U - z))) := fun z => by ring
    simp_rw [h3]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_heat_mul_heat hb hkb]
    congr 3
    push_cast
    ring

/-! ### The open chain and the loop -/

theorem prod_tsum_mul_tsum {W : Type*} {k : ℕ} (f : Fin k → W → ℝ≥0∞) (g : W → ℝ≥0∞) :
    (∏ i, ∑' u, f i u) * ∑' u, g u =
      ∑' u : Fin (k + 1) → W, (∏ i : Fin k, f i (u i.castSucc)) * g (u (Fin.last k)) := by
  have h := prod_tsum (Fin.snoc f g : Fin (k + 1) → W → ℝ≥0∞)
  simp_rw [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h
  exact h

theorem openChain_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j k : ℕ) (x y : Plane) :
    openChain (planeLegs L j) (fun w w' => ∑' u, liftKernel L h u w w') (startLegs x j)
        (endWeight L h y) k =
      ENNReal.ofReal (periodicHeat L ((k + 1) * ((j + 1) * h)) (y - x)) := by
  have hm : ∀ u : Fin (k + 1) → Fin 2 → ℤ,
      Measurable fun p : (Fin (j + 1) → Plane) × (Fin k → Fin (j + 1) → Plane) =>
        chainWeight L h u (Fin.cons p.1 p.2) y := fun u => by fun_prop
  have hm' : ∀ u : Fin (k + 1) → Fin 2 → ℤ, Measurable fun q : Fin (j + 1) → Plane =>
      ∫⁻ w : Fin k → Fin (j + 1) → Plane, chainWeight L h u (Fin.cons q w) y
        ∂(Measure.pi fun _ => planeLegs L j) := fun u => (hm u).lintegral_prod_right'
  unfold openChain endWeight
  simp_rw [prod_tsum_mul_tsum]
  change ∫⁻ q, ∫⁻ w : Fin k → Fin (j + 1) → Plane, ∑' u : Fin (k + 1) → Fin 2 → ℤ,
    chainWeight L h u (Fin.cons q w) y ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j) = _
  have h1 : ∀ q : Fin (j + 1) → Plane, ∫⁻ w : Fin k → Fin (j + 1) → Plane,
      ∑' u : Fin (k + 1) → Fin 2 → ℤ, chainWeight L h u (Fin.cons q w) y
        ∂(Measure.pi fun _ => planeLegs L j) =
      ∑' u : Fin (k + 1) → Fin 2 → ℤ, ∫⁻ w : Fin k → Fin (j + 1) → Plane,
        chainWeight L h u (Fin.cons q w) y ∂(Measure.pi fun _ => planeLegs L j) := fun q =>
    lintegral_tsum fun u => ((hm u).comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp_rw [h1]
  rw [lintegral_tsum fun u => (hm' u).aemeasurable]
  have h2 := tsum_chainIntegral hL hh j y k (fun _ => 1) x
  simp only [one_mul] at h2
  rw [ofReal_periodicHeat hL (by positivity)]
  simp_rw [sub_add_eq_add_sub]
  rw [← h2]
  refine tsum_congr fun u => ?_
  rw [lintegral_startLegs x j (hm' u), chainIntegral]

theorem loopSecond_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (j k : ℕ) :
    loopSecond (planeLegs L j) (liftKernel L h) (fun u => (u 0 : ℝ)) (k + 1) =
      ENNReal.ofReal (L ^ 2) * ∑' u : Fin 2 → ℤ,
        ENNReal.ofReal ((u 0 : ℝ) ^ 2 * heat ((k + 1) * ((j + 1) * h)) (period L u)) := by
  have h1 : ∀ (w : Fin (k + 1) → Fin (j + 1) → Plane) (u : Fin (k + 1) → Fin 2 → ℤ),
      (∏ i, liftKernel L h (u i) (w i) (w (finRotate (k + 1) i))) *
          ENNReal.ofReal ((∑ i, (u i 0 : ℝ)) ^ 2) =
        ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) * chainWeight L h u w (w 0 0) := by
    intro w u
    rw [mul_comm, chainWeight, Fin.prod_univ_castSucc, finRotate_last, liftKernel_eq,
      liftKernel_eq L h (u (Fin.last k))]
    congr 2
    · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      ext
      simp
  have hm : ∀ u : Fin (k + 1) → Fin 2 → ℤ, Measurable fun w : Fin (k + 1) → Fin (j + 1) → Plane =>
      chainWeight L h u w (w 0 0) := fun u => by fun_prop
  -- the integral over a loop with given lifts
  have h2 : ∀ u : Fin (k + 1) → Fin 2 → ℤ, ∫⁻ w : Fin (k + 1) → Fin (j + 1) → Plane,
      chainWeight L h u w (w 0 0) ∂(Measure.pi fun _ => planeLegs L j) =
        ∫⁻ x in cell L, chainIntegral L h j k u x x := by
    intro u
    have hm2 : Measurable fun q : Fin (j + 1) → Plane => ∫⁻ w : Fin k → Fin (j + 1) → Plane,
        chainWeight L h u (Fin.cons q w) (q 0) ∂(Measure.pi fun _ => planeLegs L j) := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Fin (j + 1) → Plane) ×
        (Fin k → Fin (j + 1) → Plane) => chainWeight L h u (Fin.cons p.1 p.2) (p.1 0)) ?_
      fun_prop
    rw [lintegral_pi_cons _ (hm u)]
    simp_rw [Fin.cons_zero]
    rw [lintegral_planeLegs L j hm2]
    simp_rw [Fin.cons_zero, chainIntegral]
  unfold loopSecond
  simp_rw [h1]
  rw [lintegral_tsum fun u => ((hm u).const_mul _).aemeasurable]
  have h6 : ∀ u : Fin (k + 1) → Fin 2 → ℤ, ∫⁻ w : Fin (k + 1) → Fin (j + 1) → Plane,
      ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) * chainWeight L h u w (w 0 0)
        ∂(Measure.pi fun _ => planeLegs L j) =
      ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) * ∫⁻ x in cell L, chainIntegral L h j k u x x :=
    fun u => by rw [lintegral_const_mul _ (hm u), h2]
  simp_rw [h6]
  have hmc : ∀ u, Measurable fun x => chainIntegral L h j k u x x := fun u =>
    (measurable_chainIntegral L hh j k u).comp (measurable_id.prodMk measurable_id)
  have h3 : ∑' u : Fin (k + 1) → Fin 2 → ℤ, ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) *
      ∫⁻ x in cell L, chainIntegral L h j k u x x =
      ∫⁻ x in cell L, ∑' u : Fin (k + 1) → Fin 2 → ℤ, ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) *
        chainIntegral L h j k u x x := by
    rw [lintegral_tsum fun u => ((hmc u).const_mul _).aemeasurable]
    exact tsum_congr fun u => (lintegral_const_mul _ (hmc u)).symm
  rw [h3]
  have h4 : ∀ x, ∑' u : Fin (k + 1) → Fin 2 → ℤ, ENNReal.ofReal (((∑ i, u i) 0 : ℝ) ^ 2) *
      chainIntegral L h j k u x x = ∑' U : Fin 2 → ℤ, ENNReal.ofReal ((U 0 : ℝ) ^ 2) *
        ENNReal.ofReal (heat ((k + 1) * ((j + 1) * h)) (period L U)) := by
    intro x
    have h5 := tsum_chainIntegral hL hh j x k (fun U => ENNReal.ofReal ((U 0 : ℝ) ^ 2)) x
    simpa only [add_sub_cancel_left] using h5
  simp_rw [h4]
  rw [setLIntegral_const, volume_cell hL, mul_comm]
  simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]

end BoseGas2D.Gas.Unfold
