-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.IdealRegionBessel
public import BoseGas2D.Gas.IdealRegionForm

/-!
# The heat kernel of several particles on the torus

The kernel is bounded, symmetric and a semigroup, its rows have the integral one, and its quadratic
form at the time `h` is at least the square norm minus `h` times the kinetic energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace BoseGas2D.Gas.IdealRegion

open LoopBounds Sausage

/-! ### Increments of periodic functions -/

/-- The square of an increment is at most the mean of the squares of the derivatives on the way. -/
theorem sq_increment_le {n : ℕ} {ξ : (Fin n → Plane) → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (X Z : Fin n → Plane) : ENNReal.ofReal ((ξ (X + Z) - ξ X) ^ 2) ≤
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal ((fderiv ℝ ξ (X + s • Z) Z) ^ 2) := by
  have hc := hξ.continuous_fderiv one_ne_zero
  have hg : Continuous fun s : ℝ => fderiv ℝ ξ (X + s • Z) Z := by fun_prop
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ξ (X + s • Z)) (fderiv ℝ ξ (X + s • Z) Z) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => X + s • Z) Z s := by
      simpa using ((hasDerivAt_id s).smul_const Z).const_add X
    exact ((hξ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s h1
  have hint : ∫ s in (0 : ℝ)..1, fderiv ℝ ξ (X + s • Z) Z = ξ (X + Z) - ξ X := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hg.intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_of_le zero_le_one] at hint
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hi : ∀ {φ : ℝ → ℝ}, Continuous φ → Integrable φ (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun hφ => (hφ.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  have hJ := ConvexOn.map_integral_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (s := univ) (g := fun x : ℝ => x ^ 2) (f := fun s : ℝ => fderiv ℝ ξ (X + s • Z) Z)
    (even_two.convexOn_pow) (by fun_prop) isClosed_univ (.of_forall fun _ => mem_univ _) (hi hg)
    (hi (hg.pow 2))
  rw [hint] at hJ
  refine (ENNReal.ofReal_le_ofReal hJ).trans (le_of_eq ?_)
  exact ofReal_integral_eq_lintegral_ofReal (hi (hg.pow 2)) (.of_forall fun s => sq_nonneg _)

theorem fderiv_periodic {L : ℝ} {n : ℕ} {ξ : (Fin n → Plane) → ℝ} (hp : IsPeriodic L ξ)
    (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    fderiv ℝ ξ (fun i => X i + period L (u i)) = fderiv ℝ ξ X := by
  have h1 : (fun Y : Fin n → Plane => ξ (Y + fun i => period L (u i))) = ξ :=
    funext fun Y => hp Y u
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := ξ) (x := X) (fun i => period L (u i))
  rw [h1] at h2
  exact h2.symm

/-- The mean square of the increments for a fixed displacement. -/
theorem lintegral_increment_le {L : ℝ} (hL : 0 < L) {n : ℕ} {ξ : (Fin n → Plane) → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hp : IsPeriodic L ξ) (Z : Fin n → Plane) :
    ∫⁻ X, ENNReal.ofReal ((ξ (X + Z) - ξ X) ^ 2) ∂(cellPi L n) ≤
      ∫⁻ X, ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) ∂(cellPi L n) := by
  have hc := hξ.continuous_fderiv one_ne_zero
  have hF : Measurable fun X => ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  have hFp : IsLattice L fun X => ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) := by
    intro X u
    simp only
    rw [fderiv_periodic hp]
  have hm : Measurable fun p : (Fin n → Plane) × ℝ =>
      ENNReal.ofReal ((fderiv ℝ ξ (p.1 + p.2 • Z) Z) ^ 2) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  calc _ ≤ ∫⁻ X, (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal ((fderiv ℝ ξ (X + s • Z) Z) ^ 2))
          ∂(cellPi L n) := lintegral_mono fun X => sq_increment_le hξ X Z
    _ = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ X, ENNReal.ofReal ((fderiv ℝ ξ (X + s • Z) Z) ^ 2)
          ∂(cellPi L n) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ _ in Ioc (0 : ℝ) 1, ∫⁻ X, ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) ∂(cellPi L n) :=
        lintegral_congr fun s => lintegral_cellPi_add hL hF hFp (s • Z)
    _ = _ := by simp

/-- **The Dirichlet form**, as an integral with values in `[0,∞]`. -/
theorem lintegral_form_le {L : ℝ} (hL : 0 < L) {h : ℝ} (hh : 0 < h) {n : ℕ}
    {ξ : (Fin n → Plane) → ℝ} (hξ : ContDiff ℝ 1 ξ) (hp : IsPeriodic L ξ) :
    ∫⁻ X, ∫⁻ Y, (∏ i, pheat L h (Y i - X i)) * ENNReal.ofReal ((ξ Y - ξ X) ^ 2)
        ∂(cellPi L n) ∂(cellPi L n) ≤
      ∫⁻ X, ENNReal.ofReal (2 * h * gradSq ξ X) ∂(cellPi L n) := by
  have := isProbabilityMeasure_shifts hh n
  have hcξ := hξ.continuous
  have hc := hξ.continuous_fderiv one_ne_zero
  have hm1 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      ENNReal.ofReal ((ξ (p.1 + p.2) - ξ p.1) ^ 2) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  have hm2 : Measurable fun p : (Fin n → Plane) × (Fin n → Plane) =>
      ENNReal.ofReal ((fderiv ℝ ξ p.2 p.1) ^ 2) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  calc _ = ∫⁻ X, ∫⁻ Z, ENNReal.ofReal ((ξ (X + Z) - ξ X) ^ 2) ∂(shifts h n) ∂(cellPi L n) := by
        refine lintegral_congr fun X => ?_
        refine lintegral_cellPi_pheat hL hh X (F := fun Y => ENNReal.ofReal ((ξ Y - ξ X) ^ 2)) ?_ ?_
        · refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
          fun_prop
        · intro Y u
          simp only
          rw [hp Y u]
    _ = ∫⁻ Z, ∫⁻ X, ENNReal.ofReal ((ξ (X + Z) - ξ X) ^ 2) ∂(cellPi L n) ∂(shifts h n) :=
        lintegral_lintegral_swap hm1.aemeasurable
    _ ≤ ∫⁻ Z, ∫⁻ X, ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) ∂(cellPi L n) ∂(shifts h n) :=
        lintegral_mono fun Z => lintegral_increment_le hL hξ hp Z
    _ = ∫⁻ X, ∫⁻ Z, ENNReal.ofReal ((fderiv ℝ ξ X Z) ^ 2) ∂(shifts h n) ∂(cellPi L n) :=
        lintegral_lintegral_swap hm2.aemeasurable
    _ = _ := lintegral_congr fun X => lintegral_shifts_sq hh (fderiv ℝ ξ X)

/-! ### Bounded functions on the torus -/

theorem restrict_cells (L : ℝ) (n : ℕ) : volume.restrict (cells (Fin n) L) = cellPi L n := by
  have h : cells (Fin n) L = univ.pi fun _ => cell L := by ext X; simp [cells]
  rw [h, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem isFiniteMeasure_cell {L : ℝ} (hL : 0 < L) : IsFiniteMeasure (volume.restrict (cell L)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cell hL]; exact ENNReal.ofReal_lt_top⟩

theorem isFiniteMeasure_cellPi {L : ℝ} (hL : 0 < L) (n : ℕ) : IsFiniteMeasure (cellPi L n) := by
  have := isFiniteMeasure_cell hL
  unfold cellPi; infer_instance

/-- Continuous functions on the torus are bounded. -/
theorem bdd_of_periodic {L : ℝ} (hL : 0 < L) {n : ℕ} {ξ : (Fin n → Plane) → ℝ} (hξ : Continuous ξ)
    (hp : IsPeriodic L ξ) : Bdd ξ := by
  refine ⟨hξ.measurable, ?_⟩
  set K : Set (Fin n → Plane) := univ.pi fun _ => Metric.closedBall 0 (√(2 * L ^ 2)) with hK
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hξ.continuousOn
  refine ⟨C, fun X => ?_⟩
  have h1 := hp X fun i j => -⌊X i j / L⌋
  rw [← h1]
  refine hC _ fun i _ => ?_
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_cell ?_)
  have h2 := (mem_cell_sub_period_iff hL (X i) fun j => ⌊X i j / L⌋).2 fun j => rfl
  rwa [sub_eq_add_neg, ← period_neg] at h2

/-! ### The kernel -/

/-- The heat kernel of `n` particles on the torus. -/
def torusKernel (L t : ℝ) {n : ℕ} (X Y : Fin n → Plane) : ℝ := ∏ i, (pheat L t (Y i - X i)).toReal

theorem torusKernel_nonneg (L t : ℝ) {n : ℕ} (X Y : Fin n → Plane) : 0 ≤ torusKernel L t X Y :=
  Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem torusKernel_comm (L t : ℝ) {n : ℕ} (X Y : Fin n → Plane) :
    torusKernel L t X Y = torusKernel L t Y X :=
  Finset.prod_congr rfl fun i _ => by rw [pheat_sub_comm]

theorem ofReal_torusKernel {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {n : ℕ} (X Y : Fin n → Plane) :
    ENNReal.ofReal (torusKernel L t X Y) = ∏ i, pheat L t (Y i - X i) := by
  unfold torusKernel
  rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  exact Finset.prod_congr rfl fun i _ => ENNReal.ofReal_toReal (pheat_ne_top hL ht _)

theorem bdd_torusKernel {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (n : ℕ) :
    Bdd (Function.uncurry (torusKernel L t (n := n))) := by
  refine ⟨?_, (pheat L t 0).toReal ^ n, fun p => ?_⟩
  · unfold torusKernel Function.uncurry
    fun_prop
  · rw [Function.uncurry, abs_of_nonneg (torusKernel_nonneg _ _ _ _)]
    calc torusKernel L t p.1 p.2 ≤ ∏ _i : Fin n, (pheat L t 0).toReal :=
          Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ =>
            ENNReal.toReal_mono (pheat_ne_top hL ht 0) (pheat_le_zero hL ht _)
      _ = _ := by simp

/-- The rows have the integral one. -/
theorem integral_torusKernel {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {n : ℕ} (X : Fin n → Plane) :
    ∫ Y, torusKernel L t X Y ∂(cellPi L n) = 1 := by
  unfold torusKernel cellPi
  rw [integral_fintype_prod_eq_prod fun i (y : Plane) => (pheat L t (y - X i)).toReal]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [integral_toReal (by fun_prop) (.of_forall fun y => (pheat_ne_top hL ht _).lt_top),
    lintegral_cell_pheat hL ht, ENNReal.toReal_one]

/-- The semigroup property. -/
theorem integral_torusKernel_mul {L s t : ℝ} (hL : 0 < L) (hs : 0 < s) (ht : 0 < t) {n : ℕ}
    (X Y : Fin n → Plane) :
    ∫ Q, torusKernel L s Q X * torusKernel L t Q Y ∂(cellPi L n) = torusKernel L (s + t) X Y := by
  unfold torusKernel cellPi
  simp_rw [← Finset.prod_mul_distrib, ← ENNReal.toReal_mul]
  rw [integral_fintype_prod_eq_prod fun i (q : Plane) =>
    (pheat L s (X i - q) * pheat L t (Y i - q)).toReal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_toReal (by fun_prop) (.of_forall fun q =>
    ENNReal.mul_lt_top (pheat_ne_top hL hs _).lt_top (pheat_ne_top hL ht _).lt_top)]
  simp_rw [pheat_sub_comm L s (X i)]
  rw [lintegral_pheat_mul_pheat hL hs ht]

theorem torusKernel_comp (L t : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n)) (X Y : Fin n → Plane) :
    torusKernel L t (X ∘ π) (Y ∘ π) = torusKernel L t X Y :=
  Equiv.prod_comp π fun i => (pheat L t (Y i - X i)).toReal

/-! ### The quadratic form -/

theorem ofReal_integral_integral {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {F : S → S → ℝ} (hF : Bdd (Function.uncurry F)) (h0 : ∀ x y, 0 ≤ F x y) :
    ENNReal.ofReal (∫ x, ∫ y, F x y ∂μ ∂μ) = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (F x y) ∂μ ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hF.integral μ).integrable μ)
    (.of_forall fun x => integral_nonneg fun y => h0 x y)]
  refine lintegral_congr fun x => ?_
  exact ofReal_integral_eq_lintegral_ofReal
    ((hF.comp (r := fun y => (x, y)) measurable_prodMk_left).integrable μ) (.of_forall fun y => h0 x y)

/-- The mean square of the increments in terms of the quadratic form. -/
theorem integral_increments {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ} {ξ : (Fin n → Plane) → ℝ}
    (hξ : Bdd ξ) : ∫ X, ∫ Y, torusKernel L h X Y * (ξ Y - ξ X) ^ 2 ∂(cellPi L n) ∂(cellPi L n) =
      2 * (∫ X, ξ X ^ 2 ∂(cellPi L n)) - 2 * formK (cellPi L n) (torusKernel L h) ξ := by
  have := isFiniteMeasure_cellPi hL n
  have hK := bdd_torusKernel hL hh n
  set μ := cellPi L n with hμ
  have hKX : ∀ X, Bdd fun Y => torusKernel L h X Y := fun X =>
    hK.comp (r := fun Y => (X, Y)) measurable_prodMk_left
  have h2 : Bdd (Function.uncurry fun X Y => torusKernel L h X Y * ξ Y ^ 2) :=
    hK.mul (hξ.sq.comp measurable_snd)
  have hT : Bdd (opK μ (torusKernel L h) ξ) := bdd_opK hK hξ
  have inner : ∀ X, ∫ Y, torusKernel L h X Y * (ξ Y - ξ X) ^ 2 ∂μ =
      ∫ Y, torusKernel L h X Y * ξ Y ^ 2 ∂μ - 2 * (ξ X * opK μ (torusKernel L h) ξ X) +
        ξ X ^ 2 := by
    intro X
    have e : ∀ Y, torusKernel L h X Y * (ξ Y - ξ X) ^ 2 =
        torusKernel L h X Y * ξ Y ^ 2 - 2 * ξ X * (torusKernel L h X Y * ξ Y) +
          ξ X ^ 2 * torusKernel L h X Y := fun Y => by ring
    simp_rw [e]
    rw [Bdd.integral_sub_add ((hKX X).mul hξ.sq) ((hKX X).mul hξ)
      ((Bdd.const (ξ X ^ 2)).mul (hKX X)), integral_const_mul, integral_torusKernel hL hh, mul_one,
      mul_assoc]
    rfl
  simp_rw [inner]
  rw [Bdd.integral_sub_add (h2.integral μ) (hξ.mul hT) hξ.sq, integral_integral_swap (h2.integrable _)]
  have outer : ∀ Y, ∫ X, torusKernel L h X Y * ξ Y ^ 2 ∂μ = ξ Y ^ 2 := by
    intro Y
    simp_rw [torusKernel_comm L h _ Y]
    rw [integral_mul_const, integral_torusKernel hL hh, one_mul]
  simp_rw [outer]
  unfold formK
  ring

theorem gradSq_nonneg {n : ℕ} (ξ : (Fin n → Plane) → ℝ) (X : Fin n → Plane) : 0 ≤ gradSq ξ X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bdd_gradSq {L : ℝ} (hL : 0 < L) {n : ℕ} {ξ : (Fin n → Plane) → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hp : IsPeriodic L ξ) : Bdd (gradSq ξ) := by
  have hc := hξ.continuous_fderiv one_ne_zero
  refine bdd_of_periodic hL ?_ fun X u => ?_
  · unfold gradSq
    fun_prop
  · unfold gradSq
    rw [fderiv_periodic hp]

/-- **The form at a small time.** -/
theorem norm_sub_energy_le_formK {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {n : ℕ}
    {ξ : (Fin n → Plane) → ℝ} (hξ : ContDiff ℝ 1 ξ) (hp : IsPeriodic L ξ) :
    (∫ X, ξ X ^ 2 ∂(cellPi L n)) - h * ∫ X, gradSq ξ X ∂(cellPi L n) ≤
      formK (cellPi L n) (torusKernel L h) ξ := by
  have := isFiniteMeasure_cellPi hL n
  have hK := bdd_torusKernel hL hh n
  have hb := bdd_of_periodic hL hξ.continuous hp
  have hg := bdd_gradSq hL hξ hp
  have hF : Bdd (Function.uncurry fun X Y : Fin n → Plane =>
      torusKernel L h X Y * (ξ Y - ξ X) ^ 2) :=
    hK.mul ((hb.comp measurable_snd).sub (hb.comp measurable_fst)).sq
  have h1 := ofReal_integral_integral (μ := cellPi L n) hF fun X Y =>
    mul_nonneg (torusKernel_nonneg _ _ _ _) (sq_nonneg _)
  have h2 : ∀ X Y : Fin n → Plane, ENNReal.ofReal (torusKernel L h X Y * (ξ Y - ξ X) ^ 2) =
      (∏ i, pheat L h (Y i - X i)) * ENNReal.ofReal ((ξ Y - ξ X) ^ 2) := fun X Y => by
    rw [ENNReal.ofReal_mul (torusKernel_nonneg _ _ _ _), ofReal_torusKernel hL hh]
  simp_rw [h2] at h1
  have h3 := lintegral_form_le hL hh hξ hp
  rw [← h1, ← ofReal_integral_eq_lintegral_ofReal (((Bdd.const (2 * h)).mul hg).integrable _)
    (.of_forall fun X => mul_nonneg (by positivity) (gradSq_nonneg ξ X)),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun X =>
      mul_nonneg (by positivity) (gradSq_nonneg ξ X)), integral_increments hL hh hb,
    integral_const_mul] at h3
  linarith

end BoseGas2D.Gas.IdealRegion
