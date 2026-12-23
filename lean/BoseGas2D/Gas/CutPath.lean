-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldGrid

/-!
# Integrals over paths, cut at a time of the grid

The integral over all paths on the time grid with given end points, of a function of the path after
a certain time, is an integral over the position at that time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Cut

open Unfold

variable {ι : Type*} [Fintype ι]

/-- The path that begins at `X` and continues with `Q`. -/
def consPath {j : ℕ} (X : ι → Plane) (Q : ι → Fin j → Plane) : ι → Fin (j + 1) → Plane :=
  fun i => Fin.cons (X i) (Q i)

/-- The weight of the path `w` that ends at `Y`. -/
def pathWeight (U : (ι → Plane) → ℝ) (h : ℝ) {j : ℕ} (w : ι → Fin (j + 1) → Plane)
    (Y : ι → Plane) : ℝ≥0∞ :=
  (∏ i, legKernel (heat h) (w i) fun _ => Y i) *
    ENNReal.ofReal (Real.exp (-h * ∑ k, U fun i => w i k))

/-- The integral of `Φ` over all paths from `X` to `Y`. -/
def pathInt (U : (ι → Plane) → ℝ) (h : ℝ) (j : ℕ) (X Y : ι → Plane)
    (Φ : (ι → Fin (j + 1) → Plane) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Q : ι → Fin j → Plane, pathWeight U h (consPath X Q) Y * Φ (consPath X Q)

variable {U : (ι → Plane) → ℝ} {h : ℝ}

theorem measurable_consPath (j : ℕ) :
    Measurable fun p : (ι → Plane) × (ι → Fin j → Plane) => consPath p.1 p.2 :=
  measurable_pi_iff.2 fun i => measurable_cons (n := j)
    ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_consPath_right {j : ℕ} (X : ι → Plane) :
    Measurable fun Q : ι → Fin j → Plane => consPath X Q :=
  (measurable_consPath j).comp measurable_prodMk_left

theorem measurable_pathWeight (hU : Measurable U) (h : ℝ) (j : ℕ) (Y : ι → Plane) :
    Measurable fun w : ι → Fin (j + 1) → Plane => pathWeight U h w Y :=
  measurable_gridWeight hU h j Y

theorem pathWeight_cons (hh : 0 < h) {j : ℕ} (X : ι → Plane)
    (w : ι → Fin (j + 1) → Plane) (Y : ι → Plane) :
    pathWeight U h (consPath X w) Y =
      ENNReal.ofReal (gridKernel U h 0 X fun i => w i 0) * pathWeight U h w Y := by
  unfold pathWeight consPath
  simp_rw [fun i => legKernel_cons (heat h) (X i) (w i) (fun _ => Y i) (fun _ => Y i) rfl]
  rw [Finset.prod_mul_distrib, gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ofReal_freeKernel hh, Fin.sum_univ_succ, mul_add, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Without a function the integral is the kernel. -/
theorem pathInt_const (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) (a : ℝ≥0∞) :
    pathInt U h j X Y (fun _ => a) = ENNReal.ofReal (gridKernel U h j X Y) * a := by
  have hm : Measurable fun Q : ι → Fin j → Plane => pathWeight U h (consPath X Q) Y :=
    (measurable_pathWeight hU h j Y).comp (measurable_consPath_right X)
  unfold pathInt
  rw [lintegral_mul_const _ hm, ofReal_gridKernel hU hU0 hh Y j X]
  rfl

/-- A function of the first position. -/
theorem pathInt_start (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) (f : (ι → Plane) → ℝ≥0∞) :
    pathInt U h j X Y (fun w => f fun i => w i 0) =
      ENNReal.ofReal (gridKernel U h j X Y) * f X :=
  pathInt_const hU hU0 hh j X Y (f X)

/-- The first step. -/
theorem pathInt_succ (hU : Measurable U) (hh : 0 < h) (j : ℕ) (X Y : ι → Plane)
    {Φ : (ι → Fin (j + 1 + 1) → Plane) → ℝ≥0∞} (hΦ : Measurable Φ) :
    pathInt U h (j + 1) X Y Φ = ∫⁻ Q, ENNReal.ofReal (gridKernel U h 0 X Q) *
      pathInt U h j Q Y fun w => Φ (consPath X w) := by
  have hm : Measurable fun Q : ι → Fin (j + 1) → Plane =>
      pathWeight U h (consPath X Q) Y * Φ (consPath X Q) :=
    ((measurable_pathWeight hU h (j + 1) Y).comp (measurable_consPath_right X)).mul
      (hΦ.comp (measurable_consPath_right X))
  unfold pathInt
  rw [lintegral_family_cons hm]
  refine lintegral_congr fun Q₁ => ?_
  have hm' : Measurable fun Q : ι → Fin j → Plane =>
      pathWeight U h (consPath Q₁ Q) Y * Φ (consPath X (consPath Q₁ Q)) :=
    ((measurable_pathWeight hU h j Y).comp (measurable_consPath_right Q₁)).mul
      ((hΦ.comp (measurable_consPath_right X)).comp (measurable_consPath_right Q₁))
  rw [← lintegral_const_mul _ hm']
  refine lintegral_congr fun Q => ?_
  change pathWeight U h (consPath X (consPath Q₁ Q)) Y * Φ (consPath X (consPath Q₁ Q)) = _
  rw [pathWeight_cons hh, mul_assoc]
  rfl

theorem measurable_pathInt (hU : Measurable U) (h : ℝ) (j : ℕ) (Y : ι → Plane)
    {Φ : (ι → Fin (j + 1) → Plane) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun X => pathInt U h j X Y Φ :=
  Measurable.lintegral_prod_right' (f := fun p : (ι → Plane) × (ι → Fin j → Plane) =>
    pathWeight U h (consPath p.1 p.2) Y * Φ (consPath p.1 p.2))
    (((measurable_pathWeight hU h j Y).comp (measurable_consPath j)).mul
      (hΦ.comp (measurable_consPath j)))

/-- **The cut at one time.** A function of the path from the time `i + 1` on. -/
theorem pathInt_tail (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (l : ℕ) (Y : ι → Plane)
    {Φ : (ι → Fin (l + 1) → Plane) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∀ (i j : ℕ) (hj : j = i + 1 + l) (X : ι → Plane),
      pathInt U h j X Y (fun w => Φ fun p k => w p ⟨i + 1 + k, by omega⟩) =
        ∫⁻ y, ENNReal.ofReal (gridKernel U h i X y) * pathInt U h l y Y Φ
  | 0, j, hj, X => by
    obtain rfl : j = l + 1 := by omega
    have hΦ1 : Measurable fun w : ι → Fin (l + 1 + 1) → Plane =>
        Φ fun p k => w p ⟨0 + 1 + k, by omega⟩ := hΦ.comp (by fun_prop)
    rw [pathInt_succ hU hh l X Y hΦ1]
    refine lintegral_congr fun Q => ?_
    congr 2
    funext w
    congr 1
    funext p k
    have hk : (⟨0 + 1 + (k : ℕ), by omega⟩ : Fin (l + 1 + 1)) = k.succ :=
      Fin.ext (by simp [add_comm])
    rw [hk, consPath, Fin.cons_succ]
  | i + 1, j, hj, X => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨i + 1 + l, by omega⟩
    have hj' : j = i + 1 + l := by omega
    have hm : Measurable (Function.uncurry fun X Y : ι → Plane =>
      ENNReal.ofReal (gridKernel U h i X Y)) := (measurable_gridKernel hU h i).ennreal_ofReal
    have hm0 : Measurable fun Q => ENNReal.ofReal (gridKernel U h 0 X Q) :=
      ((measurable_gridKernel hU h 0).comp measurable_prodMk_left).ennreal_ofReal
    have hP := measurable_pathInt hU h l Y hΦ
    have h1 : ∀ Q, Measurable fun y =>
        ENNReal.ofReal (gridKernel U h i Q y) * pathInt U h l y Y Φ := fun Q =>
      (hm.comp measurable_prodMk_left).mul hP
    have h2 : ∀ y, Measurable fun Q =>
        ENNReal.ofReal (gridKernel U h 0 X Q) * ENNReal.ofReal (gridKernel U h i Q y) := fun y =>
      hm0.mul (hm.comp measurable_prodMk_right)
    have hΦ1 : Measurable fun w : ι → Fin (j + 1 + 1) → Plane =>
        Φ fun p k => w p ⟨i + 1 + 1 + k, by omega⟩ := hΦ.comp (by fun_prop)
    rw [pathInt_succ hU hh j X Y hΦ1]
    calc _ = ∫⁻ Q, ENNReal.ofReal (gridKernel U h 0 X Q) *
          ∫⁻ y, ENNReal.ofReal (gridKernel U h i Q y) * pathInt U h l y Y Φ := by
          refine lintegral_congr fun Q => ?_
          rw [← pathInt_tail hU hU0 hh l Y hΦ i j hj' Q]
          congr 2
          funext w
          congr 1
          funext p k
          have hk : (⟨i + 1 + 1 + (k : ℕ), by omega⟩ : Fin (j + 1 + 1)) =
              Fin.succ ⟨i + 1 + k, by omega⟩ := Fin.ext (by simp; omega)
          rw [hk, consPath, Fin.cons_succ]
      _ = _ := by
          simp_rw [← lintegral_const_mul _ (h1 _)]
          rw [lintegral_lintegral_swap]
          · refine lintegral_congr fun y => ?_
            simp_rw [← mul_assoc]
            rw [lintegral_mul_const _ (h2 y), ofReal_gridKernel_succ hU hU0 hh,
              ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            congr 1
            refine lintegral_congr fun Q => ?_
            rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
          · exact ((hm0.comp measurable_fst).mul (hm.mul (hP.comp measurable_snd))).aemeasurable

/-- **The cut at two times.** A function of the positions at the times `0`, `r` and `2 r`. -/
theorem pathInt_cut (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (j r : ℕ) (hr : 1 ≤ r)
    (hrj : 2 * r ≤ j) (X Y : ι → Plane) {F : (ι → Plane) → (ι → Plane) → (ι → Plane) → ℝ≥0∞}
    (hF : Measurable fun p : (ι → Plane) × (ι → Plane) × (ι → Plane) => F p.1 p.2.1 p.2.2) :
    pathInt U h j X Y (fun w => F (fun i => w i 0) (fun i => w i ⟨r, by omega⟩)
        fun i => w i ⟨2 * r, by omega⟩) =
      ∫⁻ y, ENNReal.ofReal (gridKernel U h (r - 1) X y) *
        ∫⁻ b, ENNReal.ofReal (gridKernel U h (r - 1) y b) *
          (ENNReal.ofReal (gridKernel U h (j - 2 * r) b Y) * F X y b) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hF1 : ∀ X y, Measurable fun b => F X y b := fun X y =>
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hF2 : ∀ X, Measurable fun p : (ι → Plane) × (ι → Plane) => F X p.1 p.2 := fun X =>
    hF.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  -- the first position is `X`
  have h1 : pathInt U h j X Y (fun w => F (fun i => w i 0) (fun p => w p ⟨i + 1, by omega⟩)
        fun p => w p ⟨2 * (i + 1), by omega⟩) =
      pathInt U h j X Y fun w => (fun w' : ι → Fin (j - (i + 1) + 1) → Plane =>
        F X (fun p => w' p 0) fun p => w' p ⟨i + 1, by omega⟩)
          fun p k => w p ⟨i + 1 + k, by omega⟩ := by
    unfold pathInt
    refine lintegral_congr fun Q => ?_
    congr 1
    have h2 : (⟨2 * (i + 1), by omega⟩ : Fin (j + 1)) = ⟨i + 1 + (i + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [h2]
    rfl
  have hm1 : Measurable fun w' : ι → Fin (j - (i + 1) + 1) → Plane =>
      F X (fun p => w' p 0) fun p => w' p ⟨i + 1, by omega⟩ := by
    have h3 : Measurable fun w' : ι → Fin (j - (i + 1) + 1) → Plane =>
        ((fun p => w' p 0, fun p => w' p ⟨i + 1, by omega⟩) : (ι → Plane) × (ι → Plane)) := by
      fun_prop
    exact (hF2 X).comp h3
  rw [h1, pathInt_tail hU hU0 hh (j - (i + 1)) Y hm1 i j (by omega) X]
  refine lintegral_congr fun y => ?_
  congr 1
  have h4 : pathInt U h (j - (i + 1)) y Y (fun w' => F X (fun p => w' p 0)
        fun p => w' p ⟨i + 1, by omega⟩) =
      pathInt U h (j - (i + 1)) y Y fun w' =>
        (fun w'' : ι → Fin (j - 2 * (i + 1) + 1) → Plane => F X y fun p => w'' p 0)
          fun p k => w' p ⟨i + 1 + k, by omega⟩ := by
    unfold pathInt
    refine lintegral_congr fun Q => ?_
    congr 1
  have hm2 : Measurable fun w'' : ι → Fin (j - 2 * (i + 1) + 1) → Plane =>
      F X y fun p => w'' p 0 := (hF1 X y).comp (by fun_prop)
  rw [h4, pathInt_tail hU hU0 hh (j - 2 * (i + 1)) Y hm2 i (j - (i + 1)) (by omega) y]
  refine lintegral_congr fun b => ?_
  rw [pathInt_start hU hU0 hh _ b Y fun z => F X y z]

/-- The integral over a gas of legs with given links as an integral over paths. -/
theorem lintegral_legs_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (m j n : ℕ)
    (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) {Φ : (Fin n → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ w : Fin n → Fin (j + 1) → Plane, (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) * Φ w
          ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
        pathInt (energy v L m) h j X (fun i => X (π i) + period L (u i)) Φ := by
  rw [restrict_cell_pi, lintegral_family_planeLegs L
    (measurable_mul (measurable_gasWeight hv L h m j n π u) hΦ)]
  refine lintegral_congr fun X => lintegral_congr fun Q => ?_
  rw [pairSum_legEnergy, pathWeight, neg_mul]
  simp_rw [liftKernel_eq, Fin.cons_zero]
  rfl

end BoseGas2D.Gas.Cut
