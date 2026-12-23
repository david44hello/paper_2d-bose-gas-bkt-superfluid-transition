-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.CutPath
public import BoseGas2D.Gas.CutKernel

/-!
# Functions of the whole path, cut at a time of the grid

The integral over the paths of a function of the part before and of the part after a time of the grid is
an integral over the position at that time and over the two parts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ArmsCut

open Unfold Cut

variable {ι : Type*} [Fintype ι] {U : (ι → Plane) → ℝ} {h : ℝ}

theorem measurable_pathWeight_comp {γ : Type*} [MeasurableSpace γ] (hU : Measurable U) (h : ℝ) (j : ℕ)
    {f : γ → ι → Fin (j + 1) → Plane} {g : γ → ι → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => pathWeight U h (f c) (g c) := by
  unfold pathWeight
  refine Unfold.measurable_mul (Finset.measurable_fun_prod _ fun i _ => ?_) ?_
  · exact measurable_legKernel_heat h (by fun_prop) (by fun_prop)
  · refine (Real.measurable_exp.comp (Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ =>
      hU.comp ?_) _)).ennreal_ofReal
    fun_prop

theorem measurable_pathInt_comp {γ : Type*} [MeasurableSpace γ] (hU : Measurable U) (h : ℝ) (j : ℕ)
    {f g : γ → ι → Plane} (hf : Measurable f) (hg : Measurable g)
    {Φ : γ → (ι → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable fun p : γ × (ι → Fin (j + 1) → Plane) => Φ p.1 p.2) :
    Measurable fun c => pathInt U h j (f c) (g c) (Φ c) := by
  have h1 : Measurable fun p : γ × (ι → Fin j → Plane) => consPath (f p.1) p.2 :=
    (measurable_consPath j).comp ((hf.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.lintegral_prod_right' (f := fun p : γ × (ι → Fin j → Plane) =>
    pathWeight U h (consPath (f p.1) p.2) (g p.1) * Φ p.1 (consPath (f p.1) p.2))
    ((measurable_pathWeight_comp hU h j h1 (hg.comp measurable_fst)).mul
      (hΦ.comp (measurable_fst.prodMk h1)))

/-- A constant factor. -/
theorem pathInt_const_mul (hU : Measurable U) (h : ℝ) (j : ℕ) (X Y : ι → Plane) (a : ℝ≥0∞)
    {Φ : (ι → Fin (j + 1) → Plane) → ℝ≥0∞} (hΦ : Measurable Φ) :
    pathInt U h j X Y (fun w => a * Φ w) = a * pathInt U h j X Y Φ := by
  have hm : Measurable fun Q : ι → Fin j → Plane =>
      pathWeight U h (consPath X Q) Y * Φ (consPath X Q) :=
    ((measurable_pathWeight hU h j Y).comp (measurable_consPath_right X)).mul
      (hΦ.comp (measurable_consPath_right X))
  unfold pathInt
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr fun Q => mul_left_comm _ _ _

/-- An integral over a parameter. -/
theorem pathInt_lintegral {β : Type*} [MeasurableSpace β] {μ : Measure β} [SigmaFinite μ]
    (hU : Measurable U) (h : ℝ) (j : ℕ) (X Y : ι → Plane)
    {F : (ι → Fin (j + 1) → Plane) → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    pathInt U h j X Y (fun w => ∫⁻ b, F w b ∂μ) = ∫⁻ b, pathInt U h j X Y (fun w => F w b) ∂μ := by
  have hw : Measurable fun Q : ι → Fin j → Plane => pathWeight U h (consPath X Q) Y :=
    (measurable_pathWeight hU h j Y).comp (measurable_consPath_right X)
  have hF1 : ∀ w, Measurable fun b => F w b := fun w => hF.comp measurable_prodMk_left
  unfold pathInt
  simp_rw [← lintegral_const_mul _ (hF1 _)]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact (hw.comp measurable_fst).mul
    (hF.comp (((measurable_consPath_right X).comp measurable_fst).prodMk measurable_snd))

/-- Paths of one step. -/
theorem pathInt_zero (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (X Y : ι → Plane)
    (Φ : (ι → Fin (0 + 1) → Plane) → ℝ≥0∞) :
    pathInt U h 0 X Y Φ = ENNReal.ofReal (gridKernel U h 0 X Y) * Φ fun i _ => X i := by
  rw [← pathInt_const hU hU0 hh 0 X Y]
  unfold pathInt
  refine lintegral_congr fun Q => ?_
  congr 2
  funext i k
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  rfl

/-! ### The two parts of a path -/

/-- The part of the path up to the time `i`. -/
def headPath {i j : ℕ} (hi : i ≤ j) (w : ι → Fin (j + 1) → Plane) : ι → Fin (i + 1) → Plane :=
  fun p k => w p ⟨k, by omega⟩

/-- The part of the path from the time `i + 1` on. -/
def tailPath {i l j : ℕ} (hj : j = i + 1 + l) (w : ι → Fin (j + 1) → Plane) :
    ι → Fin (l + 1) → Plane := fun p k => w p ⟨i + 1 + k, by omega⟩

omit [Fintype ι] in
theorem measurable_headPath {i j : ℕ} (hi : i ≤ j) : Measurable (headPath (ι := ι) hi) := by
  unfold headPath
  fun_prop

omit [Fintype ι] in
theorem measurable_tailPath {i l j : ℕ} (hj : j = i + 1 + l) :
    Measurable (tailPath (ι := ι) hj) := by
  unfold tailPath
  fun_prop

omit [Fintype ι] in
theorem headPath_consPath {i j : ℕ} (hi : i ≤ j) (X : ι → Plane) (w : ι → Fin (j + 1) → Plane) :
    headPath (Nat.succ_le_succ hi) (consPath X w) = consPath X (headPath hi w) := by
  funext p k
  refine Fin.cases ?_ (fun k => ?_) k
  · rfl
  · rfl

omit [Fintype ι] in
theorem headPath_consPath_zero {j : ℕ} (X : ι → Plane) (w : ι → Fin (j + 1) → Plane) :
    headPath (Nat.zero_le (j + 1)) (consPath X w) = fun p _ => X p := by
  funext p k
  obtain rfl : k = 0 := Fin.fin_one_eq_zero k
  rfl

omit [Fintype ι] in
theorem tailPath_consPath_zero {l : ℕ} (hl : l + 1 = 0 + 1 + l) (X : ι → Plane)
    (w : ι → Fin (l + 1) → Plane) : tailPath hl (consPath X w) = w := by
  funext p k
  have hk : (⟨0 + 1 + (k : ℕ), by omega⟩ : Fin (l + 1 + 1)) = k.succ :=
    Fin.ext (by simp [add_comm])
  rw [tailPath, hk, consPath, Fin.cons_succ]

omit [Fintype ι] in
theorem tailPath_consPath {i l j : ℕ} (hj : j = i + 1 + l) (hj' : j + 1 = i + 1 + 1 + l)
    (X : ι → Plane) (w : ι → Fin (j + 1) → Plane) :
    tailPath hj' (consPath X w) = tailPath hj w := by
  funext p k
  have hk : (⟨i + 1 + 1 + (k : ℕ), by omega⟩ : Fin (j + 1 + 1)) =
      Fin.succ ⟨i + 1 + k, by omega⟩ := Fin.ext (by simp; omega)
  rw [tailPath, hk, consPath, Fin.cons_succ]
  rfl

/-! ### Measurability of the integrals over the two parts -/

section Parts

variable {i l : ℕ}

theorem measurable_inner (hU : Measurable U) (h : ℝ) (Y : ι → Plane)
    {Φ : (ι → Fin (i + 1) → Plane) → (ι → Fin (l + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun p : (ι → Plane) × (ι → Fin (i + 1) → Plane) =>
      pathInt U h l p.1 Y fun Q => Φ p.2 Q := by
  have h1 : Measurable fun x : ((ι → Plane) × (ι → Fin (i + 1) → Plane)) ×
      (ι → Fin (l + 1) → Plane) => Φ x.1.2 x.2 :=
    hΦ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pathInt_comp hU h l measurable_fst measurable_const h1

theorem measurable_outer (hU : Measurable U) (h : ℝ) (Y : ι → Plane)
    {Φ : (ι → Fin (i + 1) → Plane) → (ι → Fin (l + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun p : (ι → Plane) × (ι → Plane) =>
      pathInt U h i p.1 p.2 fun P => pathInt U h l p.2 Y fun Q => Φ P Q := by
  have h1 : Measurable fun x : ((ι → Plane) × (ι → Plane)) × (ι → Fin (i + 1) → Plane) =>
      pathInt U h l x.1.2 Y fun Q => Φ x.2 Q :=
    ((measurable_inner hU h Y hΦ).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) :)
  exact measurable_pathInt_comp hU h i measurable_fst measurable_snd h1

/-- The integral over a parameter with a weight. -/
theorem pathInt_lintegral_mul (hU : Measurable U) (h : ℝ) (X Y : ι → Plane)
    {K : (ι → Plane) → ℝ≥0∞} (hK : Measurable K)
    {F : (ι → Fin (i + 1) → Plane) → (ι → Plane) → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    pathInt U h i X Y (fun P => ∫⁻ b, K b * F P b) =
      ∫⁻ b, K b * pathInt U h i X Y fun P => F P b := by
  have hKF : Measurable (Function.uncurry fun P b => K b * F P b) :=
    (hK.comp measurable_snd).mul hF
  rw [pathInt_lintegral hU h i X Y hKF]
  exact lintegral_congr fun b =>
    pathInt_const_mul hU h i X Y (K b) (hF.comp measurable_prodMk_right)

/-! ### The cuts -/

theorem pathInt_split_zero (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (Y : ι → Plane)
    (hl : l + 1 = 0 + 1 + l) (X : ι → Plane)
    {Φ : (ι → Fin (0 + 1) → Plane) → (ι → Fin (l + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ)) :
    pathInt U h (l + 1) X Y (fun w => Φ (headPath (Nat.zero_le (l + 1)) w) (tailPath hl w)) =
      ∫⁻ y, pathInt U h 0 X y fun P => pathInt U h l y Y fun Q => Φ P Q := by
  have hΦ1 : Measurable fun w : ι → Fin (l + 1 + 1) → Plane =>
      Φ (headPath (Nat.zero_le (l + 1)) w) (tailPath hl w) :=
    hΦ.comp ((measurable_headPath (Nat.zero_le (l + 1))).prodMk (measurable_tailPath hl))
  rw [pathInt_succ hU hh l X Y hΦ1]
  refine lintegral_congr fun Q => ?_
  rw [pathInt_zero hU hU0 hh]
  simp_rw [headPath_consPath_zero, tailPath_consPath_zero]

theorem pathInt_split_succ (hU : Measurable U) (hh : 0 < h) (Y : ι → Plane) {j : ℕ}
    (hi : i ≤ j) (hj : j = i + 1 + l) (hj' : j + 1 = i + 1 + 1 + l) (X : ι → Plane)
    {Φ : (ι → Fin (i + 1 + 1) → Plane) → (ι → Fin (l + 1) → Plane) → ℝ≥0∞}
    (hΦ : Measurable (Function.uncurry Φ))
    (ih : ∀ Q, pathInt U h j Q Y (fun w => Φ (consPath X (headPath hi w)) (tailPath hj w)) =
      ∫⁻ y, pathInt U h i Q y fun P => pathInt U h l y Y fun R => Φ (consPath X P) R) :
    pathInt U h (j + 1) X Y (fun w => Φ (headPath (Nat.succ_le_succ hi) w) (tailPath hj' w)) =
      ∫⁻ y, pathInt U h (i + 1) X y fun P => pathInt U h l y Y fun Q => Φ P Q := by
  have hΦ1 : Measurable fun w : ι → Fin (j + 1 + 1) → Plane =>
      Φ (headPath (Nat.succ_le_succ hi) w) (tailPath hj' w) :=
    hΦ.comp ((measurable_headPath (Nat.succ_le_succ hi)).prodMk (measurable_tailPath hj'))
  have hΦX : Measurable (Function.uncurry fun (P : ι → Fin (i + 1) → Plane)
      (Q : ι → Fin (l + 1) → Plane) => Φ (consPath X P) Q) :=
    hΦ.comp (((measurable_consPath_right X).comp measurable_fst).prodMk measurable_snd)
  have hm0 : Measurable fun Q => ENNReal.ofReal (gridKernel U h 0 X Q) :=
    ((measurable_gridKernel hU h 0).comp measurable_prodMk_left).ennreal_ofReal
  have hin := measurable_outer hU h Y hΦX
  rw [pathInt_succ hU hh j X Y hΦ1]
  simp_rw [headPath_consPath hi, tailPath_consPath hj, ih]
  have h1 : ∀ Q, ENNReal.ofReal (gridKernel U h 0 X Q) *
        ∫⁻ y, pathInt U h i Q y (fun P => pathInt U h l y Y fun R => Φ (consPath X P) R) =
      ∫⁻ y, ENNReal.ofReal (gridKernel U h 0 X Q) *
        pathInt U h i Q y fun P => pathInt U h l y Y fun R => Φ (consPath X P) R := fun Q =>
    (lintegral_const_mul _ (hin.comp (measurable_prodMk_left (x := Q)) :)).symm
  rw [lintegral_congr h1, lintegral_lintegral_swap]
  · refine lintegral_congr fun y => ?_
    have h2 : Measurable fun P => pathInt U h l y Y fun Q => Φ P Q :=
      ((measurable_inner hU h Y hΦ).comp (measurable_prodMk_left (x := y)) :)
    exact (pathInt_succ hU hh i X y h2).symm
  · exact ((hm0.comp measurable_fst).mul hin).aemeasurable

/-- **The cut at one time.** A function of the path before and of the path after the time `i + 1`. -/
theorem pathInt_split (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) (l : ℕ) (Y : ι → Plane)
    (i : ℕ) : ∀ (j : ℕ) (hi : i ≤ j) (hj : j = i + 1 + l) (X : ι → Plane)
      (Φ : (ι → Fin (i + 1) → Plane) → (ι → Fin (l + 1) → Plane) → ℝ≥0∞),
      Measurable (Function.uncurry Φ) →
      pathInt U h j X Y (fun w => Φ (headPath hi w) (tailPath hj w)) =
        ∫⁻ y, pathInt U h i X y fun P => pathInt U h l y Y fun Q => Φ P Q := by
  induction i with
  | zero =>
    intro j hi hj X Φ hΦ
    obtain rfl : j = l + 1 := by omega
    exact pathInt_split_zero hU hU0 hh Y hj X hΦ
  | succ i ih =>
    intro j hi hj X Φ hΦ
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨i + 1 + l, by omega⟩
    have hj' : j = i + 1 + l := by omega
    refine pathInt_split_succ hU hh Y (Nat.le_of_succ_le_succ hi) hj' hj X hΦ fun Q => ?_
    exact ih j _ hj' Q (fun P R => Φ (consPath X P) R)
      (hΦ.comp (((measurable_consPath_right X).comp measurable_fst).prodMk measurable_snd))

/-- The second cut: a function of the second part and of the position after it. -/
theorem pathInt_split_last (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) {j : ℕ}
    (hi : i ≤ j) (hj : j = i + 1 + l) (y Z : ι → Plane)
    {Φ : (ι → Fin (i + 1) → Plane) → (ι → Plane) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    pathInt U h j y Z (fun R => Φ (headPath hi R) fun p => tailPath hj R p 0) =
      ∫⁻ b, ENNReal.ofReal (gridKernel U h l b Z) * pathInt U h i y b fun Q => Φ Q b := by
  have h0 : Measurable fun (S : ι → Fin (l + 1) → Plane) (p : ι) => S p 0 := by fun_prop
  have hm : Measurable (Function.uncurry fun (Q : ι → Fin (i + 1) → Plane)
      (S : ι → Fin (l + 1) → Plane) => Φ Q fun p => S p 0) :=
    hΦ.comp (measurable_fst.prodMk (h0.comp measurable_snd))
  refine (pathInt_split hU hU0 hh l Z i j hi hj y _ hm).trans (lintegral_congr fun b => ?_)
  have hΦb : Measurable fun Q => Φ Q b := hΦ.comp measurable_prodMk_right
  rw [← pathInt_const_mul hU h i y b _ hΦb]
  congr 1
  funext Q
  exact pathInt_start hU hU0 hh l b Z fun z => Φ Q z

section Three

variable {Φ : (ι → Fin (i + 1) → Plane) → (ι → Fin (i + 1) → Plane) → (ι → Plane) → ℝ≥0∞}

theorem measurable_second (hU : Measurable U) (h : ℝ)
    (hΦ : Measurable fun x : (ι → Fin (i + 1) → Plane) × (ι → Fin (i + 1) → Plane) ×
      (ι → Plane) => Φ x.1 x.2.1 x.2.2) :
    Measurable fun x : ((ι → Plane) × (ι → Fin (i + 1) → Plane)) × (ι → Plane) =>
      pathInt U h i x.1.1 x.2 fun Q => Φ x.1.2 Q x.2 := by
  have h1 : Measurable fun x : (((ι → Plane) × (ι → Fin (i + 1) → Plane)) × (ι → Plane)) ×
      (ι → Fin (i + 1) → Plane) => Φ x.1.1.2 x.2 x.1.2 :=
    hΦ.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  exact measurable_pathInt_comp hU h i (measurable_fst.comp measurable_fst) measurable_snd h1

/-- The integral over both parts, for the start `x.1.1`, the end `x.1.2` and the middle point `x.2`. -/
theorem measurable_first (hU : Measurable U) (h : ℝ)
    (hΦ : Measurable fun x : (ι → Fin (i + 1) → Plane) × (ι → Fin (i + 1) → Plane) ×
      (ι → Plane) => Φ x.1 x.2.1 x.2.2) :
    Measurable fun x : ((ι → Plane) × (ι → Plane)) × (ι → Plane) =>
      pathInt U h i x.1.1 x.2 fun P => pathInt U h i x.2 x.1.2 fun Q => Φ P Q x.1.2 := by
  have h1 : Measurable fun x : (((ι → Plane) × (ι → Plane)) × (ι → Plane)) ×
      (ι → Fin (i + 1) → Plane) => pathInt U h i x.1.2 x.1.1.2 fun Q => Φ x.2 Q x.1.1.2 :=
    ((measurable_second hU h hΦ).comp (((measurable_snd.comp measurable_fst).prodMk
      measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))) :)
  exact measurable_pathInt_comp hU h i (measurable_fst.comp measurable_fst) measurable_snd h1

/-- **The cut at two times.** A function of the first part, of the second part, and of the position after
it. -/
theorem pathInt_split_two (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) (hh : 0 < h) {l' j : ℕ}
    (hi : i ≤ j) (hj : j = i + 1 + l') (hi' : i ≤ l') (hj' : l' = i + 1 + l) (X Z : ι → Plane)
    (hΦ : Measurable fun x : (ι → Fin (i + 1) → Plane) × (ι → Fin (i + 1) → Plane) ×
      (ι → Plane) => Φ x.1 x.2.1 x.2.2) :
    pathInt U h j X Z (fun w => Φ (headPath hi w) (headPath hi' (tailPath hj w))
        fun p => tailPath hj' (tailPath hj w) p 0) =
      ∫⁻ b, ENNReal.ofReal (gridKernel U h l b Z) *
        ∫⁻ y, pathInt U h i X y fun P => pathInt U h i y b fun Q => Φ P Q b := by
  have hK : Measurable fun b => ENNReal.ofReal (gridKernel U h l b Z) :=
    ((measurable_gridKernel hU h _).comp measurable_prodMk_right).ennreal_ofReal
  have h0 : Measurable fun (S : ι → Fin (l + 1) → Plane) (p : ι) => S p 0 := by fun_prop
  have hm : Measurable (Function.uncurry fun (P : ι → Fin (i + 1) → Plane)
      (R : ι → Fin (l' + 1) → Plane) => Φ P (headPath hi' R) fun p => tailPath hj' R p 0) :=
    hΦ.comp (measurable_fst.prodMk (((measurable_headPath hi').comp measurable_snd).prodMk
      (h0.comp ((measurable_tailPath hj').comp measurable_snd))))
  have hsec := measurable_second hU h hΦ
  have hout : Measurable fun x : (ι → Plane) × (ι → Plane) =>
      pathInt U h i X x.1 fun P => pathInt U h i x.1 x.2 fun Q => Φ P Q x.2 :=
    ((measurable_first hU h hΦ).comp
      (((measurable_const (a := X)).prodMk measurable_snd).prodMk measurable_fst) :)
  refine (pathInt_split hU hU0 hh l' Z i j hi hj X _ hm).trans ?_
  have h1 : ∀ y, (pathInt U h i X y fun P => pathInt U h l' y Z fun R =>
        Φ P (headPath hi' R) fun p => tailPath hj' R p 0) =
      ∫⁻ b, ENNReal.ofReal (gridKernel U h l b Z) *
        pathInt U h i X y fun P => pathInt U h i y b fun Q => Φ P Q b := by
    intro y
    have h2 : ∀ P, (pathInt U h l' y Z fun R => Φ P (headPath hi' R) fun p => tailPath hj' R p 0) =
        ∫⁻ b, ENNReal.ofReal (gridKernel U h l b Z) * pathInt U h i y b fun Q => Φ P Q b := fun P =>
      pathInt_split_last hU hU0 hh hi' hj' y Z (Φ := Φ P) (hΦ.comp measurable_prodMk_left)
    have hF : Measurable (Function.uncurry fun (P : ι → Fin (i + 1) → Plane) (b : ι → Plane) =>
        pathInt U h i y b fun Q => Φ P Q b) :=
      (hsec.comp (((measurable_const (a := y)).prodMk measurable_fst).prodMk measurable_snd) :)
    rw [funext h2]
    exact pathInt_lintegral_mul hU h X y hK hF
  rw [lintegral_congr h1, lintegral_lintegral_swap]
  · exact lintegral_congr fun b =>
      lintegral_const_mul _ (hout.comp (measurable_prodMk_right (y := b)) :)
  · exact ((hK.comp measurable_snd).mul hout).aemeasurable

end Three

end Parts

end BoseGas2D.Gas.ArmsCut
