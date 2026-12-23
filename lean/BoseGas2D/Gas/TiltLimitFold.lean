-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SlabPaths
public import BoseGas2D.Gas.TiltLimitIter

/-!
# Closed paths on the torus as traces of kernels of the plane

The weight of the legs on the torus with a general step is written as a product over the times. When
the step of the torus is the sum of a kernel of the plane over all shifts, the integral over the closed
paths is the trace of the products of the kernel of the plane, summed over all shifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.TiltLimit

open Unfold Slab

variable {n : ℕ} {L : ℝ}

/-! ### Paths in a general space -/

section Paths

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ] {B : S → S → ℝ≥0∞}

/-- The weight of a path that ends at `y`. -/
def pathW (B : S → S → ℝ≥0∞) (y : S) {j : ℕ} (w : Fin (j + 1) → S) : ℝ≥0∞ :=
  (∏ k : Fin j, B (w k.castSucc) (w k.succ)) * B (w (Fin.last j)) y

theorem measurable_pathW (hB : Measurable (Function.uncurry B)) (j : ℕ) :
    Measurable fun p : (Fin (j + 1) → S) × S => pathW B p.2 p.1 := by
  unfold pathW
  refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => ?_) ?_
  · exact measurable_ins hB (by fun_prop) (by fun_prop)
  · exact measurable_ins hB (by fun_prop) (by fun_prop)

omit [MeasurableSpace S] in
theorem pathW_cons (B : S → S → ℝ≥0∞) (y x : S) {j : ℕ} (w : Fin (j + 1) → S) :
    pathW B y (Fin.cons x w : Fin (j + 1 + 1) → S) = B x (w 0) * pathW B y w := by
  unfold pathW
  rw [Fin.prod_univ_succ, ← Fin.succ_last]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, mul_assoc]

theorem lintegral_pathW (hB : Measurable (Function.uncurry B)) (y : S) :
    ∀ (j : ℕ) (x : S), ∫⁻ w : Fin j → S, pathW B y (Fin.cons x w : Fin (j + 1) → S)
      ∂(Measure.pi fun _ => μ) = iterK μ B j x y
  | 0, x => by
    rw [lintegral_pi_isEmpty _ _ Fin.elim0]
    simp [pathW, iterK]
  | j + 1, x => by
    have hm : Measurable fun w : Fin (j + 1) → S => pathW B y w :=
      (measurable_pathW hB j).comp (measurable_id.prodMk measurable_const)
    have hx : Measurable fun z => B x z := hB.comp (measurable_const.prodMk measurable_id)
    have hm1 : Measurable fun w : Fin (j + 1) → S => B x (w 0) * pathW B y w :=
      (hx.comp (measurable_pi_apply 0)).mul hm
    simp_rw [pathW_cons]
    rw [lintegral_pi_cons _ hm1]
    change _ = ∫⁻ z, B x z * iterK μ B j z y ∂μ
    refine lintegral_congr fun z => ?_
    have hm2 : Measurable fun w : Fin j → S => pathW B y (Fin.cons z w : Fin (j + 1) → S) :=
      hm.comp (measurable_cons measurable_const measurable_id)
    simp only [Fin.cons_zero]
    rw [lintegral_const_mul _ hm2, lintegral_pathW hB y j z]

/-- Closed paths, with a map `g` between the first and the last point. -/
theorem lintegral_pathW_closed (hB : Measurable (Function.uncurry B)) {g : S → S}
    (hg : Measurable g) (j : ℕ) :
    ∫⁻ w : Fin (j + 1) → S, pathW B (g (w 0)) w ∂(Measure.pi fun _ => μ) =
      ∫⁻ x, iterK μ B j x (g x) ∂μ := by
  have hm : Measurable fun w : Fin (j + 1) → S => pathW B (g (w 0)) w :=
    (measurable_pathW hB j).comp (measurable_id.prodMk (hg.comp (measurable_pi_apply 0)))
  rw [lintegral_pi_cons _ hm]
  refine lintegral_congr fun x => ?_
  simp only [Fin.cons_zero]
  exact lintegral_pathW hB (g x) j x

end Paths

/-! ### Folding -/

/-- The step of the torus that belongs to a step of the plane. -/
def foldK (L : ℝ) (A : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ∑' u : Fin n → Fin 2 → ℤ, A X (act L 1 u Y)

theorem act_act (L : ℝ) (u v : Fin n → Fin 2 → ℤ) (X : Fin n → Plane) :
    act L 1 u (act L 1 v X) = act L 1 (v + u) X := by
  funext i
  simp only [act, Equiv.Perm.one_apply, Pi.add_apply, period_add, add_assoc]

theorem iterK_act {A : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A))
    (hi : ∀ u X Y, A (act L 1 u X) (act L 1 u Y) = A X Y) (u : Fin n → Fin 2 → ℤ) :
    ∀ (j : ℕ) (X Y : Fin n → Plane),
      iterK volume A j (act L 1 u X) (act L 1 u Y) = iterK volume A j X Y
  | 0, X, Y => hi u X Y
  | j + 1, X, Y => by
    change ∫⁻ Z, A (act L 1 u X) Z * iterK volume A j Z (act L 1 u Y) = ∫⁻ Z, A X Z * iterK volume A j Z Y
    have hm : Measurable fun Z => A (act L 1 u X) Z * iterK volume A j Z (act L 1 u Y) :=
      (hA.comp (measurable_const.prodMk measurable_id)).mul
        ((measurable_iterK hA j).comp (measurable_id.prodMk measurable_const))
    rw [← lintegral_act L 1 u hm]
    simp_rw [hi, iterK_act hA hi u j]

theorem measurable_foldK {A : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A)) : Measurable (Function.uncurry (foldK L A)) := by
  unfold foldK Function.uncurry
  exact Measurable.ennreal_tsum fun u =>
    hA.comp (measurable_fst.prodMk ((measurable_act L 1 u).comp measurable_snd))

/-- **Folding** of all steps. -/
theorem iterK_foldK (hL : 0 < L) {A : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞}
    (hA : Measurable (Function.uncurry A))
    (hi : ∀ u X Y, A (act L 1 u X) (act L 1 u Y) = A X Y) :
    ∀ (j : ℕ) (X Y : Fin n → Plane),
      iterK (cellConf L n) (foldK L A) j X Y = foldK L (iterK volume A j) X Y
  | 0, X, Y => rfl
  | j + 1, X, Y => by
    have hK := measurable_iterK (μ := (volume : Measure (Fin n → Plane))) hA j
    have hAX : Measurable fun Z => A X Z := hA.comp (measurable_const.prodMk measurable_id)
    set H : (Fin n → Plane) → ℝ≥0∞ := fun Z => foldK L (iterK volume A j) Z Y with hH
    have hHm : Measurable H := (measurable_foldK hK).comp (measurable_id.prodMk measurable_const)
    have hHi : ∀ v Z, H (act L 1 v Z) = H Z := by
      intro v Z
      simp only [hH, foldK]
      rw [← (Equiv.addRight v).tsum_eq]
      refine tsum_congr fun u => ?_
      rw [Equiv.coe_addRight, ← act_act, iterK_act hA hi]
    change ∫⁻ Z, foldK L A X Z * iterK (cellConf L n) (foldK L A) j Z Y ∂cellConf L n =
      ∑' u, ∫⁻ Z, A X Z * iterK volume A j Z (act L 1 u Y)
    simp_rw [iterK_foldK hL hA hi j]
    have h1 : ∀ u : Fin n → Fin 2 → ℤ, Measurable fun Z =>
        A X Z * iterK volume A j Z (act L 1 u Y) := fun u =>
      hAX.mul (measurable_ins hK measurable_id measurable_const)
    rw [← lintegral_tsum fun u => (h1 u).aemeasurable]
    simp_rw [ENNReal.tsum_mul_left]
    change ∫⁻ Z, foldK L A X Z * H Z ∂cellConf L n = ∫⁻ Z, A X Z * H Z
    have h2 : Measurable fun Z => A X Z * H Z := hAX.mul hHm
    have h3 : ∀ u : Fin n → Fin 2 → ℤ, Measurable fun Z =>
        A X (act L 1 u Z) * H (act L 1 u Z) := fun u => h2.comp (measurable_act L 1 u)
    rw [lintegral_conf_eq hL h2, ← lintegral_tsum fun u => (h3 u).aemeasurable]
    refine lintegral_congr fun Z => ?_
    simp_rw [hHi]
    rw [ENNReal.tsum_mul_right]
    rfl

/-! ### Legs -/

/-- The weights of the links of legs with the step kernel `T`, and a factor `E` at every time. -/
theorem prod_steps_eq (T : Plane → Plane → ℝ≥0∞) (E : (Fin n → Plane) → ℝ≥0∞) {j : ℕ}
    (π : Equiv.Perm (Fin n)) (w : Fin n → Fin (j + 1) → Plane) :
    links (fun w w' : Fin (j + 1) → Plane => ∏ k, T (w k) (nextPoint w w' k)) π w *
        ∏ k, E (fun i => w i k) =
      pathW (fun X Y => E X * ∏ i, T (X i) (Y i)) (fun i => w (π i) 0) fun k i => w i k := by
  have h1 : ∀ w w' : Fin (j + 1) → Plane, ∏ k, T (w k) (nextPoint w w' k) =
      (∏ k : Fin j, T (w k.castSucc) (w k.succ)) * T (w (Fin.last j)) (w' 0) := by
    intro w w'
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      congr 1
      unfold nextPoint
      rw [dite_eq_left (by simp)]
      congr 1
    · congr 1
      unfold nextPoint
      rw [dite_eq_right (by simp)]
  unfold links pathW
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, Finset.prod_comm, Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
  ring

/-- **Closed legs on the torus** as traces of the products of a kernel of the plane. -/
theorem lintegral_links_eq (hL : 0 < L) {T G : Plane → Plane → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hGi : ∀ (u : Fin 2 → ℤ) x y, G (x + period L u) (y + period L u) = G x y)
    (hT : ∀ x y, T x y = ∑' u : Fin 2 → ℤ, G x (y + period L u))
    {E : (Fin n → Plane) → ℝ≥0∞} (hE : Measurable E) (hEi : ∀ u X, E (act L 1 u X) = E X) (j : ℕ) :
    ∫⁻ w : Fin n → Fin (j + 1) → Plane,
      (∑ π : Equiv.Perm (Fin n),
        links (fun w w' : Fin (j + 1) → Plane => ∏ k, T (w k) (nextPoint w w' k)) π w) *
          ∏ k, E (fun i => w i k) ∂(Measure.pi fun _ => cellLegs L j) =
      ∑ π : Equiv.Perm (Fin n), ∑' u : Fin n → Fin 2 → ℤ,
        ∫⁻ X, iterK volume (fun X Y => E X * ∏ i, G (X i) (Y i)) j X
          (fun i => (X ∘ π) i + period L (u i)) ∂cellConf L n := by
  set A : (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞ := fun X Y => E X * ∏ i, G (X i) (Y i) with hAdef
  have hA : Measurable (Function.uncurry A) := by
    refine (hE.comp measurable_fst).mul (Finset.measurable_fun_prod _ fun i _ => ?_)
    exact measurable_ins hG (by fun_prop) (by fun_prop)
  have hi : ∀ u X Y, A (act L 1 u X) (act L 1 u Y) = A X Y := by
    intro u X Y
    simp only [hAdef]
    rw [hEi]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hGi (u i) (X i) (Y i)
  have hB : (fun X Y : Fin n → Plane => E X * ∏ i, T (X i) (Y i)) = foldK L A := by
    funext X Y
    simp only [hAdef, foldK]
    rw [ENNReal.tsum_mul_left]
    simp_rw [hT]
    rw [prod_tsum fun i u => G (X i) (Y i + period L u)]
    rfl
  have hBm : Measurable (Function.uncurry (foldK L A)) := measurable_foldK hA
  have hπ : ∀ π : Equiv.Perm (Fin n), Measurable fun X : Fin n → Plane => fun i => X (π i) :=
    fun π => measurable_pi_iff.2 fun i => measurable_pi_apply (π i)
  have hm : ∀ π : Equiv.Perm (Fin n), Measurable fun w : Fin n → Fin (j + 1) → Plane =>
      pathW (foldK L A) (fun i => w (π i) 0) fun k i => w i k := by
    intro π
    have h1 : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        ((fun k i => w i k : Fin (j + 1) → Fin n → Plane), fun i => w (π i) 0) := by fun_prop
    exact (measurable_pathW hBm j).comp h1
  simp_rw [Finset.sum_mul, prod_steps_eq, hB]
  rw [lintegral_finsetSum _ fun π _ => hm π]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold cellLegs
  rw [lintegral_swap n _ (hm π)]
  change ∫⁻ X : Fin (j + 1) → Fin n → Plane, pathW (foldK L A) (fun i => X 0 (π i)) X
    ∂(Measure.pi fun _ => cellConf L n) = _
  rw [lintegral_pathW_closed hBm (hπ π) j]
  simp_rw [iterK_foldK hL hA hi]
  unfold foldK
  have h2 : ∀ u : Fin n → Fin 2 → ℤ, Measurable fun X : Fin n → Plane =>
      iterK volume A j X (act L 1 u fun i => X (π i)) := fun u =>
    measurable_ins (measurable_iterK hA j) measurable_id ((measurable_act L 1 u).comp (hπ π))
  rw [lintegral_tsum fun u => (h2 u).aemeasurable]
  rfl

end BoseGas2D.Gas.TiltLimit
