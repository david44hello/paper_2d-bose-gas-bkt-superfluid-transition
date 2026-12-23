-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.SausageHeat
public import BoseGas2D.Gas.LegsBasic
public import BoseGas2D.Gas.UnfoldGrid

/-!
# The kernel of an arm against fixed arms, and the tests of a middle point

Measurability, dependence on the obstacles, monotonicity in the set of obstacles and the comparison
with the heat kernel.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Unfold

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m : ℕ} {s r₀ : ℝ} {j : ℕ}

theorem measurableSet_forall_mem {γ ι : Type*} [MeasurableSpace γ] (O : Finset ι) {p : ι → γ → Prop}
    (hp : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i ∈ O, p i x} := by
  have h1 : {x | ∀ i ∈ O, p i x} = ⋂ i ∈ O, {x | p i x} := by ext x; simp
  rw [h1]
  exact Finset.measurableSet_biInter _ fun i _ => hp i

theorem measurableSet_forall_fin {γ ι : Type*} [MeasurableSpace γ] [Countable ι] {p : ι → γ → Prop}
    (hp : ∀ i, MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i, p i x} := by
  have h1 : {x | ∀ i, p i x} = ⋂ i, {x | p i x} := by ext x; simp
  rw [h1]
  exact MeasurableSet.iInter fun i => hp i

theorem measurableSet_confined{γ : Type*} [MeasurableSpace γ] (R : ℝ) {f : γ → Fin (j + 1) → Plane}
    (hf : Measurable f) : MeasurableSet {x | Confined R (f x)} := by
  have h1 : {x | Confined R (f x)} = ⋂ k, {x | ‖f x k - f x 0‖ ≤ R} := by
    ext x; simp [Confined]
  rw [h1]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem measurable_legEnergy_comp {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ)
    (m : ℕ) {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => legEnergy v L h m (f x) (g x) :=
  (measurable_legEnergy hv L h m j).comp (f := fun x => (f x, g x)) (hf.prodMk hg)

theorem measurable_expEnergy {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ)
    (m : ℕ) {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ENNReal.ofReal (Real.exp (-legEnergy v L h m (f x) (g x))) :=
  (Real.measurable_exp.comp (measurable_legEnergy_comp hv L h m hf hg).neg).ennreal_ofReal

/-- The integral over the arms from `a` to `z` as an integral over the inner points. -/
theorem armIntegral_eq (h : ℝ) (a z : Plane) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    armIntegral h a z f = ∫⁻ Q : Fin j → Plane, legKernel (heat h) (Fin.cons a Q) (fun _ => z) *
      f (Fin.cons a Q) := by
  unfold armIntegral
  exact lintegral_startLegs a j
    (f := fun w => legKernel (heat h) w (fun _ => z) * f w) (by fun_prop)

theorem armIntegral_mono (h : ℝ) (a z : Plane) {f g : (Fin (j + 1) → Plane) → ℝ≥0∞} (hfg : f ≤ g) :
    armIntegral h a z f ≤ armIntegral h a z g :=
  lintegral_mono fun w => mul_le_mul_right (hfg w) _

/-- The free arms have at most the mass of the heat kernel. -/
theorem armIntegral_one_le {h : ℝ} (hh : 0 < h) (a z : Plane) :
    armIntegral (j := j) h a z (fun _ => 1) ≤ ENNReal.ofReal (heat ((j + 1) * h) (z - a)) := by
  have hU : Measurable fun _ : Unit → Plane => (0 : ℝ) := measurable_const
  have h1 := ofReal_gridKernel hU (fun _ => le_rfl) hh (fun _ => z) j (fun _ => a)
  have h2 := (gridKernel_bounds hU (fun _ => le_rfl) hh j (fun _ => a) (fun _ => z)).2
  have h3 : freeKernel ((j + 1) * h) (fun _ : Unit => a) (fun _ => z) = heat ((j + 1) * h) (z - a) := by
    simp [freeKernel]
  rw [armIntegral_eq h a z measurable_const]
  refine le_trans (le_of_eq ?_) (h1.symm.le.trans (ENNReal.ofReal_le_ofReal (h2.trans_eq h3)))
  have hp := (volume_preserving_funUnique Unit (Fin j → Plane)).symm
  rw [← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  refine lintegral_congr fun Q => ?_
  simp

section Kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The integrand of the kernel of an arm. -/
theorem measurable_armFactor {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (O : Finset ι) {c : γ → ι → Fin (j + 1) → Plane} (hc : Measurable c)
    {w : γ → Fin (j + 1) → Plane} (hw : Measurable w) :
    Measurable fun x => if Confined (10 * s) (w x) then
      ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w x) (c x i))) else 0 :=
  Measurable.ite (measurableSet_confined _ hw)
    (Finset.measurable_fun_prod _ fun i _ => measurable_expEnergy hv L h m hw (by fun_prop))
    measurable_const

theorem measurable_armKernel {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (O : Finset ι) {c : γ → ι → Fin (j + 1) → Plane} (hc : Measurable c) {a z : γ → Plane}
    (ha : Measurable a) (hz : Measurable z) :
    Measurable fun x => armKernel v L h m s O (c x) (a x) (z x) := by
  classical
  have h1 : ∀ x, armKernel v L h m s O (c x) (a x) (z x) = ∫⁻ Q : Fin j → Plane,
      legKernel (heat h) (Fin.cons (a x) Q) (fun _ => z x) *
        (if Confined (10 * s) (Fin.cons (a x) Q : Fin (j + 1) → Plane) then
          ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (Fin.cons (a x) Q) (c x i))) else 0) := by
    intro x
    unfold armKernel
    rw [armIntegral_eq h (a x) (z x)
      (measurable_armFactor hv L h m s O (c := fun _ => c x) (w := fun w => w) measurable_const measurable_id)]
  simp_rw [h1]
  have hw : Measurable fun p : γ × (Fin j → Plane) => (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane) :=
    measurable_cons (ha.comp measurable_fst) measurable_snd
  exact Measurable.lintegral_prod_right' (f := fun p : γ × (Fin j → Plane) =>
    legKernel (heat h) (Fin.cons (a p.1) p.2) (fun _ => z p.1) *
        (if Confined (10 * s) (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane) then
          ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m (Fin.cons (a p.1) p.2) (c p.1 i))) else 0))
    ((measurable_legKernel_heat h hw (measurable_pi_iff.2 fun _ => hz.comp measurable_fst)).mul
      (measurable_armFactor hv L h m s O (hc.comp measurable_fst) hw))

theorem armKernel_congr (O : Finset ι) {c c' : ι → Fin (j + 1) → Plane} (hc : ∀ i ∈ O, c i = c' i)
    (a z : Plane) : armKernel v L h m s O c a z = armKernel v L h m s O c' a z := by
  unfold armKernel
  congr 1
  funext w
  split_ifs
  · exact Finset.prod_congr rfl fun i hi => by rw [hc i hi]
  · rfl

/-- More obstacles make the kernel smaller. -/
theorem armKernel_anti (hh : 0 ≤ h) {O O' : Finset ι} (hO : O ⊆ O') (c : ι → Fin (j + 1) → Plane)
    (a z : Plane) : armKernel v L h m s O' c a z ≤ armKernel v L h m s O c a z := by
  unfold armKernel
  refine armIntegral_mono h a z fun w => ?_
  dsimp only
  split_ifs
  · exact Finset.prod_le_prod_of_subset_of_le_one' hO fun i _ _ =>
      ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (legEnergy_nonneg v L hh m _ _)))
  · exact le_rfl

theorem armKernel_le_heat (hh : 0 < h) (O : Finset ι) (c : ι → Fin (j + 1) → Plane) (a z : Plane) :
    armKernel v L h m s O c a z ≤ ENNReal.ofReal (heat ((j + 1) * h) (z - a)) := by
  refine le_trans (armIntegral_mono h a z fun w => ?_) (armIntegral_one_le hh a z)
  dsimp only
  split_ifs
  · exact Finset.prod_le_one' fun i _ =>
      ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (legEnergy_nonneg v L hh.le m _ _)))
  · exact zero_le

/-! ### The tests -/

variable {P Q P' Q' : ι → Fin (j + 1) → Plane} {b : ι → Plane}

theorem passesTests_iff (O : Finset ι) (i : ι) (z : Plane) :
    PassesTests v L h m s r₀ P Q b O i z ↔ ‖z - P i 0‖ ≤ 6 * s ∧ ‖b i - z‖ ≤ 6 * s ∧
      (∀ i' ∈ O, r₀ < torusNorm L (z - Q i' 0)) ∧
      ENNReal.ofReal (heat ((j + 1) * h) (z - P i 0) / 2) ≤ armKernel v L h m s O P (P i 0) z ∧
      ENNReal.ofReal (heat ((j + 1) * h) (b i - z) / 2) ≤ armKernel v L h m s O Q z (b i) :=
  ⟨fun H => ⟨H.1, H.2, H.3, H.4, H.5⟩, fun H => ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2⟩⟩

theorem passesTests_congr {O : Finset ι} (hP : ∀ i ∈ O, P i = P' i) (hQ : ∀ i ∈ O, Q i = Q' i) {i : ι}
    (h0 : P i 0 = P' i 0) (z : Plane) :
    PassesTests v L h m s r₀ P Q b O i z ↔ PassesTests v L h m s r₀ P' Q' b O i z := by
  rw [passesTests_iff, passesTests_iff, h0, armKernel_congr O hP, armKernel_congr O hQ]
  have h1 : (∀ i' ∈ O, r₀ < torusNorm L (z - Q i' 0)) ↔ ∀ i' ∈ O, r₀ < torusNorm L (z - Q' i' 0) :=
    forall₂_congr fun i' hi' => by rw [hQ i' hi']
  rw [h1]

theorem passesTests_mono (hh : 0 ≤ h) {O O' : Finset ι} (hO : O ⊆ O') {i : ι} {z : Plane}
    (H : PassesTests v L h m s r₀ P Q b O' i z) : PassesTests v L h m s r₀ P Q b O i z :=
  ⟨H.near_start, H.near_end, fun i' hi' => H.separated i' (hO hi'),
    H.first.trans (armKernel_anti hh hO _ _ _), H.second.trans (armKernel_anti hh hO _ _ _)⟩

theorem measurableSet_passesTests {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ) (m : ℕ)
    (s r₀ : ℝ) {P Q : γ → ι → Fin (j + 1) → Plane} (hP : Measurable P) (hQ : Measurable Q)
    {b : γ → ι → Plane} (hb : Measurable b) (O : Finset ι) (i : ι) {z : γ → Plane} (hz : Measurable z) :
    MeasurableSet {x | PassesTests v L h m s r₀ (P x) (Q x) (b x) O i (z x)} := by
  simp_rw [passesTests_iff]
  have hP0 : Measurable fun x => P x i 0 := by fun_prop
  have hbi : Measurable fun x => b x i := by fun_prop
  refine (measurableSet_le (hz.sub hP0).norm measurable_const).inter
    ((measurableSet_le (hbi.sub hz).norm measurable_const).inter (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ ?_)))
  · exact measurableSet_forall_mem O fun i' => measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_le (((measurable_heat _).comp (hz.sub hP0)).div_const _).ennreal_ofReal
      (measurable_armKernel hv L h m s O hP hP0 hz)
  · exact measurableSet_le (((measurable_heat _).comp (hbi.sub hz)).div_const _).ennreal_ofReal
      (measurable_armKernel hv L h m s O hQ hz hbi)

end Kernel

end BoseGas2D.Gas.Survive
