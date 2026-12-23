-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldGrid

/-!
# Steps of configurations on the torus

The permutations of the particles and the shifts by lattice vectors act on the configurations of `n`
points of the plane. One step of the time grid is the product of the heat kernels of the particles.
The step that closes the period sums over the action.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

open Unfold

variable {n : ℕ} {L h : ℝ}

/-- The action of a permutation and of lattice shifts on the configurations. -/
def act (L : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) (X : Fin n → Plane) :
    Fin n → Plane := fun i => X (π i) + period L (u i)

/-- The configurations with all points in the cell. -/
def cellConf (L : ℝ) (n : ℕ) : Measure (Fin n → Plane) := Measure.pi fun _ => volume.restrict (cell L)

/-- One step in the plane. -/
def stepK (h : ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (heat h (Y i - X i))

/-- One step on the torus. -/
def stepT (L h : ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (periodicHeat L h (Y i - X i))

/-- The step that closes the period, summed over the permutations. -/
def closeK (L h : ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ∑ π : Equiv.Perm (Fin n), ∏ i, ENNReal.ofReal (periodicHeat L h (Y (π i) - X i))

/-- Functions of the configurations that are invariant under the action. -/
def IsInv (L : ℝ) (f : (Fin n → Plane) → ℝ≥0∞) : Prop := ∀ π u X, f (act L π u X) = f X

instance : SigmaFinite (cellConf L n) := by unfold cellConf; infer_instance

instance : SigmaFinite (volume : Measure (Fin n → Plane)) := inferInstance

/-! ### Measurability -/

@[fun_prop]
theorem measurable_act (L : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    Measurable (act L π u) := by
  unfold act; fun_prop

@[fun_prop]
theorem measurable_stepK {γ : Type*} [MeasurableSpace γ] (h : ℝ) {f g : γ → Fin n → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun c => stepK h (f c) (g c) := by
  unfold stepK
  exact Finset.measurable_fun_prod _ fun i _ => by fun_prop

theorem measurable_stepT (hL : 0 < L) (hh : 0 < h) {γ : Type*} [MeasurableSpace γ]
    {f g : γ → Fin n → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => stepT L h (f c) (g c) := by
  unfold stepT
  exact Finset.measurable_fun_prod _ fun i _ =>
    (measurable_ofReal_periodicHeat hL hh).comp (by fun_prop)

theorem measurable_closeK (hL : 0 < L) (hh : 0 < h) {γ : Type*} [MeasurableSpace γ]
    {f g : γ → Fin n → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => closeK L h (f c) (g c) := by
  unfold closeK
  exact Finset.measurable_fun_sum _ fun π _ => Finset.measurable_fun_prod _ fun i _ =>
    (measurable_ofReal_periodicHeat hL hh).comp (by fun_prop)

/-! ### Invariance of the steps -/

theorem periodicHeat_neg (L t : ℝ) (z : Plane) : periodicHeat L t (-z) = periodicHeat L t z := by
  unfold periodicHeat
  rw [← (Equiv.neg (Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, Unfold.period_neg, ← neg_add, heat_neg]

theorem stepK_act (h : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) (X Y : Fin n → Plane) :
    stepK h (act L π u X) (act L π u Y) = stepK h X Y := by
  unfold stepK act
  simp_rw [add_sub_add_right_eq_sub]
  exact Equiv.prod_comp π fun i => ENNReal.ofReal (heat h (Y i - X i))

theorem closeK_eq (hL : 0 < L) (hh : 0 < h) (X Y : Fin n → Plane) :
    closeK L h X Y = ∑ π : Equiv.Perm (Fin n), ∑' u, stepK h X (act L π u Y) := by
  unfold closeK stepK act
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [ofReal_periodicHeat hL hh]
  rw [prod_tsum fun i u => ENNReal.ofReal (heat h (Y (π i) - X i + period L u))]
  simp_rw [add_sub_right_comm]

theorem closeK_act_right (h : ℝ) (X : Fin n → Plane) : IsInv L fun Y => closeK L h X Y := by
  intro π u Y
  change closeK L h X (act L π u Y) = closeK L h X Y
  unfold closeK act
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft π) _)
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => ?_
  rw [add_sub_right_comm, periodicHeat_add_period]
  rfl

theorem closeK_comm (L h : ℝ) (X Y : Fin n → Plane) : closeK L h X Y = closeK L h Y X := by
  unfold closeK
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.inv_apply, show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, ← periodicHeat_neg, neg_sub]

theorem closeK_act_left (h : ℝ) (Y : Fin n → Plane) : IsInv L fun X => closeK L h X Y := by
  intro π u X
  simp only [closeK_comm L h _ Y]
  exact closeK_act_right h Y π u X

/-! ### Integrals over the configurations -/

theorem measurePreserving_act (L : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    MeasurePreserving (act L π u) volume volume := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Plane) π.symm
  have h2 := measurePreserving_add_right (volume : Measure (Fin n → Plane)) fun i => period L (u i)
  have h3 := h2.comp h1
  convert! h3 using 1
  funext X i
  have h4 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Plane) π.symm X (π i)
  rw [Equiv.symm_apply_apply] at h4
  simp only [Function.comp_apply, Pi.add_apply, act]
  rw [← h4]

theorem lintegral_act (L : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ)
    {f : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ X, f (act L π u X) = ∫⁻ X, f X :=
  (measurePreserving_act L π u).lintegral_comp hf

theorem lintegral_cellConf_perm (L : ℝ) (π : Equiv.Perm (Fin n)) {f : (Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ X, f (fun i => X (π i)) ∂cellConf L n = ∫⁻ X, f X ∂cellConf L n := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin n => Plane)
    (fun _ => volume.restrict (cell L)) π.symm
  have h2 := h1.lintegral_comp hf
  unfold cellConf
  rw [← h2]
  refine lintegral_congr fun X => ?_
  congr 1
  funext i
  have h4 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Plane) π.symm X (π i)
  rw [Equiv.symm_apply_apply] at h4
  exact h4.symm

/-- **Unfolding** of all positions. -/
theorem lintegral_conf_eq (hL : 0 < L) : ∀ {n : ℕ} {f : (Fin n → Plane) → ℝ≥0∞} (_ : Measurable f),
    ∫⁻ X, f X = ∑' u : Fin n → Fin 2 → ℤ, ∫⁻ X, f (act L 1 u X) ∂cellConf L n
  | 0, f, _ => by
    unfold cellConf
    rw [volume_pi, lintegral_pi_isEmpty _ _ Fin.elim0, tsum_fintype, Fintype.sum_unique,
      lintegral_pi_isEmpty _ _ Fin.elim0]
    exact congrArg f (Subsingleton.elim _ _)
  | n + 1, f, hf => by
    have hc : ∀ x : Plane, Measurable fun X : Fin n → Plane => f (Fin.cons x X) := fun x =>
      hf.comp (measurable_cons measurable_const measurable_id)
    have hact : ∀ (a : Fin 2 → ℤ) (u : Fin n → Fin 2 → ℤ) (x : Plane) (X : Fin n → Plane),
        act L 1 (Fin.cons a u : Fin (n + 1) → Fin 2 → ℤ) (Fin.cons x X : Fin (n + 1) → Plane) =
          Fin.cons (x + period L a) (act L 1 u X) := by
      intro a u x X
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [act]
    have hj : ∀ (a : Fin 2 → ℤ) (u : Fin n → Fin 2 → ℤ),
        Measurable fun p : Plane × (Fin n → Plane) =>
          f (Fin.cons (p.1 + period L a) (act L 1 u p.2) : Fin (n + 1) → Plane) := fun a u =>
      hf.comp (measurable_cons (by fun_prop) (by fun_prop))
    rw [volume_pi, lintegral_pi_cons _ hf, lintegral_plane_eq hL,
      ← (Fin.consEquiv fun _ => Fin 2 → ℤ).tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun a => ?_
    have h1 : ∀ x : Plane, ∫⁻ X : Fin n → Plane, f (Fin.cons (x + period L a) X)
        ∂(Measure.pi fun _ => volume) = ∑' u : Fin n → Fin 2 → ℤ,
          ∫⁻ X, f (Fin.cons (x + period L a) (act L 1 u X)) ∂cellConf L n := fun x =>
      lintegral_conf_eq hL (hc _)
    simp_rw [h1]
    rw [lintegral_tsum fun u => ((hj a u).lintegral_prod_right' (ν := cellConf L n)).aemeasurable]
    refine tsum_congr fun u => ?_
    have h2 : Measurable fun X => f (act L 1 (Fin.consEquiv (fun _ => Fin 2 → ℤ) (a, u)) X) :=
      hf.comp (measurable_act _ _ _)
    unfold cellConf
    rw [lintegral_pi_cons _ h2]
    refine lintegral_congr fun x => lintegral_congr fun X => ?_
    exact (congrArg f (hact a u x X)).symm

/-- Folding of one step. -/
theorem lintegral_stepK_mul (hL : 0 < L) (hh : 0 < h) (X : Fin n → Plane)
    {H : (Fin n → Plane) → ℝ≥0∞} (hH : Measurable H) (hi : IsInv L H) :
    ∫⁻ Z, stepK h X Z * H Z = ∫⁻ Z, stepT L h X Z * H Z ∂cellConf L n := by
  rw [lintegral_conf_eq hL (by fun_prop), ← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun Z => ?_
  simp_rw [hi 1]
  rw [ENNReal.tsum_mul_right]
  congr 1
  unfold stepT stepK act
  simp_rw [ofReal_periodicHeat hL hh]
  rw [prod_tsum fun i u => ENNReal.ofReal (heat h (Z i - X i + period L u))]
  simp_rw [add_sub_right_comm, Equiv.Perm.one_apply]

/-- A step on the torus may be replaced by its symmetrization. -/
theorem lintegral_closeK_mul (hL : 0 < L) (hh : 0 < h) (X : Fin n → Plane)
    {H : (Fin n → Plane) → ℝ≥0∞} (hH : Measurable H) (hi : IsInv L H) :
    ∫⁻ Z, closeK L h X Z * H Z ∂cellConf L n =
      (n ! : ℝ≥0∞) * ∫⁻ Z, stepT L h X Z * H Z ∂cellConf L n := by
  have hm : Measurable fun Z => stepT L h X Z * H Z :=
    (measurable_stepT hL hh measurable_const measurable_id).mul hH
  have h1 : ∀ Z : Fin n → Plane, closeK L h X Z * H Z =
      ∑ π : Equiv.Perm (Fin n), stepT L h X (fun i => Z (π i)) * H fun i => Z (π i) := by
    intro Z
    unfold closeK stepT
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h2 : act L π 0 Z = fun i => Z (π i) := by
      funext i
      change Z (π i) + period L 0 = Z (π i)
      rw [period_zero, add_zero]
    rw [← h2, hi, h2]
  simp_rw [h1]
  have h3 : ∀ π : Equiv.Perm (Fin n), Measurable fun Z : Fin n → Plane =>
      stepT L h X (fun i => Z (π i)) * H fun i => Z (π i) := fun π =>
    hm.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (π i))
  rw [lintegral_finsetSum _ fun π _ => h3 π]
  simp_rw [lintegral_cellConf_perm L _ hm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **One step**: the integral over the plane is an integral over the cell with the symmetrized
kernel. -/
theorem lintegral_step (hL : 0 < L) (hh : 0 < h) (X : Fin n → Plane)
    {H : (Fin n → Plane) → ℝ≥0∞} (hH : Measurable H) (hi : IsInv L H) :
    ∫⁻ Z, stepK h X Z * H Z =
      (n ! : ℝ≥0∞)⁻¹ * ∫⁻ Z, closeK L h X Z * H Z ∂cellConf L n := by
  rw [lintegral_stepK_mul hL hh X hH hi, lintegral_closeK_mul hL hh X hH hi, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero) (ENNReal.natCast_ne_top _),
    one_mul]

/-- **The closing step commutes with the others.** -/
theorem lintegral_step_closeK (hL : 0 < L) (hh : 0 < h) (X Y : Fin n → Plane)
    {E : (Fin n → Plane) → ℝ≥0∞} (hE : Measurable E) (hi : IsInv L E) :
    ∫⁻ Z, E Z * stepK h Z Y * closeK L h X Z = ∫⁻ Z, E Z * stepK h X Z * closeK L h Z Y := by
  simp_rw [closeK_eq hL hh, Finset.mul_sum, ← ENNReal.tsum_mul_left]
  rw [lintegral_finsetSum _ fun π _ => Measurable.ennreal_tsum fun u => by fun_prop,
    lintegral_finsetSum _ fun π _ => Measurable.ennreal_tsum fun u => by fun_prop]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [lintegral_tsum fun u => by fun_prop, lintegral_tsum fun u => by fun_prop]
  refine tsum_congr fun u => ?_
  have hm : Measurable fun Z => E Z * stepK h X Z * stepK h Z (act L π u Y) := by fun_prop
  rw [← lintegral_act L π u hm]
  refine lintegral_congr fun Z => ?_
  rw [hi, stepK_act]
  ring

end BoseGas2D.Gas.Slab
