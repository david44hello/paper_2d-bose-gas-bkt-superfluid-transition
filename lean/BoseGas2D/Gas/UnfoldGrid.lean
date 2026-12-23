-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldLegs
public import BoseGas2D.Gas.Trotter

/-!
# The kernel on the time grid as one integral over legs
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Unfold

section Kernel

variable {ι : Type*} [Fintype ι]

theorem freeKernel_nonneg {h : ℝ} (hh : 0 < h) (X Y : ι → Plane) : 0 ≤ freeKernel h X Y :=
  Finset.prod_nonneg fun _ _ => heat_nonneg hh _

theorem ofReal_freeKernel {h : ℝ} (hh : 0 < h) (X Y : ι → Plane) :
    ENNReal.ofReal (freeKernel h X Y) = ∏ i, ENNReal.ofReal (heat h (Y i - X i)) :=
  ENNReal.ofReal_prod_of_nonneg fun _ _ => heat_nonneg hh _

theorem heat_le {t : ℝ} (ht : 0 < t) (z : Plane) : heat t z ≤ (4 * Real.pi * t)⁻¹ := by
  unfold heat
  have h1 : Real.exp (-‖z‖ ^ 2 / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  exact mul_le_of_le_one_right (by positivity) h1

theorem integrable_freeKernel {h : ℝ} (hh : 0 < h) (X : ι → Plane) :
    Integrable fun Q => freeKernel h X Q := by
  unfold freeKernel
  exact Integrable.fintype_prod (f := fun i q => heat h (q - X i)) fun i =>
    (integrable_heat hh).comp_sub_right (X i)

variable {U : (ι → Plane) → ℝ}

theorem gridKernel_bounds (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) :
    0 ≤ gridKernel U h j X Y ∧ gridKernel U h j X Y ≤ freeKernel ((j + 1) * h) X Y := by
  have h1 := gridKernel_nonneg_le hU hU0 (t := (j + 1) * h) (by positivity) j X Y
  rwa [mul_div_cancel_left₀ h (by positivity : ((j : ℝ) + 1) ≠ 0)] at h1

theorem integrable_step (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h) (j : ℕ)
    (X Y : ι → Plane) : Integrable fun Q => freeKernel h X Q * gridKernel U h j Q Y := by
  refine (integrable_freeKernel hh X).mul_bdd (c := ∏ _i : ι, (4 * Real.pi * ((j + 1) * h))⁻¹)
    ((measurable_gridKernel hU h j).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Q => ?_)
  obtain ⟨h1, h2⟩ := gridKernel_bounds hU hU0 hh j Q Y
  rw [Real.norm_of_nonneg h1]
  exact h2.trans (Finset.prod_le_prod₀ (fun _ _ => heat_nonneg (by positivity) _)
    fun _ _ => heat_le (by positivity) _)

theorem ofReal_gridKernel_succ (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h)
    (j : ℕ) (X Y : ι → Plane) :
    ENNReal.ofReal (gridKernel U h (j + 1) X Y) = ENNReal.ofReal (Real.exp (-h * U X)) *
      ∫⁻ Q, ENNReal.ofReal (freeKernel h X Q) * ENNReal.ofReal (gridKernel U h j Q Y) := by
  rw [gridKernel, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (integrable_step hU hU0 hh j X Y)
      (Filter.Eventually.of_forall fun Q =>
        mul_nonneg (freeKernel_nonneg hh _ _) (gridKernel_bounds hU hU0 hh j Q Y).1)]
  simp_rw [ENNReal.ofReal_mul (freeKernel_nonneg hh _ _)]

/-- Families of legs with free positions, split into first positions and the rest. -/
theorem lintegral_family_cons {j : ℕ} {f : (ι → Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w = ∫⁻ X : ι → Plane, ∫⁻ Q : ι → Fin j → Plane,
      f fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane) := by
  have h := measurePreserving_cons fun _ : Fin (j + 1) => (volume : Measure Plane)
  exact lintegral_pi_prod (ι := ι) h hf

/-- Families of legs that start in the cell, split into first positions and the rest. -/
theorem lintegral_family_planeLegs (L : ℝ) {j : ℕ} {f : (ι → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f w ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ X : ι → Plane, (∫⁻ Q : ι → Fin j → Plane,
        f fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane))
          ∂(Measure.pi fun _ => volume.restrict (cell L)) :=
  lintegral_pi_prod (ι := ι) (measurePreserving_planeLegs L j) hf

/-- The weight of a family of legs `w` that ends at the configuration `Y`. -/
theorem measurable_gridWeight (hU : Measurable U) (h : ℝ) (j : ℕ) (Y : ι → Plane) :
    Measurable fun w : ι → Fin (j + 1) → Plane => (∏ i, legKernel (heat h) (w i) fun _ => Y i) *
      ENNReal.ofReal (Real.exp (-h * ∑ k, U fun i => w i k)) := by
  refine (Finset.measurable_fun_prod _ fun i _ => by fun_prop).mul ?_
  refine (Real.measurable_exp.comp (Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ =>
    hU.comp ?_) _)).ennreal_ofReal
  fun_prop

/-- **The grid kernel as one integral** over the intermediate positions. -/
theorem ofReal_gridKernel (hU : Measurable U) (hU0 : ∀ X, 0 ≤ U X) {h : ℝ} (hh : 0 < h)
    (Y : ι → Plane) : ∀ (j : ℕ) (X : ι → Plane), ENNReal.ofReal (gridKernel U h j X Y) =
      ∫⁻ Q : ι → Fin j → Plane,
        (∏ i, legKernel (heat h) (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane) fun _ => Y i) *
          ENNReal.ofReal (Real.exp
            (-h * ∑ k, U fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane) k))
  | 0, X => by
    have h1 : ∀ Q : ι → Fin 0 → Plane,
        (∏ i, legKernel (heat h) (Fin.cons (X i) (Q i) : Fin (0 + 1) → Plane) fun _ => Y i) *
          ENNReal.ofReal (Real.exp
            (-h * ∑ k, U fun i => (Fin.cons (X i) (Q i) : Fin (0 + 1) → Plane) k)) =
        ENNReal.ofReal (gridKernel U h 0 X Y) := by
      intro Q
      rw [gridKernel, mul_comm (Real.exp _), ENNReal.ofReal_mul (freeKernel_nonneg hh _ _),
        ofReal_freeKernel hh]
      simp [legKernel_split]
    have h0 : (volume : Measure (Fin 0 → Plane)) univ = 1 := by
      rw [volume_pi, Measure.pi_empty_univ]
    simp_rw [h1]
    rw [lintegral_const, volume_pi, Measure.pi_univ]
    simp [h0]
  | j + 1, X => by
    rw [ofReal_gridKernel_succ hU hU0 hh]
    have hm := (measurable_gridWeight hU h (j + 1) Y).comp
      (measurable_pi_iff.2 fun i => measurable_cons (n := j + 1) (f := fun _ => X i)
        measurable_const (measurable_pi_apply i))
    simp only [Function.comp_def] at hm
    have hm1 : Measurable fun Q => ENNReal.ofReal (freeKernel h X Q) := by
      simp_rw [ofReal_freeKernel hh]
      exact Finset.measurable_fun_prod _ fun i _ => by fun_prop
    have hm2 : Measurable fun Q => ENNReal.ofReal (gridKernel U h j Q Y) :=
      ((measurable_gridKernel hU h j).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    rw [lintegral_family_cons hm, ← lintegral_const_mul _ (measurable_mul hm1 hm2)]
    refine lintegral_congr fun Q₁ => ?_
    have hm' := (measurable_gridWeight hU h j Y).comp
      (measurable_pi_iff.2 fun i => measurable_cons (n := j) (f := fun _ => Q₁ i)
        measurable_const (measurable_pi_apply i))
    simp only [Function.comp_def] at hm'
    rw [ofReal_gridKernel hU hU0 hh Y j Q₁, ← mul_assoc, ← lintegral_const_mul _ hm']
    refine lintegral_congr fun Q => ?_
    simp_rw [fun i => legKernel_cons (heat h) (X i) (Fin.cons (Q₁ i) (Q i) : Fin (j + 1) → Plane)
      (fun _ => Y i) (fun _ => Y i) rfl]
    rw [Finset.prod_mul_distrib, ofReal_freeKernel hh, Fin.sum_univ_succ (n := j + 1), mul_add,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring

end Kernel

/-- The restriction to the cell in every coordinate. -/
theorem restrict_cell_pi (L : ℝ) (n : ℕ) :
    (volume : Measure (Fin n → Plane)).restrict {X | ∀ i, X i ∈ cell L} =
      Measure.pi fun _ => volume.restrict (cell L) := by
  have h : {X : Fin n → Plane | ∀ i, X i ∈ cell L} = univ.pi fun _ => cell L := by
    ext X; simp
  rw [h, volume_pi, Measure.restrict_pi_pi]

/-- The weight of a gas of legs with given lifts of the links. -/
theorem measurable_gasWeight {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j n : ℕ)
    (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    Measurable fun w : Fin n → Fin (j + 1) → Plane => (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) :=
  (Finset.measurable_fun_prod _ fun i _ => by fun_prop).mul
    (Real.measurable_exp.comp (measurable_pairSum hv L h m).neg).ennreal_ofReal

theorem lintegral_gridKernel_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ}
    (hh : 0 < h) (m j n : ℕ) (π : Equiv.Perm (Fin n)) (u : Fin n → Fin 2 → ℤ) :
    ∫⁻ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (gridKernel (energy v L m) h j X fun i => X (π i) + period L (u i)) =
      ∫⁻ w : Fin n → Fin (j + 1) → Plane, (∏ i, liftKernel L h (u i) (w i) (w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w))
          ∂(Measure.pi fun _ => planeLegs L j) := by
  rw [restrict_cell_pi, lintegral_family_planeLegs L (measurable_gasWeight hv L h m j n π u)]
  refine lintegral_congr fun X => ?_
  rw [ofReal_gridKernel (measurable_energy hv L m) (energy_nonneg v L m) hh]
  refine lintegral_congr fun Q => ?_
  rw [pairSum_legEnergy, neg_mul]
  simp_rw [liftKernel_eq, Fin.cons_zero]

/-! ### One free pair of end points -/

/-- The weight of a gas of legs with given lifts of the links, when the link to particle `0` is
replaced by a link to the point `y`. -/
theorem measurable_openWeight {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (y : Plane) (u : Fin (n + 1) → Fin 2 → ℤ) :
    Measurable fun w : Fin (n + 1) → Fin (j + 1) → Plane =>
      (∏ i, liftKernel L h (u i) (w i) (if π i = 0 then fun _ => y else w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := by
  refine (Finset.measurable_fun_prod _ fun i _ => ?_).mul
    (Real.measurable_exp.comp (measurable_pairSum hv L h m).neg).ennreal_ofReal
  split_ifs <;> fun_prop

/-- Legs with a marked first leg, written with first positions and the rest. -/
theorem cons_family {n j : ℕ} (x : Plane) (X : Fin n → Plane) (Q₀ : Fin j → Plane)
    (Q : Fin n → Fin j → Plane) :
    (fun i => (Fin.cons ((Fin.cons x X : Fin (n + 1) → Plane) i)
      ((Fin.cons Q₀ Q : Fin (n + 1) → Fin j → Plane) i) : Fin (j + 1) → Plane)) =
      Fin.cons (Fin.cons x Q₀ : Fin (j + 1) → Plane)
        fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem lintegral_open_lift {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ}
    (hh : 0 < h) (m j n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x y : Plane)
    (u : Fin (n + 1) → Fin 2 → ℤ) :
    ∫⁻ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (gridKernel (energy v L m) h j (Fin.cons x X : Fin (n + 1) → Plane)
          fun i => (Fin.cons y X : Fin (n + 1) → Plane) (π i) + period L (u i)) =
      ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Plane, (∏ i, liftKernel L h (u i)
            ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
            (if π i = 0 then fun _ => y else
              (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane)))
          ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j) := by
  set G : (Fin (n + 1) → Fin (j + 1) → Plane) → ℝ≥0∞ := fun w =>
    (∏ i, liftKernel L h (u i) (w i) (if π i = 0 then fun _ => y else w (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) with hG
  have hGm : Measurable G := measurable_openWeight hv L h m j n π y u
  have hGc : Measurable fun p : (Fin (j + 1) → Plane) × (Fin n → Fin (j + 1) → Plane) =>
      G (Fin.cons p.1 p.2) := hGm.comp (measurable_cons measurable_fst measurable_snd)
  -- the kernel as an integral over the intermediate positions
  have h1 : ∀ X : Fin n → Plane,
      ENNReal.ofReal (gridKernel (energy v L m) h j (Fin.cons x X : Fin (n + 1) → Plane)
          fun i => (Fin.cons y X : Fin (n + 1) → Plane) (π i) + period L (u i)) =
        ∫⁻ Q₀ : Fin j → Plane, ∫⁻ Q : Fin n → Fin j → Plane,
          G (Fin.cons (Fin.cons x Q₀ : Fin (j + 1) → Plane)
            fun i => (Fin.cons (X i) (Q i) : Fin (j + 1) → Plane)) := by
    intro X
    have h2 : ∀ Q : Fin (n + 1) → Fin j → Plane,
        (∏ i, legKernel (heat h) (Fin.cons ((Fin.cons x X : Fin (n + 1) → Plane) i) (Q i) :
          Fin (j + 1) → Plane) fun _ => (Fin.cons y X : Fin (n + 1) → Plane) (π i) +
            period L (u i)) * ENNReal.ofReal (Real.exp (-h * ∑ k, energy v L m fun i =>
              (Fin.cons ((Fin.cons x X : Fin (n + 1) → Plane) i) (Q i) : Fin (j + 1) → Plane) k)) =
        G fun i => (Fin.cons ((Fin.cons x X : Fin (n + 1) → Plane) i) (Q i) :
          Fin (j + 1) → Plane) := by
      intro Q
      rw [hG]
      simp only [pairSum_legEnergy, neg_mul, liftKernel_eq]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      funext _
      congr 1
      by_cases hi : π i = 0
      · simp [hi]
      · obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.2 hi
        simp [← hi']
    rw [ofReal_gridKernel (measurable_energy hv L m) (energy_nonneg v L m) hh]
    simp_rw [h2]
    have hm : Measurable fun Q : Fin (n + 1) → Fin j → Plane => G fun i =>
        (Fin.cons ((Fin.cons x X : Fin (n + 1) → Plane) i) (Q i) : Fin (j + 1) → Plane) :=
      hGm.comp (measurable_pi_iff.2 fun i => measurable_cons measurable_const (measurable_pi_apply i))
    rw [volume_pi, lintegral_pi_cons _ hm]
    simp_rw [cons_family]
    rfl
  simp_rw [h1]
  change _ = ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Plane, G (Fin.cons x' w)
    ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j)
  clear_value G
  rw [restrict_cell_pi, lintegral_startLegs x j hGc.lintegral_prod_right', lintegral_lintegral_swap]
  · refine lintegral_congr fun Q₀ => ?_
    have hm : Measurable fun w : Fin n → Fin (j + 1) → Plane =>
        G (Fin.cons (Fin.cons x Q₀ : Fin (j + 1) → Plane) w) :=
      hGc.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_family_planeLegs L hm).symm
  · have hm : Measurable fun p : ((Fin n → Plane) × (Fin j → Plane)) × (Fin n → Fin j → Plane) =>
        G (Fin.cons (Fin.cons x p.1.2 : Fin (j + 1) → Plane)
          fun i => (Fin.cons (p.1.1 i) (p.2 i) : Fin (j + 1) → Plane)) :=
      hGm.comp (measurable_cons (by fun_prop) (measurable_pi_iff.2 fun i => by fun_prop))
    exact (hm.lintegral_prod_right' (ν := volume)).aemeasurable

theorem lintegral_open_gridKernel_eq {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ}
    (hh : 0 < h) (m j n : ℕ) (π : Equiv.Perm (Fin (n + 1))) (x y : Plane) :
    ∑' u : Fin (n + 1) → Fin 2 → ℤ, ∫⁻ X in {X : Fin n → Plane | ∀ i, X i ∈ cell L},
        ENNReal.ofReal (gridKernel (energy v L m) h j (Fin.cons x X : Fin (n + 1) → Plane)
          fun i => (Fin.cons y X : Fin (n + 1) → Plane) (π i) + period L (u i)) =
      ∫⁻ x', ∫⁻ w : Fin n → Fin (j + 1) → Plane, (∏ i,
          if π i = 0 then endWeight L h y ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
          else ∑' u, liftKernel L h u ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
            ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane)))
          ∂(Measure.pi fun _ => planeLegs L j) ∂(startLegs x j) := by
  simp_rw [lintegral_open_lift hv hh]
  have hm : ∀ u : Fin (n + 1) → Fin 2 → ℤ,
      Measurable fun p : (Fin (j + 1) → Plane) × (Fin n → Fin (j + 1) → Plane) =>
      (∏ i, liftKernel L h (u i) ((Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) i)
        (if π i = 0 then fun _ => y else
          (Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane) (π i))) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m)
          (Fin.cons p.1 p.2 : Fin (n + 1) → Fin (j + 1) → Plane))) := fun u =>
    (measurable_openWeight hv L h m j n π y u).comp (measurable_cons measurable_fst measurable_snd)
  rw [← lintegral_tsum fun u => (hm u).lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun x' => ?_
  refine (lintegral_tsum fun u =>
    ((hm u).comp (measurable_const.prodMk measurable_id)).aemeasurable).symm.trans ?_
  refine lintegral_congr fun w => ?_
  simp only [Function.comp_apply, id]
  rw [ENNReal.tsum_mul_right, ← prod_tsum fun i u =>
    liftKernel L h u ((Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) i)
      (if π i = 0 then fun _ => y else (Fin.cons x' w : Fin (n + 1) → Fin (j + 1) → Plane) (π i))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

end BoseGas2D.Gas.Unfold
