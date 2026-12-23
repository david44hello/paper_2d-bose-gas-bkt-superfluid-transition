-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceTorus

/-!
# Densities with an exclusion

Expansion of the factors, change of one factor, and change of the names and of the lifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

variable {ι : Type} [Fintype ι]

/-! ### The indicator of the exclusion -/

open Classical in
/-- The indicator that the pairs with the relation `R` have a distance larger than `r₀`. -/
def apart (L r₀ : ℝ) (R : ι → ι → Prop) (y : ι → Plane) : ℝ≥0∞ :=
  if ∀ i i', R i i' → r₀ < torusNorm L (y i - y i') then 1 else 0

theorem apart_le_one (L r₀ : ℝ) (R : ι → ι → Prop) (y : ι → Plane) : apart L r₀ R y ≤ 1 := by
  unfold apart; split_ifs <;> simp

theorem measurable_apart (L r₀ : ℝ) (R : ι → ι → Prop) : Measurable (apart L r₀ R) := by
  classical
  unfold apart
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {y : ι → Plane | ∀ i i', R i i' → r₀ < torusNorm L (y i - y i')} =
      ⋂ i, ⋂ i', ⋂ _ : R i i', (fun y : ι → Plane => torusNorm L (y i - y i')) ⁻¹' Ioi r₀ := by
    ext; simp
  rw [this]
  exact .iInter fun i => .iInter fun i' => .iInter fun _ =>
    measurableSet_Ioi.preimage ((measurable_torusNorm L).comp (by fun_prop))

theorem apart_congr {L r₀ : ℝ} {R R' : ι → ι → Prop} {y y' : ι → Plane}
    (h : (∀ i i', R i i' → r₀ < torusNorm L (y i - y i')) ↔
      ∀ i i', R' i i' → r₀ < torusNorm L (y' i - y' i')) : apart L r₀ R y = apart L r₀ R' y' := by
  classical
  unfold apart
  exact if_congr h rfl rfl

theorem apart_mul (L r₀ : ℝ) (R R' : ι → ι → Prop) (y : ι → Plane) :
    apart L r₀ R y * apart L r₀ R' y = apart L r₀ (fun i i' => R i i' ∨ R' i i') y := by
  classical
  unfold apart
  have : (∀ i i', R i i' ∨ R' i i' → r₀ < torusNorm L (y i - y i')) ↔
      (∀ i i', R i i' → r₀ < torusNorm L (y i - y i')) ∧
        ∀ i i', R' i i' → r₀ < torusNorm L (y i - y i') := by
    constructor
    · exact fun h => ⟨fun i i' hR => h i i' (.inl hR), fun i i' hR => h i i' (.inr hR)⟩
    · rintro ⟨h1, h2⟩ i i' (hR | hR)
      exacts [h1 i i' hR, h2 i i' hR]
  simp only [this]
  split_ifs <;> simp_all

theorem apart_prod {V : Type*} (A : Finset V) (L r₀ : ℝ) (R : V → ι → ι → Prop) (y : ι → Plane) :
    ∏ v ∈ A, apart L r₀ (R v) y = apart L r₀ (fun i i' => ∃ v ∈ A, R v i i') y := by
  classical
  induction A using Finset.induction with
  | empty => simp [apart]
  | insert v A hv ih =>
    rw [Finset.prod_insert hv, ih, apart_mul]
    refine apart_congr ?_
    simp [or_imp, forall_and]

theorem exclusionDensity_eq (L r₀ : ℝ) (h : ι → Plane → ℝ≥0∞) (y : ι → Plane) :
    exclusionDensity L r₀ h y = apart L r₀ (fun i i' => i ≠ i') y * ∏ i, h i (y i) := by
  classical
  unfold exclusionDensity apart
  split_ifs <;> simp

theorem measurable_exclusionDensity (L r₀ : ℝ) {h : ι → Plane → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    Measurable (exclusionDensity L r₀ h) := by
  have : exclusionDensity L r₀ h =
      fun y => apart L r₀ (fun i i' => i ≠ i') y * ∏ i, h i (y i) :=
    funext (exclusionDensity_eq L r₀ h)
  rw [this]
  exact (measurable_apart L r₀ _).mul
    (Finset.measurable_prod _ fun i _ => (hh i).comp (measurable_pi_apply i))

/-! ### Expansion of the factors -/

theorem exclusionDensity_sum [DecidableEq ι] {A : Type*} [Fintype A] (L r₀ : ℝ)
    (h : ι → A → Plane → ℝ≥0∞) (y : ι → Plane) :
    exclusionDensity L r₀ (fun i x => ∑ a, h i a x) y =
      ∑ t : ι → A, exclusionDensity L r₀ (fun i => h i (t i)) y := by
  classical
  simp only [exclusionDensity_eq, ← Finset.mul_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem exclusionDensity_const_mul (L r₀ : ℝ) (w : ι → ℝ≥0∞) (h : ι → Plane → ℝ≥0∞) (y : ι → Plane) :
    exclusionDensity L r₀ (fun i x => w i * h i x) y =
      (∏ i, w i) * exclusionDensity L r₀ h y := by
  simp only [exclusionDensity_eq, Finset.prod_mul_distrib]
  ring

/-! ### New names and new lifts -/

theorem exclusionDensity_comp (L r₀ : ℝ) {h h' : ι → Plane → ℝ≥0∞} (σ : Equiv.Perm ι)
    (u : ι → Fin 2 → ℤ) (hh : ∀ i x, h i (x + period L (u i)) = h' (σ i) x) (y : ι → Plane) :
    exclusionDensity L r₀ h (fun i => y (σ i) + period L (u i)) = exclusionDensity L r₀ h' y := by
  rw [exclusionDensity_eq, exclusionDensity_eq]
  congr 1
  · refine apart_congr ?_
    simp only [torusNorm_sub_period]
    constructor
    · intro H i i' hne
      simpa using H (σ.symm i) (σ.symm i') (by simpa using hne)
    · intro H i i' hne
      exact H (σ i) (σ i') (by simpa using hne)
  · simp only [hh]
    exact Equiv.prod_comp σ fun i => h' i (y i)

/-- The change of the names and of the lifts preserves the volume. -/
theorem measurePreserving_relabel (σ : Equiv.Perm ι) (w : ι → Plane) :
    MeasurePreserving (fun (y : ι → Plane) i => y (σ i) + w i) := by
  have h1 := volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) σ.symm
  have h2 := measurePreserving_add_right (volume : Measure (ι → Plane)) w
  have e : (fun (y : ι → Plane) i => y (σ i) + w i) =
      (fun y => y + w) ∘ MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) σ.symm := by
    funext y i
    simp only [Function.comp, Pi.add_apply]
    congr 1
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => Plane) σ.symm y (σ i)
    simpa using this.symm
  rw [e]
  exact h2.comp h1

end BoseGas2D.Gas.Choice
