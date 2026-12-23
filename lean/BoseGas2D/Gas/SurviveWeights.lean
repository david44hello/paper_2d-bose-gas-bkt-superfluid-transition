-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveGood
public import BoseGas2D.Gas.LoopGas

/-!
# The weight of the arms of one side, split into the legs in `G` and the other legs
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Unfold

variable {ι : Type} [Fintype ι] [DecidableEq ι] {j : ℕ}

section Pairs

variable {S : Type*} {E : S → S → ℝ}

theorem pairSum_restrict (G : Finset ι) (w : ι → S) : pairSum E (fun i : G => w i) =
    2⁻¹ * ∑ i ∈ G, ∑ i' ∈ G, if i = i' then 0 else E (w i) (w i') := by
  unfold pairSum
  congr 1
  rw [← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort G]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [Subtype.ext_iff]

/-- The pairs in `G`, the pairs outside `G` and the mixed pairs. -/
theorem pairSum_split (hEs : ∀ w w', E w w' = E w' w) (G : Finset ι) (w : ι → S) :
    pairSum E w = pairSum E (fun i : G => w i) + pairSum E (fun i : (Gᶜ : Finset ι) => w i) +
      ∑ i ∈ G, ∑ i' ∈ Gᶜ, E (w i) (w i') := by
  rw [pairSum_restrict, pairSum_restrict]
  unfold pairSum
  have h1 : ∀ f : ι → ι → ℝ, ∑ i, ∑ i', f i i' =
      (∑ i ∈ G, ∑ i' ∈ G, f i i' + ∑ i ∈ G, ∑ i' ∈ Gᶜ, f i i') +
        (∑ i ∈ Gᶜ, ∑ i' ∈ G, f i i' + ∑ i ∈ Gᶜ, ∑ i' ∈ Gᶜ, f i i') := by
    intro f
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_sum_compl G]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_sum_compl G _).symm
  have h2 : ∑ i ∈ G, ∑ i' ∈ Gᶜ, (if i = i' then 0 else E (w i) (w i')) =
      ∑ i ∈ G, ∑ i' ∈ Gᶜ, E (w i) (w i') :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' =>
      if_neg (ne_of_mem_of_not_mem hi (Finset.mem_compl.1 hi'))
  have h3 : ∑ i ∈ Gᶜ, ∑ i' ∈ G, (if i = i' then 0 else E (w i) (w i')) =
      ∑ i ∈ G, ∑ i' ∈ Gᶜ, E (w i) (w i') := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => by
      rw [if_neg (ne_of_mem_of_not_mem hi (Finset.mem_compl.1 hi')).symm, hEs]
  rw [h1, h2, h3]
  ring

end Pairs

/-- The weight of the arms outside `G`. -/
def outWeight (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (G : Finset ι) (w : ι → Fin (j + 1) → Plane)
    (Y : ι → Plane) : ℝ≥0∞ :=
  (∏ i ∈ Gᶜ, legKernel (heat h) (w i) fun _ => Y i) *
    ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) fun i : (Gᶜ : Finset ι) => w i))

open Classical in
/-- The weight of the confined arms in `G` in the environment `c`. -/
def inWeight (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (G : Finset ι) (c : ι → Fin (j + 1) → Plane)
    (Y : ι → Plane) (w : G → Fin (j + 1) → Plane) : ℝ≥0∞ :=
  (∏ i, legKernel (heat h) (w i) (fun _ => Y i) *
      if Confined (10 * s) (w i) then
        ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w i) (c i'))) else 0) *
    ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w))

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m : ℕ} {s : ℝ} {G : Finset ι}

theorem outWeight_congr {w w' : ι → Fin (j + 1) → Plane} {Y Y' : ι → Plane} (hw : ∀ i ∉ G, w i = w' i)
    (hY : ∀ i ∉ G, Y i = Y' i) : outWeight v L h m G w Y = outWeight v L h m G w' Y' := by
  unfold outWeight
  have h1 : (fun i : (Gᶜ : Finset ι) => w i) = fun i : (Gᶜ : Finset ι) => w' i :=
    funext fun i => hw i (Finset.mem_compl.1 i.2)
  rw [h1]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [hw i (Finset.mem_compl.1 hi), hY i (Finset.mem_compl.1 hi)]

theorem inWeight_congr {c c' : ι → Fin (j + 1) → Plane} (hc : ∀ i ∉ G, c i = c' i) (Y : ι → Plane)
    (w : G → Fin (j + 1) → Plane) : inWeight v L h m s G c Y w = inWeight v L h m s G c' Y w := by
  have h1 : ∀ i : G, ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w i) (c i'))) =
      ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w i) (c' i'))) := fun i =>
    Finset.prod_congr rfl fun i' hi' => by rw [hc i' (Finset.mem_compl.1 hi')]
  unfold inWeight
  simp only [h1]

theorem inWeight_of_confined {c : ι → Fin (j + 1) → Plane} {Y : ι → Plane} {w : G → Fin (j + 1) → Plane}
    (hw : ∀ i, Confined (10 * s) (w i)) : inWeight v L h m s G c Y w =
      (∏ i, legKernel (heat h) (w i) (fun _ => Y i) *
        ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w i) (c i')))) *
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := by
  unfold inWeight
  refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) rfl
  rw [if_pos (hw i)]

/-- The weight of all arms, if the arms in `G` are confined. -/
theorem pathWeight_split {w : ι → Fin (j + 1) → Plane} (hw : ∀ i ∈ G, Confined (10 * s) (w i))
    (Y : ι → Plane) : Cut.pathWeight (energy v L m) h w Y =
      outWeight v L h m G w Y * inWeight v L h m s G w Y fun i => w i := by
  have h1 : -h * ∑ k, energy v L m (fun i => w i k) = -pairSum (legEnergy v L h m) w := by
    rw [pairSum_legEnergy, neg_mul]
  rw [inWeight_of_confined fun i : G => hw i i.2]
  unfold Cut.pathWeight outWeight
  rw [h1, pairSum_split (legEnergy_comm v L h m) G w]
  rw [Finset.prod_mul_distrib,Finset.prod_coe_sort G fun i => legKernel (heat h) (w i) fun _ => Y i,
    Finset.prod_coe_sort G fun i => ∏ i' ∈ Gᶜ, ENNReal.ofReal (Real.exp (-legEnergy v L h m (w i) (w i'))),
    ← Finset.prod_mul_prod_compl G, neg_add, neg_add, Real.exp_add, Real.exp_add,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_exp_neg_sum]
  simp_rw [ofReal_exp_neg_sum]
  ring

theorem inWeight_eq_zero {c : ι → Fin (j + 1) → Plane} {Y : ι → Plane} {w : G → Fin (j + 1) → Plane}
    (hw : ¬∀ i, Confined (10 * s) (w i)) : inWeight v L h m s G c Y w = 0 := by
  push Not at hw
  obtain ⟨i, hi⟩ := hw
  unfold inWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi, mul_zero]), zero_mul]

theorem measurable_outWeight {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ) (m : ℕ)
    (G : Finset ι) {w : γ → ι → Fin (j + 1) → Plane} (hw : Measurable w) {Y : γ → ι → Plane}
    (hY : Measurable Y) : Measurable fun x => outWeight v L h m G (w x) (Y x) := by
  unfold outWeight
  refine (Finset.measurable_fun_prod _ fun i _ => by fun_prop).mul ?_
  exact (Real.measurable_exp.comp ((Unfold.measurable_pairSum hv L h m).comp
    (f := fun x => fun i : (Gᶜ : Finset ι) => w x i) (by fun_prop)).neg).ennreal_ofReal

theorem measurable_inWeight {γ : Type*} [MeasurableSpace γ] (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (G : Finset ι) {c : γ → ι → Fin (j + 1) → Plane} (hc : Measurable c) (Y : ι → Plane)
    {w : γ → G → Fin (j + 1) → Plane} (hw : Measurable w) :
    Measurable fun x => inWeight v L h m s G (c x) Y (w x) := by
  unfold inWeight
  refine (Finset.measurable_fun_prod _ fun i _ => ?_).mul ?_
  · exact Measurable.mul (by fun_prop) (measurable_armFactor hv L h m s Gᶜ hc (by fun_prop))
  · exact (Real.measurable_exp.comp ((Unfold.measurable_pairSum hv L h m).comp hw).neg).ennreal_ofReal

end BoseGas2D.Gas.Survive
