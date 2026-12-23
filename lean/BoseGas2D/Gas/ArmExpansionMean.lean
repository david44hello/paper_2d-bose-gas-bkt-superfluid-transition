-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmExpansionWeight
import BoseGas2D.Gas.ArmExpansionTools

/-!
# The interaction of the arms as a product over the edges

Under the product of the laws of the single arms the interaction is almost surely a product over the
edges of the graph of near starts, and the mean defect of every edge is small.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ArmExpansion

/-- The choice of the small parameters. -/
theorem exists_small (K : ℕ) {q₁ η₀ : ℝ} (hq₁ : 0 < q₁) (hη₀ : 0 < η₀) : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η₀ ∧
    0 < η' ^ (1 / (4 + 4 * (K : ℝ))) ∧ η' ^ (1 / (4 + 4 * (K : ℝ))) ≤ 1 / 3 ∧
      3 * η' ^ (1 / (4 + 4 * (K : ℝ))) ≤ q₁ := by
  have ht : 0 < min q₁ 1 / 3 := by positivity
  have hp : (4 + 4 * K : ℕ) ≠ 0 := by omega
  have he : (1 / (4 + 4 * (K : ℝ))) = ((4 + 4 * K : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
  have hη : 0 < min η₀ ((min q₁ 1 / 3) ^ (4 + 4 * K)) := by positivity
  have hle : min η₀ ((min q₁ 1 / 3) ^ (4 + 4 * K)) ^ (1 / (4 + 4 * (K : ℝ))) ≤ min q₁ 1 / 3 := by
    rw [he]
    refine (Real.rpow_le_rpow hη.le (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    exact Real.pow_rpow_inv_natCast ht.le hp
  refine ⟨_, hη, min_le_left _ _, Real.rpow_pos_of_pos hη _, ?_, ?_⟩
  · linarith [min_le_right q₁ 1]
  · linarith [min_le_left q₁ 1]

variable {n j : ℕ} {v : ℝ → ℝ≥0∞} {N : ℕ} {s h r₀ B ε η : ℝ} {m : ℕ} {G : Finset (Fin n)}
  {c : Fin n → Fin (j + 1) → Plane} {a z : Fin n → Plane}

/-- Almost surely the interaction of the arms is a product over the edges. -/
theorem ae_exp_pairSum (hv : Measurable v) (hS : IsArmScale v N s h r₀ B ε η m j)
    (h0 : ∀ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i) ≠ 0) [DecidableEq G]
    [DecidableRel (nearGraph (N * s) (21 * s) fun i : G => a i).Adj] :
    ∀ᵐ w ∂Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i),
      Real.exp (-pairSum (legEnergy v (N * s) h m) w) =
        ∏ e ∈ (nearGraph (N * s) (21 * s) fun i : G => a i).edgeFinset,
          (1 - edgeDefect v (N * s) h m e w) := by
  have h1 : ∀ᵐ w ∂Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i),
      ∀ i : G, Confined (10 * s) (w i) ∧ w i 0 = a i := by
    refine ae_all_iff.2 fun i => ?_
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) (i := i)).eventually
        (ae_armLaw hv (h0 i) (armKernel_ne_top hS.step))
  filter_upwards [h1] with w hw
  rw [pairSum_eq_sum_edges (legEnergy v (N * s) h m) w (nearGraph (N * s) (21 * s) fun i : G => a i)
    (edgeEnergy v (N * s) h m w) (fun x y => edgeEnergy_mk v (N * s) h m w x y) ?_]
  · rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ => by rw [edgeDefect, sub_sub_cancel]
  · intro x y hxy hadj
    refine legEnergy_eq_zero m hS.range (hw x).1 (hw y).1 ?_
    rw [(hw x).2, (hw y).2]
    by_contra hle
    exact hadj (nearGraph_adj.2 ⟨hxy, not_lt.1 hle⟩)

theorem lintegral_exp_pairSum (hv : Measurable v) (hS : IsArmScale v N s h r₀ B ε η m j)
    (h0 : ∀ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i) ≠ 0) [DecidableEq G]
    [DecidableRel (nearGraph (N * s) (21 * s) fun i : G => a i).Adj] :
    ∫⁻ w, ENNReal.ofReal (Real.exp (-pairSum (legEnergy v (N * s) h m) w))
        ∂(Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) =
      ENNReal.ofReal (∫ w, ∏ e ∈ (nearGraph (N * s) (21 * s) fun i : G => a i).edgeFinset,
        (1 - edgeDefect v (N * s) h m e w)
          ∂Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) := by
  have hm : ∀ e : Sym2 G, Measurable fun w : G → Fin (j + 1) → Plane =>
      1 - edgeDefect v (N * s) h m e w := fun e =>
    measurable_const.sub (measurable_edgeDefect hv (N * s) h m e)
  have h01 : ∀ (e : Sym2 G) (w : G → Fin (j + 1) → Plane), 0 ≤ 1 - edgeDefect v (N * s) h m e w ∧
      1 - edgeDefect v (N * s) h m e w ≤ 1 := fun e w => by
    have h2 := edgeDefect_mem v (N * s) hS.step.le m e w
    constructor <;> linarith [h2.1, h2.2]
  rw [ofReal_integral_eq_lintegral_ofReal (Expansion.integrable_prod_edges _ hm h01 _)
    (Filter.Eventually.of_forall fun w => (Expansion.prod_edges_mem h01 _ w).1)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_exp_pairSum hv hS h0] with w hw
  rw [hw]

theorem measurable_pairWeight (hv : Measurable v) (L h : ℝ) (m : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] : Measurable fun w : V → Fin (j + 1) → Plane =>
      ENNReal.ofReal (Real.exp (-pairSum (legEnergy v L h m) w)) := by
  have h1 : Measurable fun w : V → Fin (j + 1) → Plane => pairSum (legEnergy v L h m) w := by
    unfold pairSum
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun x _ =>
      Finset.measurable_fun_sum _ fun y _ => ?_) _
    split_ifs
    · exact measurable_const
    · exact measurable_interaction hv L h m (measurable_pi_apply x) (measurable_pi_apply y)
  exact (Real.measurable_exp.comp h1.neg).ennreal_ofReal

/-- The integral over the arms is the product of the kernels times the mean of the product over the
edges. -/
theorem lintegral_arms_eq (hv : Measurable v) (hS : IsArmScale v N s h r₀ B ε η m j)
    (h0 : ∀ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i) ≠ 0) [DecidableEq G]
    [DecidableRel (nearGraph (N * s) (21 * s) fun i : G => a i).Adj] :
    ∫⁻ w : G → Fin (j + 1) → Plane, (∏ i : G, armDensity v (N * s) h m s Gᶜ c (z i) (w i)) *
        ENNReal.ofReal (Real.exp (-pairSum (legEnergy v (N * s) h m) w))
          ∂(Measure.pi fun i : G => startLegs (a i) j) =
      (∏ i : G, armKernel v (N * s) h m s Gᶜ c (a i) (z i)) *
        ENNReal.ofReal (∫ w, ∏ e ∈ (nearGraph (N * s) (21 * s) fun i : G => a i).edgeFinset,
          (1 - edgeDefect v (N * s) h m e w)
            ∂Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) := by
  have hd : ∀ i : G, Measurable (armDensity v (N * s) h m s Gᶜ c (z i)) := fun i =>
    measurable_armDensity hv (N * s) h m s Gᶜ measurable_const measurable_const measurable_id
  have hP : (fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) =
      fun i : G => (armKernel v (N * s) h m s Gᶜ c (a i) (z i))⁻¹ •
        (startLegs (a i) j).withDensity (armDensity v (N * s) h m s Gᶜ c (z i)) :=
    funext fun i => armLaw_of_good (h0 i) (armKernel_ne_top hS.step)
  rw [← lintegral_exp_pairSum hv hS h0, hP]
  exact lintegral_prod_mul (fun i : G => startLegs (a i) j) hd
    (fun i => lintegral_armDensity v (N * s) h m s Gᶜ c (a i) (z i)) h0
    (fun i => armKernel_ne_top hS.step) (measurable_pairWeight hv (N * s) h m)

/-- The mean defect of an edge. -/
theorem integral_edgeDefect_le (hv : Measurable v) (hη : 0 ≤ η) (hS : IsArmScale v N s h r₀ B ε η m j)
    (hgood : ∀ i ∈ G, ‖z i - a i‖ ≤ 6 * s ∧ ENNReal.ofReal (heat ((j + 1) * h) (z i - a i) / 2) ≤
      armKernel v (N * s) h m s Gᶜ c (a i) (z i))
    (hsep : ∀ i ∈ G, ∀ i' ∈ G, i ≠ i' →
      r₀ < torusNorm (N * s) (a i - a i') ∧ r₀ < torusNorm (N * s) (z i - z i'))
    {x y : G} (hxy : x ≠ y) :
    ∫ w, edgeDefect v (N * s) h m s(x, y) w
      ∂(Measure.pi fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) ≤ 4 * η := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun w => (edgeDefect_mem v (N * s) hS.step.le m s(x, y) w).1)
    (measurable_edgeDefect hv (N * s) h m s(x, y)).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hne : (x : Fin n) ≠ y := fun he => hxy (Subtype.ext he)
  have h1 := lintegral_pi_pair (fun i : G => armLaw v (N * s) h m s Gᶜ c (a i) (z i)) hxy
    (measurable_defect hv (N * s) h m j)
  refine (le_of_eq h1).trans ?_
  exact lintegral_defect_le hv hS (hgood x x.2).1 (hgood y y.2).1 (hgood x x.2).2 (hgood y y.2).2
    (hsep x x.2 y y.2 hne).1 (hsep x x.2 y y.2 hne).2

end BoseGas2D.Gas.ArmExpansion
