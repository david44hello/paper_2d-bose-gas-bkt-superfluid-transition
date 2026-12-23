-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Legs

/-!
# Measurability and symmetry of the weights of legs
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

theorem measurable_heat (t : ℝ) : Measurable (heat t) := by
  unfold heat; fun_prop

theorem heat_nonneg {t : ℝ} (ht : 0 ≤ t) (z : Plane) : 0 ≤ heat t z := by
  unfold heat; positivity

theorem measurable_torusNorm (L : ℝ) : Measurable (torusNorm L) := by
  unfold torusNorm
  exact Measurable.iInf fun u => by fun_prop

theorem period_neg (L : ℝ) (u : Fin 2 → ℤ) : period L (-u) = -period L u := by
  ext i; simp [period]

theorem torusNorm_neg (L : ℝ) (z : Plane) : torusNorm L (-z) = torusNorm L z := by
  unfold torusNorm
  rw [← (Equiv.neg (Fin 2 → ℤ)).iInf_comp]
  refine iInf_congr fun u => ?_
  rw [Equiv.neg_apply, period_neg, ← neg_add, norm_neg]

theorem measurable_nextPoint {j : ℕ} (k : Fin (j + 1)) :
    Measurable fun p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) => nextPoint p.1 p.2 k := by
  unfold nextPoint
  split_ifs <;> fun_prop

theorem measurable_legKernel {q : Plane → ℝ} (hq : Measurable q) (j : ℕ) :
    Measurable (Function.uncurry (legKernel (j := j) q)) := by
  unfold legKernel Function.uncurry
  refine Finset.measurable_prod _ fun k _ => ENNReal.measurable_ofReal.comp (hq.comp ?_)
  exact (measurable_nextPoint k).sub (by fun_prop)

theorem measurable_shift (L : ℝ) (j : ℕ) (u : Fin 2 → ℤ) :
    Measurable fun p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) =>
      (p.1, fun k => p.2 k + period L u) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun k =>
    ((measurable_pi_apply k).comp measurable_snd).add_const _)

theorem uncurry_liftKernel (L h : ℝ) (j : ℕ) (u : Fin 2 → ℤ) :
    Function.uncurry (liftKernel (j := j) L h u) = Function.uncurry (legKernel (j := j) (heat h)) ∘
      fun p => (p.1, fun k => p.2 k + period L u) := by
  funext p; rfl

theorem measurable_liftKernel (L h : ℝ) (j : ℕ) (u : Fin 2 → ℤ) :
    Measurable (Function.uncurry (liftKernel (j := j) L h u)) := by
  rw [uncurry_liftKernel]
  exact (measurable_legKernel (measurable_heat h) j).comp (measurable_shift L j u)

theorem measurable_tsum_liftKernel (L h : ℝ) (j : ℕ) :
    Measurable (Function.uncurry fun w w' : Fin (j + 1) → Plane => ∑' u, liftKernel L h u w w') := by
  have heq : (Function.uncurry fun w w' : Fin (j + 1) → Plane => ∑' u, liftKernel L h u w w') =
      fun p => ∑' u, Function.uncurry (liftKernel (j := j) L h u) p := by
    funext p; rfl
  rw [heq]
  exact Measurable.ennreal_tsum fun u => measurable_liftKernel L h j u

theorem measurable_endWeight (L h : ℝ) (y : Plane) (j : ℕ) :
    Measurable (endWeight (j := j) L h y) := by
  have hpair : Measurable fun w : Fin (j + 1) → Plane => (w, fun _ : Fin (j + 1) => y) :=
    measurable_id.prodMk measurable_const
  have heq : endWeight (j := j) L h y =
      fun w => ∑' u, (Function.uncurry (liftKernel (j := j) L h u) ∘
        fun w : Fin (j + 1) → Plane => (w, fun _ : Fin (j + 1) => y)) w := by
    funext w; rfl
  rw [heq]
  exact Measurable.ennreal_tsum fun u => (measurable_liftKernel L h j u).comp hpair

theorem measurable_legEnergy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ) :
    Measurable (Function.uncurry (legEnergy (j := j) v L h m)) := by
  unfold legEnergy Function.uncurry
  refine Measurable.const_mul (Finset.measurable_sum _ fun k _ => ?_) h
  exact ((hv.comp ((measurable_torusNorm L).comp (by fun_prop))).min measurable_const).ennreal_toReal

theorem legEnergy_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {j : ℕ}
    (w w' : Fin (j + 1) → Plane) : 0 ≤ legEnergy v L h m w w' :=
  mul_nonneg hh (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem legEnergy_comm (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {j : ℕ}
    (w w' : Fin (j + 1) → Plane) : legEnergy v L h m w w' = legEnergy v L h m w' w := by
  unfold legEnergy
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← torusNorm_neg, neg_sub]

instance (L : ℝ) (j : ℕ) : SigmaFinite (cellLegs L j) := by
  unfold cellLegs; infer_instance

instance (L : ℝ) (j : ℕ) : SigmaFinite (planeLegs L j) := by
  haveI : ∀ k : Fin (j + 1), SigmaFinite
      (if k = 0 then (volume : Measure Plane).restrict (cell L) else volume) := fun k => by
    split_ifs <;> infer_instance
  unfold planeLegs; infer_instance

instance (x : Plane) (j : ℕ) : SigmaFinite (startLegs x j) := by
  haveI : ∀ k : Fin (j + 1), SigmaFinite (if k = 0 then Measure.dirac x else volume) := fun k => by
    split_ifs <;> infer_instance
  unfold startLegs; infer_instance

theorem part_zero {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    (M : S → S → ℝ≥0∞) (E : S → S → ℝ) : part ν M E 0 = 1 := by
  simp [part, links, pairSum]

end BoseGas2D.Gas
