-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs
public import BoseGas2D.Planar.SpinProjectionNorm

/-!
# The averaged correlation as a squared projection norm

The disorder average of the Gibbs correlation equals the mean square of a conditional mean. Hence it
is real and nonnegative, it dominates the squared correlation of every bounded test, and it can only
decrease when noise is added or when observations are removed.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V} {w : UnitAddCircle → ℝ}

namespace Projection

/-- The density of independent noise on the edges. -/
def weight (E : Type*) [Fintype E] (w : UnitAddCircle → ℝ) (y : E → UnitAddCircle) : ℝ :=
  ∏ e, w (y e)

lemma continuous_noise (hw : IsNoise w) : Continuous w :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hw.smooth.continuous

lemma continuous_weight_noise (hw : IsNoise w) : Continuous (weight E w) := by
  have := continuous_noise hw
  unfold weight
  fun_prop

lemma weight_pos (hw : IsNoise w) (y : E → UnitAddCircle) : 0 < weight E w y :=
  Finset.prod_pos fun _ _ => hw.pos _

lemma integral_weight (hw : IsNoise w) : ∫ y, weight E w y = 1 := by
  unfold weight
  rw [integral_fintype_prod_volume_eq_prod (fun _ : E => w)]
  simp [hw.integral_eq_one]

omit [Fintype V] in
lemma spinWeight_eq (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) :
    spinWeight src tgt w ω σ = weight E w (ω - dgrad src tgt σ) := rfl

lemma partition_eq (ω : E → UnitAddCircle) :
    partition src tgt w ω = den src tgt (weight E w) ω := rfl

lemma gibbsCorr_eq (a b : V) (ω : E → UnitAddCircle) :
    gibbsCorr src tgt w a b ω =
      num src tgt (weight E w) a b ω / (den src tgt (weight E w) ω : ℂ) := rfl

lemma corr_eq_sqNorm (hw : IsNoise w) (a b : V) :
    corr src tgt w a b = sqNorm src tgt (weight E w) a b := by
  unfold corr sqNorm
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have h := den_pos (src := src) (tgt := tgt) (continuous_weight_noise hw) (weight_pos hw) ω
  simp only
  rw [gibbsCorr_eq, partition_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  field_simp

end Projection

open Projection

theorem averageCorr_eq_corr (hw : IsNoise w) (a b : V) :
    averageCorr src tgt w a b = (corr src tgt w a b : ℂ) := by
  rw [corr_eq_sqNorm hw, ← integral_ratio (continuous_weight_noise hw) (weight_pos hw)]
  rfl

theorem corr_nonneg (hw : IsNoise w) (a b : V) : 0 ≤ corr src tgt w a b := by
  rw [corr_eq_sqNorm hw]
  exact sqNorm_nonneg (continuous_weight_noise hw) (weight_pos hw) a b

theorem corr_le_one (hw : IsNoise w) (a b : V) : corr src tgt w a b ≤ 1 := by
  rw [corr_eq_sqNorm hw]
  exact sqNorm_le_one (continuous_weight_noise hw) (weight_pos hw) (integral_weight hw) a b

/-- The squared projection norm is at least the squared correlation of any test of modulus at most
one with the character `e(θ_b - θ_a)`. -/
theorem test_sq_le_corr (hw : IsNoise w) (a b : V) {U : (E → UnitAddCircle) → ℂ}
    (hU : Measurable U) (hU1 : ∀ y, ‖U y‖ ≤ 1) :
    ‖∫ θ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle,
        U (signal src tgt 0 0 θ ω) * (starRingEnd ℂ) (eTurn (θ b - θ a)) *
          ((∏ e, w (ω e) : ℝ) : ℂ)‖ ^ 2 ≤ corr src tgt w a b := by
  have h : ∀ (θ : V → UnitAddCircle) (ω : E → UnitAddCircle),
      signal src tgt 0 0 θ ω = dgrad src tgt θ + ω := fun θ ω => by
    funext e
    simp [signal, dgrad]
  simp only [h]
  rw [corr_eq_sqNorm hw]
  exact test_sq_le (continuous_weight_noise hw) (weight_pos hw) (integral_weight hw) a b hU hU1

/-- Added noise lowers the squared projection norm. -/
theorem corr_le_of_convolution {w' : UnitAddCircle → ℝ} (hw : IsNoise w) (hw' : IsNoise w')
    (κ : Measure UnitAddCircle) [IsProbabilityMeasure κ]
    (h : ∀ u, w' u = ∫ φ, w (u - φ) ∂κ) (a b : V) :
    corr src tgt w' a b ≤ corr src tgt w a b := by
  rw [corr_eq_sqNorm hw, corr_eq_sqNorm hw']
  refine sqNorm_le_of_convolution (continuous_weight_noise hw) (weight_pos hw)
    (Measure.pi fun _ => κ) (fun y => ?_) a b
  simp only [weight, h, Pi.sub_apply]
  exact (integral_fintype_prod_eq_prod fun e φ => w (y e - φ)).symm

/-- Fewer observations lower the squared projection norm. -/
theorem corr_le_of_subgraph {V' E' : Type*} [Fintype V'] [Fintype E'] {src' tgt' : E' → V'}
    (hw : IsNoise w) (iV : V' → V) (hiV : Function.Injective iV) (iE : E' → E)
    (hiE : Function.Injective iE) (hsrc : ∀ e, src (iE e) = iV (src' e))
    (htgt : ∀ e, tgt (iE e) = iV (tgt' e)) (a b : V') :
    corr src' tgt' w a b ≤ corr src tgt w (iV a) (iV b) := by
  classical
  have hprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  rw [corr_eq_sqNorm hw, corr_eq_sqNorm hw, ← sqNorm_subgraph (continuous_weight_noise hw)
    (weight_pos hw) hiV hiE hsrc htgt a b]
  -- uniform noise on the edges outside the smaller graph erases their observations
  let κ : E → Measure UnitAddCircle := fun e =>
    if e ∈ Set.range iE then Measure.dirac 0 else volume
  have hκ : ∀ e, IsProbabilityMeasure (κ e) := fun e => by
    simp only [κ]; split_ifs <;> infer_instance
  refine sqNorm_le_of_convolution (continuous_weight_noise hw) (weight_pos hw)
    (Measure.pi κ) (fun y => ?_) (iV a) (iV b)
  simp only [weight, Pi.sub_apply]
  rw [integral_fintype_prod_eq_prod fun e φ => w (y e - φ)]
  refine Fintype.prod_of_injective iE hiE _ _ (fun e he => ?_) fun e => ?_
  · simp only [κ, ite_eq_right he]
    rw [integral_sub_left_eq_self w volume (y e), hw.integral_eq_one]
  · simp only [κ, ite_eq_left (Set.mem_range_self e)]
    rw [integral_dirac, sub_zero]

end BoseGas2D.Planar
