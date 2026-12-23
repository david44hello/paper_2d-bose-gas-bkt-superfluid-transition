-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinProjection
public import BoseGas2D.Planar.SpinCurvature
public import BoseGas2D.Planar.VonMises

/-!
# Monotonicity in `β` and the limit along finite parts of the plane

The correlation with free boundary increases with the finite part, so it converges to its supremum.
It is nondecreasing in `β` since a smaller `β` means added noise.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set

namespace BoseGas2D.Planar

namespace Nishimori

section Graph

variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V} {w : UnitAddCircle → ℝ}

lemma averageCorr_re (hw : IsNoise w) (a b : V) :
    (averageCorr src tgt w a b).re = corr src tgt w a b := by
  rw [averageCorr_eq_corr hw, Complex.ofReal_re]

lemma averageCorr_im (hw : IsNoise w) (a b : V) : (averageCorr src tgt w a b).im = 0 := by
  rw [averageCorr_eq_corr hw, Complex.ofReal_im]

/-- A bound for the Gibbs correlation at every disorder bounds the average. -/
lemma corr_le_of_gibbsCorr_le (hw : IsNoise w) {a b : V} {K : ℝ}
    (h : ∀ ω, ‖gibbsCorr src tgt w a b ω‖ ≤ K) : corr src tgt w a b ≤ K := by
  have hi : Integrable fun ω : E → UnitAddCircle => K * ∏ e, w (ω e) :=
    (Projection.integrable_of_continuous (Projection.continuous_weight_noise hw) volume).const_mul K
  have h₁ : ‖averageCorr src tgt w a b‖ ≤ ∫ ω : E → UnitAddCircle, K * ∏ e, w (ω e) := by
    refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun ω => ?_)
    have hp : 0 ≤ ∏ e, w (ω e) := Finset.prod_nonneg fun _ _ => (hw.pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (h ω) hp
  have h₂ : ∫ ω : E → UnitAddCircle, ∏ e, w (ω e) = 1 := Projection.integral_weight hw
  rw [integral_const_mul, h₂, mul_one, averageCorr_eq_corr hw, Complex.norm_real] at h₁
  exact (le_abs_self _).trans h₁

lemma corr_mono {β₁ β₂ : ℝ} (h₀ : 0 ≤ β₁) (h : β₁ ≤ β₂) (a b : V) :
    corr src tgt (vonMises β₁) a b ≤ corr src tgt (vonMises β₂) a b := by
  obtain ⟨κ, hκ, H⟩ := vonMises_convolution h₀ h
  exact corr_le_of_convolution (isNoise_vonMises β₂) (isNoise_vonMises β₁) κ H a b

lemma curvature_mono {β₁ β₂ : ℝ} (h₀ : 0 ≤ β₁) (h : β₁ ≤ β₂) (g : E → ℝ) :
    curvature src tgt (vonMises β₁) g ≤ curvature src tgt (vonMises β₂) g := by
  obtain ⟨κ, hκ, H⟩ := vonMises_convolution h₀ h
  exact curvature_le_of_convolution (isNoise_vonMises β₂) (isNoise_vonMises β₁) κ H g

end Graph

/-! ### Finite parts of the plane -/

variable {w : UnitAddCircle → ℝ}

lemma boxAverageCorr_eq (hw : IsNoise w) (Λ : Finset Site) (a b : Site) :
    boxAverageCorr Λ w a b = (boxCorr Λ w a b : ℂ) := by
  unfold boxAverageCorr boxCorr
  split_ifs with h
  · exact averageCorr_eq_corr hw _ _
  · simp

/-- Bounds for the correlation pass to finite parts that miss a site. -/
lemma boxCorr_le {Λ : Finset Site} {a b : Site} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (ha : a ∈ Λ) (hb : b ∈ Λ), corr (boxSrc Λ) (boxTgt Λ) w ⟨a, ha⟩ ⟨b, hb⟩ ≤ K) :
    boxCorr Λ w a b ≤ K := by
  unfold boxCorr
  split_ifs with hab
  · exact h hab.1 hab.2
  · exact hK

lemma boxCorr_nonneg (hw : IsNoise w) (Λ : Finset Site) (a b : Site) : 0 ≤ boxCorr Λ w a b := by
  unfold boxCorr
  split_ifs with h
  · exact corr_nonneg hw _ _
  · exact le_rfl

lemma boxCorr_le_one (hw : IsNoise w) (Λ : Finset Site) (a b : Site) : boxCorr Λ w a b ≤ 1 :=
  boxCorr_le zero_le_one fun _ _ => corr_le_one hw _ _

lemma boxCorr_mono (hw : IsNoise w) (a b : Site) : Monotone fun Λ => boxCorr Λ w a b := by
  intro Λ Λ' hΛ
  refine boxCorr_le (boxCorr_nonneg hw Λ' a b) fun ha hb => ?_
  simp only
  rw [boxCorr, dite_eq_left ⟨hΛ ha, hΛ hb⟩]
  exact corr_le_of_subgraph (src := boxSrc Λ') (tgt := boxTgt Λ') hw
    (fun x : {x // x ∈ Λ} => (⟨x.1, hΛ x.2⟩ : {x // x ∈ Λ'}))
    (fun x y h => Subtype.ext (Subtype.mk.inj h))
    (fun e : BoxEdge Λ => (⟨e.1, hΛ e.2.1, hΛ e.2.2⟩ : BoxEdge Λ'))
    (fun x y h => Subtype.ext (Subtype.mk.inj h)) (fun _ => rfl) (fun _ => rfl) _ _

/-- The correlation of the whole plane. -/
def planeCorr (w : UnitAddCircle → ℝ) (a b : Site) : ℝ := ⨆ Λ : Finset Site, boxCorr Λ w a b

lemma bddAbove_boxCorr (hw : IsNoise w) (a b : Site) :
    BddAbove (range fun Λ : Finset Site => boxCorr Λ w a b) :=
  ⟨1, by rintro _ ⟨Λ, rfl⟩; exact boxCorr_le_one hw Λ a b⟩

lemma boxCorr_le_planeCorr (hw : IsNoise w) (Λ : Finset Site) (a b : Site) :
    boxCorr Λ w a b ≤ planeCorr w a b := le_ciSup (bddAbove_boxCorr hw a b) Λ

lemma planeCorr_nonneg (hw : IsNoise w) (a b : Site) : 0 ≤ planeCorr w a b :=
  (boxCorr_nonneg hw ∅ a b).trans (boxCorr_le_planeCorr hw ∅ a b)

lemma planeCorr_le {a b : Site} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (Λ : Finset Site) (ha : a ∈ Λ) (hb : b ∈ Λ),
      corr (boxSrc Λ) (boxTgt Λ) w ⟨a, ha⟩ ⟨b, hb⟩ ≤ K) : planeCorr w a b ≤ K :=
  ciSup_le fun Λ => boxCorr_le hK (h Λ)

theorem tendsto_boxAverageCorr (hw : IsNoise w) (a b : Site) :
    Tendsto (fun Λ : Finset Site => boxAverageCorr Λ w a b) atTop (𝓝 (planeCorr w a b : ℂ)) := by
  simp only [boxAverageCorr_eq hw]
  exact (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_atTop_ciSup (boxCorr_mono hw a b) (bddAbove_boxCorr hw a b))

theorem planeCorr_mono {β₁ β₂ : ℝ} (h₀ : 0 ≤ β₁) (h : β₁ ≤ β₂) (a b : Site) :
    planeCorr (vonMises β₁) a b ≤ planeCorr (vonMises β₂) a b := by
  have hw := isNoise_vonMises β₂
  refine planeCorr_le (planeCorr_nonneg hw a b) fun Λ ha hb => ?_
  refine (corr_mono h₀ h _ _).trans (le_trans (le_of_eq ?_) (boxCorr_le_planeCorr hw Λ a b))
  rw [boxCorr, dite_eq_left ⟨ha, hb⟩]

end Nishimori

end BoseGas2D.Planar
