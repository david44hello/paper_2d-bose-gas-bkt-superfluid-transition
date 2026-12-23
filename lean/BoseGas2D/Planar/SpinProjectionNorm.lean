-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs

/-!
# The squared projection norm for a general law of the edge noise

Here the noise on the edges has any continuous positive density `W` on the product of circles, so
that added noise and removed observations are both convolutions. The numerator and the denominator
of the conditional mean of `e(θ_b - θ_a)` given `∇θ + ω` are continuous functions of the observation.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace BoseGas2D.Planar

namespace Projection

/-- The uniform law on the circle has total mass one. -/
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-! ### Continuous functions on compact spaces -/

lemma integrable_of_continuous {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    [SecondCountableTopologyEither X F] {f : X → F} (hf : Continuous f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma continuous_integral {X Y F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopologyEither Y F] (μ : Measure Y) [IsFiniteMeasure μ] {f : X → Y → F}
    (hf : Continuous (uncurry f)) : Continuous fun x => ∫ y, f x y ∂μ := by
  have h := continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ
  simpa only [Measure.restrict_univ] using h

lemma integral_pos_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 < f x) (μ : Measure X) [IsProbabilityMeasure μ] : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le) (integrable_of_continuous hf μ)]
  have : support f = Set.univ := Set.eq_univ_of_forall fun x => (hpos x).ne'
  rw [this, measure_univ]
  exact one_pos

/-- The function `|N|²/Z` is jointly convex: the Cauchy-Schwarz inequality for averages. -/
lemma norm_integral_sq_div_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {N : X → ℂ}
    {Z : X → ℝ} (hN : Integrable N μ) (hZ : Integrable Z μ) (hpos : ∀ x, 0 < Z x)
    (hq : Integrable (fun x => ‖N x‖ ^ 2 / Z x) μ) (hZ0 : 0 < ∫ x, Z x ∂μ) :
    ‖∫ x, N x ∂μ‖ ^ 2 / ∫ x, Z x ∂μ ≤ ∫ x, ‖N x‖ ^ 2 / Z x ∂μ := by
  set A := ‖∫ x, N x ∂μ‖ with hA
  set B := ∫ x, Z x ∂μ with hB
  set r := A / B with hr
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hZ0.le
  have h₁ : ∫ x, (2 * r * ‖N x‖ - r ^ 2 * Z x) ∂μ ≤ ∫ x, ‖N x‖ ^ 2 / Z x ∂μ := by
    refine integral_mono ((hN.norm.const_mul _).sub (hZ.const_mul _)) hq fun x => ?_
    have hx := hpos x
    simp only
    rw [le_div_iff₀ hx]
    nlinarith [sq_nonneg (‖N x‖ - r * Z x)]
  rw [integral_sub (hN.norm.const_mul _) (hZ.const_mul _), integral_const_mul,
    integral_const_mul, ← hB] at h₁
  have h₂ : A ≤ ∫ x, ‖N x‖ ∂μ := norm_integral_le_integral_norm _
  have h₃ : 2 * r * A ≤ 2 * r * ∫ x, ‖N x‖ ∂μ := mul_le_mul_of_nonneg_left h₂ (by positivity)
  have h₄ : A ^ 2 / B = 2 * r * A - r ^ 2 * B := by
    rw [hr]; field_simp; ring
  linarith

/-! ### The character -/

lemma continuous_eTurn : Continuous eTurn :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

lemma norm_eTurn (s : UnitAddCircle) : ‖eTurn s‖ = 1 := Circle.norm_coe _

lemma eTurn_add (s t : UnitAddCircle) : eTurn (s + t) = eTurn s * eTurn t := by
  simp [eTurn, AddCircle.toCircle_add]

lemma conj_mul_eTurn (s : UnitAddCircle) : (starRingEnd ℂ) (eTurn s) * eTurn s = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eTurn]; simp

/-! ### Observations with a general noise density -/

section Graph

variable {V E : Type*} (src tgt : E → V)

/-- The gradient of a phase configuration. -/
def dgrad (θ : V → UnitAddCircle) : E → UnitAddCircle := fun e => θ (tgt e) - θ (src e)

lemma dgrad_add (θ σ : V → UnitAddCircle) :
    dgrad src tgt (θ + σ) = dgrad src tgt θ + dgrad src tgt σ := by
  funext e; simp only [dgrad, Pi.add_apply]; abel

lemma continuous_dgrad : Continuous (dgrad src tgt) := by unfold dgrad; fun_prop

variable [Fintype V] [Fintype E] (W : (E → UnitAddCircle) → ℝ)

/-- The integral of the character against the law of the phases and the observation. -/
def num (a b : V) (y : E → UnitAddCircle) : ℂ :=
  ∫ σ : V → UnitAddCircle, eTurn (σ b - σ a) * (W (y - dgrad src tgt σ) : ℂ)

/-- The density of the observation. -/
def den (y : E → UnitAddCircle) : ℝ := ∫ σ : V → UnitAddCircle, W (y - dgrad src tgt σ)

/-- The squared norm of the conditional mean of the character. -/
def sqNorm (a b : V) : ℝ :=
  ∫ y : E → UnitAddCircle, ‖num src tgt W a b y‖ ^ 2 / den src tgt W y

variable {W} {src tgt}

omit [Fintype V] [Fintype E] in
lemma continuous_integrand (hW : Continuous W) (a b : V) :
    Continuous (uncurry fun (y : E → UnitAddCircle) (σ : V → UnitAddCircle) =>
      eTurn (σ b - σ a) * (W (y - dgrad src tgt σ) : ℂ)) := by
  have := continuous_eTurn
  have := continuous_dgrad src tgt
  unfold uncurry
  fun_prop

omit [Fintype V] [Fintype E] in
lemma continuous_weight(hW : Continuous W) :
    Continuous (uncurry fun (y : E → UnitAddCircle) (σ : V → UnitAddCircle) =>
      W (y - dgrad src tgt σ)) := by
  have := continuous_dgrad src tgt
  unfold uncurry
  fun_prop

lemma continuous_num (hW : Continuous W) (a b : V) : Continuous (num src tgt W a b) :=
  continuous_integral volume (continuous_integrand hW a b)

lemma continuous_den (hW : Continuous W) : Continuous (den src tgt W) :=
  continuous_integral volume (continuous_weight hW)

omit [Fintype E] in
lemma den_pos (hW : Continuous W) (hpos : ∀ y, 0 < W y) (y : E → UnitAddCircle) :
    0 < den src tgt W y :=
  integral_pos_of_continuous ((continuous_weight hW).comp (Continuous.prodMk_right y))
    (fun _ => hpos _) volume

omit [Fintype E] in
lemma norm_num_le_den (hpos : ∀ y, 0 < W y) (a b : V) (y : E → UnitAddCircle) :
    ‖num src tgt W a b y‖ ≤ den src tgt W y := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [norm_mul, norm_eTurn, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hpos _)]

lemma continuous_ratio (hW : Continuous W) (hpos : ∀ y, 0 < W y) (a b : V) :
    Continuous fun y => ‖num src tgt W a b y‖ ^ 2 / den src tgt W y :=
  ((continuous_num hW a b).norm.pow 2).div (continuous_den hW) fun y => (den_pos hW hpos y).ne'

/-- The observation has total mass equal to the total mass of the noise. -/
lemma integral_den (hW : Continuous W) : ∫ y, den src tgt W y = ∫ y, W y := by
  unfold den
  rw [integral_integral_swap (integrable_of_continuous (continuous_weight hW) _)]
  have : ∀ σ : V → UnitAddCircle, ∫ y, W (y - dgrad src tgt σ) = ∫ y, W y := fun σ =>
    integral_sub_right_eq_self W _
  simp [this]

omit [Fintype E] in
/-- Gauge covariance of the numerator. -/
lemma num_dgrad_add (a b : V) (θ : V → UnitAddCircle) (y : E → UnitAddCircle) :
    num src tgt W a b (dgrad src tgt θ + y) = eTurn (θ b - θ a) * num src tgt W a b y := by
  unfold num
  rw [← integral_add_right_eq_self _ θ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only
  rw [dgrad_add, ← mul_assoc, ← eTurn_add]
  congr 2
  · simp only [Pi.add_apply]; abel
  · congr 1; abel

omit [Fintype E] in
/-- Gauge invariance of the density of the observation. -/
lemma den_dgrad_add (θ : V → UnitAddCircle) (y : E → UnitAddCircle) :
    den src tgt W (dgrad src tgt θ + y) = den src tgt W y := by
  unfold den
  rw [← integral_add_right_eq_self _ θ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only
  rw [dgrad_add]
  congr 1; abel

/-- The joint law of the phases and the observation `∇θ + ω`. -/
lemma integral_observation (hW : Continuous W)
    {F : (V → UnitAddCircle) → (E → UnitAddCircle) → ℂ} (hF : Measurable (uncurry F))
    {C : ℝ} (hC : ∀ θ y, ‖F θ y‖ ≤ C) :
    ∫ θ, ∫ ω, F θ (dgrad src tgt θ + ω) * (W ω : ℂ) =
      ∫ y, ∫ θ, F θ y * (W (y - dgrad src tgt θ) : ℂ) := by
  have h₁ : ∀ θ, ∫ ω, F θ (dgrad src tgt θ + ω) * (W ω : ℂ) =
      ∫ y, F θ y * (W (y - dgrad src tgt θ) : ℂ) := fun θ => by
    rw [← integral_sub_right_eq_self _ (dgrad src tgt θ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [add_sub_cancel]
  simp only [h₁]
  refine integral_integral_swap ?_
  have hc : Continuous fun q : (V → UnitAddCircle) × (E → UnitAddCircle) =>
      ((W (q.2 - dgrad src tgt q.1) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_weight hW).comp continuous_swap)
  exact (integrable_of_continuous hc _).bdd_mul hF.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q => hC q.1 q.2)

omit [Fintype E] in
lemma conj_num (a b : V) (y : E → UnitAddCircle) :
    (starRingEnd ℂ) (num src tgt W a b y) =
      ∫ θ, (starRingEnd ℂ) (eTurn (θ b - θ a)) * (W (y - dgrad src tgt θ) : ℂ) := by
  unfold num
  rw [← integral_conj]
  simp

/-- The mean of the conditional expectation under the noise alone is the squared norm. -/
theorem integral_ratio (hW : Continuous W) (hpos : ∀ y, 0 < W y) (a b : V) :
    ∫ ω, num src tgt W a b ω / (den src tgt W ω : ℂ) * (W ω : ℂ) =
      (sqNorm src tgt W a b : ℂ) := by
  have hden : ∀ y, (den src tgt W y : ℂ) ≠ 0 := fun y =>
    Complex.ofReal_ne_zero.2 (den_pos hW hpos y).ne'
  set R : (E → UnitAddCircle) → ℂ := fun y => num src tgt W a b y / (den src tgt W y : ℂ) with hR
  have hRc : Continuous R := (continuous_num hW a b).div
    (Complex.continuous_ofReal.comp (continuous_den hW)) hden
  have hR1 : ∀ y, ‖R y‖ ≤ 1 := fun y => by
    have h := den_pos (src := src) (tgt := tgt) hW hpos y
    rw [hR, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h, div_le_one h]
    exact norm_num_le_den hpos a b y
  have hchar : Continuous fun θ : V → UnitAddCircle => (starRingEnd ℂ) (eTurn (θ b - θ a)) :=
    Complex.continuous_conj.comp (continuous_eTurn.comp (by fun_prop))
  have h₁ : ∀ θ : V → UnitAddCircle, ∫ ω, R ω * (W ω : ℂ) =
      ∫ ω, ((starRingEnd ℂ) (eTurn (θ b - θ a)) * R (dgrad src tgt θ + ω)) * (W ω : ℂ) := by
    intro θ
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [hR]
    rw [num_dgrad_add, den_dgrad_add, mul_div_assoc, ← mul_assoc, conj_mul_eTurn, one_mul]
  have h₂ : ∫ ω, R ω * (W ω : ℂ) = ∫ θ : V → UnitAddCircle, ∫ ω,
      ((starRingEnd ℂ) (eTurn (θ b - θ a)) * R (dgrad src tgt θ + ω)) * (W ω : ℂ) := by
    simp only [← h₁]; simp
  rw [h₂, integral_observation hW (C := 1)
    (F := fun θ y => (starRingEnd ℂ) (eTurn (θ b - θ a)) * R y)
    ((hchar.comp continuous_fst).mul (hRc.comp continuous_snd)).measurable
    fun θ y => by simpa [norm_eTurn] using hR1 y]
  rw [sqNorm, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h₃ : ∫ θ : V → UnitAddCircle,
      (starRingEnd ℂ) (eTurn (θ b - θ a)) * R y * (W (y - dgrad src tgt θ) : ℂ) =
      R y * (starRingEnd ℂ) (num src tgt W a b y) := by
    rw [conj_num, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    ring
  simp only
  rw [h₃, hR]
  simp only
  rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]

lemma sqNorm_nonneg (hW : Continuous W) (hpos : ∀ y, 0 < W y) (a b : V) :
    0 ≤ sqNorm src tgt W a b :=
  integral_nonneg fun y => div_nonneg (sq_nonneg _) (den_pos hW hpos y).le

lemma sqNorm_le_one (hW : Continuous W) (hpos : ∀ y, 0 < W y) (h1 : ∫ y, W y = 1) (a b : V) :
    sqNorm src tgt W a b ≤ 1 := by
  rw [← h1, ← integral_den (src := src) (tgt := tgt) hW]
  refine integral_mono (integrable_of_continuous (continuous_ratio hW hpos a b) _)
    (integrable_of_continuous (continuous_den hW) _) fun y => ?_
  have h := den_pos (src := src) (tgt := tgt) hW hpos y
  simp only
  rw [div_le_iff₀ h, sq]
  exact mul_self_le_mul_self (norm_nonneg _) (norm_num_le_den hpos a b y)

/-- A test of modulus at most one has squared correlation at most the squared norm. -/
theorem test_sq_le (hW : Continuous W) (hpos : ∀ y, 0 < W y) (h1 : ∫ y, W y = 1) (a b : V)
    {U : (E → UnitAddCircle) → ℂ} (hU : Measurable U) (hU1 : ∀ y, ‖U y‖ ≤ 1) :
    ‖∫ θ : V → UnitAddCircle, ∫ ω, U (dgrad src tgt θ + ω) *
      (starRingEnd ℂ) (eTurn (θ b - θ a)) * (W ω : ℂ)‖ ^ 2 ≤ sqNorm src tgt W a b := by
  have hchar : Continuous fun θ : V → UnitAddCircle => (starRingEnd ℂ) (eTurn (θ b - θ a)) :=
    Complex.continuous_conj.comp (continuous_eTurn.comp (by fun_prop))
  rw [integral_observation hW (C := 1)
    (F := fun θ y => U y * (starRingEnd ℂ) (eTurn (θ b - θ a)))
    ((hU.comp measurable_snd).mul (hchar.measurable.comp measurable_fst))
    fun θ y => by simpa [norm_eTurn] using hU1 y]
  have h₁ : ∀ y, ∫ θ : V → UnitAddCircle,
      U y * (starRingEnd ℂ) (eTurn (θ b - θ a)) * (W (y - dgrad src tgt θ) : ℂ) =
      U y * (starRingEnd ℂ) (num src tgt W a b y) := fun y => by
    rw [conj_num, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only
    ring
  simp only [h₁]
  have hNc := continuous_num (src := src) (tgt := tgt) hW a b
  have hN : Integrable (fun y => U y * (starRingEnd ℂ) (num src tgt W a b y)) :=
    (integrable_of_continuous (Complex.continuous_conj.comp hNc) volume).bdd_mul
      hU.aestronglyMeasurable (Filter.Eventually.of_forall hU1)
  have hle : ∀ y, ‖U y * (starRingEnd ℂ) (num src tgt W a b y)‖ ^ 2 / den src tgt W y ≤
      ‖num src tgt W a b y‖ ^ 2 / den src tgt W y := fun y => by
    refine div_le_div_of_nonneg_right ?_ (den_pos hW hpos y).le
    rw [norm_mul, RCLike.norm_conj]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_of_le_one_left (norm_nonneg _) (hU1 y)
  have hr := integrable_of_continuous (continuous_ratio (src := src) (tgt := tgt) hW hpos a b)
    volume
  have hq : Integrable fun y =>
      ‖U y * (starRingEnd ℂ) (num src tgt W a b y)‖ ^ 2 / den src tgt W y := by
    refine hr.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (((hU.mul (Complex.continuous_conj.comp hNc).measurable).norm.pow_const 2).div
        (continuous_den hW).measurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (den_pos hW hpos y).le)]
      exact hle y
  have hd : ∫ y, den src tgt W y = 1 := (integral_den hW).trans h1
  have h := norm_integral_sq_div_le hN (integrable_of_continuous (continuous_den hW) volume)
    (den_pos hW hpos) hq (by rw [hd]; exact one_pos)
  rw [hd, div_one] at h
  exact h.trans (integral_mono hq hr hle)

/-! ### Convolutions -/

omit [Fintype V] [Fintype E] in
lemma continuous_sub_sub (hW : Continuous W) (y : E → UnitAddCircle) :
    Continuous fun q : (V → UnitAddCircle) × (E → UnitAddCircle) =>
      W (y - dgrad src tgt q.1 - q.2) := by
  have := continuous_dgrad src tgt
  fun_prop

lemma num_convolution (hW : Continuous W) {W₁ : (E → UnitAddCircle) → ℝ}
    (κ : Measure (E → UnitAddCircle)) [IsProbabilityMeasure κ]
    (h : ∀ y, W₁ y = ∫ φ, W (y - φ) ∂κ) (a b : V) (y : E → UnitAddCircle) :
    num src tgt W₁ a b y = ∫ φ, num src tgt W a b (y - φ) ∂κ := by
  have hc : Continuous fun q : (V → UnitAddCircle) × (E → UnitAddCircle) =>
      eTurn (q.1 b - q.1 a) * (W (y - dgrad src tgt q.1 - q.2) : ℂ) :=
    (continuous_eTurn.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp (continuous_sub_sub hW y))
  have h₁ : num src tgt W₁ a b y = ∫ σ : V → UnitAddCircle, ∫ φ,
      eTurn (σ b - σ a) * (W (y - dgrad src tgt σ - φ) : ℂ) ∂κ := by
    unfold num
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only
    rw [h, integral_const_mul, integral_complex_ofReal]
  rw [h₁, integral_integral_swap (integrable_of_continuous hc _)]
  simp only [num, sub_right_comm y]

lemma den_convolution (hW : Continuous W) {W₁ : (E → UnitAddCircle) → ℝ}
    (κ : Measure (E → UnitAddCircle)) [IsProbabilityMeasure κ]
    (h : ∀ y, W₁ y = ∫ φ, W (y - φ) ∂κ) (y : E → UnitAddCircle) :
    den src tgt W₁ y = ∫ φ, den src tgt W (y - φ) ∂κ := by
  have h₁ : den src tgt W₁ y = ∫ σ : V → UnitAddCircle, ∫ φ,
      W (y - dgrad src tgt σ - φ) ∂κ := by
    unfold den
    simp only [h]
  rw [h₁, integral_integral_swap (integrable_of_continuous (continuous_sub_sub hW y) _)]
  simp only [den, sub_right_comm y]

/-- Independent noise with any law `κ` lowers the squared norm. -/
theorem sqNorm_le_of_convolution (hW : Continuous W) (hpos : ∀ y, 0 < W y)
    {W₁ : (E → UnitAddCircle) → ℝ} (κ : Measure (E → UnitAddCircle)) [IsProbabilityMeasure κ]
    (h : ∀ y, W₁ y = ∫ φ, W (y - φ) ∂κ) (a b : V) :
    sqNorm src tgt W₁ a b ≤ sqNorm src tgt W a b := by
  have hsub : ∀ y : E → UnitAddCircle, Continuous fun φ : E → UnitAddCircle => y - φ :=
    fun y => by fun_prop
  have hW₁ : Continuous W₁ := by
    have : W₁ = fun y => ∫ φ, W (y - φ) ∂κ := funext h
    rw [this]
    exact continuous_integral κ (f := fun y φ => W (y - φ)) (hW.comp continuous_sub)
  have hpos₁ : ∀ y, 0 < W₁ y := fun y => by
    rw [h]
    exact integral_pos_of_continuous (hW.comp (hsub y)) (fun _ => hpos _) κ
  set G : (E → UnitAddCircle) → ℝ := fun y => ‖num src tgt W a b y‖ ^ 2 / den src tgt W y with hG
  have hGc : Continuous G := continuous_ratio hW hpos a b
  have hG2 : Continuous (uncurry fun y φ : E → UnitAddCircle => G (y - φ)) :=
    hGc.comp continuous_sub
  have h₁ : ∀ y, ‖num src tgt W₁ a b y‖ ^ 2 / den src tgt W₁ y ≤ ∫ φ, G (y - φ) ∂κ := by
    intro y
    have hd := den_pos (src := src) (tgt := tgt) hW₁ hpos₁ y
    rw [den_convolution hW κ h] at hd ⊢
    rw [num_convolution hW κ h]
    exact norm_integral_sq_div_le
      (integrable_of_continuous ((continuous_num hW a b).comp (hsub y)) κ)
      (integrable_of_continuous ((continuous_den hW).comp (hsub y)) κ)
      (fun φ => den_pos hW hpos _) (integrable_of_continuous (hGc.comp (hsub y)) κ) hd
  calc sqNorm src tgt W₁ a b ≤ ∫ y, ∫ φ, G (y - φ) ∂κ :=
        integral_mono (integrable_of_continuous (continuous_ratio hW₁ hpos₁ a b) _)
          (integrable_of_continuous (continuous_integral κ hG2) _) h₁
    _ = ∫ φ, (∫ y, G (y - φ)) ∂κ := integral_integral_swap (integrable_of_continuous hG2 _)
    _ = ∫ _φ, (∫ y, G y) ∂κ := by simp only [integral_sub_right_eq_self G]
    _ = sqNorm src tgt W a b := by simp [sqNorm, hG]

end Graph

/-! ### Fewer coordinates -/

/-- The coordinates along an injective map have the uniform product law. -/
lemma measurePreserving_precomp {ι ι' : Type*} [Fintype ι] [Fintype ι'] {i : ι' → ι}
    (hi : Injective i) :
    MeasurePreserving (fun (y : ι → UnitAddCircle) (j : ι') => y (i j)) volume volume := by
  refine ⟨by fun_prop, ?_⟩
  have h := (iIndepFun_pi (μ := fun _ : ι => (volume : Measure UnitAddCircle))
    (X := fun _ s => s) fun _ => aemeasurable_id).precomp hi
  rw [iIndepFun_iff_map_fun_eq_pi_map fun j => (measurable_pi_apply (i j)).aemeasurable] at h
  rw [volume_pi, volume_pi, h]
  congr 1
  funext j
  exact (measurePreserving_eval (fun _ : ι => (volume : Measure UnitAddCircle)) (i j)).map_eq

/-- A noise density that only sees the edges of a smaller graph gives its squared norm. -/
theorem sqNorm_subgraph {V E V' E' : Type*} [Fintype V] [Fintype E] [Fintype V'] [Fintype E']
    {src tgt : E → V} {src' tgt' : E' → V'} {W' : (E' → UnitAddCircle) → ℝ} (hW : Continuous W')
    (hpos : ∀ y, 0 < W' y) {iV : V' → V} (hiV : Injective iV) {iE : E' → E} (hiE : Injective iE)
    (hsrc : ∀ e, src (iE e) = iV (src' e)) (htgt : ∀ e, tgt (iE e) = iV (tgt' e)) (a b : V') :
    sqNorm src tgt (fun y => W' fun e => y (iE e)) (iV a) (iV b) = sqNorm src' tgt' W' a b := by
  have hV := measurePreserving_precomp hiV
  have hE := measurePreserving_precomp hiE
  have hgrad : ∀ (y : E → UnitAddCircle) (σ : V → UnitAddCircle),
      (fun e => (y - dgrad src tgt σ) (iE e)) =
        (fun e => y (iE e)) - dgrad src' tgt' fun v => σ (iV v) := by
    intro y σ; funext e
    simp only [dgrad, Pi.sub_apply, hsrc, htgt]
  have hn : ∀ y : E → UnitAddCircle, num src tgt (fun y => W' fun e => y (iE e)) (iV a) (iV b) y =
      num src' tgt' W' a b fun e => y (iE e) := by
    intro y
    have hc := (continuous_integrand (src := src') (tgt := tgt') hW a b).comp
      (Continuous.prodMk_right fun e => y (iE e))
    unfold num
    simp only [hgrad]
    rw [← hV.map_eq]
    exact (integral_map hV.measurable.aemeasurable hc.aestronglyMeasurable).symm
  have hd : ∀ y : E → UnitAddCircle, den src tgt (fun y => W' fun e => y (iE e)) y =
      den src' tgt' W' fun e => y (iE e) := by
    intro y
    have hc := (continuous_weight (src := src') (tgt := tgt') hW).comp
      (Continuous.prodMk_right fun e => y (iE e))
    unfold den
    simp only [hgrad]
    rw [← hV.map_eq]
    exact (integral_map hV.measurable.aemeasurable hc.aestronglyMeasurable).symm
  unfold sqNorm
  simp only [hn, hd]
  rw [← hE.map_eq]
  exact (integral_map hE.measurable.aemeasurable
    (continuous_ratio (src := src') (tgt := tgt') hW hpos a b).aestronglyMeasurable).symm

end Projection

end BoseGas2D.Planar
