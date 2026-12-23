-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs

/-!
# Tools for the averaged curvature

Differentiation along a flow, the smoothness of the partition function along the twist, its
invariance under gradients, and its behaviour under tests and under convolutions of the noise.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

namespace SpinCurvature

/-- The uniform measure on the circle has mass one. -/
lemma isProbabilityMeasure_volume : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by simp⟩

attribute [local instance] isProbabilityMeasure_volume

/-! ### Differentiation along a flow -/

lemma continuous_of_lift {g : UnitAddCircle → ℝ} (hg : Continuous fun s : ℝ => g s) :
    Continuous g :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hg

/-- The derivative of a smooth periodic function is periodic. -/
lemma exists_circle_deriv {g : UnitAddCircle → ℝ} {n : ℕ}
    (hg : ContDiff ℝ (n + 1) fun s : ℝ => g s) :
    ∃ g₁ : UnitAddCircle → ℝ, ContDiff ℝ n (fun s : ℝ => g₁ s) ∧
      ∀ s : ℝ, HasDerivAt (fun s : ℝ => g s) (g₁ s) s := by
  have hper : Function.Periodic (deriv fun s : ℝ => g s) 1 := by
    intro s
    rw [← deriv_comp_add_const]
    congr 1
    funext r
    simp
  refine ⟨hper.lift, ?_, fun s => ?_⟩
  · simpa only [Function.Periodic.lift_coe] using (contDiff_succ_iff_deriv.1 hg).2.2
  · rw [Function.Periodic.lift_coe]
    exact (hg.differentiable (by simp) s).hasDerivAt

lemma hasDerivAt_shift {g g₁ : UnitAddCircle → ℝ}
    (h₁ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => g s) (g₁ s) s) (c : ℝ) (u : UnitAddCircle) (τ : ℝ) :
    HasDerivAt (fun τ : ℝ => g (u - ((τ * c : ℝ) : UnitAddCircle)))
      (-c * g₁ (u - ((τ * c : ℝ) : UnitAddCircle))) τ := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective u
  have h := (h₁ (s - τ * c)).comp τ (((hasDerivAt_id τ).mul_const c).const_sub s)
  rw [mul_comm]
  simpa [Function.comp_def] using h

/-- `f₁` and `f₂` are the first two derivatives of `f` along the flow `T`. -/
structure C2Along {X : Type*} [TopologicalSpace X] (T : ℝ → X → X) (f f₁ f₂ : X → ℝ) : Prop where
  c₀ : Continuous f
  c₁ : Continuous f₁
  c₂ : Continuous f₂
  d₁ : ∀ x τ, HasDerivAt (fun τ => f (T τ x)) (f₁ (T τ x)) τ
  d₂ : ∀ x τ, HasDerivAt (fun τ => f₁ (T τ x)) (f₂ (T τ x)) τ

section Along

variable {X : Type*} [TopologicalSpace X] {T : ℝ → X → X}

lemma C2Along.mul {f f₁ f₂ g g₁ g₂ : X → ℝ} (hf : C2Along T f f₁ f₂) (hg : C2Along T g g₁ g₂) :
    C2Along T (fun x => f x * g x) (fun x => f₁ x * g x + f x * g₁ x)
      (fun x => (f₂ x * g x + f₁ x * g₁ x) + (f₁ x * g₁ x + f x * g₂ x)) where
  c₀ := hf.c₀.mul hg.c₀
  c₁ := (hf.c₁.mul hg.c₀).add (hf.c₀.mul hg.c₁)
  c₂ := ((hf.c₂.mul hg.c₀).add (hf.c₁.mul hg.c₁)).add ((hf.c₁.mul hg.c₁).add (hf.c₀.mul hg.c₂))
  d₁ x τ := (hf.d₁ x τ).mul (hg.d₁ x τ)
  d₂ x τ := ((hf.d₂ x τ).mul (hg.d₁ x τ)).add ((hf.d₁ x τ).mul (hg.d₂ x τ))

lemma C2Along.exists_prod {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i, ∃ f₁ f₂, C2Along T (f i) f₁ f₂)
    (s : Finset ι) : ∃ f₁ f₂, C2Along T (fun x => ∏ i ∈ s, f i x) f₁ f₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    simp only [Finset.prod_empty]
    exact ⟨continuous_const, continuous_const, continuous_const, fun _ _ => hasDerivAt_const _ _,
      fun _ _ => hasDerivAt_const _ _⟩
  | insert i s hi ih =>
    obtain ⟨g₁, g₂, hg⟩ := ih
    obtain ⟨k₁, k₂, hk⟩ := hf i
    simp only [Finset.prod_insert hi]
    exact ⟨_, _, hk.mul hg⟩

lemma exists_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

lemma integrable_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Differentiation under the integral of a finite measure, with a bounded derivative. -/
lemma hasDerivAt_integral_of_bound {Y G : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] [NormedAddCommGroup G] [NormedSpace ℝ G] {F F₁ : ℝ → Y → G} {C : ℝ}
    (hF : ∀ τ, Integrable (F τ) μ) (hF₁ : ∀ τ, AEStronglyMeasurable (F₁ τ) μ)
    (hb : ∀ τ y, ‖F₁ τ y‖ ≤ C) (hd : ∀ y τ, HasDerivAt (fun τ => F τ y) (F₁ τ y) τ) (τ : ℝ) :
    HasDerivAt (fun τ => ∫ y, F τ y ∂μ) (∫ y, F₁ τ y ∂μ) τ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) Filter.univ_mem
    (.of_forall fun τ => (hF τ).1) (hF τ) (hF₁ τ) (.of_forall fun y τ _ => hb τ y)
    (integrable_const _) (.of_forall fun y τ _ => hd y τ)).2

variable [CompactSpace X] [FirstCountableTopology X] {Y : Type*} [TopologicalSpace Y]
  [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

lemma continuous_integral (μ : Measure Y) [IsFiniteMeasure μ] {F : X × Y → ℝ}
    (hF : Continuous F) : Continuous fun x => ∫ y, F (x, y) ∂μ := by
  obtain ⟨C, hC⟩ := exists_bound hF
  exact continuous_of_dominated (bound := fun _ => C)
    (fun x => (hF.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    (fun x => .of_forall fun y => hC _) (integrable_const _)
    (.of_forall fun y => hF.comp (Continuous.prodMk_left y))

/-- Differentiation along a flow of the parameter commutes with integration. -/
lemma C2Along.integral (μ : Measure Y) [IsFiniteMeasure μ] {F F₁ F₂ : X × Y → ℝ}
    (hF : C2Along (fun τ p => (T τ p.1, p.2)) F F₁ F₂) :
    C2Along T (fun x => ∫ y, F (x, y) ∂μ) (fun x => ∫ y, F₁ (x, y) ∂μ)
      (fun x => ∫ y, F₂ (x, y) ∂μ) := by
  have hi : ∀ {f : X × Y → ℝ}, Continuous f → ∀ x, Integrable (fun y => f (x, y)) μ :=
    fun hf x => integrable_of_cont (hf.comp (Continuous.prodMk_right x))
  obtain ⟨C₁, hC₁⟩ := exists_bound hF.c₁
  obtain ⟨C₂, hC₂⟩ := exists_bound hF.c₂
  refine ⟨continuous_integral μ hF.c₀, continuous_integral μ hF.c₁, continuous_integral μ hF.c₂,
    fun x τ => ?_, fun x τ => ?_⟩
  · exact hasDerivAt_integral_of_bound (F := fun τ y => F (T τ x, y))
      (F₁ := fun τ y => F₁ (T τ x, y)) (fun τ => hi hF.c₀ _) (fun τ => (hi hF.c₁ _).1)
      (fun τ y => hC₁ _) (fun y τ => hF.d₁ (x, y) τ) τ
  · exact hasDerivAt_integral_of_bound (F := fun τ y => F₁ (T τ x, y))
      (F₁ := fun τ y => F₂ (T τ x, y)) (fun τ => hi hF.c₁ _) (fun τ => (hi hF.c₂ _).1)
      (fun τ y => hC₂ _) (fun y τ => hF.d₂ (x, y) τ) τ

end Along

/-! ### The partition function -/

section Partition

variable {V E : Type*} {src tgt : E → V} {w : UnitAddCircle → ℝ}

/-- The gradient of a phase configuration along the edges. -/
def edgeGrad (src tgt : E → V) (θ : V → UnitAddCircle) : E → UnitAddCircle :=
  fun e => θ (tgt e) - θ (src e)

lemma continuous_shiftBy (h : E → ℝ) (τ : ℝ) : Continuous (shiftBy h τ) := by
  unfold shiftBy
  fun_prop

lemma shiftBy_eq_sub (h : E → ℝ) (τ : ℝ) (ω : E → UnitAddCircle) :
    shiftBy h τ ω = ω - fun e => ((τ * h e : ℝ) : UnitAddCircle) := rfl

lemma shiftBy_zero (h : E → ℝ) (ω : E → UnitAddCircle) : shiftBy h 0 ω = ω := by
  funext e
  simp [shiftBy]

lemma shiftBy_add (h : E → ℝ) (τ : ℝ) (ω v : E → UnitAddCircle) :
    shiftBy h τ (ω + v) = shiftBy h τ ω + v := by
  simp only [shiftBy_eq_sub]
  abel

lemma shiftBy_sub (h : E → ℝ) (τ : ℝ) (ω v : E → UnitAddCircle) :
    shiftBy h τ (ω - v) = shiftBy h τ ω - v := by
  simp only [shiftBy_eq_sub]
  abel

lemma continuous_noise (hw : IsNoise w) : Continuous w := continuous_of_lift hw.smooth.continuous

variable [Fintype E]

lemma continuous_spinWeight (hw : IsNoise w) :
    Continuous fun p : (E → UnitAddCircle) × (V → UnitAddCircle) =>
      spinWeight src tgt w p.1 p.2 := by
  have := continuous_noise hw
  unfold spinWeight
  fun_prop

lemma spinWeight_pos (hw : IsNoise w) (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) :
    0 < spinWeight src tgt w ω σ := Finset.prod_pos fun _ _ => hw.pos _

lemma spinWeight_add_edgeGrad (ω : E → UnitAddCircle) (θ σ : V → UnitAddCircle) :
    spinWeight src tgt w (ω + edgeGrad src tgt θ) σ = spinWeight src tgt w ω (σ - θ) := by
  refine Finset.prod_congr rfl fun e _ => congrArg w ?_
  simp only [edgeGrad, Pi.add_apply, Pi.sub_apply]
  abel

lemma spinWeight_eq (ω : E → UnitAddCircle) (σ : V → UnitAddCircle) :
    spinWeight src tgt w ω σ = ∏ e, w ((ω - edgeGrad src tgt σ) e) := rfl

variable [Fintype V]

lemma partition_add_edgeGrad (ω : E → UnitAddCircle) (θ : V → UnitAddCircle) :
    partition src tgt w (ω + edgeGrad src tgt θ) = partition src tgt w ω := by
  simp only [partition, spinWeight_add_edgeGrad]
  exact integral_sub_right_eq_self (fun σ => spinWeight src tgt w ω σ) θ

lemma continuous_partition (hw : IsNoise w) : Continuous (partition src tgt w) :=
  continuous_integral volume (continuous_spinWeight (src := src) (tgt := tgt) hw)

lemma partition_pos (hw : IsNoise w) (ω : E → UnitAddCircle) : 0 < partition src tgt w ω := by
  have hc : Continuous (spinWeight src tgt w ω) :=
    (continuous_spinWeight hw).comp (Continuous.prodMk_right ω)
  refine (integral_pos_iff_support_of_nonneg (fun σ => (spinWeight_pos hw ω σ).le)
    (integrable_of_cont hc)).2 ?_
  have : Function.support (fun σ => spinWeight src tgt w ω σ) = Set.univ :=
    Set.eq_univ_of_forall fun σ => (spinWeight_pos hw ω σ).ne'
  rw [this]
  simp

/-- The partition function is twice differentiable along the twist. -/
lemma exists_partition_C2 (src tgt : E → V) (hw : IsNoise w) (h : E → ℝ) :
    ∃ Z₁ Z₂, C2Along (shiftBy h) (partition src tgt w) Z₁ Z₂ := by
  obtain ⟨w₁, hw₁, hd₁⟩ := exists_circle_deriv (n := 1) (g := w)
    (by simpa [one_add_one_eq_two] using hw.smooth)
  obtain ⟨w₂, hw₂, hd₂⟩ := exists_circle_deriv (n := 0) (g := w₁) (by simpa using hw₁)
  have c₀ := continuous_noise hw
  have c₁ := continuous_of_lift hw₁.continuous
  have c₂ := continuous_of_lift hw₂.continuous
  have key : ∀ e : E, ∃ f₁ f₂,
      C2Along (fun τ (p : (E → UnitAddCircle) × (V → UnitAddCircle)) => (shiftBy h τ p.1, p.2))
        (fun p => w (p.1 e - (p.2 (tgt e) - p.2 (src e)))) f₁ f₂ := by
    intro e
    refine ⟨fun p => -h e * w₁ (p.1 e - (p.2 (tgt e) - p.2 (src e))),
      fun p => -h e * (-h e * w₂ (p.1 e - (p.2 (tgt e) - p.2 (src e)))),
      by fun_prop, by fun_prop, by fun_prop, fun p τ => ?_, fun p τ => ?_⟩
    · simpa only [shiftBy, sub_right_comm] using
        hasDerivAt_shift hd₁ (h e) (p.1 e - (p.2 (tgt e) - p.2 (src e))) τ
    · simpa only [shiftBy, sub_right_comm] using
        (hasDerivAt_shift hd₂ (h e) (p.1 e - (p.2 (tgt e) - p.2 (src e))) τ).const_mul (-h e)
  obtain ⟨F₁, F₂, hF⟩ := C2Along.exists_prod key Finset.univ
  exact ⟨_, _, C2Along.integral volume hF⟩

lemma C2Along.slope_eq {h : E → ℝ} {Z₁ Z₂ : (E → UnitAddCircle) → ℝ}
    (hZ : C2Along (shiftBy h) (partition src tgt w) Z₁ Z₂) : slope src tgt w h = Z₁ := by
  funext ω
  rw [slope, (hZ.d₁ ω 0).deriv, shiftBy_zero]

/-- Averages of gradient invariant functions under the disorder and under the observation agree. -/
lemma integral_mul_partition (hw : IsNoise w) {G : (E → UnitAddCircle) → ℝ} (hG : Continuous G)
    (hinv : ∀ ω θ, G (ω + edgeGrad src tgt θ) = G ω) :
    ∫ ω, G ω * partition src tgt w ω = ∫ ω : E → UnitAddCircle, G ω * ∏ e, w (ω e) := by
  have hint : Integrable (Function.uncurry fun ω σ => G ω * spinWeight src tgt w ω σ)
      ((volume : Measure (E → UnitAddCircle)).prod (volume : Measure (V → UnitAddCircle))) :=
    integrable_of_cont ((hG.comp continuous_fst).mul (continuous_spinWeight hw))
  calc ∫ ω, G ω * partition src tgt w ω
      = ∫ ω, ∫ σ, G ω * spinWeight src tgt w ω σ := by simp only [partition, integral_const_mul]
    _ = ∫ σ, ∫ ω, G ω * spinWeight src tgt w ω σ := integral_integral_swap hint
    _ = ∫ _σ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle, G ω * ∏ e, w (ω e) := by
        congr 1
        funext σ
        rw [← integral_sub_right_eq_self (fun ω : E → UnitAddCircle => G ω * ∏ e, w (ω e))
          (edgeGrad src tgt σ)]
        congr 1
        funext ω
        rw [spinWeight_eq, ← hinv (ω - edgeGrad src tgt σ) σ, sub_add_cancel]
    _ = _ := by simp

lemma integral_partition (hw : IsNoise w) : ∫ ω, partition src tgt w ω = 1 := by
  have h := integral_mul_partition (src := src) (tgt := tgt) hw (G := fun _ => 1)
    continuous_const (fun _ _ => rfl)
  simp only [one_mul] at h
  rw [h, integral_fintype_prod_volume_eq_pow, hw.integral_eq_one, one_pow]

/-- The second derivative along a translation flow integrates to zero. -/
lemma integral_second_eq_zero {h : E → ℝ} {f f₁ f₂ : (E → UnitAddCircle) → ℝ}
    (hf : C2Along (shiftBy h) f f₁ f₂) : ∫ ω, f₂ ω = 0 := by
  obtain ⟨C, hC⟩ := exists_bound hf.c₂
  have hs := continuous_shiftBy h
  have h₁ := hasDerivAt_integral_of_bound (μ := (volume : Measure (E → UnitAddCircle)))
    (F := fun τ ω => f₁ (shiftBy h τ ω)) (F₁ := fun τ ω => f₂ (shiftBy h τ ω))
    (fun τ => integrable_of_cont (hf.c₁.comp (hs τ)))
    (fun τ => (hf.c₂.comp (hs τ)).aestronglyMeasurable) (fun τ ω => hC _) hf.d₂ 0
  have h₂ : (fun τ : ℝ => ∫ ω, f₁ (shiftBy h τ ω)) = fun _ => ∫ ω, f₁ ω := by
    funext τ
    simp only [shiftBy_eq_sub]
    exact integral_sub_right_eq_self f₁ _
  rw [h₂] at h₁
  simpa only [shiftBy_zero] using h₁.unique (hasDerivAt_const _ _)

omit [Fintype E] in
lemma iteratedDeriv_log {h : E → ℝ} {f f₁ f₂ : (E → UnitAddCircle) → ℝ}
    (hf : C2Along (shiftBy h) f f₁ f₂) (hpos : ∀ ω, 0 < f ω) (ω : E → UnitAddCircle) :
    iteratedDeriv 2 (fun τ : ℝ => Real.log (f (shiftBy h τ ω))) 0 =
      (f₂ ω * f ω - f₁ ω * f₁ ω) / f ω ^ 2 := by
  have h₁ : deriv (fun τ : ℝ => Real.log (f (shiftBy h τ ω))) =
      fun τ => f₁ (shiftBy h τ ω) / f (shiftBy h τ ω) := by
    funext τ
    exact ((hf.d₁ ω τ).log (hpos _).ne').deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h₁]
  have h₂ := ((hf.d₂ ω 0).div (hf.d₁ ω 0) (hpos _).ne').deriv
  simpa only [shiftBy_zero, Pi.div_def] using h₂

/-- The Cauchy-Schwarz inequality for a square divided by a positive weight. -/
lemma sq_integral_div_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {N Z : Y → ℝ}
    (hN : Integrable N μ) (hZ : Integrable Z μ) (hNZ : Integrable (fun y => N y ^ 2 / Z y) μ)
    (hpos : ∀ y, 0 < Z y) (hZ₀ : 0 < ∫ y, Z y ∂μ) :
    (∫ y, N y ∂μ) ^ 2 / ∫ y, Z y ∂μ ≤ ∫ y, N y ^ 2 / Z y ∂μ := by
  set a := ∫ y, N y ∂μ
  set b := ∫ y, Z y ∂μ
  have h : ∫ y, (2 * (a / b) * N y - (a / b) ^ 2 * Z y) ∂μ ≤ ∫ y, N y ^ 2 / Z y ∂μ := by
    refine integral_mono ((hN.const_mul _).sub (hZ.const_mul _)) hNZ fun y => ?_
    have := hpos y
    simp only
    rw [le_div_iff₀ this]
    nlinarith [sq_nonneg (N y - a / b * Z y)]
  rw [integral_sub (hN.const_mul _) (hZ.const_mul _), integral_const_mul, integral_const_mul] at h
  refine le_of_eq_of_le ?_ h
  change a ^ 2 / b = 2 * (a / b) * a - (a / b) ^ 2 * b
  field_simp
  ring

/-! ### Tests -/

/-- A bounded test times a continuous function is integrable. -/
lemma integrable_test_mul {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {W : X → ℂ} (hW : Measurable W)
    (hW1 : ∀ y, ‖W y‖ ≤ 1) {f : X → ℝ} (hf : Continuous f) :
    Integrable (fun x => W x * (f x : ℂ)) μ := by
  refine (integrable_of_cont (μ := μ) hf.norm).mono' (hW.aestronglyMeasurable.mul
    (integrable_of_cont hf).ofReal.1) (.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (hW1 x)

/-- The observation at the twist `τ` has the density `Z_τ`. -/
lemma mean_signal (hw : IsNoise w) (h : E → ℝ) {W : (E → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ y, ‖W y‖ ≤ 1) (τ : ℝ) :
    ∫ θ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle,
      W (signal src tgt h τ θ ω) * ((∏ e, w (ω e) : ℝ) : ℂ) =
        ∫ ω, W ω * (partition src tgt w (shiftBy h τ ω) : ℂ) := by
  have hint : Integrable (Function.uncurry fun (θ : V → UnitAddCircle) (ω : E → UnitAddCircle) =>
      W ω * (spinWeight src tgt w (shiftBy h τ ω) θ : ℂ))
      ((volume : Measure (V → UnitAddCircle)).prod (volume : Measure (E → UnitAddCircle))) :=
    integrable_test_mul (W := fun p : (V → UnitAddCircle) × (E → UnitAddCircle) => W p.2)
      (hW.comp measurable_snd) (fun p => hW1 _)
      ((continuous_spinWeight (src := src) (tgt := tgt) hw).comp
        (((continuous_shiftBy h τ).comp continuous_snd).prodMk continuous_fst))
  calc _ = ∫ θ : V → UnitAddCircle, ∫ ω : E → UnitAddCircle,
        W ω * (spinWeight src tgt w (shiftBy h τ ω) θ : ℂ) := by
        congr 1
        funext θ
        rw [← integral_sub_right_eq_self
          (fun ω : E → UnitAddCircle => W (signal src tgt h τ θ ω) * ((∏ e, w (ω e) : ℝ) : ℂ))
          (edgeGrad src tgt θ + fun e => ((τ * h e : ℝ) : UnitAddCircle))]
        congr 1
        funext ω
        congr 2
        · funext e
          simp only [signal, edgeGrad, Pi.sub_apply, Pi.add_apply]
          abel
        · refine Finset.prod_congr rfl fun e _ => congrArg w ?_
          simp only [shiftBy, edgeGrad, Pi.sub_apply, Pi.add_apply]
          abel
    _ = _ := by
        rw [integral_integral_swap hint]
        congr 1
        funext ω
        rw [integral_const_mul, integral_complex_ofReal, partition]

lemma hasDerivAt_eTurn (z : ℝ) :
    HasDerivAt (fun τ : ℝ => (z : ℂ) * eTurn (τ : UnitAddCircle))
      (z * (2 * Real.pi * Complex.I)) 0 := by
  have e : ∀ τ : ℝ,
      eTurn (τ : UnitAddCircle) = Complex.exp ((2 * Real.pi * Complex.I) * (τ : ℂ)) := by
    intro τ
    rw [eTurn, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring
  simp only [e]
  have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul
    (2 * Real.pi * Complex.I)).cexp).const_mul (z : ℂ)
  simpa using h

/-! ### Convolutions -/

/-- The partition function of a convolution is the convolution of the partition function. -/
lemma partition_conv {w' : UnitAddCircle → ℝ} (hw : IsNoise w) (κ : Measure UnitAddCircle)
    [IsProbabilityMeasure κ] (h : ∀ u, w' u = ∫ φ, w (u - φ) ∂κ) (y : E → UnitAddCircle) :
    partition src tgt w' y =
      ∫ φ, partition src tgt w (y - φ) ∂(Measure.pi fun _ : E => κ) := by
  have e : ∀ σ : V → UnitAddCircle, spinWeight src tgt w' y σ =
      ∫ φ, spinWeight src tgt w (y - φ) σ ∂(Measure.pi fun _ : E => κ) := by
    intro σ
    simp only [spinWeight, h, Pi.sub_apply]
    rw [← integral_fintype_prod_eq_prod
      (fun (e : E) (φ : UnitAddCircle) => w (y e - (σ (tgt e) - σ (src e)) - φ))]
    simp only [sub_right_comm]
  have hint : Integrable (Function.uncurry fun (σ : V → UnitAddCircle) (φ : E → UnitAddCircle) =>
      spinWeight src tgt w (y - φ) σ)
      ((volume : Measure (V → UnitAddCircle)).prod (Measure.pi fun _ : E => κ)) :=
    integrable_of_cont ((continuous_spinWeight (src := src) (tgt := tgt) hw).comp
      ((continuous_const.sub continuous_snd).prodMk continuous_fst))
  simp only [partition, e]
  exact integral_integral_swap hint

/-- The same for the derivative along the twist. -/
lemma deriv_conv {w' : UnitAddCircle → ℝ} (hw : IsNoise w) (κ : Measure UnitAddCircle)
    [IsProbabilityMeasure κ] (h : ∀ u, w' u = ∫ φ, w (u - φ) ∂κ) {g : E → ℝ}
    {Z₁ Z₂ Z₁' Z₂' : (E → UnitAddCircle) → ℝ}
    (hZ : C2Along (shiftBy g) (partition src tgt w) Z₁ Z₂)
    (hZ' : C2Along (shiftBy g) (partition src tgt w') Z₁' Z₂') (y : E → UnitAddCircle) :
    Z₁' y = ∫ φ, Z₁ (y - φ) ∂(Measure.pi fun _ : E => κ) := by
  obtain ⟨C, hC⟩ := exists_bound hZ.c₁
  have hs : ∀ τ, Continuous fun φ : E → UnitAddCircle => shiftBy g τ (y - φ) :=
    fun τ => (continuous_shiftBy g τ).comp (continuous_const.sub continuous_id)
  have h₁ := hasDerivAt_integral_of_bound (μ := Measure.pi fun _ : E => κ)
    (F := fun τ φ => partition src tgt w (shiftBy g τ (y - φ)))
    (F₁ := fun τ φ => Z₁ (shiftBy g τ (y - φ)))
    (fun τ => integrable_of_cont (hZ.c₀.comp (hs τ)))
    (fun τ => (integrable_of_cont (hZ.c₁.comp (hs τ))).1) (fun τ φ => hC _)
    (fun φ => hZ.d₁ (y - φ)) 0
  have h₂ := hZ'.d₁ y 0
  simp only [partition_conv hw κ h, ← shiftBy_sub] at h₂
  simpa only [shiftBy_zero] using h₂.unique h₁

end Partition

end SpinCurvature

end BoseGas2D.Planar
