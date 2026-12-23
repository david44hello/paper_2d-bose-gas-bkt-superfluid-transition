-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs
public import BoseGas2D.Planar.Torus
public import BoseGas2D.Planar.TurnExp

/-!
# The upper power bound

The bound of McBryan and Spencer: a complex shift of the spins bounds the Gibbs correlation at every
disorder. A logarithmic shift gives a power of the distance.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

open TurnExp

/-! ### The complex shift

All spins are shifted at once, `σ_x ↦ σ_x + z f_x / (2π)`, with one complex parameter `z`. The
shifted integral is an entire function of `z`. It is constant for real `z` by translation
invariance, hence constant, and its value at `z = i` gives the bound. -/

section Shift

/-- An integral over a compact space of a family of holomorphic functions is holomorphic. -/
private lemma differentiable_integral_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {H H' : ℂ → X → ℂ} (hH : Continuous (Function.uncurry H))
    (hH' : Continuous (Function.uncurry H')) (hd : ∀ z x, HasDerivAt (H · x) (H' z x) z) :
    Differentiable ℂ fun z => ∫ x, H z x ∂μ := by
  intro z₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_univ (X := X)))
    |>.exists_bound_of_continuousOn hH'.continuousOn
  have hc : ∀ z, Continuous (H z) := fun z => hH.comp (Continuous.prodMk_right z)
  have hc' : ∀ z, Continuous (H' z) := fun z => hH'.comp (Continuous.prodMk_right z)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (Metric.closedBall_mem_nhds z₀ one_pos)
    (.of_forall fun z => (integrable_of_continuous (hc z)).aestronglyMeasurable)
    (integrable_of_continuous (hc z₀)) (integrable_of_continuous (hc' z₀)).aestronglyMeasurable
    (.of_forall fun x z hz => hM (z, x) ⟨hz, Set.mem_univ _⟩) (integrable_const _)
    (.of_forall fun x z _ => hd z x)).2.differentiableAt

/-- An entire function that is constant on the real line is constant. -/
private lemma eq_of_const_on_real {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (h : ∀ t : ℝ, F t = F 0) (z : ℂ) : F z = F 0 := by
  have hlim : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have hfr : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, F z = (fun _ => F 0) z :=
    hlim.frequently (Filter.Eventually.of_forall fun t => h t).frequently
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq
    (fun z _ => hF.analyticAt z) (fun _ _ => analyticAt_const) hfr) z

variable {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) (β : ℝ) (a b : V) (f : V → ℝ)
  (ω : E → UnitAddCircle)

/-- The factor `e(ω_e - (∇σ)_e)` of an edge. -/
private def edgeTurn (e : E) (σ : V → UnitAddCircle) : ℂ := eTurn (ω e - (σ (tgt e) - σ (src e)))

/-- The logarithm of the shifted weight. -/
private def shiftLog (z : ℂ) (σ : V → UnitAddCircle) : ℂ :=
  Complex.I * z * (f b - f a : ℝ) + ∑ e, (β / 2 : ℝ) *
    (edgeTurn src tgt ω e σ * Complex.exp (-(Complex.I * z * (f (tgt e) - f (src e) : ℝ))) +
      (starRingEnd ℂ) (edgeTurn src tgt ω e σ) *
        Complex.exp (Complex.I * z * (f (tgt e) - f (src e) : ℝ)))

/-- The derivative of `shiftLog` in `z`. -/
private def shiftLogDeriv (z : ℂ) (σ : V → UnitAddCircle) : ℂ :=
  Complex.I * (f b - f a : ℝ) + ∑ e, (β / 2 : ℝ) *
    (edgeTurn src tgt ω e σ * (Complex.exp (-(Complex.I * z * (f (tgt e) - f (src e) : ℝ))) *
        -(Complex.I * (f (tgt e) - f (src e) : ℝ))) +
      (starRingEnd ℂ) (edgeTurn src tgt ω e σ) *
        (Complex.exp (Complex.I * z * (f (tgt e) - f (src e) : ℝ)) *
          (Complex.I * (f (tgt e) - f (src e) : ℝ))))

/-- The shifted integrand. -/
private def shifted (z : ℂ) (σ : V → UnitAddCircle) : ℂ :=
  eTurn (σ b - σ a) * Complex.exp (shiftLog src tgt β a b f ω z σ)

omit [Fintype V] in
private lemma hasDerivAt_shiftLog (z : ℂ) (σ : V → UnitAddCircle) :
    HasDerivAt (shiftLog src tgt β a b f ω · σ) (shiftLogDeriv src tgt β a b f ω z σ) z := by
  have hlin : ∀ g : ℂ, HasDerivAt (fun z : ℂ => Complex.I * z * g) (Complex.I * g) z := fun g => by
    simpa using ((hasDerivAt_id z).const_mul Complex.I).mul_const g
  refine (hlin _).add (HasDerivAt.fun_sum fun e _ => HasDerivAt.const_mul _ ?_)
  exact ((hlin _).neg.cexp.const_mul _).add ((hlin _).cexp.const_mul _)

omit [Fintype V] [Fintype E] in
private lemma continuous_edgeTurn (e : E) : Continuous (edgeTurn src tgt ω e) := by
  have := continuous_eTurn
  unfold edgeTurn
  fun_prop

omit [Fintype V] in
private lemma continuous_shiftLog :
    Continuous (Function.uncurry (shiftLog src tgt β a b f ω)) := by
  have := continuous_edgeTurn src tgt ω
  unfold shiftLog Function.uncurry
  fun_prop

omit [Fintype V] in
private lemma continuous_shiftLogDeriv :
    Continuous (Function.uncurry (shiftLogDeriv src tgt β a b f ω)) := by
  have := continuous_edgeTurn src tgt ω
  unfold shiftLogDeriv Function.uncurry
  fun_prop

omit [Fintype V] in
private lemma continuous_shifted : Continuous (Function.uncurry (shifted src tgt β a b f ω)) := by
  have h := continuous_shiftLog src tgt β a b f ω
  have h' := continuous_eTurn
  have : Function.uncurry (shifted src tgt β a b f ω) = fun p : ℂ × (V → UnitAddCircle) =>
      eTurn (p.2 b - p.2 a) *
        Complex.exp (Function.uncurry (shiftLog src tgt β a b f ω) p) := rfl
  rw [this]
  fun_prop

private lemma differentiable_shifted :
    Differentiable ℂ fun z => ∫ σ, shifted src tgt β a b f ω z σ := by
  refine differentiable_integral_of_compact
    (H' := fun z σ => eTurn (σ b - σ a) * (Complex.exp (shiftLog src tgt β a b f ω z σ) *
      shiftLogDeriv src tgt β a b f ω z σ))
    (continuous_shifted src tgt β a b f ω) ?_ fun z σ =>
      ((hasDerivAt_shiftLog src tgt β a b f ω z σ).cexp.const_mul _)
  have h := continuous_shiftLog src tgt β a b f ω
  have h' := continuous_eTurn
  have h'' := continuous_shiftLogDeriv src tgt β a b f ω
  have : (Function.uncurry fun (z : ℂ) (σ : V → UnitAddCircle) =>
      eTurn (σ b - σ a) * (Complex.exp (shiftLog src tgt β a b f ω z σ) *
        shiftLogDeriv src tgt β a b f ω z σ)) = fun p : ℂ × (V → UnitAddCircle) =>
      eTurn (p.2 b - p.2 a) *
        (Complex.exp (Function.uncurry (shiftLog src tgt β a b f ω) p) *
          Function.uncurry (shiftLogDeriv src tgt β a b f ω) p) := rfl
  rw [this]
  fun_prop

/-- The unnormalized weight. -/
private def rawWeight (σ : V → UnitAddCircle) : ℝ :=
  Real.exp (∑ e, β * (edgeTurn src tgt ω e σ).re)

omit [Fintype V] in
private lemma shiftLog_zero (σ : V → UnitAddCircle) :
    shiftLog src tgt β a b f ω 0 σ = (∑ e, β * (edgeTurn src tgt ω e σ).re : ℝ) := by
  unfold shiftLog
  push_cast
  simp only [mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_add, Complex.add_conj]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast; ring

omit [Fintype V] in
private lemma shifted_zero (σ : V → UnitAddCircle) :
    shifted src tgt β a b f ω 0 σ = eTurn (σ b - σ a) * (rawWeight src tgt β ω σ : ℂ) := by
  rw [shifted, shiftLog_zero, rawWeight, Complex.ofReal_exp]

private lemma eTurn_real_shift (t g : ℝ) :
    eTurn ((t * g / (2 * Real.pi) : ℝ) : UnitAddCircle) = Complex.exp (Complex.I * t * g) := by
  rw [eTurn_coe, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  congr 1; push_cast; ring

omit [Fintype V] in
/-- For real `z` the shift is a translation of the spins. -/
private lemma shifted_real (t : ℝ) (σ : V → UnitAddCircle) :
    shifted src tgt β a b f ω t σ = shifted src tgt β a b f ω 0
      ((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) := by
  have hdiff : ∀ x y : V, ((t * f y / (2 * Real.pi) : ℝ) : UnitAddCircle) -
      ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle) =
      ((t * (f y - f x) / (2 * Real.pi) : ℝ) : UnitAddCircle) := fun x y => by
    rw [← AddCircle.coe_sub]; congr 1; ring
  have hedge : ∀ e, edgeTurn src tgt ω e
      ((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) =
      edgeTurn src tgt ω e σ * Complex.exp (-(Complex.I * t * (f (tgt e) - f (src e) : ℝ))) := by
    intro e
    have harg : ω e - (((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) (tgt e) -
        ((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) (src e)) =
        ω e - (σ (tgt e) - σ (src e)) +
          -((t * (f (tgt e) - f (src e)) / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      rw [← hdiff]; simp only [Pi.add_apply]; abel
    rw [edgeTurn, harg, eTurn_add, eTurn_neg, eTurn_real_shift, ← Complex.exp_conj, edgeTurn]
    simp
  have hends : eTurn (((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) b -
      ((fun x => ((t * f x / (2 * Real.pi) : ℝ) : UnitAddCircle)) + σ) a) =
      eTurn (σ b - σ a) * Complex.exp (Complex.I * t * (f b - f a : ℝ)) := by
    rw [← eTurn_real_shift, ← eTurn_add, ← hdiff]
    simp only [Pi.add_apply]; congr 1; abel
  rw [shifted, shifted, hends, mul_assoc, ← Complex.exp_add]
  congr 2
  unfold shiftLog
  simp only [hedge, mul_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one, zero_add, map_mul,
    ← Complex.exp_conj]
  simp

/-- The integral does not depend on the shift. -/
private lemma integral_shifted (z : ℂ) :
    ∫ σ, shifted src tgt β a b f ω z σ = ∫ σ, shifted src tgt β a b f ω 0 σ := by
  refine eq_of_const_on_real (differentiable_shifted src tgt β a b f ω) (fun t => ?_) z
  simp only [shifted_real src tgt β a b f ω t]
  exact integral_add_left_eq_self (μ := (volume : Measure (V → UnitAddCircle)))
    (shifted src tgt β a b f ω 0) _

omit [Fintype V] in
variable {β} in
/-- The bound of the integrand after the shift by `i`. -/
private lemma norm_shifted_I (hβ : 0 ≤ β) (σ : V → UnitAddCircle) :
    ‖shifted src tgt β a b f ω Complex.I σ‖ ≤
      Real.exp (f a - f b + β * ∑ e, (Real.cosh (f (tgt e) - f (src e)) - 1)) *
        rawWeight src tgt β ω σ := by
  rw [shifted, norm_mul, norm_eTurn, one_mul, Complex.norm_exp, rawWeight, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hterm : ∀ e, ((β / 2 : ℝ) * (edgeTurn src tgt ω e σ *
        Complex.exp (-(Complex.I * Complex.I * (f (tgt e) - f (src e) : ℝ))) +
      (starRingEnd ℂ) (edgeTurn src tgt ω e σ) *
        Complex.exp (Complex.I * Complex.I * (f (tgt e) - f (src e) : ℝ)))).re =
      β * ((edgeTurn src tgt ω e σ).re * Real.cosh (f (tgt e) - f (src e))) := by
    intro e
    rw [Complex.I_mul_I, neg_one_mul, neg_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.add_re, Complex.re_mul_ofReal,
      Complex.re_mul_ofReal, Complex.conj_re, Real.cosh_eq]
    ring
  rw [shiftLog, Complex.add_re, Complex.re_sum, Finset.sum_congr rfl fun e _ => hterm e,
    Complex.I_mul_I, neg_one_mul, Complex.neg_re, Complex.ofReal_re, Finset.mul_sum, add_assoc,
    ← Finset.sum_add_distrib, neg_sub]
  refine add_le_add le_rfl (Finset.sum_le_sum fun e _ => ?_)
  have h1 : (edgeTurn src tgt ω e σ).re ≤ 1 := (abs_le.1 (abs_re_eTurn_le _)).2
  have h2 := Real.one_le_cosh (f (tgt e) - f (src e))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  nlinarith

omit [Fintype V] in
private lemma spinWeight_eq (σ : V → UnitAddCircle) :
    spinWeight src tgt (vonMises β) ω σ =
      (expMean β)⁻¹ ^ Fintype.card E * rawWeight src tgt β ω σ := by
  have : ∀ e, vonMises β (ω e - (σ (tgt e) - σ (src e))) =
      (expMean β)⁻¹ * Real.exp (β * (edgeTurn src tgt ω e σ).re) := fun e => by
    rw [mul_comm, ← div_eq_mul_inv]; rfl
  simp only [spinWeight, this, Finset.prod_mul_distrib, Finset.prod_const, rawWeight,
    Real.exp_sum, Finset.card_univ]

end Shift

/-- The shift of each spin contour by an imaginary constant. -/
theorem gibbsCorr_le_shift {V E : Type*} [Fintype V] [Fintype E] (src tgt : E → V) {β : ℝ}
    (hβ : 0 ≤ β) (a b : V) (f : V → ℝ) (ω : E → UnitAddCircle) :
    ‖gibbsCorr src tgt (vonMises β) a b ω‖ ≤
      Real.exp (f a - f b + β * ∑ e, (Real.cosh (f (tgt e) - f (src e)) - 1)) := by
  set K := Real.exp (f a - f b + β * ∑ e, (Real.cosh (f (tgt e) - f (src e)) - 1)) with hK
  have hraw : Integrable (rawWeight src tgt β ω) := by
    have := continuous_edgeTurn src tgt ω
    refine integrable_of_continuous ?_
    unfold rawWeight
    fun_prop
  have hq : (((expMean β)⁻¹ ^ Fintype.card E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_ne_zero _ (inv_ne_zero (expMean_pos β).ne'))
  have hcorr : gibbsCorr src tgt (vonMises β) a b ω =
      (∫ σ, shifted src tgt β a b f ω Complex.I σ) / ((∫ σ, rawWeight src tgt β ω σ : ℝ) : ℂ) := by
    rw [integral_shifted]
    simp only [gibbsCorr, partition, spinWeight_eq, shifted_zero, integral_const_mul,
      Complex.ofReal_mul]
    have : ∀ σ : V → UnitAddCircle, eTurn (σ b - σ a) *
        ((((expMean β)⁻¹ ^ Fintype.card E : ℝ) : ℂ) * (rawWeight src tgt β ω σ : ℂ)) =
        (((expMean β)⁻¹ ^ Fintype.card E : ℝ) : ℂ) *
          (eTurn (σ b - σ a) * (rawWeight src tgt β ω σ : ℂ)) := fun σ => by ring
    simp only [this, integral_const_mul]
    exact mul_div_mul_left _ _ hq
  have h0 : 0 ≤ ∫ σ, rawWeight src tgt β ω σ := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [hcorr, norm_div, Complex.norm_real, Real.norm_of_nonneg h0]
  refine div_le_of_le_mul₀ h0 (Real.exp_pos _).le ?_
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hraw.const_mul K)
    (.of_forall fun σ => norm_shifted_I src tgt a b f ω hβ σ)

/-! ### The logarithmic shift -/

section Shells

private lemma cosh_sub_one_le {y : ℝ} (hy : |y| ≤ 1) : Real.cosh y - 1 ≤ y ^ 2 := by
  have h1 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg y) hy
  have h2 : |y ^ 2 / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h2)).2
  have h4 := Real.cosh_le_exp_half_sq y
  nlinarith [sq_nonneg y]

private lemma abs_log_sub_log_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (h₁ : p ≤ q + 1)
    (h₂ : q ≤ p + 1) : |Real.log p - Real.log q| ≤ 2 / q := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h₁' : (p : ℝ) ≤ q + 1 := by exact_mod_cast h₁
  have h₂' : (q : ℝ) ≤ p + 1 := by exact_mod_cast h₂
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have e₁ : Real.log p - Real.log q ≤ 2 / q := by
    rw [← Real.log_div hp0.ne' hq0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp0 hq0)).trans ?_
    rw [div_sub_one hq0.ne']
    exact div_le_div_of_nonneg_right (by linarith) hq0.le
  have e₂ : Real.log q - Real.log p ≤ 2 / q := by
    rw [← Real.log_div hq0.ne' hp0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)).trans ?_
    rw [div_sub_one hp0.ne', div_le_div_iff₀ hp0 hq0]
    nlinarith
  exact abs_le.2 ⟨by linarith, e₁⟩

/-- The integer points at sup distance `k` from the origin, with a direction. -/
private lemma card_shell (k : ℕ) (S : Finset ((ℤ × ℤ) × Dir))
    (hS : ∀ p ∈ S, max p.1.1.natAbs p.1.2.natAbs = k) : S.card ≤ 16 * (k + 1) := by
  let I : Finset ℤ := Finset.Icc (-k : ℤ) k
  let B : Finset ℤ := {(k : ℤ), -(k : ℤ)}
  have hI : I.card = 2 * k + 1 := by simp only [I, Int.card_Icc]; omega
  have hB : B.card ≤ 2 := Finset.card_le_two
  have hsub : S ⊆ (B ×ˢ I ∪ I ×ˢ B) ×ˢ (Finset.univ : Finset Dir) := by
    intro p hp
    have := hS p hp
    simp only [Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true, B, I,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hU : (B ×ˢ I ∪ I ×ˢ B).card ≤ 8 * (k + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, hI]
    nlinarith
  have hD : (Finset.univ : Finset Dir).card = 2 := rfl
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, hD]
  omega

variable {V E : Type*} [Fintype V] [Fintype E] {src tgt : E → V}

/-- The shift `l log(1 + min(d, r))` along a distance function `r`. -/
private def logShift (l : ℝ) (d : ℕ) (r : V → ℕ) (x : V) : ℝ :=
  l * Real.log ((1 + min d (r x) : ℕ) : ℝ)

omit [Fintype V] [Fintype E] in
private lemma cosh_logShift {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1 / 2) (d : ℕ) {r : V → ℕ} (e : E)
    (h₁ : r (tgt e) ≤ r (src e) + 1) (h₂ : r (src e) ≤ r (tgt e) + 1) :
    Real.cosh (logShift l d r (tgt e) - logShift l d r (src e)) - 1 ≤
      ∑ k ∈ Finset.range (d + 1), if r (src e) = k then 4 * l ^ 2 / ((k : ℝ) + 1) ^ 2 else 0 := by
  rw [Finset.sum_ite_eq]
  split_ifs with hr
  · rw [Finset.mem_range] at hr
    have hm : min d (r (src e)) = r (src e) := by omega
    have hlog := abs_log_sub_log_le (p := 1 + min d (r (tgt e))) (q := 1 + min d (r (src e)))
      (by omega) (by omega) (by omega) (by omega)
    have hk : (0 : ℝ) < (r (src e) : ℝ) + 1 := by positivity
    have hy : |logShift l d r (tgt e) - logShift l d r (src e)| ≤ 2 * l / ((r (src e) : ℝ) + 1) := by
      rw [logShift, logShift, ← mul_sub, abs_mul, abs_of_nonneg hl]
      refine (mul_le_mul_of_nonneg_left hlog hl).trans (le_of_eq ?_)
      rw [hm]; push_cast; ring
    have hy1 : 2 * l / ((r (src e) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk]
      have : (0 : ℝ) ≤ r (src e) := Nat.cast_nonneg _
      linarith
    refine (cosh_sub_one_le (hy.trans hy1)).trans ?_
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hy 2).trans (le_of_eq ?_)
    rw [div_pow]; congr 1; ring
  · rw [Finset.mem_range] at hr
    have h1 : min d (r (src e)) = d := by omega
    have h2 : min d (r (tgt e)) = d := by omega
    simp [logShift, h1, h2]

/-- The general power bound, for a distance function whose shells are like those of the plane. -/
private lemma gibbsCorr_le_of_shells {β l : ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l) (hl' : l ≤ 1 / 2)
    {a b : V} {r : V → ℕ} (ha : r a = 0) (h₁ : ∀ e, r (tgt e) ≤ r (src e) + 1)
    (h₂ : ∀ e, r (src e) ≤ r (tgt e) + 1) (pos : E → (ℤ × ℤ) × Dir)
    (hpos : Function.Injective pos)
    (hr : ∀ e, r (src e) = max (pos e).1.1.natAbs (pos e).1.2.natAbs) (ω : E → UnitAddCircle) :
    ‖gibbsCorr src tgt (vonMises β) a b ω‖ ≤
      Real.exp (-(l * Real.log (1 + (r b : ℝ))) +
        β * (64 * l ^ 2 * (1 + Real.log (1 + (r b : ℝ))))) := by
  classical
  refine (gibbsCorr_le_shift src tgt hβ a b (logShift l (r b) r) ω).trans (Real.exp_le_exp.2 ?_)
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ hβ)
  · simp [logShift, ha]
  have hcount : ∀ k : ℕ, ((Finset.univ.filter fun e => r (src e) = k).card : ℝ) ≤ 16 * (k + 1) := by
    intro k
    have := card_shell k ((Finset.univ.filter fun e => r (src e) = k).image pos) (by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      rw [← hr]; exact (Finset.mem_filter.1 he).2)
    rw [Finset.card_image_of_injective _ hpos] at this
    exact_mod_cast this
  calc ∑ e, (Real.cosh (logShift l (r b) r (tgt e) - logShift l (r b) r (src e)) - 1)
      ≤ ∑ e, ∑ k ∈ Finset.range (r b + 1),
          (if r (src e) = k then 4 * l ^ 2 / ((k : ℝ) + 1) ^ 2 else 0) :=
        Finset.sum_le_sum fun e _ => cosh_logShift hl hl' (r b) e (h₁ e) (h₂ e)
    _ = ∑ k ∈ Finset.range (r b + 1), ((Finset.univ.filter fun e => r (src e) = k).card : ℝ) *
          (4 * l ^ 2 / ((k : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range (r b + 1), 64 * l ^ 2 * ((k : ℝ) + 1)⁻¹ := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine (mul_le_mul_of_nonneg_right (hcount k) (by positivity)).trans (le_of_eq ?_)
        field_simp; ring
    _ = 64 * l ^ 2 * (harmonic (r b + 1) : ℝ) := by
        rw [← Finset.mul_sum, harmonic]; push_cast; rfl
    _ ≤ 64 * l ^ 2 * (1 + Real.log (1 + (r b : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_le_one_add_log (r b + 1)).trans (le_of_eq ?_)
        push_cast; rw [add_comm (r b : ℝ) 1]

/-- The slope of the shift at inverse temperature `β`. -/
private def slopeOf (β : ℝ) : ℝ := min (1 / 2) (1 / (128 * β))

private lemma slopeOf_pos {β : ℝ} (hβ : 0 < β) : 0 < slopeOf β :=
  lt_min (by norm_num) (by positivity)

private lemma power_form {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    Real.exp (-(slopeOf β * Real.log (1 + (d : ℝ))) +
        β * (64 * slopeOf β ^ 2 * (1 + Real.log (1 + (d : ℝ))))) ≤
      Real.exp (slopeOf β / 2) * (1 + (d : ℝ)) ^ (-(slopeOf β / 2)) := by
  have hd : (0 : ℝ) < 1 + d := by positivity
  have hL : 0 ≤ Real.log (1 + (d : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hl := slopeOf_pos hβ
  have hb : 128 * β * slopeOf β ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
    field_simp
  rw [Real.rpow_def_of_pos hd, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_right hb
    (mul_nonneg hl.le (by linarith : 0 ≤ 1 + Real.log (1 + (d : ℝ))))
  nlinarith

end Shells

/-- The power bound on the torus, uniformly in the disorder. -/
theorem torus_gibbsCorr_power {β : ℝ} (hβ : 0 < β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n] (a b : Vertex n) (ω : Edge n → UnitAddCircle),
      ‖gibbsCorr torusSrc target (vonMises β) a b ω‖ ≤ C * (1 + (supDist a b : ℝ)) ^ (-c) := by
  refine ⟨Real.exp (slopeOf β / 2), slopeOf β / 2, Real.exp_pos _, half_pos (slopeOf_pos hβ), ?_⟩
  intro n _ a b ω
  refine le_trans ?_ (power_form hβ (supDist a b))
  refine gibbsCorr_le_of_shells hβ.le (slopeOf_pos hβ).le (min_le_left _ _) (r := supDist a)
    (supDist_self a) (fun e => ?_) (fun e => ?_)
    (fun e => (((a.1 - e.1.1).valMinAbs, (a.2 - e.1.2).valMinAbs), e.2)) ?_ (fun _ => rfl) ω
  · have h₁ := supDist_triangle a e.1 (target e)
    have h₂ := supDist_target e
    rw [supDist_comm] at h₂
    change supDist a (target e) ≤ supDist a e.1 + 1
    omega
  · have h₁ := supDist_triangle a (target e) e.1
    have h₂ := supDist_target e
    change supDist a e.1 ≤ supDist a (target e) + 1
    omega
  · rintro ⟨⟨x, y⟩, i⟩ ⟨⟨x', y'⟩, i'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hx, hy⟩, rfl⟩ := h
    have hx' := sub_right_injective (ZMod.injective_valMinAbs hx)
    have hy' := sub_right_injective (ZMod.injective_valMinAbs hy)
    rw [hx', hy']

/-- The power bound on finite parts of the plane, uniformly in the disorder. -/
theorem box_gibbsCorr_power {β : ℝ} (hβ : 0 < β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Λ : Finset Site) (a b : {x // x ∈ Λ})
      (ω : BoxEdge Λ → UnitAddCircle),
      ‖gibbsCorr (boxSrc Λ) (boxTgt Λ) (vonMises β) a b ω‖ ≤
        C * (1 + (siteDist a b : ℝ)) ^ (-c) := by
  refine ⟨Real.exp (slopeOf β / 2), slopeOf β / 2, Real.exp_pos _, half_pos (slopeOf_pos hβ), ?_⟩
  intro Λ a b ω
  refine le_trans ?_ (power_form hβ (siteDist a b))
  refine gibbsCorr_le_of_shells hβ.le (slopeOf_pos hβ).le (min_le_left _ _)
    (r := fun x : {x // x ∈ Λ} => siteDist a x) (by simp [siteDist]) (fun e => ?_) (fun e => ?_)
    (fun e => ((a.1.1 - e.1.1.1, a.1.2 - e.1.1.2), e.1.2)) ?_ (fun _ => rfl) ω
  · obtain ⟨⟨x, _ | _⟩, h⟩ := e <;> simp only [siteDist, boxSrc, boxTgt, siteTarget] <;> omega
  · obtain ⟨⟨x, _ | _⟩, h⟩ := e <;> simp only [siteDist, boxSrc, boxTgt, siteTarget] <;> omega
  · rintro ⟨⟨⟨x, y⟩, i⟩, h⟩ ⟨⟨⟨x', y'⟩, i'⟩, h'⟩ hh
    simp only [Prod.mk.injEq] at hh
    obtain ⟨⟨hx, hy⟩, rfl⟩ := hh
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    rfl

end BoseGas2D.Planar
