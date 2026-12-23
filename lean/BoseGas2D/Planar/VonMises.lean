-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.SpinDefs
public import BoseGas2D.Planar.TurnExp

/-!
# The densities `w_β`

They are positive smooth probability densities, and `w_β` at a smaller `β` is `w_β` at a larger `β`
convolved with a probability law.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

open TurnExp

private lemma vonMises_eq (β : ℝ) (u : UnitAddCircle) :
    vonMises β u = Real.exp (β * (eTurn u).re) / expMean β := rfl

private lemma continuous_vonMises (β : ℝ) : Continuous (vonMises β) :=
  (continuous_expRe β).div_const _

private lemma vonMises_pos (β : ℝ) (u : UnitAddCircle) : 0 < vonMises β u :=
  div_pos (Real.exp_pos _) (expMean_pos β)

private lemma integral_vonMises (β : ℝ) : ∫ u, vonMises β u = 1 := by
  simp only [vonMises_eq]
  rw [integral_div]
  exact div_self (expMean_pos β).ne'

theorem isNoise_vonMises (β : ℝ) : IsNoise (vonMises β) := by
  refine ⟨vonMises_pos β, ?_, integral_vonMises β⟩
  simp only [vonMises_eq, re_eTurn_coe]
  fun_prop

/-! ### The convolution identity

A combination `φ(X) = ∑ cᵢ exp(X·uᵢ)` of plane exponentials with unit vectors `uᵢ` has mean
`I₀(r) φ(X)` over the circle of radius `r` about `X`, and `I₀(r) > 1`. So `φ` cannot have a negative
interior minimum on a disk: if `φ ≥ 0` on the circle of radius `β₂`, then `φ ≥ 0` in the disk. The
value at `(β₁, 0)` is therefore a positive functional of the boundary values. The extension theorem
of M. Riesz and the representation theorem turn it into a measure on the circle. -/

section Convolution

/-- The combination `∑ cᵢ exp(X·uᵢ)` of plane exponentials. -/
private def planeSum (c : UnitAddCircle →₀ ℝ) (X : ℂ) : ℝ :=
  c.sum fun u a => a * Real.exp (X * (starRingEnd ℂ) (eTurn u)).re

private lemma continuous_planeSum (c : UnitAddCircle →₀ ℝ) : Continuous (planeSum c) := by
  unfold planeSum Finsupp.sum
  fun_prop

private lemma planeSum_add (c d : UnitAddCircle →₀ ℝ) (X : ℂ) :
    planeSum (c + d) X = planeSum c X + planeSum d X := by
  unfold planeSum
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private lemma planeSum_smul (a : ℝ) (c : UnitAddCircle →₀ ℝ) (X : ℂ) :
    planeSum (a • c) X = a * planeSum c X := by
  unfold planeSum
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => mul_assoc _ _ _

private lemma mean_exp (X : ℂ) (r : ℝ) (u : UnitAddCircle) :
    ∫ s, Real.exp ((X + r * eTurn s) * (starRingEnd ℂ) (eTurn u)).re =
      expMean r * Real.exp (X * (starRingEnd ℂ) (eTurn u)).re := by
  have h : ∀ s, Real.exp ((X + r * eTurn s) * (starRingEnd ℂ) (eTurn u)).re =
      Real.exp (X * (starRingEnd ℂ) (eTurn u)).re * Real.exp (r * (eTurn (s - u)).re) := by
    intro s
    rw [← Real.exp_add, eTurn_sub, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
  simp only [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun s => Real.exp (r * (eTurn s).re)) u,
    mul_comm]
  rfl

private lemma mean_planeSum (c : UnitAddCircle →₀ ℝ) (X : ℂ) (r : ℝ) :
    ∫ s, planeSum c (X + r * eTurn s) = expMean r * planeSum c X := by
  unfold planeSum Finsupp.sum
  rw [integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_const_mul, mean_exp]; ring
  · intro u _
    refine integrable_of_continuous ?_
    have := continuous_eTurn
    fun_prop

/-- The maximum principle. -/
private lemma planeSum_nonneg {c : UnitAddCircle →₀ ℝ} {R : ℝ}
    (hc : ∀ s, 0 ≤ planeSum c (R * eTurn s)) {X : ℂ} (hX : ‖X‖ ≤ R) : 0 ≤ planeSum c X := by
  obtain ⟨X₀, hX₀, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨X, by simpa using hX⟩ (continuous_planeSum c).continuousOn
  refine le_trans ?_ (hmin (by simpa using hX : X ∈ Metric.closedBall (0 : ℂ) R))
  rw [mem_closedBall_zero_iff] at hX₀
  by_contra! hneg
  rcases hX₀.eq_or_lt with h | h
  · obtain ⟨s, hs⟩ : ∃ s : UnitAddCircle, X₀ = R * eTurn s := by
      refine ⟨((X₀.arg / (2 * Real.pi) : ℝ) : UnitAddCircle), ?_⟩
      rw [eTurn_coe, mul_div_cancel₀ _ Real.two_pi_pos.ne', ← h, Complex.norm_mul_exp_arg_mul_I]
    exact absurd (hc s) (by rw [← hs]; exact not_le.2 hneg)
  · set r := R - ‖X₀‖ with hr
    have hr0 : 0 < r := sub_pos.2 h
    have hle : planeSum c X₀ ≤ ∫ s, planeSum c (X₀ + r * eTurn s) := by
      have hcont : Continuous fun s => planeSum c (X₀ + r * eTurn s) :=
        (continuous_planeSum c).comp
          (continuous_const.add (continuous_const.mul continuous_eTurn))
      calc planeSum c X₀ = ∫ _ : UnitAddCircle, planeSum c X₀ := by simp
        _ ≤ _ := integral_mono (integrable_const _) (integrable_of_continuous hcont) fun s => by
          refine hmin ?_
          rw [mem_closedBall_zero_iff]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_eTurn, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr]
          linarith
    rw [mean_planeSum] at hle
    nlinarith [one_lt_expMean hr0]

open scoped CompactlySupported

/-- The boundary values of a combination of plane exponentials. -/
private def boundary (R : ℝ) : (UnitAddCircle →₀ ℝ) →ₗ[ℝ] C_c(UnitAddCircle, ℝ) where
  toFun c := ⟨⟨fun s => planeSum c (R * eTurn s), (continuous_planeSum c).comp
    (continuous_const.mul continuous_eTurn)⟩, HasCompactSupport.of_compactSpace _⟩
  map_add' c d := by
    ext s
    exact planeSum_add c d _
  map_smul' a c := by
    ext s
    exact planeSum_smul a c _

/-- The value at a point of the plane. -/
private def valueAt (X : ℂ) : (UnitAddCircle →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun c := planeSum c X
  map_add' c d := planeSum_add c d X
  map_smul' a c := planeSum_smul a c X

/-- The cone of nonnegative functions. -/
private def nonnegCone : PointedCone ℝ C_c(UnitAddCircle, ℝ) where
  carrier := {f | ∀ s, 0 ≤ f s}
  add_mem' hf hg s := add_nonneg (hf s) (hg s)
  zero_mem' _ := le_rfl
  smul_mem' a _ hf s := mul_nonneg a.2 (hf s)

/-- A positive functional on the continuous functions that gives the value at `X`. -/
private lemma exists_functional {R : ℝ} {X : ℂ} (hX : ‖X‖ ≤ R) :
    ∃ g : C_c(UnitAddCircle, ℝ) →ₗ[ℝ] ℝ, (∀ c, g (boundary R c) = planeSum c X) ∧
      ∀ f, 0 ≤ f → 0 ≤ g f := by
  have hker : LinearMap.ker (boundary R) ≤ LinearMap.ker (valueAt X) := by
    intro c hc
    have h0 : ∀ s, planeSum c (R * eTurn s) = 0 := fun s =>
      DFunLike.congr_fun (LinearMap.mem_ker.1 hc) s
    have h1 : 0 ≤ planeSum c X := planeSum_nonneg (fun s => (h0 s).ge) hX
    have hn : ∀ Y, planeSum (-c) Y = -planeSum c Y := fun Y => (valueAt Y).map_neg c
    have h2 : 0 ≤ planeSum (-c) X :=
      planeSum_nonneg (fun s => by rw [hn, h0, neg_zero]) hX
    rw [hn] at h2
    have h3 : planeSum c X = 0 := le_antisymm (by linarith) h1
    exact LinearMap.mem_ker.2 h3
  let f₀ : LinearMap.range (boundary R) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (boundary R)).liftQ (valueAt X) hker).comp
      (boundary R).quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ c, f₀ ⟨boundary R c, c, rfl⟩ = planeSum c X := by
    intro c
    have : (boundary R).quotKerEquivRange.symm ⟨boundary R c, c, rfl⟩ =
        Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext ((boundary R).quotKerEquivRange_apply_mk c).symm
    change (LinearMap.ker (boundary R)).liftQ (valueAt X) hker
      ((boundary R).quotKerEquivRange.symm ⟨boundary R c, c, rfl⟩) = _
    rw [this]; rfl
  obtain ⟨g, hg, hpos⟩ := riesz_extension nonnegCone
    ⟨LinearMap.range (boundary R), f₀⟩ (by
      rintro ⟨_, c, rfl⟩ hc
      change 0 ≤ f₀ _
      rw [hf₀]
      exact planeSum_nonneg (fun s => hc s) hX) (by
      intro y
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s, -y s ≤ M := by
        obtain ⟨M, hM⟩ := (isCompact_range (y.continuous.neg)).bddAbove
        exact ⟨M, fun s => hM ⟨s, rfl⟩⟩
      refine ⟨⟨boundary R (Finsupp.single 0 (|M| * Real.exp |R|)), _, rfl⟩, fun s => ?_⟩
      have hval : boundary R (Finsupp.single 0 (|M| * Real.exp |R|)) s =
          |M| * Real.exp |R| * Real.exp (R * (eTurn s).re) := by
        change planeSum _ _ = _
        unfold planeSum
        rw [Finsupp.sum_single_index (by simp), eTurn_zero, map_one, mul_one,
          Complex.re_ofReal_mul]
      change 0 ≤ boundary R (Finsupp.single 0 (|M| * Real.exp |R|)) s + y s
      rw [hval, mul_assoc, ← Real.exp_add]
      have h1 : 1 ≤ Real.exp (|R| + R * (eTurn s).re) := Real.one_le_exp (by
        have := neg_abs_le (R * (eTurn s).re)
        rw [abs_mul] at this
        nlinarith [abs_re_eTurn_le s, abs_nonneg R])
      nlinarith [hM s, le_abs_self M, abs_nonneg M])
  exact ⟨g, fun c => (hg ⟨_, c, rfl⟩).trans (hf₀ c), fun f hf => hpos f hf⟩

/-- A finite measure on the circle of radius `R` that represents plane exponentials at `X`. -/
private lemma exists_measure {R : ℝ} {X : ℂ} (hX : ‖X‖ ≤ R) :
    ∃ ν : Measure UnitAddCircle, IsFiniteMeasure ν ∧ ∀ u,
      ∫ s, Real.exp (R * (eTurn (u - s)).re) ∂ν =
        Real.exp (X * (starRingEnd ℂ) (eTurn u)).re := by
  obtain ⟨g, hg, hpos⟩ := exists_functional hX
  refine ⟨RealRMK.rieszMeasure (PositiveLinearMap.mk₀ g hpos), inferInstance, fun u => ?_⟩
  have h := RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ g hpos)
    (boundary R (Finsupp.single u 1))
  have h1 : ∀ Y, planeSum (Finsupp.single u 1) Y =
      Real.exp (Y * (starRingEnd ℂ) (eTurn u)).re := fun Y => by
    unfold planeSum
    rw [Finsupp.sum_single_index (by simp), one_mul]
  have h2 : ∀ s, boundary R (Finsupp.single u 1) s = Real.exp (R * (eTurn (u - s)).re) := by
    intro s
    refine (h1 _).trans ?_
    rw [mul_assoc, Complex.re_ofReal_mul, ← eTurn_sub, ← re_eTurn_neg, neg_sub]
  simp only [h2] at h
  rw [h]
  exact (hg _).trans (h1 X)

end Convolution

/-- Lower `β` is higher `β` with independent noise added. -/
theorem vonMises_convolution {β₁ β₂ : ℝ} (h₀ : 0 ≤ β₁) (h : β₁ ≤ β₂) :
    ∃ κ : Measure UnitAddCircle, IsProbabilityMeasure κ ∧
      ∀ u, vonMises β₁ u = ∫ φ, vonMises β₂ (u - φ) ∂κ := by
  obtain ⟨ν, hν, hrep⟩ := exists_measure (R := β₂) (X := (β₁ : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg h₀])
  have hq : 0 ≤ expMean β₂ / expMean β₁ := (div_pos (expMean_pos _) (expMean_pos _)).le
  set κ : Measure UnitAddCircle := ENNReal.ofReal (expMean β₂ / expMean β₁) • ν with hκ
  have hfin : IsFiniteMeasure κ := by
    rw [hκ]; exact Measure.smul_finite ν ENNReal.ofReal_ne_top
  have key : ∀ u, vonMises β₁ u = ∫ φ, vonMises β₂ (u - φ) ∂κ := by
    intro u
    simp only [vonMises_eq]
    rw [hκ, integral_smul_measure, integral_div, hrep, ENNReal.toReal_ofReal hq,
      Complex.re_ofReal_mul, Complex.conj_re, smul_eq_mul]
    have := (expMean_pos β₁).ne'
    have := (expMean_pos β₂).ne'
    field_simp
  refine ⟨κ, ⟨?_⟩, key⟩
  have hint : Integrable (Function.uncurry fun u φ : UnitAddCircle => vonMises β₂ (u - φ))
      ((volume : Measure UnitAddCircle).prod κ) :=
    integrable_of_continuous ((continuous_vonMises β₂).comp (continuous_fst.sub continuous_snd))
  have h1 : (1 : ℝ) = κ.real Set.univ := by
    calc (1 : ℝ) = ∫ u, ∫ φ, vonMises β₂ (u - φ) ∂κ :=
          (integral_vonMises β₁).symm.trans (integral_congr_ae (.of_forall key))
      _ = ∫ φ, (∫ u, vonMises β₂ (u - φ)) ∂κ := integral_integral_swap hint
      _ = ∫ _, (1 : ℝ) ∂κ := by
          refine integral_congr_ae (.of_forall fun φ => ?_)
          exact (integral_sub_right_eq_self (vonMises β₂) φ).trans (integral_vonMises β₂)
      _ = κ.real Set.univ := by simp
  rw [Measure.real, eq_comm, ENNReal.toReal_eq_one_iff] at h1
  exact h1

/-! ### The second moment -/

private lemma sq_le_one_sub_cos {s : ℝ} (hs : s ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)) :
    s ^ 2 ≤ 1 - (eTurn (s : UnitAddCircle)).re := by
  have h : 2 / Real.pi * |Real.pi * s| ≤ |Real.sin (Real.pi * s)| := by
    refine Real.mul_abs_le_abs_sin ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have : |s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], hs.2⟩
    nlinarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h
  have h2 : (2 * |s|) ^ 2 ≤ |Real.sin (Real.pi * s)| ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, sq_abs, sq_abs, Real.sin_sq_eq_half_sub] at h2
  rw [re_eTurn_coe, show 2 * Real.pi * s = 2 * (Real.pi * s) by ring]
  nlinarith [sq_nonneg s]

/-- The mean of `1 - cos` under `w_β` tends to zero. -/
private lemma mean_one_sub_cos {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∫ u, (1 - (eTurn u).re) * vonMises β u ≤ ε := by
  set A : Set UnitAddCircle := {u | 1 - ε / 4 < (eTurn u).re} with hA
  have hAo : IsOpen A := isOpen_lt continuous_const continuous_re_eTurn
  have hA0 : (0 : UnitAddCircle) ∈ A := by
    simp only [hA, Set.mem_ofPred_eq, eTurn_zero, Complex.one_re]; linarith
  set q := (volume : Measure UnitAddCircle).real A with hq
  have hqpos : 0 < q :=
    ENNReal.toReal_pos (hAo.measure_pos _ ⟨0, hA0⟩).ne' (measure_ne_top _ _)
  -- the normalization is at least `q exp(β (1 - ε/4))`
  have hlow : ∀ β, 0 ≤ β → q * Real.exp (β * (1 - ε / 4)) ≤ expMean β := by
    intro β hβ
    have hi := integrable_of_continuous (μ := (volume : Measure UnitAddCircle)) (continuous_expRe β)
    calc q * Real.exp (β * (1 - ε / 4)) = ∫ _ in A, Real.exp (β * (1 - ε / 4)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ u in A, Real.exp (β * (eTurn u).re) := by
          refine setIntegral_mono_on (integrable_const _) hi.integrableOn hAo.measurableSet ?_
          intro u hu
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hu) hβ)
      _ ≤ expMean β := setIntegral_le_integral hi (.of_forall fun _ => (Real.exp_pos _).le)
  have hpt : ∀ β, 0 ≤ β → ∀ u : UnitAddCircle, (1 - (eTurn u).re) * Real.exp (β * (eTurn u).re) ≤
      ε / 2 * Real.exp (β * (eTurn u).re) + 2 * Real.exp (β * (1 - ε / 2)) := by
    intro β hβ u
    have h1 := abs_le.1 (abs_re_eTurn_le u)
    by_cases h : 1 - (eTurn u).re ≤ ε / 2
    · have := mul_le_mul_of_nonneg_right h (Real.exp_pos (β * (eTurn u).re)).le
      linarith [Real.exp_pos (β * (1 - ε / 2))]
    · push Not at h
      have h2 : Real.exp (β * (eTurn u).re) ≤ Real.exp (β * (1 - ε / 2)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hβ)
      have h3 := mul_le_mul (by linarith : 1 - (eTurn u).re ≤ 2) h2 (Real.exp_pos _).le two_pos.le
      have := mul_pos (half_pos hε) (Real.exp_pos (β * (eTurn u).re))
      linarith
  have hmean : ∀ β, 0 ≤ β → ∫ u, (1 - (eTurn u).re) * vonMises β u ≤
      ε / 2 + 2 / q * Real.exp (-(β * (ε / 4))) := by
    intro β hβ
    have hi := integrable_of_continuous (μ := (volume : Measure UnitAddCircle)) (continuous_expRe β)
    have hL : Integrable fun u : UnitAddCircle => (1 - (eTurn u).re) * Real.exp (β * (eTurn u).re) :=
      integrable_of_continuous ((continuous_const.sub continuous_re_eTurn).mul (continuous_expRe β))
    have h1 : ∫ u : UnitAddCircle, (1 - (eTurn u).re) * Real.exp (β * (eTurn u).re) ≤
        ε / 2 * expMean β + 2 * Real.exp (β * (1 - ε / 2)) := by
      refine (integral_mono hL ((hi.const_mul (ε / 2)).add (integrable_const _)) (hpt β hβ)).trans ?_
      refine (integral_add (hi.const_mul _) (integrable_const _)).le.trans ?_
      rw [integral_const_mul]; simp [expMean]
    have h2 : 2 * Real.exp (β * (1 - ε / 2)) ≤
        2 / q * Real.exp (-(β * (ε / 4))) * expMean β := by
      calc 2 * Real.exp (β * (1 - ε / 2)) =
            2 / q * Real.exp (-(β * (ε / 4))) * (q * Real.exp (β * (1 - ε / 4))) := by
            rw [show β * (1 - ε / 2) = -(β * (ε / 4)) + β * (1 - ε / 4) by ring, Real.exp_add]
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlow β hβ) (by positivity)
    have h3 : ∀ u : UnitAddCircle, (1 - (eTurn u).re) * vonMises β u =
        (1 - (eTurn u).re) * Real.exp (β * (eTurn u).re) / expMean β := fun u => by
      rw [vonMises_eq, mul_div_assoc]
    simp only [h3]
    rw [integral_div, div_le_iff₀ (expMean_pos β), add_mul]
    exact h1.trans (add_le_add le_rfl h2)
  -- choose `β₀`
  have hlim : Filter.Tendsto (fun β : ℝ => 2 / q * Real.exp (-(β * (ε / 4)))) Filter.atTop
      (nhds (2 / q * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_mul_const (by positivity))).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun β hβ => ?_⟩
  have := hB β ((le_max_left _ _).trans hβ)
  have := hmean β (one_pos.le.trans ((le_max_right _ _).trans hβ))
  linarith

/-- The second moment of `w_β`, on the representatives in `(-1/2, 1/2]`, tends to zero. -/
theorem vonMises_second_moment {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β →
      ∫ s in Set.Ioc (-1 / 2 : ℝ) (1 / 2), s ^ 2 * vonMises β (s : UnitAddCircle) ≤ ε := by
  obtain ⟨β₀, h₀, h⟩ := mean_one_sub_cos hε
  refine ⟨β₀, h₀, fun β hβ => le_trans ?_ (h β hβ)⟩
  rw [← UnitAddCircle.integral_preimage (-1 / 2), show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  have hw : Continuous fun s : ℝ => vonMises β (s : UnitAddCircle) :=
    (continuous_vonMises β).comp (AddCircle.continuous_mk' 1)
  have hr : Continuous fun s : ℝ => (eTurn (s : UnitAddCircle)).re :=
    continuous_re_eTurn.comp (AddCircle.continuous_mk' 1)
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs =>
    mul_le_mul_of_nonneg_right (sq_le_one_sub_cos hs) (vonMises_pos _ _).le
  · exact (((continuous_pow 2).mul hw).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · exact (((continuous_const.sub hr).mul hw).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

end BoseGas2D.Planar
