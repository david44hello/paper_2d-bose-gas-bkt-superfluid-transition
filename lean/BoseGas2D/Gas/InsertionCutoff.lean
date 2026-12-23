-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionPeriodic

/-!
# Insertion: the logarithmic cutoff

The function `cut` is one within the distance `b₀` of the lattice, zero beyond the distance `b`, and
linear in the logarithm of the distance between. Its Dirichlet integral over the cell is at most
`2π / log(b/b₀)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-! ### The profile -/

/-- The logarithmic profile: one up to `b₀`, zero beyond `b`. -/
def prof (b₀ b r : ℝ) : ℝ := (Real.log b - Real.log (max b₀ (min b r))) / Real.log (b / b₀)

section Profile

variable {b₀ b : ℝ}

theorem log_ratio_pos (h₀ : 0 < b₀) (h : b₀ < b) : 0 < Real.log (b / b₀) :=
  Real.log_pos ((one_lt_div h₀).2 h)

theorem prof_anti (h₀ : 0 < b₀) (h : b₀ < b) : Antitone (prof b₀ b) := by
  intro r r' hr
  refine div_le_div_of_nonneg_right ?_ (log_ratio_pos h₀ h).le
  refine sub_le_sub_left (Real.log_le_log (h₀.trans_le (le_max_left _ _)) ?_) _
  exact max_le_max le_rfl (min_le_min le_rfl hr)

theorem prof_eq_one (h₀ : 0 < b₀) (h : b₀ < b) {r : ℝ} (hr : r ≤ b₀) : prof b₀ b r = 1 := by
  have h1 : max b₀ (min b r) = b₀ := max_eq_left ((min_le_right _ _).trans hr)
  rw [prof, h1, ← Real.log_div (h₀.trans h).ne' h₀.ne', div_self (log_ratio_pos h₀ h).ne']

theorem prof_eq_zero (h : b₀ < b) {r : ℝ} (hr : b ≤ r) : prof b₀ b r = 0 := by
  have h1 : max b₀ (min b r) = b := by rw [min_eq_left hr, max_eq_right h.le]
  rw [prof, h1, sub_self, zero_div]

theorem prof_eq_of_mem {r : ℝ} (hr : r ∈ Icc b₀ b) :
    prof b₀ b r = (Real.log b - Real.log r) / Real.log (b / b₀) := by
  rw [prof, min_eq_right hr.2, max_eq_right hr.1]

theorem prof_nonneg (h₀ : 0 < b₀) (h : b₀ < b) (r : ℝ) : 0 ≤ prof b₀ b r := by
  rcases le_total b r with hr | hr
  · exact (prof_eq_zero h hr).ge
  · exact (prof_eq_zero h le_rfl).symm.le.trans (prof_anti h₀ h hr)

theorem prof_le_one (h₀ : 0 < b₀) (h : b₀ < b) (r : ℝ) : prof b₀ b r ≤ 1 := by
  rcases le_total r b₀ with hr | hr
  · exact (prof_eq_one h₀ h hr).le
  · exact (prof_anti h₀ h hr).trans (prof_eq_one h₀ h le_rfl).le

theorem log_sub_log_le (h₀ : 0 < b₀) {r r' : ℝ} (hr : b₀ ≤ r) (hr' : b₀ ≤ r') :
    Real.log r - Real.log r' ≤ |r - r'| / b₀ := by
  have h1 : 0 < r := h₀.trans_le hr
  have h2 : 0 < r' := h₀.trans_le hr'
  rw [← Real.log_div h1.ne' h2.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
  rw [div_sub_one h2.ne']
  calc _ ≤ |r - r'| / r' := div_le_div_of_nonneg_right (le_abs_self _) h2.le
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) h₀ hr'

theorem prof_lipschitz (h₀ : 0 < b₀) (h : b₀ < b) :
    LipschitzWith (Real.toNNReal (1 / (b₀ * Real.log (b / b₀)))) (prof b₀ b) := by
  have hl := log_ratio_pos h₀ h
  have hc : LipschitzWith 1 fun r : ℝ => max b₀ (min b r) :=
    (LipschitzWith.id.const_min b).const_max b₀
  refine LipschitzWith.of_le_add_mul' _ fun r r' => ?_
  have h1 := log_sub_log_le h₀ (le_max_left b₀ (min b r')) (le_max_left b₀ (min b r))
  have h2 := hc.dist_le_mul r' r
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at h2
  have h3 := h1.trans (div_le_div_of_nonneg_right h2 h₀.le)
  unfold prof
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hl]
  calc _ ≤ dist r r' / b₀ := by linarith
    _ = _ := by field_simp

end Profile

/-! ### The cutoff on the torus -/

/-- The squared gradient of a function of one position. -/
def gradP (f : Plane → ℝ) (z : Plane) : ℝ :=
  ∑ k : Fin 2, (fderiv ℝ f z (EuclideanSpace.single k 1)) ^ 2

theorem gradP_nonneg (f : Plane → ℝ) (z : Plane) : 0 ≤ gradP f z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem measurable_gradP (f : Plane → ℝ) : Measurable (gradP f) :=
  Finset.measurable_fun_sum _ fun _ _ => (measurable_fderiv_apply_const ℝ f _).pow_const 2

/-- The logarithmic cutoff near the points of the lattice. -/
def cut (L b₀ b : ℝ) (w : Plane) : ℝ := prof b₀ b (torusNorm L w)

/-- The square of the slope of the profile. -/
def slopeSq (b₀ b r : ℝ) : ℝ := (Ioo b₀ b).indicator (fun r => (r ^ 2 * Real.log (b / b₀) ^ 2)⁻¹) r

theorem slopeSq_nonneg (b₀ b r : ℝ) : 0 ≤ slopeSq b₀ b r :=
  indicator_nonneg (fun _ _ => by positivity) _

theorem measurable_slopeSq (b₀ b : ℝ) : Measurable (slopeSq b₀ b) := by
  unfold slopeSq
  exact Measurable.indicator (by fun_prop) measurableSet_Ioo

section Cut

variable {L b₀ b : ℝ}

theorem cut_nonneg (h₀ : 0 < b₀) (h : b₀ < b) (w : Plane) : 0 ≤ cut L b₀ b w := prof_nonneg h₀ h _

theorem cut_le_one (h₀ : 0 < b₀) (h : b₀ < b) (w : Plane) : cut L b₀ b w ≤ 1 := prof_le_one h₀ h _

theorem cut_period (w : Plane) (u : Fin 2 → ℤ) : cut L b₀ b (w + period L u) = cut L b₀ b w := by
  rw [cut, Unfold.torusNorm_add_period, cut]

theorem cut_lipschitz (h₀ : 0 < b₀) (h : b₀ < b) :
    LipschitzWith (Real.toNNReal (1 / (b₀ * Real.log (b / b₀)))) (cut L b₀ b) := by
  have h1 := (prof_lipschitz h₀ h).comp (lipschitz_torusNorm L)
  rw [mul_one] at h1
  exact h1

theorem cut_eq_one (h₀ : 0 < b₀) (h : b₀ < b) {w : Plane} (hw : torusNorm L w ≤ b₀) :
    cut L b₀ b w = 1 := prof_eq_one h₀ h hw

/-- The area covered by the cutoff. -/
theorem lintegral_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫⁻ w in cell L, ENNReal.ofReal (cut L b₀ b w) ≤ ENNReal.ofReal (Real.pi * b ^ 2) := by
  have hb := h₀.trans h
  have h1 : ∀ w : Plane, ENNReal.ofReal (cut L b₀ b w) ≤
      ∑' u, (Metric.ball (0 : Plane) b).indicator 1 (w + period L u) := by
    intro w
    by_cases hw : torusNorm L w < b
    · obtain ⟨u, hu⟩ := exists_torusNorm_eq hL w
      refine le_trans ?_ (ENNReal.le_tsum u)
      rw [indicator_of_mem (by rw [mem_ball_zero_iff, ← hu]; exact hw), Pi.one_apply]
      exact ENNReal.ofReal_le_one.2 (cut_le_one h₀ h w)
    · rw [cut, prof_eq_zero h (not_lt.1 hw), ENNReal.ofReal_zero]
      exact bot_le
  have hi : Measurable ((Metric.ball (0 : Plane) b).indicator (1 : Plane → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_ball
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_tsum fun u => by fun_prop, ← Unfold.lintegral_plane_eq hL,
    lintegral_indicator_one measurableSet_ball, EuclideanSpace.volume_ball_fin_two,
    ← ENNReal.ofReal_pow hb.le, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-! ### The gradient of the cutoff -/

/-- The derivative of the logarithm of the distance. -/
theorem hasFDerivAt_log_norm {p w : Plane} (hw : w + p ≠ 0) :
    HasFDerivAt (fun x : Plane => Real.log ‖x + p‖) ((‖w + p‖ ^ 2)⁻¹ • innerSL ℝ (w + p)) w := by
  have hn : ‖w + p‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h1 : HasFDerivAt (fun x : Plane => ‖x + p‖ ^ 2) (2 • innerSL ℝ (w + p)) w := by
    simpa using ((hasFDerivAt_id w).add_const p).norm_sq
  have h2 := (h1.log (pow_ne_zero 2 hn)).const_mul (2⁻¹ : ℝ)
  have h3 : (fun x : Plane => (2⁻¹ : ℝ) * Real.log (‖x + p‖ ^ 2)) =
      fun x => Real.log ‖x + p‖ := by
    funext x
    rw [Real.log_pow]
    push_cast
    ring
  rw [h3] at h2
  convert! h2 using 1
  ext x
  simp
  ring

/-- Where the cutoff is differentiable, its gradient is that of the logarithm of the distance to the
next lattice point. -/
theorem gradP_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) {w : Plane}
    (hd : DifferentiableAt ℝ (cut L b₀ b) w) :
    ENNReal.ofReal (gradP (cut L b₀ b) w) ≤
      ∑' u, ENNReal.ofReal (slopeSq b₀ b ‖w + period L u‖) := by
  have hflat : fderiv ℝ (cut L b₀ b) w = 0 → ENNReal.ofReal (gradP (cut L b₀ b) w) ≤
      ∑' u, ENNReal.ofReal (slopeSq b₀ b ‖w + period L u‖) := by
    intro h0
    simp [gradP, h0]
  rcases le_or_gt (torusNorm L w) b₀ with h1 | h1
  · refine hflat (IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun x => ?_))
    rw [cut_eq_one h₀ h h1]
    exact cut_le_one h₀ h x
  rcases le_or_gt b (torusNorm L w) with h2 | h2
  · refine hflat (IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun x => ?_))
    rw [cut, prof_eq_zero h h2]
    exact cut_nonneg h₀ h x
  obtain ⟨u, hu⟩ := exists_torusNorm_eq hL w
  refine le_trans ?_ (ENNReal.le_tsum u)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hu] at h1 h2
  have hne : w + period L u ≠ 0 := norm_ne_zero_iff.1 (h₀.trans h1).ne'
  set Λ := Real.log (b / b₀) with hΛ
  -- the function with the distance to one fixed lattice point
  have hφ : HasFDerivAt (fun x : Plane => prof b₀ b ‖x + period L u‖)
      (-(Λ⁻¹ • ((‖w + period L u‖ ^ 2)⁻¹ • innerSL ℝ (w + period L u)))) w := by
    have h3 := ((hasFDerivAt_log_norm hne).const_sub (Real.log b)).const_mul Λ⁻¹
    rw [smul_neg] at h3
    refine h3.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun x : Plane => ‖x + period L u‖) w := by fun_prop
    filter_upwards [hc (Ioo_mem_nhds h1 h2)] with x hx
    rw [prof_eq_of_mem ⟨hx.1.le, hx.2.le⟩, div_eq_inv_mul]
  have hD : fderiv ℝ (cut L b₀ b) w =
      -(Λ⁻¹ • ((‖w + period L u‖ ^ 2)⁻¹ • innerSL ℝ (w + period L u))) := by
    have hmin : IsLocalMin (fun x => cut L b₀ b x - prof b₀ b ‖x + period L u‖) w := by
      refine Eventually.of_forall fun x => ?_
      have h4 : cut L b₀ b w = prof b₀ b ‖w + period L u‖ := by rw [cut, hu]
      have h5 : prof b₀ b ‖x + period L u‖ ≤ cut L b₀ b x := prof_anti h₀ h (torusNorm_le L x u)
      change cut L b₀ b w - prof b₀ b ‖w + period L u‖ ≤ cut L b₀ b x - prof b₀ b ‖x + period L u‖
      linarith
    have h5 := hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub hφ)
    exact sub_eq_zero.1 h5
  set y := w + period L u with hy
  have hyn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hcoord : ∀ k : Fin 2, (innerSL ℝ y) (EuclideanSpace.single k 1) = y k := fun k => by
    simp [EuclideanSpace.inner_single_right]
  have h6 : gradP (cut L b₀ b) w = Λ⁻¹ ^ 2 * (‖y‖ ^ 2)⁻¹ ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
    rw [gradP, Fin.sum_univ_two, hD]
    simp only [neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hcoord]
    ring
  have hmem : ‖y‖ ∈ Ioo b₀ b := ⟨h1, h2⟩
  rw [h6, slopeSq, indicator_of_mem hmem, ← Unfold.norm_sq_plane, ← hΛ]
  refine le_of_eq ?_
  field_simp

/-- The Dirichlet integral of the logarithm over an annulus. -/
theorem lintegral_slopeSq (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫⁻ x : Plane, ENNReal.ofReal (slopeSq b₀ b ‖x‖) =
      ENNReal.ofReal (2 * Real.pi / Real.log (b / b₀)) := by
  set Λ := Real.log (b / b₀) with hΛ
  have hΛ0 : 0 < Λ := log_ratio_pos h₀ h
  have hdim : Module.finrank ℝ Plane = 2 := by simp
  have h1 : (fun y : ℝ => y ^ (Module.finrank ℝ Plane - 1) • slopeSq b₀ b y) =
      (Ioo b₀ b).indicator fun y => (Λ ^ 2)⁻¹ * y⁻¹ := by
    funext y
    rw [hdim, slopeSq, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    by_cases hy : y ∈ Ioo b₀ b
    · have : y ≠ 0 := (h₀.trans hy.1).ne'
      simp only [indicator_of_mem hy, smul_eq_mul, ← hΛ]
      field_simp
    · simp [indicator_of_notMem hy]
  have hsub : Ioo b₀ b ⊆ Ioi 0 := fun y hy => h₀.trans hy.1
  have hii : IntervalIntegrable (fun y : ℝ => (Λ ^ 2)⁻¹ * y⁻¹) volume b₀ b := by
    refine (intervalIntegrable_inv_iff.2 (Or.inr ?_)).const_mul _
    rw [uIcc_of_le h.le]
    exact fun h0 => absurd h0.1 (not_le.2 h₀)
  have hio : IntegrableOn (fun y : ℝ => (Λ ^ 2)⁻¹ * y⁻¹) (Ioo b₀ b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h.le).1 hii
  have hint : Integrable (fun x : Plane => slopeSq b₀ b ‖x‖) := by
    refine (integrable_fun_norm_addHaar volume (f := slopeSq b₀ b)).2 ?_
    rw [h1]
    exact ((integrable_indicator_iff measurableSet_Ioo).2 hio).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => slopeSq_nonneg _ _ _),
    integral_fun_norm_addHaar volume (slopeSq b₀ b), h1, setIntegral_indicator measurableSet_Ioo,
    inter_eq_self_of_subset_right hsub, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h.le, integral_inv_of_pos h₀ (h₀.trans h), ← hΛ, hdim,
    Measure.real, EuclideanSpace.volume_ball_fin_two]
  congr 1
  simp [ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp

/-- **The Dirichlet integral of the cutoff** over the cell. -/
theorem lintegral_gradP_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫⁻ w in cell L, ENNReal.ofReal (gradP (cut L b₀ b) w) ≤
      ENNReal.ofReal (2 * Real.pi / Real.log (b / b₀)) := by
  have hd : ∀ᵐ w ∂(volume.restrict (cell L)), DifferentiableAt ℝ (cut L b₀ b) w :=
    ae_restrict_of_ae (cut_lipschitz h₀ h).ae_differentiableAt
  have hm : Measurable fun x : Plane => ENNReal.ofReal (slopeSq b₀ b ‖x‖) :=
    ((measurable_slopeSq b₀ b).comp measurable_norm).ennreal_ofReal
  have hmu : ∀ u : Fin 2 → ℤ, Measurable fun x : Plane =>
      ENNReal.ofReal (slopeSq b₀ b ‖x + period L u‖) := fun u =>
    hm.comp (measurable_id.add_const (period L u))
  refine (lintegral_mono_ae (hd.mono fun w hw => gradP_cut_le hL h₀ h hw)).trans ?_
  rw [lintegral_tsum fun u => (hmu u).aemeasurable,
    ← Unfold.lintegral_plane_eq hL fun x => ENNReal.ofReal (slopeSq b₀ b ‖x‖), lintegral_slopeSq h₀ h]

end Cut

end BoseGas2D.Gas.Insertion
