-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Definitions

/-!
# The energy of two particles in a square

Inequality (7.3): in a square of side `a`, the kinetic energy of one particle and its repulsion from a
fixed point of the square are together at least of the order `1/(a² log a)`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The square of side `a` with lower left corner `q`. -/
def square (q : Plane) (a : ℝ) : Set Plane := {x | ∀ i, x i ∈ Ico (q i) (q i + a)}

/-- The bounded minorant `min(v, 1)` of the interaction. -/
def minorant (v : ℝ → ℝ≥0∞) (r : ℝ) : ℝ := (min (v r) 1).toReal

namespace PairBound

/-! ### The square -/

theorem measurableSet_square (q : Plane) (a : ℝ) : MeasurableSet (square q a) := by
  have : square q a = ⋂ i, (fun x : Plane => x i) ⁻¹' Ico (q i) (q i + a) := by
    ext x; simp [square]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

theorem volume_square (q : Plane) (a : ℝ) : volume (square q a) = ENNReal.ofReal a ^ 2 := by
  have h : square q a = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹'
      (Set.univ.pi fun i => Ico (q i) (q i + a)) := by
    ext x; simp [square]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico]

theorem segment_mem_square {q x z : Plane} {a s : ℝ} (hx : x ∈ square q a) (hz : z ∈ square q a)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : z + s • (x - z) ∈ square q a := by
  intro i
  have h2 := hx i
  have h3 := hz i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mem_Ico] at *
  constructor
  · nlinarith
  · rcases eq_or_lt_of_le h0 with h | h
    · subst h; linarith
    · nlinarith

theorem norm_sub_sq_le {q x z : Plane} {a : ℝ} (hx : x ∈ square q a) (hz : z ∈ square q a) :
    ‖x - z‖ ^ 2 ≤ 2 * a ^ 2 := by
  have h : ∀ i, (x i - z i) ^ 2 ≤ a ^ 2 := fun i => by
    have h2 := hx i
    have h3 := hz i
    simp only [mem_Ico] at h2 h3
    apply sq_le_sq'
    · linarith
    · linarith
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  linarith [h 0, h 1]

theorem isBounded_square (q : Plane) (a : ℝ) : Bornology.IsBounded (square q a) := by
  rw [Metric.isBounded_iff]
  refine ⟨√(2 * a ^ 2), fun x hx z hz => ?_⟩
  rw [dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (norm_sub_sq_le hx hz)

/-- A continuous function is integrable on a square. -/
theorem integrableOn_square {h : Plane → ℝ} (hh : Continuous h) (q : Plane) (a : ℝ) :
    IntegrableOn h (square q a) :=
  (hh.continuousOn.integrableOn_compact (isBounded_square q a).isCompact_closure).mono_set
    subset_closure

/-! ### Substitution along segments -/

theorem lintegral_segment {F : Plane → ℝ≥0∞} (hF : Measurable F) (z : Plane) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, F (z + s • (x - z)) = ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ w, F w := by
  have h1 : ∫⁻ x, F (z + s • (x - z)) = ∫⁻ x, F (z + s • x) :=
    lintegral_sub_right_eq_self (fun x => F (z + s • x)) z
  have h2 : ∫⁻ x, F (z + s • x) = ∫⁻ x, F (z + x) ∂(Measure.map (s • ·) volume) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [h1, h2, Measure.map_addHaar_smul _ hs.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self F z]
  simp [finrank_euclideanSpace, abs_of_pos hs]

/-- For fixed `z` the points `z + s (x - z)` stay in the square. -/
theorem lintegral_segment_le {g : Plane → ℝ≥0∞} (hg : Measurable g) {q z : Plane} {a s : ℝ}
    (hz : z ∈ square q a) (h0 : 0 < s) (h1 : s ≤ 1) :
    ∫⁻ x in square q a, g (z + s • (x - z)) ≤
      ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ w in square q a, g w := by
  have hQ := measurableSet_square q a
  rw [← lintegral_indicator hQ g, ← lintegral_segment (hg.indicator hQ) z h0,
    ← lintegral_indicator hQ]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ square q a
  · rw [indicator_of_mem hx, indicator_of_mem (segment_mem_square hx hz h0.le h1)]
  · rw [indicator_of_notMem hx]; exact zero_le

/-- The pairs of points of the square for a fixed parameter of the segment. -/
theorem lintegral_pair_le {g : Plane → ℝ≥0∞} (hg : Measurable g) (q : Plane) {a s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) :
    ∫⁻ z in square q a, ∫⁻ x in square q a, g (z + s • (x - z)) ≤
      4 * ENNReal.ofReal a ^ 2 * ∫⁻ w in square q a, g w := by
  have hQ := measurableSet_square q a
  have key : ∀ t : ℝ, 2⁻¹ ≤ t → t ≤ 1 → ∀ G : ℝ≥0∞,
      ENNReal.ofReal ((t ^ 2)⁻¹) * G ≤ 4 * G := fun t ht _ G => by
    have h4 : (t ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    calc _ ≤ ENNReal.ofReal 4 * G := by gcongr
      _ = _ := by norm_num
  have fin : ∀ F : Plane → ℝ≥0∞, (∀ z ∈ square q a, F z ≤ 4 * ∫⁻ w in square q a, g w) →
      ∫⁻ z in square q a, F z ≤ 4 * ENNReal.ofReal a ^ 2 * ∫⁻ w in square q a, g w := fun F hF => by
    calc _ ≤ ∫⁻ z in square q a, 4 * ∫⁻ w in square q a, g w := setLIntegral_mono' hQ hF
      _ = _ := by rw [setLIntegral_const, volume_square]; ring
  rcases le_total 2⁻¹ s with hs | hs
  · exact fin _ fun z hz => (lintegral_segment_le hg hz h0 h1.le).trans (key s hs h1.le _)
  · rw [lintegral_lintegral_swap (by fun_prop)]
    refine fin _ fun x hx => ?_
    have e : ∀ z : Plane, z + s • (x - z) = x + (1 - s) • (z - x) := fun z => by
      module
    simp_rw [e]
    exact (lintegral_segment_le hg hx (by linarith) (by linarith)).trans
      (key (1 - s) (by linarith) (by linarith) _)

/-! ### The weight along the segment -/

theorem lintegral_cube_le {r b : ℝ} (hr : 0 ≤ r) (hb : 0 < b) :
    ∫⁻ s in Ioo (0 : ℝ) 1, (if r ≤ b * s then ENNReal.ofReal (r ^ 2 * (s ^ 3)⁻¹) else 0) ≤
      ENNReal.ofReal (b ^ 2 / 2) := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  have hρ : 0 < r / b := by positivity
  calc _ ≤ ∫⁻ s in Ici (r / b), ENNReal.ofReal (r ^ 2 * s ^ (-3 : ℝ)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ici]
        refine lintegral_mono fun s => ?_
        by_cases h1 : s ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem h1]
          split_ifs with h2
          · have h3 : s ∈ Ici (r / b) := by
              rw [mem_Ici, div_le_iff₀ hb]; linarith
            rw [indicator_of_mem h3, Real.rpow_neg h1.1.le]
            norm_cast
          · exact zero_le
        · rw [indicator_of_notMem h1]; exact zero_le
    _ = ∫⁻ s in Ioi (r / b), ENNReal.ofReal (r ^ 2 * s ^ (-3 : ℝ)) :=
        setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ s in Ioi (r / b), r ^ 2 * s ^ (-3 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_Ioi_rpow_of_lt (by norm_num) hρ).const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have : 0 < s := hρ.trans hs
        positivity
    _ ≤ _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hρ]
        apply le_of_eq
        congr 1
        have e : (-3 : ℝ) + 1 = -(2 : ℕ) := by norm_num
        rw [e, Real.rpow_neg hρ.le, Real.rpow_natCast]
        field_simp
        norm_num

/-- The weight of a point at distance `r` from the end point, reached at the parameter `s`. -/
def polarWeight (b s r : ℝ) : ℝ≥0∞ := if r ≤ b * s then ENNReal.ofReal (r ^ 2 * (s ^ 3)⁻¹) else 0

theorem measurable_polarWeight (b : ℝ) : Measurable fun p : ℝ × ℝ => polarWeight b p.1 p.2 := by
  unfold polarWeight
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const

/-- The substitution `w = z + s (x - z)` in the weighted integral. -/
theorem lintegral_polar_step {g : Plane → ℝ≥0∞} (hg : Measurable g) {q z : Plane} {a b s : ℝ}
    (hb0 : 0 < b) (hb2 : b ^ 2 = 2 * a ^ 2) (hz : z ∈ square q a) (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ x in square q a,
      ENNReal.ofReal s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2)) ≤
        ∫⁻ w in square q a, g w * polarWeight b s ‖w - z‖ := by
  have hQ := measurableSet_square q a
  have hw : Measurable fun w : Plane => polarWeight b s ‖w - z‖ :=
    (measurable_polarWeight b).comp (by fun_prop : Measurable fun w : Plane => (s, ‖w - z‖))
  have hm : Measurable fun w => g w * (ENNReal.ofReal (s ^ 2) * polarWeight b s ‖w - z‖) :=
    hg.mul (hw.const_mul _)
  calc _ ≤ ∫⁻ x, (square q a).indicator
            (fun w => g w * (ENNReal.ofReal (s ^ 2) * polarWeight b s ‖w - z‖))
            (z + s • (x - z)) := by
        rw [← lintegral_indicator hQ]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ square q a
        · rw [indicator_of_mem hx, indicator_of_mem (segment_mem_square hx hz hs0.le hs1.le)]
          have e1 : ‖z + s • (x - z) - z‖ = s * ‖x - z‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
          have e2 : ‖x - z‖ ≤ b :=
            (sq_le_sq₀ (norm_nonneg _) hb0.le).1 (by rw [hb2]; exact norm_sub_sq_le hx hz)
          have e4 : s * ‖x - z‖ ≤ b * s := by rw [mul_comm b]; gcongr
          have e3 : polarWeight b s (s * ‖x - z‖) =
              ENNReal.ofReal ((s * ‖x - z‖) ^ 2 * (s ^ 3)⁻¹) := ite_eq_left e4
          rw [e1, e3, ← ENNReal.ofReal_mul (by positivity), mul_left_comm,
            ← ENNReal.ofReal_mul hs0.le]
          have e5 : s * ‖x - z‖ ^ 2 = s ^ 2 * ((s * ‖x - z‖) ^ 2 * (s ^ 3)⁻¹) := by field_simp
          rw [e5]
        · rw [indicator_of_notMem hx]; exact zero_le
    _ = ENNReal.ofReal ((s ^ 2)⁻¹) *
          ∫⁻ w in square q a, g w * (ENNReal.ofReal (s ^ 2) * polarWeight b s ‖w - z‖) := by
        rw [lintegral_segment (hm.indicator hQ) z hs0, lintegral_indicator hQ]
    _ = _ := by
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun w => ?_
        rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal ((s ^ 2)⁻¹)),
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]

/-- For a fixed end point `z`, the segments to the points of the square with the weight `s`: no
logarithm is lost here, because a point `w` is reached only for `s ≥ |w - z| / (√2 a)`. -/
theorem lintegral_polar_le {g : Plane → ℝ≥0∞} (hg : Measurable g) {q z : Plane} {a : ℝ} (ha : 0 < a)
    (hz : z ∈ square q a) :
    ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ x in square q a,
        ENNReal.ofReal s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2)) ≤
      ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w := by
  obtain ⟨b, hb0, hb2⟩ : ∃ b : ℝ, 0 < b ∧ b ^ 2 = 2 * a ^ 2 :=
    ⟨√2 * a, by positivity, by rw [mul_pow, Real.sq_sqrt (by norm_num)]⟩
  have hw := measurable_polarWeight b
  calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ w in square q a, g w * polarWeight b s ‖w - z‖ :=
        setLIntegral_mono' measurableSet_Ioo fun s hs => lintegral_polar_step hg hb0 hb2 hz hs.1 hs.2
    _ = ∫⁻ w in square q a, ∫⁻ s in Ioo (0 : ℝ) 1, g w * polarWeight b s ‖w - z‖ :=
        lintegral_lintegral_swap ((hg.comp measurable_snd).mul
          (hw.comp (by fun_prop : Measurable fun p : ℝ × Plane => (p.1, ‖p.2 - z‖)))).aemeasurable
    _ ≤ ∫⁻ w in square q a, g w * ENNReal.ofReal (a ^ 2) := by
        refine lintegral_mono fun w => ?_
        have hs : Measurable fun s : ℝ => polarWeight b s ‖w - z‖ :=
          hw.comp (by fun_prop : Measurable fun s : ℝ => (s, ‖w - z‖))
        rw [lintegral_const_mul _ hs]
        gcongr
        refine (lintegral_cube_le (norm_nonneg (w - z)) hb0).trans (le_of_eq ?_)
        rw [hb2]
        congr 1
        ring
    _ = _ := by rw [lintegral_mul_const _ hg, mul_comm]

/-- The Cauchy-Schwarz inequality with a weight. -/
theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {w h : α → ℝ≥0∞}
    (hw : Measurable w) (hh : Measurable h) (h0 : ∀ x, w x ≠ 0) (h1 : ∀ x, w x ≠ ⊤) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, (w x)⁻¹ ∂μ) * ∫⁻ x, w x * h x ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => ((w x)⁻¹) ^ (1 / 2 : ℝ)) (g := fun x => w x ^ (1 / 2 : ℝ) * h x)
    (by fun_prop) (by fun_prop)
  have e1 : ∀ x, (w x)⁻¹ ^ (1 / 2 : ℝ) * (w x ^ (1 / 2 : ℝ) * h x) = h x := fun x => by
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.inv_mul_cancel (h0 x) (h1 x), ENNReal.one_rpow, one_mul]
  have e2 : ∀ u : ℝ≥0∞, (u ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = u := fun u => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ x, (w x ^ (1 / 2 : ℝ) * h x) ^ (2 : ℝ) = w x * h x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, e2, e3] at H
  calc _ ≤ ((∫⁻ x, (w x)⁻¹ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, w x * h x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, e2, e2]

/-- The increment of a function along a segment. -/
theorem enorm_sub_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (x z : Plane) :
    ‖f x - f z‖ₑ ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, ‖fderiv ℝ f (z + s • (x - z))‖ₑ * ‖x - z‖ₑ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (z + s • (x - z)))
      (fderiv ℝ f (z + s • (x - z)) (x - z)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => z + s • (x - z)) (x - z) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - z)).const_add z
    exact (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
  have hc : Continuous fun s : ℝ => fderiv ℝ f (z + s • (x - z)) (x - z) :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 1)
  simp only [one_smul, add_sub_cancel, zero_smul, add_zero] at h
  rw [← h, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (enorm_integral_le_lintegral_enorm _).trans
    (lintegral_mono fun s => ContinuousLinearMap.le_opENorm _ _)

/-- The weight `max(s, 1/a)` in the parameter of the segment. -/
def weight (a s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (max s a⁻¹)

theorem measurable_weight (a : ℝ) : Measurable (weight a) := by unfold weight; fun_prop

theorem weight_ne_zero {a : ℝ} (ha : 0 < a) (s : ℝ) : weight a s ≠ 0 := by
  have : 0 < max s a⁻¹ := lt_max_of_lt_right (by positivity)
  exact (ENNReal.ofReal_pos.2 this).ne'

theorem weight_ne_top (a s : ℝ) : weight a s ≠ ⊤ := ENNReal.ofReal_ne_top

theorem weight_le (a s : ℝ) :
    weight a s ≤ ENNReal.ofReal s + (Iio a⁻¹).indicator (fun _ => ENNReal.ofReal a⁻¹) s := by
  unfold weight
  rcases lt_or_ge s a⁻¹ with h | h
  · rw [max_eq_right h.le, indicator_of_mem (mem_Iio.2 h)]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

theorem lintegral_inv_weight {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ s in Ioo (0 : ℝ) 1, (weight a s)⁻¹ ≤ ENNReal.ofReal (1 + Real.log a) := by
  have h0 : 0 < a := by linarith
  have hi : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioc 0 a⁻¹ ∪ Ioc a⁻¹ 1 := fun s hs => by
    rcases le_or_gt s a⁻¹ with h | h
    · exact Or.inl ⟨hs.1, h⟩
    · exact Or.inr ⟨h, hs.2.le⟩
  have b1 : ∫⁻ s in Ioc 0 a⁻¹, (weight a s)⁻¹ ≤ 1 := by
    calc _ ≤ ∫⁻ _ in Ioc 0 a⁻¹, ENNReal.ofReal a := by
          refine lintegral_mono fun s => ?_
          rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos h0]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      _ = 1 := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul h0.le,
            mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one]
  have b2 : ∫⁻ s in Ioc a⁻¹ 1, (weight a s)⁻¹ ≤ ENNReal.ofReal (Real.log a) := by
    have hint : IntervalIntegrable (fun s : ℝ => s⁻¹) volume a⁻¹ 1 :=
      intervalIntegral.intervalIntegrable_inv (fun s hs => by
        rw [uIcc_of_le hi] at hs
        exact ((inv_pos.2 h0).trans_le hs.1).ne') continuousOn_id
    calc _ ≤ ∫⁻ s in Ioc a⁻¹ 1, ENNReal.ofReal s⁻¹ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hs0 : 0 < s := (inv_pos.2 h0).trans hs.1
          rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (inv_pos.2 hs0), inv_inv]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ = ENNReal.ofReal (∫ s in Ioc a⁻¹ 1, s⁻¹) := by
          rw [ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hi).1 hint)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (inv_pos.2 ((inv_pos.2 h0).trans hs.1)).le
      _ = _ := by
          rw [← intervalIntegral.integral_of_le hi, integral_inv_of_pos (by positivity) one_pos,
            one_div, inv_inv]
  calc _ ≤ ∫⁻ s in Ioc 0 a⁻¹ ∪ Ioc a⁻¹ 1, (weight a s)⁻¹ := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ 1 + ENNReal.ofReal (Real.log a) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_add zero_le_one (Real.log_nonneg ha), ENNReal.ofReal_one]

/-- The part of the weight for the short parameters `s < 1/a`. -/
def low (a s : ℝ) : ℝ≥0∞ := (Iio a⁻¹).indicator (fun _ => ENNReal.ofReal a⁻¹) s

theorem measurable_low (a : ℝ) : Measurable (low a) :=
  measurable_const.indicator measurableSet_Iio

theorem lintegral_low {a : ℝ} :
    ∫⁻ s in Ioo (0 : ℝ) 1, low a s ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal a⁻¹ := by
  unfold low
  rw [lintegral_indicator_const measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  gcongr
  calc _ ≤ volume (Ioo 0 a⁻¹) := measure_mono fun s hs => ⟨hs.2.1, hs.1⟩
    _ = _ := by rw [Real.volume_Ioo, sub_zero]

/-- The short parameters, for which both end points are averaged over the square. -/
theorem lintegral_low_le {g : Plane → ℝ≥0∞} (hg : Measurable g) (q : Plane) {a : ℝ} (ha : 0 < a) :
    ∫⁻ z in square q a, ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ x in square q a,
        low a s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2)) ≤
      8 * ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w := by
  have hQ := measurableSet_square q a
  have hl := measurable_low a
  set G := ∫⁻ w in square q a, g w
  calc _ ≤ ∫⁻ z in square q a, ∫⁻ s in Ioo (0 : ℝ) 1,
          low a s * ENNReal.ofReal (2 * a ^ 2) * ∫⁻ x in square q a, g (z + s • (x - z)) := by
        refine setLIntegral_mono' hQ fun z hz => lintegral_mono fun s => ?_
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine setLIntegral_mono' hQ fun x hx => ?_
        calc _ ≤ low a s * (g (z + s • (x - z)) * ENNReal.ofReal (2 * a ^ 2)) := by
              gcongr; exact norm_sub_sq_le hx hz
          _ = _ := by ring
    _ = ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ z in square q a,
          low a s * ENNReal.ofReal (2 * a ^ 2) * ∫⁻ x in square q a, g (z + s • (x - z)) :=
        lintegral_lintegral_swap (by fun_prop)
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1,
          low a s * (ENNReal.ofReal (2 * a ^ 2) * (4 * ENNReal.ofReal a ^ 2 * G)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        rw [lintegral_const_mul _ (by fun_prop), mul_assoc]
        gcongr
        exact lintegral_pair_le hg q hs.1 hs.2
    _ = (∫⁻ s in Ioo (0 : ℝ) 1, low a s) *
          (ENNReal.ofReal (2 * a ^ 2) * (4 * ENNReal.ofReal a ^ 2 * G)) := lintegral_mul_const _ hl
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal a⁻¹ *
          (ENNReal.ofReal (2 * a ^ 2) * (4 * ENNReal.ofReal a ^ 2 * G)) := by
        gcongr; exact lintegral_low
    _ = _ := by
        have e4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
        have e8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
        rw [e4, e8, ← ENNReal.ofReal_pow ha.le, ← mul_assoc, ← mul_assoc]
        simp only [← mul_assoc]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        field_simp
        norm_num

/-- The square of the mean increment from a fixed end point. -/
theorem sq_lintegral_enorm_sub_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (q z : Plane) {a : ℝ}
    (ha : 1 ≤ a) :
    (∫⁻ x in square q a, ‖f x - f z‖ₑ) ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (1 + Real.log a) *
        ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ x in square q a, weight a s *
          (‖fderiv ℝ f (z + s • (x - z))‖ₑ ^ 2 * ENNReal.ofReal (‖x - z‖ ^ 2)) := by
  have hw := measurable_weight a
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hH : Measurable fun p : Plane × ℝ =>
      ‖fderiv ℝ f (z + p.2 • (p.1 - z))‖ₑ * ‖p.1 - z‖ₑ :=
    ((hcf.comp (by fun_prop)).enorm.measurable).mul (by fun_prop)
  have h1 : ∫⁻ x in square q a, ‖f x - f z‖ₑ ≤
      ∫⁻ p, ‖fderiv ℝ f (z + p.2 • (p.1 - z))‖ₑ * ‖p.1 - z‖ₑ
        ∂((volume.restrict (square q a)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [lintegral_prod _ hH.aemeasurable]
    exact lintegral_mono fun x => enorm_sub_le hf x z
  have h2 := sq_lintegral_le
    ((volume.restrict (square q a)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
    (w := fun p => weight a p.2) (hw.comp measurable_snd) hH
    (fun p => weight_ne_zero (by linarith) p.2) (fun p => weight_ne_top a p.2)
  have h3 : ∫⁻ p, (weight a p.2)⁻¹
      ∂((volume.restrict (square q a)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ≤
        ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (1 + Real.log a) := by
    have hi : Measurable fun p : Plane × ℝ => (weight a p.2)⁻¹ := (hw.comp measurable_snd).inv
    rw [lintegral_prod _ hi.aemeasurable]
    simp only [setLIntegral_const]
    rw [volume_square, mul_comm, ← ENNReal.ofReal_pow (by linarith)]
    gcongr
    exact lintegral_inv_weight ha
  refine (pow_le_pow_left₀ zero_le h1 2).trans (h2.trans ?_)
  have hm : Measurable fun p : Plane × ℝ =>
      weight a p.2 * (‖fderiv ℝ f (z + p.2 • (p.1 - z))‖ₑ * ‖p.1 - z‖ₑ) ^ 2 :=
    (hw.comp measurable_snd).mul (hH.pow_const 2)
  rw [lintegral_prod_symm _ hm.aemeasurable]
  refine mul_le_mul' h3 (le_of_eq ?_)
  refine lintegral_congr fun s => lintegral_congr fun x => ?_
  simp only
  rw [mul_pow, ← ofReal_norm (x - z), ENNReal.ofReal_pow (norm_nonneg _)]

/-- The mean increments from the points of a set `A`: one logarithm only, times the area of `A`. -/
theorem lintegral_sq_mean_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {q : Plane} {a : ℝ} (ha : 1 ≤ a)
    {A : Set Plane} (hA : MeasurableSet A) (hAQ : A ⊆ square q a) :
    ∫⁻ z in A, (∫⁻ x in square q a, ‖f x - f z‖ₑ) ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (1 + Real.log a) *
        ((volume A + 8) * ENNReal.ofReal (a ^ 2) *
          ∫⁻ w in square q a, ‖fderiv ℝ f w‖ₑ ^ 2) := by
  have hw := measurable_weight a
  have hl := measurable_low a
  have hg : Measurable fun w => ‖fderiv ℝ f w‖ₑ ^ 2 :=
    (hf.continuous_fderiv one_ne_zero).enorm.measurable.pow_const 2
  have h0 : 0 < a := by linarith
  set c := ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (1 + Real.log a)
  generalize hgg : (fun w => ‖fderiv ℝ f w‖ₑ ^ 2) = g at hg
  have hgw : ∀ w, ‖fderiv ℝ f w‖ₑ ^ 2 = g w := fun w => congrFun hgg w
  have pt : ∀ z ∈ A, (∫⁻ x in square q a, ‖f x - f z‖ₑ) ^ 2 ≤
      c * (ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w) +
        c * ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ x in square q a,
          low a s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2)) := fun z hz => by
    refine (sq_lintegral_enorm_sub_le hf q z ha).trans ?_
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    simp only [hgw]
    calc _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ((∫⁻ x in square q a,
              ENNReal.ofReal s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2))) +
            ∫⁻ x in square q a,
              low a s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2))) := by
          refine lintegral_mono fun s => ?_
          rw [← lintegral_add_left (by fun_prop)]
          refine lintegral_mono fun x => ?_
          rw [← add_mul]
          exact mul_le_mul' (weight_le a s) le_rfl
      _ = _ := lintegral_add_left (by fun_prop) _
      _ ≤ _ := by gcongr; exact lintegral_polar_le hg h0 (hAQ hz)
  calc _ ≤ _ := setLIntegral_mono' hA pt
    _ = c * (ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w) * volume A +
        c * ∫⁻ z in A, ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ x in square q a,
          low a s * (g (z + s • (x - z)) * ENNReal.ofReal (‖x - z‖ ^ 2)) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ c * (ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w) * volume A +
        c * (8 * ENNReal.ofReal (a ^ 2) * ∫⁻ w in square q a, g w) := by
        gcongr
        exact (lintegral_mono_set hAQ).trans (lintegral_low_le hg q h0)
    _ = _ := by ring

/-- The Poincaré inequality on a square, as a double integral. -/
theorem lintegral_poincare {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (q : Plane) {a : ℝ} (ha : 0 < a) :
    ∫⁻ z in square q a, ∫⁻ x in square q a, ‖f x - f z‖ₑ ^ 2 ≤
      8 * ENNReal.ofReal (a ^ 2) ^ 2 * ∫⁻ w in square q a, ‖fderiv ℝ f w‖ₑ ^ 2 := by
  have hQ := measurableSet_square q a
  have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hg : Measurable fun w => ‖fderiv ℝ f w‖ₑ ^ 2 := hcf.enorm.measurable.pow_const 2
  have pt0 : ∀ x z : Plane, ‖f x - f z‖ₑ ^ 2 ≤
      ∫⁻ s in Ioo (0 : ℝ) 1, (‖fderiv ℝ f (z + s • (x - z))‖ₑ * ‖x - z‖ₑ) ^ 2 := fun x z => by
    have hH : Measurable fun s : ℝ => ‖fderiv ℝ f (z + s • (x - z))‖ₑ * ‖x - z‖ₑ :=
      ((hcf.comp (by fun_prop)).enorm.measurable).mul_const _
    have h := sq_lintegral_le (volume.restrict (Ioo (0 : ℝ) 1)) (w := fun _ => 1)
      measurable_const hH (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
    simp only [inv_one, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      one_mul] at h
    exact (pow_le_pow_left₀ zero_le (enorm_sub_le hf x z) 2).trans h
  generalize hgg : (fun w => ‖fderiv ℝ f w‖ₑ ^ 2) = g at hg
  have hgw : ∀ w, ‖fderiv ℝ f w‖ₑ ^ 2 = g w := fun w => congrFun hgg w
  have pt : ∀ z ∈ square q a, ∀ x ∈ square q a, ‖f x - f z‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * a ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, g (z + s • (x - z)) := fun z hz x hx => by
    refine (pt0 x z).trans ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun s => ?_
    rw [mul_pow, hgw, mul_comm, ← ofReal_norm (x - z), ← ENNReal.ofReal_pow (norm_nonneg _)]
    gcongr
    exact norm_sub_sq_le hx hz
  calc _ ≤ ∫⁻ z in square q a, ∫⁻ x in square q a,
          ENNReal.ofReal (2 * a ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, g (z + s • (x - z)) :=
        setLIntegral_mono' hQ fun z hz => setLIntegral_mono' hQ fun x hx => pt z hz x hx
    _ = ENNReal.ofReal (2 * a ^ 2) * ∫⁻ z in square q a, ∫⁻ x in square q a,
          ∫⁻ s in Ioo (0 : ℝ) 1, g (z + s • (x - z)) := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        exact lintegral_congr fun z => lintegral_const_mul _ (by fun_prop)
    _ = ENNReal.ofReal (2 * a ^ 2) * ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ z in square q a,
          ∫⁻ x in square q a, g (z + s • (x - z)) := by
        congr 1
        exact (lintegral_congr fun z =>
          lintegral_lintegral_swap (f := fun x s => g (z + s • (x - z))) (by fun_prop)).trans
          (lintegral_lintegral_swap
            (f := fun z s => ∫⁻ x in square q a, g (z + s • (x - z))) (by fun_prop))
    _ ≤ ENNReal.ofReal (2 * a ^ 2) * ∫⁻ _ in Ioo (0 : ℝ) 1,
          4 * ENNReal.ofReal a ^ 2 * ∫⁻ w in square q a, g w := by
        gcongr ENNReal.ofReal (2 * a ^ 2) * ?_
        exact setLIntegral_mono' measurableSet_Ioo fun s hs => lintegral_pair_le hg q hs.1 hs.2
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one,
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow ha.le]
        ring

/-! ### The same inequalities for real integrals -/

theorem ofReal_integral_sq {h : Plane → ℝ} (hh : Continuous h) {A : Set Plane} {q : Plane} {a : ℝ}
    (hAQ : A ⊆ square q a) :
    ENNReal.ofReal (∫ x in A, h x ^ 2) = ∫⁻ x in A, ‖h x‖ₑ ^ 2 := by
  have hc : Continuous fun x => h x ^ 2 := hh.pow 2
  rw [ofReal_integral_eq_lintegral_ofReal ((integrableOn_square hc q a).mono_set hAQ)
    (ae_of_all _ fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [← enorm_pow, Real.enorm_eq_ofReal (sq_nonneg _)]

theorem ofReal_integral_grad {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (q : Plane) (a : ℝ) :
    ENNReal.ofReal (∫ x in square q a, ‖fderiv ℝ f x‖ ^ 2) =
      ∫⁻ x in square q a, ‖fderiv ℝ f x‖ₑ ^ 2 := by
  have h := ofReal_integral_sq (h := fun x => ‖fderiv ℝ f x‖)
    (hf.continuous_fderiv one_ne_zero).norm (Subset.refl (square q a))
  simpa only [enorm_norm] using h

/-- The mean of a function over the square. -/
def mean (f : Plane → ℝ) (q : Plane) (a : ℝ) : ℝ := (a ^ 2)⁻¹ * ∫ x in square q a, f x

theorem volume_real_square (q : Plane) {a : ℝ} (ha : 0 < a) :
    volume.real (square q a) = a ^ 2 := by
  rw [Measure.real, volume_square, ← ENNReal.ofReal_pow ha.le, ENNReal.toReal_ofReal (by positivity)]

theorem enorm_sub_mean_le {f : Plane → ℝ} (hf : Continuous f) (q z : Plane) {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ 2) * ‖f z - mean f q a‖ₑ ≤ ∫⁻ x in square q a, ‖f x - f z‖ₑ := by
  have h : ∫ x in square q a, (f x - f z) = -(a ^ 2 * (f z - mean f q a)) := by
    rw [integral_sub (integrableOn_square hf q a) (integrableOn_square continuous_const q a),
      setIntegral_const, smul_eq_mul, volume_real_square q ha, mean]
    field_simp
    ring
  have h2 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (square q a))
    fun x => f x - f z
  rwa [h, enorm_neg, enorm_mul, Real.enorm_eq_ofReal (by positivity)] at h2

/-- The Poincaré inequality on a square. -/
theorem integral_poincare {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (q : Plane) {a : ℝ} (ha : 0 < a) :
    ∫ z in square q a, (f z - mean f q a) ^ 2 ≤
      8 * a ^ 2 * ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2 := by
  have hfc : Continuous f := hf.continuous
  have hfm : Measurable f := hfc.measurable
  have h1 : ∀ z, (ENNReal.ofReal (a ^ 2) * ‖f z - mean f q a‖ₑ) ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * ∫⁻ x in square q a, ‖f x - f z‖ₑ ^ 2 := fun z => by
    have h := sq_lintegral_le (volume.restrict (square q a)) (w := fun _ => 1)
      (h := fun x => ‖f x - f z‖ₑ) measurable_const (by fun_prop) (fun _ => one_ne_zero)
      (fun _ => ENNReal.one_ne_top)
    simp only [inv_one, setLIntegral_const, one_mul, volume_square, ← ENNReal.ofReal_pow ha.le] at h
    exact (pow_le_pow_left₀ zero_le (enorm_sub_mean_le hfc q z ha) 2).trans h
  have h2 : ENNReal.ofReal (a ^ 2) ^ 2 * ∫⁻ z in square q a, ‖f z - mean f q a‖ₑ ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * (8 * ENNReal.ofReal (a ^ 2) ^ 2 *
        ∫⁻ w in square q a, ‖fderiv ℝ f w‖ₑ ^ 2) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    simp only [← mul_pow]
    calc _ ≤ ∫⁻ z in square q a, ENNReal.ofReal (a ^ 2) *
            ∫⁻ x in square q a, ‖f x - f z‖ₑ ^ 2 := lintegral_mono h1
      _ = ENNReal.ofReal (a ^ 2) * ∫⁻ z in square q a,
            ∫⁻ x in square q a, ‖f x - f z‖ₑ ^ 2 := lintegral_const_mul _ (by fun_prop)
      _ ≤ _ := by
          gcongr
          exact lintegral_poincare hf q ha
  have hG : 0 ≤ ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [← ofReal_integral_sq (h := fun z => f z - mean f q a) (hfc.sub continuous_const)
      (Subset.refl (square q a)),
    ← ofReal_integral_grad hf, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 8,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) (by positivity : 0 < (a ^ 2) ^ 2)
  ring

/-- The deviation from the mean on a set of bounded area. -/
theorem integral_sub_mean_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {q : Plane} {a : ℝ} (ha : 1 ≤ a)
    {A : Set Plane} (hA : MeasurableSet A) (hAQ : A ⊆ square q a) {M : ℝ} (hM : 0 ≤ M)
    (hAM : volume A = ENNReal.ofReal M) :
    ∫ z in A, (f z - mean f q a) ^ 2 ≤
      (1 + Real.log a) * (M + 8) * ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2 := by
  have h0 : 0 < a := by linarith
  have hlog : 0 ≤ Real.log a := Real.log_nonneg ha
  have hfc : Continuous f := hf.continuous
  have hfm : Measurable f := hfc.measurable
  have h2 : ENNReal.ofReal (a ^ 2) ^ 2 * ∫⁻ z in A, ‖f z - mean f q a‖ₑ ^ 2 ≤
      ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (1 + Real.log a) *
        ((ENNReal.ofReal M + ENNReal.ofReal 8) * ENNReal.ofReal (a ^ 2) *
          ∫⁻ w in square q a, ‖fderiv ℝ f w‖ₑ ^ 2) := by
    rw [← lintegral_const_mul _ (by fun_prop), ← hAM, ENNReal.ofReal_ofNat]
    refine le_trans ?_ (lintegral_sq_mean_le hf ha hA hAQ)
    refine lintegral_mono fun z => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ zero_le (enorm_sub_mean_le hfc q z h0) 2
  have hG : 0 ≤ ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [← ofReal_integral_sq (h := fun z => f z - mean f q a) (hfc.sub continuous_const) hAQ,
    ← ofReal_integral_grad hf,
    ← ENNReal.ofReal_add hM (by norm_num), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) (by positivity : 0 < (a ^ 2) ^ 2)
  ring

/-! ### A quadrant of a level set of the interaction -/

theorem measurable_minorant {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : Measurable (minorant v) :=
  (hv.measurable.min measurable_const).ennreal_toReal

theorem minorant_nonneg (v : ℝ → ℝ≥0∞) (r : ℝ) : 0 ≤ minorant v r := ENNReal.toReal_nonneg

theorem minorant_le_one (v : ℝ → ℝ≥0∞) (r : ℝ) : minorant v r ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

theorem minorant_pos {v : ℝ → ℝ≥0∞} {r : ℝ} (h : v r ≠ 0) : 0 < minorant v r := by
  refine ENNReal.toReal_pos ?_ (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  rcases min_choice (v r) 1 with h1 | h1 <;> rw [h1]
  · exact h
  · exact one_ne_zero

/-- The reflection of the coordinates marked by `σ`. -/
def flip (σ : Fin 2 → Bool) : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if σ i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flip_apply (σ : Fin 2 → Bool) (x : Plane) (i : Fin 2) :
    flip σ x i = if σ i then -x i else x i := by
  unfold flip
  by_cases h : σ i <;> simp [h]

theorem volume_flip_preimage (σ : Fin 2 → Bool) {S : Set Plane} (hS : MeasurableSet S) :
    volume (flip σ ⁻¹' S) = volume S :=
  (flip σ).measurePreserving.measure_preimage hS.nullMeasurableSet

theorem exists_level {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ (ε R : ℝ) (S : Set Plane), 0 < ε ∧ 0 < R ∧ MeasurableSet S ∧ volume S ≠ 0 ∧ volume S ≠ ⊤ ∧
      ∀ x ∈ S, (∀ i, 0 ≤ x i ∧ x i ≤ R) ∧ ε ≤ minorant v ‖x‖ := by
  let T : ℕ → Set Plane := fun n =>
    {x | 1 / ((n : ℝ) + 1) ≤ minorant v ‖x‖} ∩ Metric.closedBall 0 ((n : ℝ) + 1)
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    (measurableSet_le measurable_const ((measurable_minorant hv).comp measurable_norm)).inter
      Metric.isClosed_closedBall.measurableSet
  have hcover : {x : Plane | v ‖x‖ ≠ 0} ⊆ ⋃ n, T n := fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (minorant_pos hx)
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max n k, ?_, ?_⟩
    · refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hn.le
      have : (n : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_left n k
      linarith
    · rw [mem_closedBall_zero_iff]
      have : (k : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_right n k
      linarith
  obtain ⟨n, hn⟩ : ∃ n, volume (T n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv.nonzero (measure_mono_null hcover (measure_iUnion_null hcon))
  let P : Set Plane := {x | ∀ i, 0 ≤ x i}
  have hP : MeasurableSet P := by
    have : P = ⋂ i, (fun x : Plane => x i) ⁻¹' Ici 0 := by ext x; simp [P]
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_Ici.preimage (by fun_prop)
  have hS : MeasurableSet (T n ∩ P) := (hTm n).inter hP
  refine ⟨1 / ((n : ℝ) + 1), (n : ℝ) + 1, T n ∩ P, by positivity, by positivity, hS, ?_, ?_, ?_⟩
  · intro h0
    refine hn (measure_mono_null (t := ⋃ σ, flip σ ⁻¹' (T n ∩ P)) (fun x hx => ?_)
      (measure_iUnion_null fun σ => by rw [volume_flip_preimage σ hS, h0]))
    refine mem_iUnion.2 ⟨fun i => decide (x i < 0), ⟨?_, ?_⟩, fun i => ?_⟩
    · have h1 := hx.1
      simp only [mem_ofPred_eq, LinearIsometryEquiv.norm_map] at h1 ⊢
      exact h1
    · have h1 := hx.2
      rw [mem_closedBall_zero_iff] at h1 ⊢
      rwa [LinearIsometryEquiv.norm_map]
    · rw [flip_apply]
      by_cases h1 : x i < 0
      · simp [h1, h1.le]
      · rw [ite_eq_right (by simpa using h1)]
        exact not_lt.1 h1
  · exact ((Metric.isBounded_closedBall.subset inter_subset_right).subset
      inter_subset_left).measure_lt_top.ne
  · rintro x ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i => ⟨h3 i, ?_⟩, h1⟩
    rw [mem_closedBall_zero_iff] at h2
    exact (le_abs_self _).trans ((PiLp.norm_apply_le x i).trans h2)

/-- A translated quadrant fits into the square: in each coordinate take the longer direction. -/
theorem exists_subset_square {v : ℝ → ℝ≥0∞} {ε R : ℝ} {S : Set Plane} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, (∀ i, 0 ≤ x i ∧ x i ≤ R) ∧ ε ≤ minorant v ‖x‖) {a : ℝ} (ha : 2 * R < a)
    {q y : Plane} (hy : y ∈ square q a) :
    ∃ A, MeasurableSet A ∧ A ⊆ square q a ∧ volume A = volume S ∧
      ∀ x ∈ A, ε ≤ minorant v ‖x - y‖ := by
  let σ : Fin 2 → Bool := fun i => decide (a / 2 < y i - q i)
  have hfm : MeasurableSet (flip σ ⁻¹' S) := hS.preimage (flip σ).continuous.measurable
  refine ⟨(fun x => x + -y) ⁻¹' (flip σ ⁻¹' S), hfm.preimage (by fun_prop), fun x hx i => ?_, ?_,
    fun x hx => ?_⟩
  · have h1 := (h _ hx).1 i
    have h2 := hy i
    rw [flip_apply] at h1
    simp only [mem_Ico, PiLp.add_apply, PiLp.neg_apply] at h1 h2 ⊢
    by_cases h3 : a / 2 < y i - q i
    · simp only [σ, h3, decide_true, ite_true] at h1
      constructor <;> linarith
    · simp only [σ, h3, decide_false, Bool.false_eq_true, ite_false] at h1
      constructor <;> linarith
  · rw [measure_preimage_add_right, volume_flip_preimage σ hS]
  · have h1 : ε ≤ minorant v ‖flip σ (x + -y)‖ := (h _ hx).2
    rwa [LinearIsometryEquiv.norm_map, ← sub_eq_add_neg] at h1

/-- The mean of `f` is controlled by the values on the set `A` and the gradient. -/
theorem mean_sq_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) {q : Plane} {a : ℝ} (ha : 1 ≤ a)
    {A : Set Plane} (hA : MeasurableSet A) (hAQ : A ⊆ square q a) {M : ℝ} (hM : 0 ≤ M)
    (hAM : volume A = ENNReal.ofReal M) :
    M * mean f q a ^ 2 ≤ 2 * (∫ x in A, f x ^ 2) +
      2 * ((1 + Real.log a) * (M + 8) * ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2) := by
  have hfc : Continuous f := hf.continuous
  have i1 : IntegrableOn (fun x => 2 * f x ^ 2) A :=
    (integrableOn_square (by fun_prop) q a).mono_set hAQ
  have i2 : IntegrableOn (fun x => 2 * (f x - mean f q a) ^ 2) A :=
    (integrableOn_square (by fun_prop) q a).mono_set hAQ
  have i0 : IntegrableOn (fun _ : Plane => mean f q a ^ 2) A :=
    (integrableOn_square continuous_const q a).mono_set hAQ
  have h1 : ∫ _ in A, mean f q a ^ 2 = M * mean f q a ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hAM, ENNReal.toReal_ofReal hM]
  have h2 : ∫ _ in A, mean f q a ^ 2 ≤ ∫ x in A, (2 * f x ^ 2 + 2 * (f x - mean f q a) ^ 2) :=
    setIntegral_mono i0 (i1.add i2) fun x => by
      nlinarith [sq_nonneg (2 * f x - mean f q a)]
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, h1] at h2
  linarith [integral_sub_mean_le hf ha hA hAQ hM hAM]

theorem integral_sq_le {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (q : Plane) {a : ℝ} (ha : 0 < a) :
    ∫ x in square q a, f x ^ 2 ≤ 2 * a ^ 2 * mean f q a ^ 2 +
      16 * a ^ 2 * ∫ w in square q a, ‖fderiv ℝ f w‖ ^ 2 := by
  have hfc : Continuous f := hf.continuous
  have i0 : IntegrableOn (fun _ : Plane => 2 * mean f q a ^ 2) (square q a) :=
    integrableOn_square continuous_const q a
  have i2 : IntegrableOn (fun x => 2 * (f x - mean f q a) ^ 2) (square q a) :=
    integrableOn_square (by fun_prop) q a
  have h2 : ∫ x in square q a, f x ^ 2 ≤
      ∫ x in square q a, (2 * mean f q a ^ 2 + 2 * (f x - mean f q a) ^ 2) :=
    setIntegral_mono (integrableOn_square (by fun_prop) q a) (i0.add i2) fun x => by
      nlinarith [sq_nonneg (f x - 2 * mean f q a)]
  rw [integral_add i0 i2, setIntegral_const, smul_eq_mul, volume_real_square q ha,
    integral_const_mul] at h2
  linarith [integral_poincare hf q ha]

/-- The interaction term is integrable. -/
theorem integrableOn_minorant {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {f : Plane → ℝ}
    (hf : Continuous f) (q y : Plane) (a : ℝ) :
    IntegrableOn (fun x => minorant v ‖x - y‖ * f x ^ 2) (square q a) := by
  have hm : Measurable fun x : Plane => minorant v ‖x - y‖ :=
    (measurable_minorant hv).comp (by fun_prop)
  refine Integrable.bdd_mul (c := 1) (integrableOn_square (by fun_prop) q a)
    hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (minorant_nonneg v _)]
  exact minorant_le_one v _

/-- On the set `A` the interaction controls `f`. -/
theorem integral_sq_level_le {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {f : Plane → ℝ}
    (hf : Continuous f) {q y : Plane} {a ε : ℝ} {A : Set Plane} (hA : MeasurableSet A)
    (hAQ : A ⊆ square q a) (h : ∀ x ∈ A, ε ≤ minorant v ‖x - y‖) :
    ε * ∫ x in A, f x ^ 2 ≤ ∫ x in square q a, minorant v ‖x - y‖ * f x ^ 2 := by
  have hi := integrableOn_minorant hv hf q y a
  rw [← integral_const_mul]
  calc _ ≤ ∫ x in A, minorant v ‖x - y‖ * f x ^ 2 :=
        setIntegral_mono_on ((integrableOn_square (by fun_prop) q a).mono_set hAQ)
          (hi.mono_set hAQ) hA fun x hx => mul_le_mul_of_nonneg_right (h x hx) (sq_nonneg _)
    _ ≤ _ := setIntegral_mono_set hi
        (ae_of_all _ fun x => mul_nonneg (minorant_nonneg v _) (sq_nonneg _))
        hAQ.eventuallyLE

/-- The final comparison of numbers: `F` is the mass, `G` the kinetic energy, `V` the repulsion, `m`
the mean and `I` the mass on the level set. -/
theorem final_bound {F G V m I M ε a l : ℝ} (hM : 0 < M) (hε : 0 < ε) (hG : 0 ≤ G) (hV : 0 ≤ V)
    (hl : 1 ≤ l) (h1 : F ≤ 2 * a ^ 2 * m ^ 2 + 16 * a ^ 2 * G)
    (h2 : M * m ^ 2 ≤ 2 * I + 2 * ((1 + l) * (M + 8) * G)) (h3 : ε * I ≤ V) :
    (4 / (M * ε) + 8 * (M + 8) / M + 16)⁻¹ * F ≤ a ^ 2 * l * (G + V) := by
  have hC : 0 < 4 / (M * ε) + 8 * (M + 8) / M + 16 := by positivity
  rw [inv_mul_le_iff₀ hC]
  have hI : I ≤ V / ε := by rw [le_div_iff₀ hε]; linarith
  have hm : m ^ 2 ≤ (2 * (V / ε) + 4 * l * (M + 8) * G) / M := by
    rw [le_div_iff₀ hM]
    have : (1 + l) * (M + 8) * G ≤ 2 * l * (M + 8) * G := by gcongr; linarith
    linarith
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have e1 : 2 * a ^ 2 * ((2 * (V / ε) + 4 * l * (M + 8) * G) / M) + 16 * a ^ 2 * G =
      a ^ 2 * (4 / (M * ε) * V + 8 * (M + 8) / M * (l * G) + 16 * G) := by
    field_simp
    ring
  have hGl : G ≤ l * (G + V) := by nlinarith
  have hVl : V ≤ l * (G + V) := by nlinarith
  have hlG : l * G ≤ l * (G + V) := by gcongr; linarith
  calc F ≤ 2 * a ^ 2 * ((2 * (V / ε) + 4 * l * (M + 8) * G) / M) + 16 * a ^ 2 * G :=
        h1.trans (by gcongr)
    _ = _ := e1
    _ ≤ a ^ 2 * (4 / (M * ε) * (l * (G + V)) + 8 * (M + 8) / M * (l * (G + V)) +
          16 * (l * (G + V))) := by gcongr
    _ = _ := by ring

end PairBound

open PairBound in
/-- **Inequality (7.3).** -/
theorem exists_square_bound {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c a₀ : ℝ, 0 < c ∧ 1 < a₀ ∧ ∀ (a : ℝ) (q y : Plane) (f : Plane → ℝ), a₀ ≤ a →
      y ∈ square q a → ContDiff ℝ 1 f →
        c * ∫ x in square q a, f x ^ 2 ≤ a ^ 2 * Real.log a *
          ∫ x in square q a, (‖fderiv ℝ f x‖ ^ 2 + minorant v ‖x - y‖ * f x ^ 2) := by
  obtain ⟨ε, R, S, hε, hR, hS, hS0, hS1, h⟩ := exists_level hv
  have hM : 0 < (volume S).toReal := ENNReal.toReal_pos hS0 hS1
  refine ⟨(4 / ((volume S).toReal * ε) + 8 * ((volume S).toReal + 8) / (volume S).toReal + 16)⁻¹,
    2 * R + 3, by positivity, by linarith, fun a q y f ha hy hf => ?_⟩
  obtain ⟨A, hA, hAQ, hAv, hAε⟩ := exists_subset_square hS h (by linarith : 2 * R < a) hy
  have hAM : volume A = ENNReal.ofReal (volume S).toReal := by rw [hAv, ENNReal.ofReal_toReal hS1]
  have ha1 : 1 ≤ a := by linarith
  have hlog : 1 ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hcg : Continuous fun x => ‖fderiv ℝ f x‖ ^ 2 :=
    (hf.continuous_fderiv one_ne_zero).norm.pow 2
  rw [integral_add (integrableOn_square hcg q a) (integrableOn_minorant hv hf.continuous q y a)]
  exact final_bound hM hε (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun x => mul_nonneg (minorant_nonneg v _) (sq_nonneg _)) hlog
    (integral_sq_le hf q (by linarith)) (mean_sq_le hf ha1 hA hAQ hM.le hAM)
    (integral_sq_level_le hv hf.continuous hA hAQ hAε)

end BoseGas2D.Gas
