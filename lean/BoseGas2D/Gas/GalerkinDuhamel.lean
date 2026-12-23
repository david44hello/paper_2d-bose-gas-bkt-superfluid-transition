-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinKernel

/-!
# The Duhamel formula for eigenfunctions of the heat kernel

For a bounded function `g` with `exp(sΔ) g = exp(-λ s) g` the function `S_t g`, where `S_t` has the
kernel `boundedKernel U t`, solves
`S_t g = exp(-λ t) g - ∫₀ᵗ exp(-λ s) S_{t-s} (U g) ds`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Nat

namespace BoseGas2D.Gas.Galerkin

open BoseGas2D.Gas.Trotter

variable {ι : Type*} [Fintype ι] {U : (ι → Plane) → ℝ} {B : ℝ}

/-- The function `S_t g`, where `S_t` has the kernel `boundedKernel U t`. -/
def evolve (U : (ι → Plane) → ℝ) (t : ℝ) (g : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  ∫ Y, boundedKernel U t X Y * g Y

/-! ### The free kernel is a probability density -/

theorem integral_heat {t : ℝ} (ht : 0 < t) (x : Plane) : ∫ q, heat t (q - x) = 1 := by
  have h := integral_gauss (by positivity : 0 < (4 * t)⁻¹) x
  have he : ∀ q : Plane, heat t (q - x) =
      (4 * Real.pi * t)⁻¹ * Real.exp (-(4 * t)⁻¹ * ‖q - x‖ ^ 2) := fun q => by
    unfold heat
    congr 2
    field_simp
  simp_rw [he]
  rw [integral_const_mul, h]
  have := Real.pi_pos
  field_simp

theorem integral_freeKernel {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    ∫ Q, freeKernel t X Q = 1 := by
  unfold freeKernel
  rw [integral_fintype_prod_volume_eq_prod (fun (i : ι) (q : Plane) => heat t (q - X i))]
  exact Finset.prod_eq_one fun i _ => integral_heat ht _

theorem integrable_freeKernel {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    Integrable fun Q => freeKernel t X Q := by
  by_contra h
  have := integral_freeKernel ht X
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem integral_freeKernel_left {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    ∫ Q, freeKernel t Q X = 1 := by
  simp_rw [fun Q => freeKernel_comm t Q X]
  exact integral_freeKernel ht X

theorem integrable_freeKernel_left {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    Integrable fun Q => freeKernel t Q X := by
  simp_rw [fun Q => freeKernel_comm t Q X]
  exact integrable_freeKernel ht X

/-! ### Dominated kernels acting on bounded functions -/

section Dominated

variable {K : (ι → Plane) → (ι → Plane) → ℝ} {c b t : ℝ} {g : (ι → Plane) → ℝ}

theorem abs_mul_le_right (hK : Dominated c t K) (ht : 0 < t) (hb : ∀ X, |g X| ≤ b)
    (X Y : ι → Plane) : |K X Y * g Y| ≤ c * b * freeKernel t X Y := by
  rw [abs_mul]
  calc _ ≤ (c * freeKernel t X Y) * b := mul_le_mul (hK.le X Y) (hb Y) (abs_nonneg _)
        (mul_nonneg (hK.nonneg ht) (freeKernel_pos ht X Y).le)
    _ = _ := by ring

theorem integrable_mul_right (hK : Dominated c t K) (ht : 0 < t) (hg : Measurable g)
    (hb : ∀ X, |g X| ≤ b) (X : ι → Plane) : Integrable fun Y => K X Y * g Y :=
  ((integrable_freeKernel ht X).const_mul (c * b)).mono'
    ((hK.measurable_right X).mul hg).aestronglyMeasurable
    (ae_of_all _ fun Y => abs_mul_le_right hK ht hb X Y)

theorem abs_integral_mul_right_le (hK : Dominated c t K) (ht : 0 < t) (hb : ∀ X, |g X| ≤ b)
    (X : ι → Plane) : |∫ Y, K X Y * g Y| ≤ c * b := by
  have h := norm_integral_le_of_norm_le (f := fun Y => K X Y * g Y)
    ((integrable_freeKernel ht X).const_mul (c * b))
    (ae_of_all _ fun Y => abs_mul_le_right hK ht hb X Y)
  rwa [integral_const_mul, integral_freeKernel ht, mul_one, Real.norm_eq_abs] at h

theorem Dominated.swap (hK : Dominated c t K) : Dominated c t fun X Y => K Y X :=
  ⟨hK.measurable.comp measurable_swap, fun X Y => by
    rw [freeKernel_comm]
    exact hK.le Y X⟩

/-- Fubini's theorem for a bounded function, the free kernel and an integrable function. -/
theorem integral_mul_free {s : ℝ} (hs : 0 < s) (hg : Measurable g) (hb : ∀ X, |g X| ≤ b)
    {f : (ι → Plane) → ℝ} (hf : Measurable f) (hfi : Integrable f) :
    ∫ Y, (∫ Q, freeKernel s Y Q * f Q) * g Y = ∫ Q, (∫ Y, freeKernel s Q Y * g Y) * f Q := by
  have hm : Measurable (Function.uncurry fun Y Q : ι → Plane => freeKernel s Y Q * f Q * g Y) :=
    ((measurable_freeKernel s).mul (hf.comp measurable_snd)).mul (hg.comp measurable_fst)
  have hle : ∀ Y Q, ‖freeKernel s Y Q * f Q * g Y‖ ≤ b * |f Q| * freeKernel s Y Q := fun Y Q => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (freeKernel_pos hs Y Q)]
    have h1 : 0 ≤ freeKernel s Y Q * |f Q| :=
      mul_nonneg (freeKernel_pos hs Y Q).le (abs_nonneg _)
    calc _ ≤ freeKernel s Y Q * |f Q| * b := mul_le_mul_of_nonneg_left (hb Y) h1
      _ = _ := by ring
  have hi : Integrable (Function.uncurry fun Y Q : ι → Plane => freeKernel s Y Q * f Q * g Y)
      (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨ae_of_all _ fun Q => ?_, ?_⟩
    · exact ((integrable_freeKernel_left hs Q).const_mul (b * |f Q|)).mono'
        (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun Y => hle Y Q)
    · refine (hfi.abs.const_mul b).mono'
        (hm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        (ae_of_all _ fun Q => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        ((integrable_freeKernel_left hs Q).const_mul (b * |f Q|))
        (ae_of_all _ fun Y => hle Y Q)).trans_eq ?_
      rw [integral_const_mul, integral_freeKernel_left hs, mul_one]
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  congr 1 with Q
  congr 1 with Y
  rw [freeKernel_comm]
  ring

end Dominated

/-! ### The terms -/

/-- The function `D_k(t) g`, with the integration over the first argument. -/
def term (U : (ι → Plane) → ℝ) (k : ℕ) (t : ℝ) (g : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  ∫ Y, dyson U k t Y X * g Y

variable {g : (ι → Plane) → ℝ} {b l : ℝ}

theorem dominated_dyson (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Dominated ((2 * B * t) ^ k / k !) t (dyson U k t) :=
  ⟨(measurable_dyson hU k).comp (measurable_const.prodMk measurable_id), abs_dyson_le hU hB k ht⟩

theorem measurable_term (hU : Measurable U) (hg : Measurable g) (k : ℕ) (X : ι → Plane) :
    Measurable fun t => term U k t g X := by
  have h : Measurable fun p : ℝ × (ι → Plane) => dyson U k p.1 p.2 X * g p.2 :=
    ((measurable_dyson hU k).comp (by fun_prop :
      Measurable fun p : ℝ × (ι → Plane) => (p.1, p.2, X))).mul (hg.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem abs_term_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hb : ∀ X, |g X| ≤ b) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (X : ι → Plane) : |term U k t g X| ≤ (2 * B * t) ^ k / k ! * b :=
  abs_integral_mul_right_le (Dominated.swap (dominated_dyson hU hB k ht)) ht hb X

omit [Fintype ι] in
theorem abs_mul_potential_le (hB : ∀ X, |U X| ≤ B) (hb : ∀ X, |g X| ≤ b) (X : ι → Plane) :
    |U X * g X| ≤ B * b := by
  rw [abs_mul]
  exact mul_le_mul (hB X) (hb X) (abs_nonneg _) ((abs_nonneg _).trans (hB X))

theorem term_zero {t : ℝ} (hP : ∀ X, ∫ Q, freeKernel t X Q * g Q = Real.exp (-l * t) * g X)
    (X : ι → Plane) : term U 0 t g X = Real.exp (-l * t) * g X := by
  rw [← hP]
  unfold term
  congr 1 with Q
  rw [freeKernel_comm]
  rfl

theorem term_succ (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hg : Measurable g)
    (hb : ∀ X, |g X| ≤ b)
    (hP : ∀ s, 0 < s → ∀ X, ∫ Q, freeKernel s X Q * g Q = Real.exp (-l * s) * g X)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    term U (k + 1) t g X =
      -∫ s in (0 : ℝ)..t, Real.exp (-l * s) * term U k (t - s) (fun Y => U Y * g Y) X := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb X)
  have hB0 := bound_nonneg hB
  let J : (ι → Plane) → ℝ → ℝ := fun Y s =>
    ∫ Q, freeKernel s Y Q * (U Q * dyson U k (t - s) Q X)
  have hJm : Measurable (Function.uncurry J) := by
    have h : Measurable fun q : ((ι → Plane) × ℝ) × (ι → Plane) =>
        freeKernel q.1.2 q.1.1 q.2 * (U q.2 * dyson U k (t - q.1.2) q.2 X) := by
      refine Measurable.mul ?_ ((hU.comp measurable_snd).mul ?_)
      · exact measurable_freeKernel_time.comp (by fun_prop :
          Measurable fun q : ((ι → Plane) × ℝ) × (ι → Plane) => (q.1.2, q.1.1, q.2))
      · exact (measurable_dyson hU k).comp (by fun_prop :
          Measurable fun q : ((ι → Plane) × ℝ) × (ι → Plane) => (t - q.1.2, q.2, X))
    exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  set M : ℝ := B * ((2 * B * t) ^ k / k !)
  have hM : 0 ≤ M := by positivity
  have hdom : ∀ s ∈ Ioo 0 t, Dominated M (t - s) (lmul U (dyson U k (t - s))) := by
    intro s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    refine ((dominated_dyson hU hB k hts).lmul hU hB).mono hts ?_
    have : 0 ≤ 2 * B * (t - s) := by positivity
    change B * ((2 * B * (t - s)) ^ k / k !) ≤ B * ((2 * B * t) ^ k / k !)
    gcongr
    linarith [hs.1]
  have hJle : ∀ Y, ∀ s ∈ Ioo 0 t, |J Y s| ≤ M * freeKernel t Y X := by
    intro Y s hs
    have h := ((Dominated.free hs.1).comp (hdom s hs) hs.1 (sub_pos.2 hs.2)).le Y X
    rwa [one_mul, add_sub_cancel] at h
  have hinner : ∀ s ∈ Ioo 0 t, ∫ Y, J Y s * g Y =
      Real.exp (-l * s) * term U k (t - s) (fun Y => U Y * g Y) X := by
    intro s hs
    have hts : 0 < t - s := sub_pos.2 hs.2
    have hfi : Integrable fun Q => U Q * dyson U k (t - s) Q X :=
      ((integrable_freeKernel_left hts X).const_mul M).mono'
        ((hdom s hs).measurable_left X).aestronglyMeasurable
        (ae_of_all _ fun Q => (hdom s hs).le Q X)
    refine (integral_mul_free hs.1 hg hb ((hdom s hs).measurable_left X) hfi).trans ?_
    unfold term lmul
    rw [← integral_const_mul]
    congr 1 with Q
    rw [hP s hs.1]
    ring
  have hswap : ∫ Y, (∫ s in Ioo 0 t, J Y s) * g Y = ∫ s in Ioo 0 t, ∫ Y, J Y s * g Y := by
    simp_rw [← integral_mul_const]
    refine integral_integral_swap ?_
    have hmaj : Integrable (fun p : (ι → Plane) × ℝ => M * b * freeKernel t p.1 X * 1)
        (volume.prod (volume.restrict (Ioo 0 t))) :=
      ((integrable_freeKernel_left ht X).const_mul (M * b)).mul_prod
        (integrable_const (1 : ℝ))
    refine hmaj.mono' (hJm.mul (hg.comp measurable_fst)).aestronglyMeasurable ?_
    have hae : ∀ᵐ p : (ι → Plane) × ℝ ∂(volume.prod (volume.restrict (Ioo 0 t))), p.2 ∈ Ioo 0 t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    calc _ ≤ (M * freeKernel t p.1 X) * b := mul_le_mul (hJle p.1 p.2 hp) (hb p.1) (abs_nonneg _)
          (mul_nonneg hM (freeKernel_pos ht _ _).le)
      _ = _ := by ring
  have hdy : ∀ Y, dyson U (k + 1) t Y X = -∫ s in Ioo 0 t, J Y s := by
    intro Y
    rw [dyson, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    simp only [J, mul_assoc]
  have h0 : ∀ Y, dyson U (k + 1) t Y X * g Y = -((∫ s in Ioo 0 t, J Y s) * g Y) := fun Y => by
    rw [hdy, neg_mul]
  change ∫ Y, dyson U (k + 1) t Y X * g Y = _
  simp_rw [h0]
  rw [integral_neg, hswap, intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo hinner]

/-! ### The sum -/

theorem hasSum_term (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hg : Measurable g)
    (hb : ∀ X, |g X| ≤ b) {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    HasSum (fun k => term U k t g X) (evolve U t g X) := by
  have he : evolve U t g X = ∫ Y, boundedKernel U t Y X * g Y := by
    unfold evolve
    simp_rw [fun Y => boundedKernel_comm hU hB ht X Y]
  rw [he]
  have hs : ∀ Y, Summable fun k : ℕ => (2 * B * t) ^ k / k ! * b * freeKernel t X Y := fun Y =>
    ((Real.summable_pow_div_factorial (2 * B * t)).mul_right b).mul_right _
  refine hasSum_integral_of_dominated_convergence
    (fun k Y => (2 * B * t) ^ k / k ! * b * freeKernel t X Y) (fun k => ?_) (fun k => ?_)
    (ae_of_all _ hs) ?_ (ae_of_all _ fun Y => ?_)
  · exact (((dominated_dyson hU hB k ht).measurable_left X).mul hg).aestronglyMeasurable
  · exact ae_of_all _ fun Y =>
      abs_mul_le_right (Dominated.swap (dominated_dyson hU hB k ht)) ht hb X Y
  · simp_rw [tsum_mul_right]
    exact (integrable_freeKernel ht X).const_mul _
  · exact (hasSum_dyson hU hB ht Y X).mul_right (g Y)

theorem abs_evolve_le (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hb : ∀ X, |g X| ≤ b) {t : ℝ}
    (ht : 0 < t) (X : ι → Plane) : |evolve U t g X| ≤ Real.exp (2 * B * t) * b :=
  abs_integral_mul_right_le (dominated_boundedKernel hU hB ht) ht hb X

theorem measurable_evolve (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hg : Measurable g) {t : ℝ}
    (ht : 0 < t) : Measurable (evolve U t g) := by
  have h : Measurable fun p : (ι → Plane) × (ι → Plane) => boundedKernel U t p.1 p.2 * g p.2 :=
    (measurable_boundedKernel hU hB ht).mul (hg.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Joint measurability in the time and the position. -/
theorem measurable_evolve_time (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hg : Measurable g) :
    Measurable fun p : ℝ × (ι → Plane) => if 0 < p.1 then evolve U p.1 g p.2 else 0 := by
  have h : Measurable fun q : (ℝ × (ι → Plane)) × (ι → Plane) =>
      (if 0 < q.1.1 then boundedKernel U q.1.1 q.1.2 q.2 else 0) * g q.2 :=
    ((measurable_boundedKernel_time hU hB).comp (by fun_prop :
      Measurable fun q : (ℝ × (ι → Plane)) × (ι → Plane) => (q.1.1, q.1.2, q.2))).mul
      (hg.comp measurable_snd)
  have h2 := (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert h2 using 2 with p
  by_cases hp : 0 < p.1 <;> simp [hp, evolve]

/-- **The Duhamel formula.** -/
theorem evolve_eq (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hg : Measurable g)
    (hb : ∀ X, |g X| ≤ b) (hl : 0 ≤ l)
    (hP : ∀ s, 0 < s → ∀ X, ∫ Q, freeKernel s X Q * g Q = Real.exp (-l * s) * g X)
    {t : ℝ} (ht : 0 < t) (X : ι → Plane) :
    evolve U t g X = Real.exp (-l * t) * g X -
      ∫ s in (0 : ℝ)..t, Real.exp (-l * s) * evolve U (t - s) (fun Y => U Y * g Y) X := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb X)
  have hB0 := bound_nonneg hB
  have hUg : Measurable fun Y => U Y * g Y := hU.mul hg
  have hUb := abs_mul_potential_le hB hb
  have h1 := hasSum_term hU hB hg hb ht X
  have h2 : HasSum (fun k => ∫ s in (0 : ℝ)..t,
      Real.exp (-l * s) * term U k (t - s) (fun Y => U Y * g Y) X)
      (∫ s in (0 : ℝ)..t, Real.exp (-l * s) * evolve U (t - s) (fun Y => U Y * g Y) X) := by
    have hne : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => (2 * B * t) ^ k / k ! * (B * b)) (fun k => ?_) (fun k => ?_)
      (ae_of_all _ fun s _ => (Real.summable_pow_div_factorial (2 * B * t)).mul_right _)
      intervalIntegrable_const ?_
    · have := (measurable_term hU hUg k X).comp (measurable_const.sub measurable_id :
        Measurable fun s : ℝ => t - s)
      exact ((by fun_prop : Measurable fun s : ℝ => Real.exp (-l * s)).mul
        this).aestronglyMeasurable
    · filter_upwards [hne] with s hs hsm
      rw [uIoc_of_le ht.le] at hsm
      have hts : 0 < t - s := sub_pos.2 (lt_of_le_of_ne hsm.2 hs)
      have h3 := abs_term_le hU hB hUb k hts X
      have h4 : Real.exp (-l * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hsm.1])
      have h5 : (2 * B * (t - s)) ^ k / k ! * (B * b) ≤ (2 * B * t) ^ k / k ! * (B * b) := by
        have : 0 ≤ 2 * B * (t - s) := by positivity
        gcongr
        linarith [hsm.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ 1 * |term U k (t - s) (fun Y => U Y * g Y) X| :=
            mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h3.trans h5
    · filter_upwards [hne] with s hs hsm
      rw [uIoc_of_le ht.le] at hsm
      exact (hasSum_term hU hB hUg hUb (sub_pos.2 (lt_of_le_of_ne hsm.2 hs)) X).mul_left _
  have h3 := (hasSum_nat_add_iff' 1).2 h1
  rw [Finset.sum_range_one, term_zero (hP t ht)] at h3
  simp_rw [term_succ hU hB hg hb hP _ ht] at h3
  have h4 := h3.unique h2.neg
  linarith

end BoseGas2D.Gas.Galerkin
