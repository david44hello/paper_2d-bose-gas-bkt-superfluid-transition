-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinWave

/-!
# The waves are a complete orthonormal system on the cell

The cell is mapped to the unit torus, where the complex Fourier basis of Mathlib gives Parseval's
identity. The mixed products of cosine and sine coefficients are odd in the frequency and drop out.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace BoseGas2D.Gas.Galerkin

/-- In this file the measure on `ℝ / ℤ` has total volume 1, as for the Fourier basis. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {ι : Type*} [Fintype ι] {L : ℝ}

/-! ### The map to the unit torus -/

theorem volume_Ico_circle {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    volume (Ico (0 : ℝ) 1 ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' s) = volume s := by
  have h := (AddCircle.measurePreserving_mk 1 0).measure_preimage hs.nullMeasurableSet
  rw [zero_add, Measure.restrict_apply (AddCircle.measurable_mk' hs), inter_comm] at h
  have h2 : (Ico (0 : ℝ) 1 ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' s : Set ℝ) =ᵐ[volume]
      (Ioc (0 : ℝ) 1 ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' s : Set ℝ) :=
    Ico_ae_eq_Ioc.inter (ae_eq_refl _)
  rw [measure_congr h2]
  refine h.trans ?_
  change (ENNReal.ofReal 1 • AddCircle.haarAddCircle) s = AddCircle.haarAddCircle s
  simp

theorem volume_Ico_scaled (hL : 0 < L) {s : Set UnitAddCircle} (hs : MeasurableSet s) :
    volume {y : ℝ | y ∈ Ico 0 L ∧ ((y / L : ℝ) : UnitAddCircle) ∈ s} =
      ENNReal.ofReal L * volume s := by
  have h : {y : ℝ | y ∈ Ico 0 L ∧ ((y / L : ℝ) : UnitAddCircle) ∈ s} =
      (· * L⁻¹) ⁻¹' (Ico (0 : ℝ) 1 ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' s) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_Ico, ← div_eq_mul_inv,
      le_div_iff₀ hL, div_lt_iff₀ hL, zero_mul, one_mul]
  rw [h, Real.volume_preimage_mul_right (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
    volume_Ico_circle hs]

/-- The map of the configurations to the unit torus. -/
def toTorus (L : ℝ) (X : ι → Plane) : UnitAddTorus (ι × Fin 2) :=
  fun d => ((X d.1 d.2 / L : ℝ) : UnitAddCircle)

omit [Fintype ι] in
theorem measurable_toTorus (L : ℝ) : Measurable (toTorus (ι := ι) L) := by
  refine measurable_pi_iff.2 fun d => AddCircle.measurable_mk'.comp ?_
  fun_prop

/-- The measure on the cell is mapped to a multiple of the measure on the unit torus. -/
theorem map_toTorus (hL : 0 < L) :
    Measure.map (toTorus L) ((volume : Measure (ι → Plane)).restrict (cells ι L)) =
      (volume : Measure (ι → Plane)) (cells ι L) • (volume : Measure (UnitAddTorus (ι × Fin 2))) := by
  set c := (volume : Measure (ι → Plane)) (cells ι L)
  have hc0 : c ≠ 0 := by
    simp only [c, volume_cells]
    have : ENNReal.ofReal L ≠ 0 := by simpa using hL
    positivity
  have hct : c ≠ ⊤ := volume_cells_ne_top L
  have key : (volume : Measure (UnitAddTorus (ι × Fin 2))) =
      c⁻¹ • Measure.map (toTorus L) ((volume : Measure (ι → Plane)).restrict (cells ι L)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.smul_apply, Measure.map_apply (measurable_toTorus L) (MeasurableSet.univ_pi hs),
      Measure.restrict_apply (measurable_toTorus L (MeasurableSet.univ_pi hs)), smul_eq_mul]
    have h1 : toTorus L ⁻¹' univ.pi s ∩ cells ι L = univ.pi fun i =>
        (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' univ.pi fun k =>
          {y : ℝ | y ∈ Ico 0 L ∧ ((y / L : ℝ) : UnitAddCircle) ∈ s (i, k)} := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, cells, cell, mem_ofPred_eq, toTorus,
        Prod.forall]
      exact ⟨fun h i k => ⟨h.2 i k, h.1 i k⟩, fun h => ⟨fun i k => (h i k).2, fun i k => (h i k).1⟩⟩
    have hm : ∀ d : ι × Fin 2, MeasurableSet
        {y : ℝ | y ∈ Ico 0 L ∧ ((y / L : ℝ) : UnitAddCircle) ∈ s d} := fun d =>
      measurableSet_Ico.inter
        ((AddCircle.measurable_mk'.comp (measurable_id.div_const L)) (hs d))
    rw [h1, volume_pi_pi]
    have h2 : ∀ i : ι, volume ((@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' univ.pi fun k =>
        {y : ℝ | y ∈ Ico 0 L ∧ ((y / L : ℝ) : UnitAddCircle) ∈ s (i, k)}) =
        ENNReal.ofReal L ^ 2 * ∏ k, volume (s (i, k)) := by
      intro i
      rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun k => hm (i, k)).nullMeasurableSet, volume_pi_pi]
      simp_rw [volume_Ico_scaled hL (hs _)]
      rw [Finset.prod_mul_distrib]
      simp
    simp_rw [h2]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← volume_cells (ι := ι) L,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, Fintype.prod_prod_type]
  rw [key, smul_smul, ENNReal.mul_inv_cancel hc0 hct, one_smul]

theorem integral_toTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hL : 0 < L)
    {F : UnitAddTorus (ι × Fin 2) → E} (hF : StronglyMeasurable F) :
    ∫ X in cells ι L, F (toTorus L X) =
      (volume : Measure (ι → Plane)).real (cells ι L) • ∫ x, F x := by
  rw [← integral_map (measurable_toTorus L).aemeasurable hF.aestronglyMeasurable, map_toTorus hL,
    integral_smul_measure]
  rfl

/-- The representative of a point of the unit torus in the cell. -/
def ofTorus (L : ℝ) (x : UnitAddTorus (ι × Fin 2)) : ι → Plane :=
  fun i => WithLp.toLp 2 fun k => L * (AddCircle.measurableEquivIco 1 0 (x (i, k)) : ℝ)

omit [Fintype ι] in
theorem measurable_ofTorus (L : ℝ) : Measurable (ofTorus (ι := ι) L) := by
  refine measurable_pi_iff.2 fun i => (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.2 fun k => Measurable.const_mul ?_ _)
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco 1 0).measurable.comp (measurable_pi_apply (i, k)))

omit [Fintype ι] in
theorem ofTorus_toTorus (hL : 0 < L) {X : ι → Plane} (hX : X ∈ cells ι L) :
    ofTorus L (toTorus L X) = X := by
  funext i
  ext k
  have h := hX i k
  have h1 : X i k / L ∈ Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨div_nonneg h.1 hL.le, (div_lt_one hL).2 h.2⟩
  have h2 : (AddCircle.measurableEquivIco 1 0 (((X i k / L : ℝ) : UnitAddCircle)) : ℝ) =
      X i k / L := AddCircle.equivIco_coe_of_mem h1
  change L * (AddCircle.measurableEquivIco 1 0 (((X i k / L : ℝ) : UnitAddCircle)) : ℝ) = X i k
  rw [h2]
  field_simp

/-! ### The monomials -/

theorem mFourier_toTorus (n : ι → Fin 2 → ℤ) (X : ι → Plane) :
    UnitAddTorus.mFourier (fun d : ι × Fin 2 => n d.1 d.2) (toTorus L X) =
      Complex.exp ((phase L n X : ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, toTorus, fourier_coe_apply]
  rw [← Complex.exp_sum, Fintype.sum_prod_type, phase_apply]
  congr 1
  simp only [PiLp.inner_apply, freq_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem integral_mFourier {d : Type*} [Fintype d] [DecidableEq (d → ℤ)] (n : d → ℤ) :
    ∫ x, UnitAddTorus.mFourier n x = if n = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.1 (UnitAddTorus.orthonormal_mFourier (d := d)) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simp only [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  rw [h]
  simp only [eq_comm]

theorem integral_cexp_phase (hL : 0 < L) (n : ι → Fin 2 → ℤ) :
    ∫ X in cells ι L, Complex.exp ((phase L n X : ℝ) * Complex.I) =
      if n = 0 then ((volume : Measure (ι → Plane)).real (cells ι L) : ℂ) else 0 := by
  classical
  have h := integral_toTorus (ι := ι) hL
    (UnitAddTorus.mFourier fun d : ι × Fin 2 => n d.1 d.2).continuous.stronglyMeasurable
  simp_rw [mFourier_toTorus] at h
  rw [h, integral_mFourier]
  have : (fun d : ι × Fin 2 => n d.1 d.2) = 0 ↔ n = 0 := by
    constructor
    · intro h0
      funext i k
      exact congrFun h0 (i, k)
    · rintro rfl
      rfl
  by_cases hn : n = 0
  · rw [ite_eq_left (this.2 hn), ite_eq_left hn]
    simp
  · rw [ite_eq_right (mt this.1 hn), ite_eq_right hn, smul_zero]

theorem integrable_cells_of_continuous {E : Type*} [NormedAddCommGroup E] {f : (ι → Plane) → E}
    (hf : Continuous f) {c : ℝ} (hc : ∀ X, ‖f X‖ ≤ c) :
    Integrable f (volume.restrict (cells ι L)) :=
  Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ hc)

theorem integral_cos_phase (hL : 0 < L) (n : ι → Fin 2 → ℤ) :
    ∫ X in cells ι L, Real.cos (phase L n X) =
      if n = 0 then (volume : Measure (ι → Plane)).real (cells ι L) else 0 := by
  have hc : Continuous fun X => Complex.exp ((phase L n X : ℝ) * Complex.I) := by
    have := (phase L n).continuous
    fun_prop
  have hi := integrable_cells_of_continuous (L := L) hc
    (fun X => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := congrArg Complex.re (integral_cexp_phase hL n)
  rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re] at h
  simp_rw [Complex.exp_ofReal_mul_I_re] at h
  rw [h]
  split_ifs <;> simp

theorem integral_sin_phase (hL : 0 < L) (n : ι → Fin 2 → ℤ) :
    ∫ X in cells ι L, Real.sin (phase L n X) = 0 := by
  have hc : Continuous fun X => Complex.exp ((phase L n X : ℝ) * Complex.I) := by
    have := (phase L n).continuous
    fun_prop
  have hi := integrable_cells_of_continuous (L := L) hc
    (fun X => (Complex.norm_exp_ofReal_mul_I _).le)
  have h := congrArg Complex.im (integral_cexp_phase hL n)
  rw [← RCLike.im_eq_complex_im, ← integral_im hi, RCLike.im_eq_complex_im] at h
  simp_rw [Complex.exp_ofReal_mul_I_im] at h
  rw [h]
  split_ifs <;> simp

/-- The waves are orthonormal. -/
theorem integral_wave_mul_wave (hL : 0 < L) (n m : ι → Fin 2 → ℤ) :
    ∫ X in cells ι L, wave L n X * wave L m X = if n = m then 1 else 0 := by
  have hp : ∀ X, wave L n X * wave L m X = norming ι L ^ 2 *
      (Real.cos (phase L (n + -m) X) + Real.sin (phase L (n + m) X)) := by
    intro X
    have h1 : phase L (n + -m) X = phase L n X - phase L m X := by
      rw [sub_eq_add_neg, ← phase_neg]
      simp only [phase_apply, ← Finset.sum_add_distrib, ← inner_add_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ext k
      simp [freq_apply]
      ring
    have h2 : phase L (n + m) X = phase L n X + phase L m X := by
      simp only [phase_apply, ← Finset.sum_add_distrib, ← inner_add_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      ext k
      simp [freq_apply]
      ring
    rw [h1, h2, Real.cos_sub, Real.sin_add]
    unfold wave
    ring
  have hc : ∀ k : ι → Fin 2 → ℤ, Continuous fun X => phase L k X := fun k => (phase L k).continuous
  simp_rw [hp]
  rw [integral_const_mul, integral_add, integral_cos_phase hL, integral_sin_phase hL, add_zero]
  · by_cases h : n = m
    · subst h
      simp only [add_neg_cancel, ite_true]
      exact norming_sq hL
    · have : n + -m ≠ 0 := fun h0 => h (by rwa [← sub_eq_add_neg, sub_eq_zero] at h0)
      simp [h, this]
  · exact integrable_cells_of_continuous (Real.continuous_cos.comp (hc _))
      (fun X => by simpa using Real.abs_cos_le_one _)
  · exact integrable_cells_of_continuous (Real.continuous_sin.comp (hc _))
      (fun X => by simpa using Real.abs_sin_le_one _)

/-! ### Parseval's identity -/

omit [Fintype ι] in
theorem hasSum_eq_zero_of_odd {f : (ι → Fin 2 → ℤ) → ℝ} (hf : Summable f)
    (hodd : ∀ n, f (-n) = -f n) : HasSum f 0 := by
  have h1 := hf.hasSum
  have h2 := (Equiv.neg (ι → Fin 2 → ℤ)).hasSum_iff.2 h1
  have h3 : HasSum f (-∑' n, f n) := by
    have := h2.neg
    refine this.congr_fun fun n => ?_
    simp [hodd]
  have h4 := h1.unique h3
  have h5 : ∑' n, f n = 0 := by linarith
  rwa [h5] at h1

theorem hasSum_sq_cexp (hL : 0 < L) {g : (ι → Plane) → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ X, |g X| ≤ b) :
    HasSum (fun n : ι → Fin 2 → ℤ =>
      ‖∫ X in cells ι L, Complex.exp ((phase L n X : ℝ) * Complex.I) * (g X : ℂ)‖ ^ 2)
      ((volume : Measure (ι → Plane)).real (cells ι L) * ∫ X in cells ι L, g X ^ 2) := by
  set V := (volume : Measure (ι → Plane)).real (cells ι L)
  have hV : 0 < V := by
    simp only [V, volume_real_cells hL]
    positivity
  let F : UnitAddTorus (ι × Fin 2) → ℂ := fun x => (g (ofTorus L x) : ℂ)
  have hFm : Measurable F := Complex.measurable_ofReal.comp (hg.comp (measurable_ofTorus L))
  have hF : MemLp F 2 volume := MemLp.of_bound hFm.aestronglyMeasurable b
    (ae_of_all _ fun x => by simpa [F] using hb _)
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff hF.toLp
  have hFX : ∀ X ∈ cells ι L, F (toTorus L X) = (g X : ℂ) := fun X hX => by
    simp only [F, ofTorus_toTorus hL hX]
  -- the coefficients
  have hcoef : ∀ m : ι × Fin 2 → ℤ, UnitAddTorus.mFourierCoeff hF.toLp m = (V : ℂ)⁻¹ *
      ∫ X in cells ι L, Complex.exp ((phase L (fun i k => -m (i, k)) X : ℝ) * Complex.I) *
        (g X : ℂ) := by
    intro m
    have h1 : UnitAddTorus.mFourierCoeff hF.toLp m =
        ∫ x, UnitAddTorus.mFourier (-m) x * F x := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
    have h2 := integral_toTorus (ι := ι) hL
      (F := fun x => UnitAddTorus.mFourier (-m) x * F x)
      ((UnitAddTorus.mFourier (-m)).continuous.measurable.mul hFm).stronglyMeasurable
    have h3 : ∫ X in cells ι L, UnitAddTorus.mFourier (-m) (toTorus L X) * F (toTorus L X) =
        ∫ X in cells ι L, Complex.exp ((phase L (fun i k => -m (i, k)) X : ℝ) * Complex.I) *
          (g X : ℂ) := by
      refine setIntegral_congr_fun (measurableSet_cells L) fun X hX => ?_
      rw [hFX X hX, ← mFourier_toTorus]
      rfl
    rw [h1, ← h3, h2, Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hV.ne'),
      one_mul]
  have hnorm : ∫ x, ‖(hF.toLp : UnitAddTorus (ι × Fin 2) → ℂ) x‖ ^ 2 =
      V⁻¹ * ∫ X in cells ι L, g X ^ 2 := by
    have h1 : ∫ x, ‖(hF.toLp : UnitAddTorus (ι × Fin 2) → ℂ) x‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]
    have h2 := integral_toTorus (ι := ι) hL (F := fun x => ‖F x‖ ^ 2)
      (hFm.norm.pow_const 2).stronglyMeasurable
    have h3 : ∫ X in cells ι L, ‖F (toTorus L X)‖ ^ 2 = ∫ X in cells ι L, g X ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_cells L) fun X hX => ?_
      rw [hFX X hX, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, ← h3, h2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  rw [hnorm] at h
  -- reindexing
  let e : (ι → Fin 2 → ℤ) ≃ (ι × Fin 2 → ℤ) :=
    (Equiv.neg (ι → Fin 2 → ℤ)).trans (Equiv.curry ι (Fin 2) ℤ).symm
  have h' := (e.hasSum_iff.2 h).mul_left (V ^ 2)
  have hval : V ^ 2 * (V⁻¹ * ∫ X in cells ι L, g X ^ 2) = V * ∫ X in cells ι L, g X ^ 2 := by
    field_simp
  rw [hval] at h'
  refine h'.congr_fun fun n => ?_
  have hn : (fun i k => -(e n) (i, k)) = n := by
    funext i k
    simp [e, Function.uncurry]
  simp only [Function.comp_apply]
  rw [hcoef, hn, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hV.le, mul_pow,
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hV.ne', one_pow, one_mul]

/-- **Parseval's identity** for the waves. -/
theorem hasSum_sq_wave (hL : 0 < L) {g : (ι → Plane) → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ X, |g X| ≤ b) :
    HasSum (fun n : ι → Fin 2 → ℤ => (∫ X in cells ι L, wave L n X * g X) ^ 2)
      (∫ X in cells ι L, g X ^ 2) := by
  set V := (volume : Measure (ι → Plane)).real (cells ι L)
  have hP := norming_sq (ι := ι) hL
  let co : (ι → Fin 2 → ℤ) → ℝ := fun n => ∫ X in cells ι L, Real.cos (phase L n X) * g X
  let si : (ι → Fin 2 → ℤ) → ℝ := fun n => ∫ X in cells ι L, Real.sin (phase L n X) * g X
  have hc : ∀ n : ι → Fin 2 → ℤ, Continuous fun X => phase L n X := fun n => (phase L n).continuous
  have hgi : Integrable g (volume.restrict (cells ι L)) :=
    Integrable.of_bound hg.aestronglyMeasurable b (ae_of_all _ hb)
  have hci : ∀ n, Integrable (fun X => Real.cos (phase L n X) * g X)
      (volume.restrict (cells ι L)) := fun n =>
    hgi.bdd_mul (c := 1) (Real.continuous_cos.comp (hc n)).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa using Real.abs_cos_le_one _)
  have hsi : ∀ n, Integrable (fun X => Real.sin (phase L n X) * g X)
      (volume.restrict (cells ι L)) := fun n =>
    hgi.bdd_mul (c := 1) (Real.continuous_sin.comp (hc n)).aestronglyMeasurable
      (ae_of_all _ fun X => by simpa using Real.abs_sin_le_one _)
  have hE : ∀ n : ι → Fin 2 → ℤ,
      ∫ X in cells ι L, Complex.exp ((phase L n X : ℝ) * Complex.I) * (g X : ℂ) =
        (co n : ℂ) + (si n : ℂ) * Complex.I := by
    intro n
    have h1 : ∀ X, Complex.exp ((phase L n X : ℝ) * Complex.I) * (g X : ℂ) =
        ((Real.cos (phase L n X) * g X : ℝ) : ℂ) +
          ((Real.sin (phase L n X) * g X : ℝ) : ℂ) * Complex.I := by
      intro X
      rw [Complex.exp_mul_I]
      push_cast
      ring
    simp_rw [h1]
    rw [integral_add (hci n).ofReal ((hsi n).ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  have h1 : HasSum (fun n => co n ^ 2 + si n ^ 2) (V * ∫ X in cells ι L, g X ^ 2) := by
    refine (hasSum_sq_cexp hL hg hb).congr_fun fun n => ?_
    rw [hE, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h2 : HasSum (fun n => 2 * (co n * si n)) 0 := by
    refine hasSum_eq_zero_of_odd (Summable.of_norm_bounded h1.summable fun n => ?_) fun n => ?_
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (co n + si n), sq_nonneg (co n - si n)]
    · have hc1 : co (-n) = co n := by
        simp only [co, phase_neg, Real.cos_neg]
      have hs1 : si (-n) = -si n := by
        simp only [si, phase_neg, Real.sin_neg, neg_mul, integral_neg]
      rw [hc1, hs1]
      ring
  have h3 := (h1.add h2).mul_left (norming ι L ^ 2)
  have hval : norming ι L ^ 2 * (V * (∫ X in cells ι L, g X ^ 2) + 0) =
      ∫ X in cells ι L, g X ^ 2 := by
    rw [add_zero, ← mul_assoc, hP, one_mul]
  rw [hval] at h3
  refine h3.congr_fun fun n => ?_
  have hw : ∀ X, wave L n X * g X =
      norming ι L * (Real.cos (phase L n X) * g X + Real.sin (phase L n X) * g X) := by
    intro X
    unfold wave
    ring
  simp_rw [hw]
  rw [integral_const_mul, integral_add (hci n) (hsi n)]
  change (norming ι L * (co n + si n)) ^ 2 = _
  ring

end BoseGas2D.Gas.Galerkin
