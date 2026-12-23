-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.LegsBasic
import BoseGas2D.Gas.ArmExpansionTools
import BoseGas2D.Gas.UnfoldChain

/-!
# The law of a single arm

The law of a confined arm from `a` to `z` against fixed arms of other legs is the free law with a
density, divided by its mass `armKernel`. For two arms with separated end points the mean of
`1 - exp(-E)` is small, and two arms with distant starts do not interact.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.ArmExpansion

variable {n j : ℕ}

open Classical in
/-- The density of a confined arm that ends at `z`, with the interaction with the arms `c i`, `i ∈ O`. -/
def armDensity (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (z : Plane) (w : Fin (j + 1) → Plane) : ℝ≥0∞ :=
  legKernel (heat h) w (fun _ => z) * if Confined (10 * s) w then
    ∏ i ∈ O, ENNReal.ofReal (Real.exp (-legEnergy v L h m w (c i))) else 0

open Classical in
/-- The normalized law of an arm from `a` to `z`. For bad data it is a point mass. -/
def armLaw (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (a z : Plane) : Measure (Fin (j + 1) → Plane) :=
  if armKernel v L h m s O c a z ≠ 0 ∧ armKernel v L h m s O c a z ≠ ∞ then
    (armKernel v L h m s O c a z)⁻¹ • (startLegs a j).withDensity (armDensity v L h m s O c z)
  else Measure.dirac 0

theorem lintegral_armDensity (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (a z : Plane) :
    ∫⁻ w, armDensity v L h m s O c z w ∂startLegs a j = armKernel v L h m s O c a z := rfl

/-! ### Measurability -/

theorem measurable_lintegral_startLegs {γ : Type*} [MeasurableSpace γ] {a : γ → Plane}
    (ha : Measurable a) {F : γ → (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) : Measurable fun x => ∫⁻ w, F x w ∂startLegs (a x) j := by
  have h : ∀ x, ∫⁻ w, F x w ∂startLegs (a x) j =
      ∫⁻ Q : Fin j → Plane, F x (Fin.cons (a x) Q) := fun x =>
    Unfold.lintegral_startLegs (a x) j (hF.comp measurable_prodMk_left)
  simp_rw [h]
  have hp : Measurable fun p : γ × (Fin j → Plane) =>
      (p.1, (Fin.cons (a p.1) p.2 : Fin (j + 1) → Plane)) :=
    measurable_fst.prodMk (Unfold.measurable_cons (ha.comp measurable_fst) measurable_snd)
  exact (hF.comp hp).lintegral_prod_right'

theorem measurableSet_confined (R : ℝ) :
    MeasurableSet {w : Fin (j + 1) → Plane | Confined R w} := by
  have h : {w : Fin (j + 1) → Plane | Confined R w} = ⋂ k, {w | ‖w k - w 0‖ ≤ R} := by
    ext w; simp [Confined]
  rw [h]
  exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const

theorem measurable_interaction {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) {γ : Type*}
    [MeasurableSpace γ] {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => legEnergy v L h m (f x) (g x) := by
  have h1 : Measurable fun x => Function.uncurry (legEnergy (j := j) v L h m) (f x, g x) :=
    (measurable_legEnergy hv L h m j).comp (hf.prodMk hg)
  simpa only [Function.uncurry_apply_pair] using h1

theorem measurable_armDensity {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (O : Finset (Fin n)) {γ : Type*} [MeasurableSpace γ] {c : γ → Fin n → Fin (j + 1) → Plane}
    {z : γ → Plane} {w : γ → Fin (j + 1) → Plane} (hc : Measurable c) (hz : Measurable z)
    (hw : Measurable w) : Measurable fun x => armDensity v L h m s O (c x) (z x) (w x) := by
  unfold armDensity
  refine Measurable.mul (Unfold.measurable_legKernel_heat h hw (measurable_pi_iff.2 fun _ => hz))
    (Measurable.ite (hw (measurableSet_confined _)) ?_ measurable_const)
  refine Finset.measurable_fun_prod _ fun i _ => ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (Measurable.neg ?_))
  exact measurable_interaction hv L h m hw ((measurable_pi_apply i).comp hc)

section Parameter

variable {γ : Type*} [MeasurableSpace γ] {c : γ → Fin n → Fin (j + 1) → Plane} {a z : γ → Plane}

theorem measurable_armKernel {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (O : Finset (Fin n)) (hc : Measurable c) (ha : Measurable a) (hz : Measurable z) :
    Measurable fun x => armKernel v L h m s O (c x) (a x) (z x) :=
  measurable_lintegral_startLegs ha (F := fun x w => armDensity v L h m s O (c x) (z x) w)
    (measurable_armDensity hv L h m s O (hc.comp measurable_fst) (hz.comp measurable_fst)
      measurable_snd)

theorem measurable_armLaw {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) (s : ℝ)
    (O : Finset (Fin n)) (hc : Measurable c) (ha : Measurable a) (hz : Measurable z) :
    Measurable fun x => armLaw v L h m s O (c x) (a x) (z x) := by
  have hk := measurable_armKernel hv L h m s O hc ha hz
  unfold armLaw
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hk (measurableSet_singleton 0).compl).inter (hk (measurableSet_singleton ∞).compl)
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : ∀ x, ((armKernel v L h m s O (c x) (a x) (z x))⁻¹ •
        (startLegs (a x) j).withDensity (armDensity v L h m s O (c x) (z x))) B =
          (armKernel v L h m s O (c x) (a x) (z x))⁻¹ *
            ∫⁻ w, B.indicator (armDensity v L h m s O (c x) (z x)) w ∂startLegs (a x) j := by
      intro x
      rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hB, lintegral_indicator hB]
    simp_rw [h1]
    refine hk.inv.mul (measurable_lintegral_startLegs ha
      (F := fun x w => B.indicator (armDensity v L h m s O (c x) (z x)) w) ?_)
    have h2 : (Function.uncurry fun x w => B.indicator (armDensity v L h m s O (c x) (z x)) w) =
        (Prod.snd ⁻¹' B).indicator fun p : γ × (Fin (j + 1) → Plane) =>
          armDensity v L h m s O (c p.1) (z p.1) p.2 := by
      funext p; rfl
    rw [h2]
    exact (measurable_armDensity hv L h m s O (hc.comp measurable_fst) (hz.comp measurable_fst)
      measurable_snd).indicator (measurable_snd hB)

end Parameter

/-! ### The law for good data -/

section Good

variable {v : ℝ → ℝ≥0∞} {L h : ℝ} {m : ℕ} {s : ℝ} {O : Finset (Fin n)}
  {c : Fin n → Fin (j + 1) → Plane} {a z : Plane}

theorem armDensity_congr {c' : Fin n → Fin (j + 1) → Plane} (hc : ∀ i ∈ O, c i = c' i) (z : Plane) :
    armDensity v L h m s O c z = armDensity v L h m s O c' z := by
  funext w
  unfold armDensity
  rw [Finset.prod_congr rfl fun i hi => by rw [hc i hi]]

theorem armLaw_congr {c' : Fin n → Fin (j + 1) → Plane} (hc : ∀ i ∈ O, c i = c' i) (a z : Plane) :
    armLaw v L h m s O c a z = armLaw v L h m s O c' a z := by
  have hk : armKernel v L h m s O c a z = armKernel v L h m s O c' a z := by
    rw [← lintegral_armDensity, ← lintegral_armDensity, armDensity_congr hc]
  unfold armLaw
  rw [hk, armDensity_congr hc]

theorem armLaw_of_good (h0 : armKernel v L h m s O c a z ≠ 0)
    (h1 : armKernel v L h m s O c a z ≠ ∞) : armLaw v L h m s O c a z =
      (armKernel v L h m s O c a z)⁻¹ • (startLegs a j).withDensity (armDensity v L h m s O c z) :=
  ite_eq_left ⟨h0, h1⟩

instance isProbabilityMeasure_armLaw (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (a z : Plane) :
    IsProbabilityMeasure (armLaw v L h m s O c a z) := by
  by_cases hk : armKernel v L h m s O c a z ≠ 0 ∧ armKernel v L h m s O c a z ≠ ∞
  · rw [armLaw_of_good hk.1 hk.2]
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_armDensity, ENNReal.inv_mul_cancel hk.1 hk.2]
  · rw [armLaw, ite_eq_right hk]
    infer_instance

theorem armDensity_le (v : ℝ → ℝ≥0∞) (L : ℝ) (hh : 0 ≤ h) (m : ℕ) (s : ℝ) (O : Finset (Fin n))
    (c : Fin n → Fin (j + 1) → Plane) (z : Plane) (w : Fin (j + 1) → Plane) :
    armDensity v L h m s O c z w ≤ legKernel (heat h) w fun _ => z := by
  unfold armDensity
  refine mul_le_of_le_one_right' ?_
  split_ifs
  · refine Finset.prod_le_one fun i _ => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
    exact neg_nonpos.2 (legEnergy_nonneg v L hh m w (c i))
  · exact zero_le_one

theorem armKernel_le (hh : 0 < h) :
    armKernel v L h m s O c a z ≤ ENNReal.ofReal (heat ((j + 1) * h) (z - a)) := by
  have hm : Measurable fun w : Fin (j + 1) → Plane => legKernel (heat h) w fun _ => z :=
    Unfold.measurable_legKernel_heat h measurable_id measurable_const
  rw [← lintegral_armDensity, ← Unfold.lintegral_free_leg hh z j a,
    ← Unfold.lintegral_startLegs a j hm]
  exact lintegral_mono fun w => armDensity_le v L hh.le m s O c z w

theorem armKernel_ne_top (hh : 0 < h) : armKernel v L h m s O c a z ≠ ∞ :=
  ((armKernel_le hh).trans_lt ENNReal.ofReal_lt_top).ne

theorem armKernel_ne_zero (hh : 0 < h)
    (hk : ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤ armKernel v L h m s O c a z) :
    armKernel v L h m s O c a z ≠ 0 := by
  have ht : 0 < heat ((j + 1) * h) (z - a) := by unfold heat; positivity
  exact ((ENNReal.ofReal_pos.2 (half_pos ht)).trans_le hk).ne'

theorem ae_startLegs (a : Plane) (j : ℕ) : ∀ᵐ w ∂startLegs a j, w 0 = a := by
  have : ∀ k : Fin (j + 1), SigmaFinite
      (if k = 0 then Measure.dirac a else (volume : Measure Plane)) := fun k => by
    split_ifs <;> infer_instance
  have h : ∀ᵐ x ∂(if (0 : Fin (j + 1)) = 0 then Measure.dirac a else (volume : Measure Plane)),
      x = a := by
    rw [ite_eq_left rfl, ae_dirac_eq]
    rfl
  exact (Measure.tendsto_eval_ae_ae (μ := fun k : Fin (j + 1) =>
    if k = 0 then Measure.dirac a else (volume : Measure Plane)) (i := 0)).eventually h

/-- Almost surely the arm starts at `a` and is confined. -/
theorem ae_armLaw (hv : Measurable v) (h0 : armKernel v L h m s O c a z ≠ 0)
    (h1 : armKernel v L h m s O c a z ≠ ∞) :
    ∀ᵐ w ∂armLaw v L h m s O c a z, Confined (10 * s) w ∧ w 0 = a := by
  rw [armLaw_of_good h0 h1]
  refine Measure.ae_smul_measure ?_ _
  have hd : Measurable (armDensity v L h m s O c z) :=
    measurable_armDensity hv L h m s O measurable_const measurable_const measurable_id
  rw [ae_withDensity_iff hd]
  filter_upwards [ae_startLegs a j] with w hw hd
  refine ⟨?_, hw⟩
  by_contra hc
  exact hd (by simp [armDensity, hc])

end Good

/-! ### Distant arms -/

theorem torusNorm_add_le (L : ℝ) (x y : Plane) : torusNorm L (x + y) ≤ torusNorm L x + ‖y‖ := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun u => ?_
  rw [sub_le_iff_le_add]
  have h : torusNorm L (x + y) ≤ ‖x + y + period L u‖ :=
    ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u
  refine h.trans ?_
  rw [add_right_comm]
  exact norm_add_le _ _

/-- Confined arms whose starts are at distance more than `21 s` do not interact. -/
theorem legEnergy_eq_zero {v : ℝ → ℝ≥0∞} {L h s : ℝ} (m : ℕ) (hv : ∀ r, s < r → v r = 0)
    {w w' : Fin (j + 1) → Plane} (hw : Confined (10 * s) w) (hw' : Confined (10 * s) w')
    (ha : 21 * s < torusNorm L (w 0 - w' 0)) : legEnergy v L h m w w' = 0 := by
  unfold legEnergy
  rw [Finset.sum_eq_zero, mul_zero]
  intro k _
  have h1 := torusNorm_add_le L (w k - w' k) ((w' k - w' 0) - (w k - w 0))
  have h2 : (w k - w' k) + ((w' k - w' 0) - (w k - w 0)) = w 0 - w' 0 := by abel
  rw [h2] at h1
  have h3 := norm_sub_le (w' k - w' 0) (w k - w 0)
  have h4 := hw k
  have h5 := hw' k
  rw [hv _ (by linarith)]
  simp

/-! ### The mean defect -/

/-- The mean of a function of two independent arms, bounded by the integral over the free arms. -/
theorem lintegral_two_arms_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L h : ℝ} (hh : 0 < h) {m : ℕ}
    {s : ℝ} {O : Finset (Fin n)} {c : Fin n → Fin (j + 1) → Plane} {a a' z z' : Plane}
    (h0 : armKernel v L h m s O c a z ≠ 0) (h0' : armKernel v L h m s O c a' z' ≠ 0)
    {D : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞} (hD : Measurable (Function.uncurry D)) :
    ∫⁻ w, ∫⁻ w', D w w' ∂armLaw v L h m s O c a' z' ∂armLaw v L h m s O c a z ≤
      (armKernel v L h m s O c a z)⁻¹ * ((armKernel v L h m s O c a' z')⁻¹ *
        armIntegral h a z fun w : Fin (j + 1) → Plane => armIntegral h a' z' fun w' =>
          {w' | Confined (10 * s) w ∧ Confined (10 * s) w'}.indicator (D w) w') := by
  have hf : ∀ z, Measurable (armDensity v L h m s O c z) := fun z =>
    measurable_armDensity hv _ h m s O measurable_const measurable_const measurable_id
  rw [armLaw_of_good h0 (armKernel_ne_top hh), armLaw_of_good h0' (armKernel_ne_top hh),
    lintegral_two_densities (hf z) (hf z') hD]
  refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono fun w => ?_))
  by_cases hw : Confined (10 * s) w
  · refine mul_le_mul' (armDensity_le v _ hh.le m s O c z w) (lintegral_mono fun w' => ?_)
    by_cases hw' : Confined (10 * s) w'
    · refine mul_le_mul' (armDensity_le v _ hh.le m s O c z' w') (le_of_eq ?_)
      exact (indicator_of_mem (s := {w' | Confined (10 * s) w ∧ Confined (10 * s) w'})
        ⟨hw, hw'⟩ (D w)).symm
    · simp [armDensity, hw']
  · simp [armDensity, hw]

theorem inv_le_of_half_le {H : ℝ} {κ : ℝ≥0∞} (hH : 0 < H) (hκ : ENNReal.ofReal (H / 2) ≤ κ) :
    κ⁻¹ ≤ ENNReal.ofReal (2 / H) := by
  rw [← inv_div, ENNReal.ofReal_inv_of_pos (half_pos hH)]
  exact ENNReal.inv_le_inv.2 hκ

theorem measurable_defect {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ) :
    Measurable (Function.uncurry fun w w' : Fin (j + 1) → Plane =>
      ENNReal.ofReal (1 - Real.exp (-legEnergy v L h m w w'))) := by
  have h1 : Measurable fun p : (Fin (j + 1) → Plane) × (Fin (j + 1) → Plane) =>
      legEnergy v L h m p.1 p.2 := measurable_interaction hv L h m measurable_fst measurable_snd
  exact (measurable_const.sub (Real.measurable_exp.comp h1.neg)).ennreal_ofReal

/-- The mean of `1 - exp(-E)` for two independent arms with separated ends. -/
theorem lintegral_defect_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {N : ℕ} {s h r₀ B ε η : ℝ} {m : ℕ}
    (hS : IsArmScale v N s h r₀ B ε η m j) {O : Finset (Fin n)}
    {c : Fin n → Fin (j + 1) → Plane} {a a' z z' : Plane} (hz : ‖z - a‖ ≤ 6 * s)
    (hz' : ‖z' - a'‖ ≤ 6 * s)
    (hk : ENNReal.ofReal (heat ((j + 1) * h) (z - a) / 2) ≤ armKernel v (N * s) h m s O c a z)
    (hk' : ENNReal.ofReal (heat ((j + 1) * h) (z' - a') / 2) ≤ armKernel v (N * s) h m s O c a' z')
    (ha : r₀ < torusNorm (N * s) (a - a')) (hzz : r₀ < torusNorm (N * s) (z - z')) :
    ∫⁻ w, ∫⁻ w', ENNReal.ofReal (1 - Real.exp (-legEnergy v (N * s) h m w w'))
        ∂armLaw v (N * s) h m s O c a' z' ∂armLaw v (N * s) h m s O c a z ≤
      ENNReal.ofReal (4 * η) := by
  have hh := hS.step
  have hT : 0 < ((j : ℝ) + 1) * h := by positivity
  have hH : 0 < heat ((j + 1) * h) (z - a) := by unfold heat; positivity
  have hH' : 0 < heat ((j + 1) * h) (z' - a') := by unfold heat; positivity
  refine (lintegral_two_arms_le hv hh (armKernel_ne_zero hh hk) (armKernel_ne_zero hh hk')
    (measurable_defect hv (N * s) h m j)).trans ?_
  refine (mul_le_mul' (inv_le_of_half_le hH hk) (mul_le_mul' (inv_le_of_half_le hH' hk')
    (hS.defect a a' z z' hz hz' ha hzz))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp
  ring

end BoseGas2D.Gas.ArmExpansion
