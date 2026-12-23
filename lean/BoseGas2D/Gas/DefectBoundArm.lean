-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Contact
import BoseGas2D.Gas.UnfoldChain

/-!
# Mean values over one free arm

The total weight of an arm, the density of one position, and the mean of a Gaussian of the torus
distance of this position from a given point.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.DefectBound

/-! ### One position -/

/-- The weight of the free legs from `x` to `z` with a function of one inner position. -/
theorem lintegral_leg_mul {h : ℝ} (hh : 0 < h) (z : Plane) {φ : Plane → ℝ≥0∞} (hφ : Measurable φ) :
    ∀ (j : ℕ) (i : Fin j) (x : Plane),
      ∫⁻ Q : Fin j → Plane,
          legKernel (heat h) (Fin.cons x Q : Fin (j + 1) → Plane) (fun _ => z) * φ (Q i) =
        ∫⁻ y, ENNReal.ofReal (heat (((i : ℕ) + 1) * h) (y - x)) *
          ENNReal.ofReal (heat (((j : ℝ) - (i : ℕ)) * h) (z - y)) * φ y
  | 0, i, _ => i.elim0
  | j + 1, i, x => by
    have hm : Measurable fun Q : Fin (j + 1) → Plane =>
        legKernel (heat h) (Fin.cons x Q : Fin (j + 1 + 1) → Plane) (fun _ => z) * φ (Q i) :=
      Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply i))
    rw [volume_pi, Unfold.lintegral_pi_cons _ hm, ← volume_pi]
    have h1 : ∀ (x₁ : Plane) (Q : Fin j → Plane),
        legKernel (heat h) (Fin.cons x (Fin.cons x₁ Q : Fin (j + 1) → Plane) :
          Fin (j + 1 + 1) → Plane) (fun _ => z) =
        ENNReal.ofReal (heat h (x₁ - x)) *
          legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Plane) (fun _ => z) := by
      intro x₁ Q
      rw [Unfold.legKernel_cons (heat h) x (Fin.cons x₁ Q : Fin (j + 1) → Plane)
        (fun _ => z) (fun _ => z) rfl, Fin.cons_zero]
    simp_rw [h1]
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [Fin.cons_zero, Fin.val_zero]
      refine lintegral_congr fun x₁ => ?_
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        Unfold.lintegral_free_leg hh]
      push_cast
      simp
    · simp only [Fin.cons_succ]
      have h2 : ∀ x₁ : Plane, ∫⁻ Q : Fin j → Plane, ENNReal.ofReal (heat h (x₁ - x)) *
            legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Plane) (fun _ => z) * φ (Q i') =
          ∫⁻ y, ENNReal.ofReal (heat h (x₁ - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) := by
        intro x₁
        simp_rw [mul_assoc (ENNReal.ofReal (heat h (x₁ - x)))]
        have hm3 : Measurable fun Q : Fin j → Plane =>
            legKernel (heat h) (Fin.cons x₁ Q : Fin (j + 1) → Plane) (fun _ => z) * φ (Q i') :=
          Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply i'))
        have hm4 : Measurable fun y : Plane =>
            ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y :=
          Measurable.mul (by fun_prop) hφ
        rw [lintegral_const_mul _ hm3, lintegral_leg_mul hh z hφ j i' x₁,
          lintegral_const_mul _ hm4]
      simp_rw [h2]
      have hm2 : Measurable fun p : Plane × Plane => ENNReal.ofReal (heat h (p.1 - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (p.2 - p.1)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - p.2)) * φ p.2) :=
        Measurable.mul (by fun_prop) (Measurable.mul (by fun_prop) (hφ.comp measurable_snd))
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      refine lintegral_congr fun y => ?_
      have h3 : ∀ x₁ : Plane, ENNReal.ofReal (heat h (x₁ - x)) *
            (ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
              ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) =
          ENNReal.ofReal (heat h (x₁ - x)) * ENNReal.ofReal (heat (((i' : ℕ) + 1) * h) (y - x₁)) *
            (ENNReal.ofReal (heat (((j : ℝ) - (i' : ℕ)) * h) (z - y)) * φ y) := fun x₁ => by ring
      simp_rw [h3]
      rw [lintegral_mul_const _ (by fun_prop),
        Unfold.lintegral_heat_mul_heat hh (by positivity), mul_assoc, Fin.val_succ]
      push_cast
      congr 4 <;> ring

theorem armIntegral_one {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Plane) :
    armIntegral h a z (fun _ : Fin (j + 1) → Plane => 1) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) := by
  unfold armIntegral
  simp_rw [mul_one]
  rw [Unfold.lintegral_startLegs a j (by fun_prop), Unfold.lintegral_free_leg hh]

theorem armIntegral_const {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Plane) (c : ℝ≥0∞) :
    armIntegral h a z (fun _ : Fin (j + 1) → Plane => c) =
      ENNReal.ofReal (heat ((j + 1) * h) (z - a)) * c := by
  rw [← armIntegral_one hh]
  unfold armIntegral
  simp_rw [mul_one]
  exact lintegral_mul_const _ (by fun_prop)

theorem armIntegral_apply {h : ℝ} (hh : 0 < h) {j : ℕ} (a z : Plane) {φ : Plane → ℝ≥0∞}
    (hφ : Measurable φ) (i : Fin j) :
    armIntegral h a z (fun w : Fin (j + 1) → Plane => φ (w i.succ)) =
      ∫⁻ y, ENNReal.ofReal (heat (((i : ℕ) + 1) * h) (y - a)) *
        ENNReal.ofReal (heat (((j : ℝ) - (i : ℕ)) * h) (z - y)) * φ y := by
  have hm : Measurable fun w : Fin (j + 1) → Plane =>
      legKernel (heat h) w (fun _ => z) * φ (w i.succ) :=
    Measurable.mul (by fun_prop) (hφ.comp (measurable_pi_apply _))
  unfold armIntegral
  rw [Unfold.lintegral_startLegs a j hm]
  simp_rw [Fin.cons_succ]
  exact lintegral_leg_mul hh z hφ j i a

/-! ### Linearity -/

theorem armIntegral_mono {h : ℝ} {j : ℕ} {a z : Plane} {f g : (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hfg : ∀ᵐ w ∂startLegs a j, f w ≤ g w) : armIntegral h a z f ≤ armIntegral h a z g :=
  lintegral_mono_ae (hfg.mono fun _ hw => mul_le_mul_right hw _)

theorem armIntegral_add {h : ℝ} {j : ℕ} (a z : Plane) (f : (Fin (j + 1) → Plane) → ℝ≥0∞)
    {g : (Fin (j + 1) → Plane) → ℝ≥0∞} (hg : Measurable g) :
    armIntegral h a z (fun w => f w + g w) = armIntegral h a z f + armIntegral h a z g := by
  unfold armIntegral
  simp_rw [mul_add]
  exact lintegral_add_right _ (Measurable.mul (by fun_prop) hg)

theorem armIntegral_const_mul {h : ℝ} {j : ℕ} (a z : Plane) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (f : (Fin (j + 1) → Plane) → ℝ≥0∞) :
    armIntegral h a z (fun w => c * f w) = c * armIntegral h a z f := by
  unfold armIntegral
  simp_rw [mul_left_comm _ c]
  exact lintegral_const_mul' _ _ hc

theorem armIntegral_sum {h : ℝ} {j : ℕ} (a z : Plane) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    armIntegral h a z (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, armIntegral h a z (f i) := by
  unfold armIntegral
  simp_rw [Finset.mul_sum]
  exact lintegral_finsetSum _ fun i _ => Measurable.mul (by fun_prop) (hf i)

/-- Almost all arms start at their starting point. -/
theorem ae_startLegs (a : Plane) (j : ℕ) : ∀ᵐ w ∂startLegs a j, w 0 = a := by
  have h1 : ∀ᵐ x ∂(if (0 : Fin (j + 1)) = 0 then Measure.dirac a else volume : Measure Plane),
      x = a := by
    rw [if_pos rfl, ae_dirac_eq]
    exact Filter.eventually_pure.2 rfl
  unfold startLegs
  exact (Measure.tendsto_eval_ae_ae (μ := fun k : Fin (j + 1) =>
    (if k = 0 then Measure.dirac a else volume : Measure Plane)) (i := 0)).eventually h1

/-- The order of the integrations over two arms. -/
theorem armIntegral_comm {h : ℝ} {j : ℕ} (a a' z z' : Plane)
    {f : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    armIntegral h a z (fun w => armIntegral h a' z' (f w)) =
      armIntegral h a' z' (fun w' => armIntegral h a z fun w => f w w') := by
  have hK : ∀ b y : Plane, Measurable fun w : Fin (j + 1) → Plane =>
      legKernel (heat h) w fun _ => y := fun b y => by fun_prop
  unfold armIntegral
  have h1 : ∀ w : Fin (j + 1) → Plane, legKernel (heat h) w (fun _ => z) *
      ∫⁻ w', legKernel (heat h) w' (fun _ => z') * f w w' ∂startLegs a' j =
      ∫⁻ w', legKernel (heat h) w (fun _ => z) *
        (legKernel (heat h) w' (fun _ => z') * f w w') ∂startLegs a' j := fun w =>
    (lintegral_const_mul _ ((hK a z').mul (hf.comp (measurable_const.prodMk measurable_id)))).symm
  have h2 : ∀ w' : Fin (j + 1) → Plane, legKernel (heat h) w' (fun _ => z') *
      ∫⁻ w, legKernel (heat h) w (fun _ => z) * f w w' ∂startLegs a j =
      ∫⁻ w, legKernel (heat h) w' (fun _ => z') *
        (legKernel (heat h) w (fun _ => z) * f w w') ∂startLegs a j := fun w' =>
    (lintegral_const_mul _ ((hK a z).mul (hf.comp (measurable_id.prodMk measurable_const)))).symm
  simp_rw [h1, h2]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun w' => lintegral_congr fun w => ?_
    ring
  · exact (((hK a z).comp measurable_fst).mul (((hK a z').comp measurable_snd).mul hf)).aemeasurable

/-! ### Gaussians of the distance on the torus -/

theorem torusNorm_add_le (L : ℝ) (x y : Plane) : torusNorm L (x + y) ≤ torusNorm L x + ‖y‖ := by
  have h1 : torusNorm L (x + y) - ‖y‖ ≤ torusNorm L x := by
    refine le_ciInf fun u => ?_
    have h2 : torusNorm L (x + y) ≤ ‖x + y + period L u‖ :=
      ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u
    have h3 : ‖x + y + period L u‖ ≤ ‖x + period L u‖ + ‖y‖ := by
      rw [add_right_comm]; exact norm_add_le _ _
    linarith
  linarith

/-- The Gaussian factor is split between the distance from the obstacle and the kernel. -/
theorem heat_mul_exp_le {v τ C D : ℝ} (hv : 0 < v) (hvτ : v ≤ τ) (hC : 0 < C) (hCD : C ≤ D)
    (hD : 8 ≤ D) (L : ℝ) (y m l : Plane) :
    heat v (y - m) * Real.exp (-torusNorm L (y - l) ^ 2 / (C * τ)) ≤
      2 * Real.exp (-torusNorm L (m - l) ^ 2 / (2 * D * τ)) * heat (2 * v) (y - m) := by
  have hτ : 0 < τ := hv.trans_le hvτ
  have hD0 : 0 < D := by linarith
  set A := torusNorm L (y - l) with hA
  set T := torusNorm L (m - l) with hT
  set N := ‖y - m‖ with hN
  have hA0 : 0 ≤ A := Unfold.torusNorm_nonneg L _
  have hT0 : 0 ≤ T := Unfold.torusNorm_nonneg L _
  have hN0 : 0 ≤ N := norm_nonneg _
  have h1 : T ≤ A + N := by
    have h2 := torusNorm_add_le L (y - l) (m - y)
    rw [norm_sub_rev, show y - l + (m - y) = m - l by abel] at h2
    exact h2
  have h2 : T ^ 2 ≤ 2 * A ^ 2 + 2 * N ^ 2 := by nlinarith [sq_nonneg (A - N)]
  have h3 : T ^ 2 / (2 * D * τ) ≤ A ^ 2 / (C * τ) + N ^ 2 / (8 * v) := by
    have h4 : A ^ 2 / (D * τ) ≤ A ^ 2 / (C * τ) := by gcongr
    have h5 : N ^ 2 / (D * τ) ≤ N ^ 2 / (8 * v) := by gcongr
    have h6 : T ^ 2 / (2 * D * τ) ≤ (2 * A ^ 2 + 2 * N ^ 2) / (2 * D * τ) := by gcongr
    have h7 : (2 * A ^ 2 + 2 * N ^ 2) / (2 * D * τ) = A ^ 2 / (D * τ) + N ^ 2 / (D * τ) := by
      field_simp
    linarith
  have h8 : Real.exp (-N ^ 2 / (4 * v)) * Real.exp (-A ^ 2 / (C * τ)) ≤
      Real.exp (-T ^ 2 / (2 * D * τ)) * Real.exp (-N ^ 2 / (4 * (2 * v))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h9 : N ^ 2 / (4 * v) = N ^ 2 / (8 * v) + N ^ 2 / (8 * v) := by field_simp; ring
    have h10 : N ^ 2 / (4 * (2 * v)) = N ^ 2 / (8 * v) := by ring_nf
    rw [neg_div, neg_div, neg_div, neg_div, h9, h10]
    linarith
  unfold heat
  have hpi := Real.pi_pos
  have h11 : (4 * Real.pi * (2 * v))⁻¹ = (4 * Real.pi * v)⁻¹ / 2 := by field_simp
  rw [h11]
  calc (4 * Real.pi * v)⁻¹ * Real.exp (-N ^ 2 / (4 * v)) * Real.exp (-A ^ 2 / (C * τ))
      = (4 * Real.pi * v)⁻¹ * (Real.exp (-N ^ 2 / (4 * v)) * Real.exp (-A ^ 2 / (C * τ))) := by ring
    _ ≤ (4 * Real.pi * v)⁻¹ *
        (Real.exp (-T ^ 2 / (2 * D * τ)) * Real.exp (-N ^ 2 / (4 * (2 * v)))) := by gcongr
    _ = _ := by ring

/-- The mean over a position with a Gaussian density of the bridge. -/
theorem lintegral_bridge_exp_le {s t τ C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hτ : s * t / (s + t) ≤ τ) (hC : 0 < C) (hCD : C ≤ D) (hD : 8 ≤ D) (L : ℝ) (a z l : Plane) :
    ∫⁻ y, ENNReal.ofReal (heat s (y - a)) * ENNReal.ofReal (heat t (z - y)) *
        ENNReal.ofReal (Real.exp (-torusNorm L (y - l) ^ 2 / (C * τ))) ≤
      ENNReal.ofReal (heat (s + t) (z - a)) * ENNReal.ofReal (2 *
        Real.exp (-torusNorm L ((s + t)⁻¹ • (t • a + s • z) - l) ^ 2 / (2 * D * τ))) := by
  have hv : 0 < s * t / (s + t) := by positivity
  set m : Plane := (s + t)⁻¹ • (t • a + s • z) with hm
  have h1 : ∀ y : Plane, ENNReal.ofReal (heat s (y - a)) * ENNReal.ofReal (heat t (z - y)) *
        ENNReal.ofReal (Real.exp (-torusNorm L (y - l) ^ 2 / (C * τ))) ≤
      ENNReal.ofReal (heat (s + t) (z - a)) * ENNReal.ofReal (2 *
        Real.exp (-torusNorm L (m - l) ^ 2 / (2 * D * τ))) *
          ENNReal.ofReal (heat (2 * (s * t / (s + t))) (y - m)) := by
    intro y
    have h0 : 0 ≤ heat (s + t) (z - a) := Unfold.heat_nonneg (by positivity) _
    rw [← ENNReal.ofReal_mul (Unfold.heat_nonneg hs _), Unfold.heat_mul_heat hs ht,
      ← ENNReal.ofReal_mul (mul_nonneg h0 (Unfold.heat_nonneg hv _)), ← ENNReal.ofReal_mul h0,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (heat_mul_exp_le hv hτ hC hCD hD L y m l) h0
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul _ (by fun_prop),
    lintegral_sub_right_eq_self (fun y => ENNReal.ofReal (heat (2 * (s * t / (s + t))) y)) m,
    Unfold.lintegral_heat (by positivity), mul_one]

end BoseGas2D.Gas.DefectBound
