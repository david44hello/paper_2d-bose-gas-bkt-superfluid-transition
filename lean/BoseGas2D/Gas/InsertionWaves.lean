-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionPeriodic

/-!
# Insertion: plane waves on the torus

A finite orthogonal family of real plane waves with bounded momenta.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-- The phase `2π (a z₀ + b z₁) / L`. -/
def phase (L : ℝ) (a : Fin 2 → ℤ) (z : Plane) : ℝ :=
  2 * Real.pi / L * (a 0 * z 0 + a 1 * z 1)

@[fun_prop]
theorem measurable_phase (L : ℝ) (a : Fin 2 → ℤ) : Measurable (phase L a) := by
  unfold phase; fun_prop

theorem phase_period {L : ℝ} (hL : 0 < L) (a : Fin 2 → ℤ) (z : Plane) (u : Fin 2 → ℤ) :
    phase L a (z + period L u) = phase L a z + ((a 0 * u 0 + a 1 * u 1 : ℤ) : ℝ) * (2 * Real.pi) := by
  simp only [phase, PiLp.add_apply, Unfold.period_apply]
  push_cast
  field_simp
  ring

theorem phase_sub (L : ℝ) (a : Fin 2 → ℤ) (z w : Plane) :
    phase L a (z - w) = phase L a z - phase L a w := by
  simp only [phase, PiLp.sub_apply]; ring

theorem phase_add_left (L : ℝ) (a a' : Fin 2 → ℤ) (z : Plane) :
    phase L (a + a') z = phase L a z + phase L a' z := by
  simp only [phase, Pi.add_apply]; push_cast; ring

theorem phase_sub_left (L : ℝ) (a a' : Fin 2 → ℤ) (z : Plane) :
    phase L (a - a') z = phase L a z - phase L a' z := by
  simp only [phase, Pi.sub_apply]; push_cast; ring

/-- A shift by half a wave length. -/
theorem exists_phase_eq_pi {L : ℝ} (hL : 0 < L) {a : Fin 2 → ℤ} (ha : a ≠ 0) :
    ∃ w, phase L a w = Real.pi := by
  have h : ∃ i, a i ≠ 0 := by
    by_contra hne
    push Not at hne
    exact ha (funext hne)
  obtain ⟨i, hi⟩ := h
  have hi' : (a i : ℝ) ≠ 0 := by exact_mod_cast hi
  refine ⟨EuclideanSpace.single i (L / (2 * a i)), ?_⟩
  fin_cases i <;> simp [phase] at hi' ⊢ <;> field_simp

theorem integral_cos_phase {L : ℝ} (hL : 0 < L) {a : Fin 2 → ℤ} (ha : a ≠ 0) :
    ∫ z in cell L, Real.cos (phase L a z) = 0 := by
  obtain ⟨w, hw⟩ := exists_phase_eq_pi hL ha
  have h := integral_cell_shift hL (f := fun z => Real.cos (phase L a z)) (by fun_prop) (M := 1)
    (fun z => Real.abs_cos_le_one _)
    (fun z u => by rw [phase_period hL, Real.cos_add_int_mul_two_pi]) w
  simp_rw [phase_sub, hw, Real.cos_sub_pi, integral_neg] at h
  linarith

theorem integral_sin_phase {L : ℝ} (hL : 0 < L) (a : Fin 2 → ℤ) :
    ∫ z in cell L, Real.sin (phase L a z) = 0 := by
  by_cases ha : a = 0
  · simp [ha, phase]
  obtain ⟨w, hw⟩ := exists_phase_eq_pi hL ha
  have h := integral_cell_shift hL (f := fun z => Real.sin (phase L a z)) (by fun_prop) (M := 1)
    (fun z => Real.abs_sin_le_one _)
    (fun z u => by rw [phase_period hL, Real.sin_add_int_mul_two_pi]) w
  simp_rw [phase_sub, hw, Real.sin_sub_pi, integral_neg] at h
  linarith

/-- Cosine or sine of the phase. -/
def trig (L : ℝ) (s : Bool) (a : Fin 2 → ℤ) (z : Plane) : ℝ :=
  bif s then Real.sin (phase L a z) else Real.cos (phase L a z)

@[fun_prop]
theorem measurable_trig (L : ℝ) (s : Bool) (a : Fin 2 → ℤ) : Measurable (trig L s a) := by
  cases s
  · exact Real.measurable_cos.comp (measurable_phase L a)
  · exact Real.measurable_sin.comp (measurable_phase L a)

theorem abs_trig_le (L : ℝ) (s : Bool) (a : Fin 2 → ℤ) (z : Plane) : |trig L s a z| ≤ 1 := by
  cases s
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem integrableOn_trig {L : ℝ} (hL : 0 < L) (s : Bool) (a : Fin 2 → ℤ) :
    IntegrableOn (trig L s a) (cell L) :=
  integrableOn_cell hL (measurable_trig L s a) (abs_trig_le L s a)

theorem integral_trig {L : ℝ} (hL : 0 < L) (s : Bool) {a : Fin 2 → ℤ} (ha : a ≠ 0) :
    ∫ z in cell L, trig L s a z = 0 := by
  cases s
  · exact integral_cos_phase hL ha
  · exact integral_sin_phase hL a

/-- Orthogonality of the plane waves. -/
theorem integral_trig_mul {L : ℝ} (hL : 0 < L) (s s' : Bool) {a a' : Fin 2 → ℤ}
    (h : a + a' ≠ 0) : ∫ z in cell L, trig L s a z * trig L s' a' z =
      if s = s' ∧ a = a' then L ^ 2 / 2 else 0 := by
  have hc0 : ∀ z, trig L false 0 z = 1 := fun z => by simp [trig, phase]
  have hV : ∫ z in cell L, trig L false 0 z = L ^ 2 := by
    simp_rw [hc0]
    rw [setIntegral_const, volume_real_cell hL, smul_eq_mul, mul_one]
  have hsub : ∀ t : Bool, a ≠ a' → ∫ z in cell L, trig L t (a - a') z = 0 := fun t hne =>
    integral_trig hL t (sub_ne_zero.2 hne)
  have hi := integrableOn_trig hL
  cases s <;> cases s'
  · have h1 : ∀ z, trig L false a z * trig L false a' z =
        2⁻¹ * (trig L false (a - a') z + trig L false (a + a') z) := fun z => by
      simp only [trig, Bool.cond_false, phase_add_left, phase_sub_left, Real.cos_add, Real.cos_sub]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_add (hi _ _) (hi _ _), integral_trig hL _ h]
    by_cases ha : a = a'
    · rw [ha, sub_self, hV]; simp; ring
    · rw [hsub _ ha]; simp [ha]
  · have h1 : ∀ z, trig L false a z * trig L true a' z =
        2⁻¹ * (trig L true (a + a') z - trig L true (a - a') z) := fun z => by
      simp only [trig, Bool.cond_false, Bool.cond_true, phase_add_left, phase_sub_left, Real.sin_add,
        Real.sin_sub]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_sub (hi _ _) (hi _ _), integral_trig hL _ h]
    simp only [trig, Bool.cond_true, integral_sin_phase hL]
    simp
  · have h1 : ∀ z, trig L true a z * trig L false a' z =
        2⁻¹ * (trig L true (a + a') z + trig L true (a - a') z) := fun z => by
      simp only [trig, Bool.cond_false, Bool.cond_true, phase_add_left, phase_sub_left, Real.sin_add,
        Real.sin_sub]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_add (hi _ _) (hi _ _), integral_trig hL _ h]
    simp only [trig, Bool.cond_true, integral_sin_phase hL]
    simp
  · have h1 : ∀ z, trig L true a z * trig L true a' z =
        2⁻¹ * (trig L false (a - a') z - trig L false (a + a') z) := fun z => by
      simp only [trig, Bool.cond_false, Bool.cond_true, phase_add_left, phase_sub_left, Real.cos_add,
        Real.cos_sub]; ring
    simp_rw [h1]
    rw [integral_const_mul, integral_sub (hi _ _) (hi _ _), integral_trig hL _ h]
    by_cases ha : a = a'
    · rw [ha, sub_self, hV]; simp; ring
    · rw [hsub _ ha]; simp [ha]

/-! ### Derivatives -/

/-- The phase as a linear map. -/
def phaseL (L : ℝ) (a : Fin 2 → ℤ) : Plane →L[ℝ] ℝ :=
  (2 * Real.pi / L) • ((a 0 : ℝ) • EuclideanSpace.proj 0 + (a 1 : ℝ) • EuclideanSpace.proj 1)

theorem phaseL_apply (L : ℝ) (a : Fin 2 → ℤ) (z : Plane) : phaseL L a z = phase L a z := by
  simp [phaseL, phase]
  ring

theorem hasFDerivAt_phase (L : ℝ) (a : Fin 2 → ℤ) (z : Plane) :
    HasFDerivAt (phase L a) (phaseL L a) z := by
  have h := (phaseL L a).hasFDerivAt (x := z)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (phaseL_apply L a x).symm)

theorem hasFDerivAt_trig (L : ℝ) (s : Bool) (a : Fin 2 → ℤ) (z : Plane) :
    HasFDerivAt (trig L s a)
      ((bif s then Real.cos (phase L a z) else -Real.sin (phase L a z)) • phaseL L a) z := by
  cases s
  · exact (hasFDerivAt_phase L a z).cos
  · exact (hasFDerivAt_phase L a z).sin

theorem trig_lipschitz (L : ℝ) (s : Bool) (a : Fin 2 → ℤ) : ∃ C, LipschitzWith C (trig L s a) := by
  have h : LipschitzWith ‖phaseL L a‖₊ (phase L a) := by
    have h1 := (phaseL L a).lipschitzWith
    have h2 : (phaseL L a : Plane → ℝ) = phase L a := funext (phaseL_apply L a)
    rwa [h2] at h1
  cases s
  · exact ⟨_, Real.lipschitzWith_cos.comp h⟩
  · exact ⟨_, Real.lipschitzWith_sin.comp h⟩

theorem trig_period {L : ℝ} (hL : 0 < L) (s : Bool) (a : Fin 2 → ℤ) (z : Plane) (u : Fin 2 → ℤ) :
    trig L s a (z + period L u) = trig L s a z := by
  cases s <;> simp only [trig, Bool.cond_true, Bool.cond_false, phase_period hL, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

/-! ### The family -/

/-- A momentum with positive components, and a choice of cosine or sine. -/
abbrev WaveIndex (M : ℕ) : Type := Bool × Fin M × Fin M

/-- The momentum. -/
def mom {M : ℕ} (p : Fin M × Fin M) : Fin 2 → ℤ := ![(p.1 : ℤ) + 1, (p.2 : ℤ) + 1]

theorem mom_injective {M : ℕ} : Function.Injective (mom (M := M)) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [mom, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem mom_add_ne_zero {M : ℕ} (p q : Fin M × Fin M) : mom p + mom q ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [mom, Matrix.cons_val_zero, Pi.add_apply, Pi.zero_apply] at h0
  omega

/-- The normalized waves. -/
def wave (L : ℝ) {M : ℕ} (j : WaveIndex M) (z : Plane) : ℝ := √2 * trig L j.1 (mom j.2) z

/-- The derivative of a wave. -/
def waveD (L : ℝ) {M : ℕ} (j : WaveIndex M) (z v : Plane) : ℝ :=
  √2 * ((bif j.1 then Real.cos (phase L (mom j.2) z) else -Real.sin (phase L (mom j.2) z)) *
    phase L (mom j.2) v)

section Wave

variable {L : ℝ} {M : ℕ}

theorem card_waveIndex : (Fintype.card (WaveIndex M) : ℝ) = 2 * (M : ℝ) ^ 2 := by
  simp [WaveIndex]; ring

theorem differentiableAt_wave (j : WaveIndex M) (z : Plane) : DifferentiableAt ℝ (wave L j) z :=
  (hasFDerivAt_trig L j.1 (mom j.2) z).differentiableAt.const_mul _

theorem fderiv_wave (j : WaveIndex M) (z v : Plane) :
    fderiv ℝ (wave L j) z v = waveD L j z v := by
  have h := (hasFDerivAt_trig L j.1 (mom j.2) z).const_mul √2
  have h' : fderiv ℝ (wave L j) z = _ := h.fderiv
  rw [h', waveD]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, phaseL_apply]

theorem sum_wave_sq (z : Plane) :
    ∑ j : WaveIndex M, wave L j z ^ 2 = Fintype.card (WaveIndex M) := by
  rw [card_waveIndex, Fintype.sum_prod_type_right]
  have h : ∀ p : Fin M × Fin M, ∑ s : Bool, wave L (s, p) z ^ 2 = 2 := fun p => by
    simp only [wave, trig, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_pow,
      Real.sq_sqrt zero_le_two]
    linear_combination 2 * Real.sin_sq_add_cos_sq (phase L (mom p) z)
  simp_rw [h]
  simp
  ring

theorem sum_wave_mul_waveD (z v : Plane) :
    ∑ j : WaveIndex M, wave L j z * waveD L j z v = 0 := by
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun p _ => ?_
  simp only [wave, waveD, trig, Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
  ring

theorem sum_waveD_sq_le {κ : ℝ} (hκ : (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ κ)
    (z : Plane) : ∑ k : Fin 2, ∑ j : WaveIndex M, waveD L j z (EuclideanSpace.single k 1) ^ 2 ≤
      Fintype.card (WaveIndex M) * κ := by
  rw [Finset.sum_comm, Fintype.sum_prod_type_right]
  have h : ∀ p : Fin M × Fin M, ∑ s : Bool, ∑ k : Fin 2,
      waveD L (s, p) z (EuclideanSpace.single k 1) ^ 2 ≤ 2 * κ := fun p => by
    have h1 : ∑ s : Bool, ∑ k : Fin 2, waveD L (s, p) z (EuclideanSpace.single k 1) ^ 2 =
        2 * ((2 * Real.pi / L) ^ 2 * (((p.1 : ℝ) + 1) ^ 2 + ((p.2 : ℝ) + 1) ^ 2)) := by
      have hk0 : phase L (mom p) (EuclideanSpace.single 0 1) = 2 * Real.pi / L * ((p.1 : ℝ) + 1) := by
        simp [phase, mom]
      have hk1 : phase L (mom p) (EuclideanSpace.single 1 1) = 2 * Real.pi / L * ((p.2 : ℝ) + 1) := by
        simp [phase, mom]
      simp only [waveD, Fintype.sum_bool, Fin.sum_univ_two, Bool.cond_true, Bool.cond_false, mul_pow,
        Real.sq_sqrt zero_le_two, hk0, hk1]
      linear_combination 2 * ((2 * Real.pi / L) ^ 2 *
        (((p.1 : ℝ) + 1) ^ 2 + ((p.2 : ℝ) + 1) ^ 2)) *
          Real.sin_sq_add_cos_sq (phase L (mom p) z)
    rw [h1]
    have hp1 : ((p.1 : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast p.1.2) 2
    have hp2 : ((p.2 : ℝ) + 1) ^ 2 ≤ (M : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast p.2.2) 2
    have := mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (sq_nonneg (2 * Real.pi / L))
    linarith
  refine (Finset.sum_le_sum fun p _ => h p).trans (le_of_eq ?_)
  rw [card_waveIndex]
  simp
  ring

theorem wave_period (hL : 0 < L) (j : WaveIndex M) (z : Plane) (u : Fin 2 → ℤ) :
    wave L j (z + period L u) = wave L j z := by
  rw [wave, trig_period hL, wave]

theorem abs_wave_le (j : WaveIndex M) (z : Plane) : |wave L j z| ≤ √2 := by
  rw [wave, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_trig_le _ _ _ _)

theorem wave_lipschitz (j : WaveIndex M) : ∃ C, LipschitzWith C (wave L j) := by
  obtain ⟨C, hC⟩ := trig_lipschitz L j.1 (mom j.2)
  refine ⟨‖√2‖₊ * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, wave, wave, ← mul_sub, abs_mul, NNReal.coe_mul, mul_assoc, coe_nnnorm,
    Real.norm_eq_abs, ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (abs_nonneg _)

@[fun_prop]
theorem measurable_wave (j : WaveIndex M) : Measurable (wave L j) :=
  (measurable_trig L _ _).const_mul _

theorem integral_wave_mul (hL : 0 < L) (j j' : WaveIndex M) :
    ∫ z in cell L, wave L j z * wave L j' z = if j = j' then L ^ 2 else 0 := by
  have h : ∀ z, wave L j z * wave L j' z =
      2 * (trig L j.1 (mom j.2) z * trig L j'.1 (mom j'.2) z) := fun z => by
    rw [wave, wave, mul_mul_mul_comm, Real.mul_self_sqrt zero_le_two]
  simp_rw [h]
  rw [integral_const_mul, integral_trig_mul hL _ _ (mom_add_ne_zero _ _)]
  have h1 : (j.1 = j'.1 ∧ mom j.2 = mom j'.2) ↔ j = j' := by
    rw [mom_injective.eq_iff, ← Prod.ext_iff]
  simp only [h1]
  split_ifs <;> ring

/-- The square integral of a sum of waves. -/
theorem integral_sum_wave_sq (hL : 0 < L) (c : WaveIndex M → ℝ) :
    ∫ z in cell L, (∑ j, c j * wave L j z) ^ 2 = L ^ 2 * ∑ j, c j ^ 2 := by
  have h : ∀ z, (∑ j, c j * wave L j z) ^ 2 =
      ∑ j, ∑ j', c j * c j' * (wave L j z * wave L j' z) := fun z => by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
  have hi : ∀ j j' : WaveIndex M,
      IntegrableOn (fun z => c j * c j' * (wave L j z * wave L j' z)) (cell L) := fun j j' => by
    refine (integrableOn_cell hL (by fun_prop) (M := √2 * √2) fun z => ?_).const_mul _
    rw [abs_mul]
    exact mul_le_mul (abs_wave_le _ _) (abs_wave_le _ _) (abs_nonneg _) (Real.sqrt_nonneg _)
  simp_rw [h]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hi j j', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun j' _ => hi j j']
  simp_rw [integral_const_mul, integral_wave_mul hL]
  simp
  ring

end Wave

end BoseGas2D.Gas.Insertion
