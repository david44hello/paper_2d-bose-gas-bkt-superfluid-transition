-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltPriceCutoff
public import BoseGas2D.Gas.TiltPriceDistance
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# The tilt

The tilt is a cutoff of the logarithm of the smooth distance to the center of a box. Its gradient at the
distance `d` is at most of the order `1 / (1 + d)`, and it vanishes from the distance `D` on.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.TiltPrice

/-- The logarithm of the smooth distance to the box `c`. -/
def logDist (L : ℝ) {k : ℕ} (c : Fin 2 → ZMod k) (x : Plane) : ℝ := 1 / 2 * Real.log (1 + wave L c x)

/-- The height where the tilt to a box at the distance `D` vanishes. -/
def level (D : ℕ) : ℝ := Real.log (1 + D) - 2

/-- The tilt with the strength `lam` around the box `c` that vanishes from the distance `D` on. -/
def tilt (L lam : ℝ) (D : ℕ) {k : ℕ} (c : Fin 2 → ZMod k) (x : Plane) : ℝ :=
  lam * cutoff (level D) (logDist L c x)

variable {L lam : ℝ} {D k : ℕ}

theorem one_add_wave_pos (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) : 0 < 1 + wave L c x := by
  linarith [wave_nonneg L c x]

theorem contDiff_logDist (L : ℝ) (c : Fin 2 → ZMod k) : ContDiff ℝ 3 (logDist L c) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_wave L c)).log
    fun x => (one_add_wave_pos L c x).ne')

theorem contDiff_tilt (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) : ContDiff ℝ 3 (tilt L lam D c) :=
  contDiff_const.mul ((contDiff_cutoff _).comp (contDiff_logDist L c))

theorem tilt_periodic [NeZero k] (hL : 0 < L) (lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) (x : Plane)
    (u : Fin 2 → ℤ) : tilt L lam D c (x + period L u) = tilt L lam D c x := by
  simp only [tilt, logDist, wave_periodic hL]

/-- The logarithm of the smooth distance on the box itself. -/
theorem logDist_le_one [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) {x : Plane} (hx : boxOf L k x = c) :
    logDist L c x ≤ 1 := by
  have h := wave_le_sep L c x
  rw [hx, sep_self] at h
  norm_num at h
  have h1 := Real.log_le_sub_one_of_pos (one_add_wave_pos L c x)
  unfold logDist
  linarith

/-- The logarithm of the smooth distance from below. -/
theorem le_logDist [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    Real.log (1 + sep (boxOf L k x) c) - 2 ≤ logDist L c x := by
  have h1 : (0 : ℝ) < 1 + sep (boxOf L k x) c := by positivity
  have h2 := Real.log_le_log (by positivity) (sep_le_wave L c x)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h2
  have h3 : Real.log 40 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc (40 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]
  unfold logDist
  push_cast at h2
  linarith

theorem level_le_logDist [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) {x : Plane}
    (h : D ≤ sep (boxOf L k x) c) : level D ≤ logDist L c x := by
  refine le_trans ?_ (le_logDist L c x)
  unfold level
  gcongr

theorem tilt_of_mem [NeZero k] (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) {x : Plane}
    (hx : boxOf L k x = c) : tilt L lam D c x = lam * cutoff (level D) 1 := by
  rw [tilt, cutoff_of_le_one (logDist_le_one L c hx)]

theorem tilt_of_far [NeZero k] (L lam : ℝ) (c : Fin 2 → ZMod k) {x : Plane}
    (h : D ≤ sep (boxOf L k x) c) : tilt L lam D c x = 0 := by
  rw [tilt, cutoff_of_ge (level_le_logDist L c h), mul_zero]

theorem hasFDerivAt_tilt [NeZero k] (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) (x : Plane) :
    HasFDerivAt (tilt L lam D c)
      ((lam * (-slope (level D) (logDist L c x) * (1 / 2 * (1 + wave L c x)⁻¹))) •
        ∑ l, waveSlope L c x l • (EuclideanSpace.proj l : Plane →L[ℝ] ℝ)) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 * Real.log (1 + s)) (1 / 2 * (1 + wave L c x)⁻¹)
      (wave L c x) := by
    have h2 := ((hasDerivAt_id (wave L c x)).const_add 1).log (one_add_wave_pos L c x).ne'
    refine (h2.const_mul (1 / 2)).congr_deriv ?_
    simp
  have h3 : HasDerivAt (fun s : ℝ => lam * cutoff (level D) (1 / 2 * Real.log (1 + s)))
      (lam * (-slope (level D) (logDist L c x) * (1 / 2 * (1 + wave L c x)⁻¹))) (wave L c x) :=
    (HasDerivAt.comp (wave L c x) (h₂ := cutoff (level D))
      (hasDerivAt_cutoff (level D) (logDist L c x)) h1).const_mul lam
  exact HasDerivAt.comp_hasFDerivAt (f := wave L c) x h3 (hasFDerivAt_wave L c x)

/-- **The gradient of the tilt.** -/
theorem norm_fderiv_tilt_sq [NeZero k] (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) (x : Plane) :
    ‖fderiv ℝ (tilt L lam D c) x‖ ^ 2 ≤
      40 * lam ^ 2 * (k / L) ^ 2 / (1 + sep (boxOf L k x) c : ℝ) ^ 2 := by
  have hw := one_add_wave_pos L c x
  have hw0 := wave_nonneg L c x
  have h1 := norm_fderiv_wave_sq L c x
  have h2 := sep_le_wave L c x
  have hs0 := slope_nonneg (level D) (logDist L c x)
  have hs1 := slope_le_one (level D) (logDist L c x)
  have hs : slope (level D) (logDist L c x) ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
  have hq : (0 : ℝ) < (1 + sep (boxOf L k x) c : ℝ) ^ 2 := by positivity
  rw [(hasFDerivAt_tilt L lam D c x).fderiv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc _ ≤ (lam * (-slope (level D) (logDist L c x) * (1 / 2 * (1 + wave L c x)⁻¹))) ^ 2 *
        (4 * (k / L) ^ 2 * wave L c x) := by gcongr
    _ = slope (level D) (logDist L c x) ^ 2 * (wave L c x / (1 + wave L c x)) *
        (lam ^ 2 * (k / L) ^ 2 * (1 + wave L c x)⁻¹) := by
      field_simp
      ring
    _ ≤ 1 * 1 * (lam ^ 2 * (k / L) ^ 2 * (1 + wave L c x)⁻¹) := by
      have h3 : wave L c x / (1 + wave L c x) ≤ 1 := by
        rw [div_le_one hw]
        linarith
      gcongr
    _ ≤ 1 * 1 * (lam ^ 2 * (k / L) ^ 2 * ((1 + sep (boxOf L k x) c : ℝ) ^ 2 / 40)⁻¹) := by
      gcongr
    _ = _ := by
      field_simp

theorem fderiv_tilt_of_far [NeZero k] (L lam : ℝ) (c : Fin 2 → ZMod k) {x : Plane}
    (h : D ≤ sep (boxOf L k x) c) : fderiv ℝ (tilt L lam D c) x = 0 := by
  rw [(hasFDerivAt_tilt L lam D c x).fderiv, slope_of_ge (level_le_logDist L c h)]
  simp

/-! ### Layers -/

/-- The inverse square as a sum over the layers up to twice the distance. -/
theorem inv_sq_le_sum {d D : ℕ} (h : d ≤ D) :
    1 / (1 + d : ℝ) ^ 2 ≤ ∑ r : Fin (2 * D + 1), if d ≤ (r : ℕ) then 8 / (1 + (r : ℕ) : ℝ) ^ 3 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => if d ≤ r then 8 / (1 + r : ℝ) ^ 3 else 0),
    ← Finset.sum_filter]
  have hsub : Finset.Icc d (2 * d) ⊆ (Finset.range (2 * D + 1)).filter fun r => d ≤ r := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity)
  have h1 : ∀ r ∈ Finset.Icc d (2 * d), 1 / (1 + d : ℝ) ^ 3 ≤ 8 / (1 + r : ℝ) ^ 3 := by
    intro r hr
    have h2 : (r : ℝ) ≤ 2 * d := by exact_mod_cast (Finset.mem_Icc.1 hr).2
    calc _ = 8 / (2 * (1 + d : ℝ)) ^ 3 := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show 2 * d + 1 - d = d + 1 by omega]
  refine le_of_eq ?_
  push_cast
  field_simp
  ring

/-- The field of the tilt as a sum over the layers. -/
theorem field_le_layers [NeZero k] (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) (x : Plane) :
    ‖fderiv ℝ (tilt L lam D c) x‖ ^ 2 ≤ ∑ r : Fin (2 * D + 1),
      320 * lam ^ 2 * (k / L) ^ 2 / (1 + (r : ℕ) : ℝ) ^ 3 *
        if boxOf L k x ∈ boxNear (r : ℕ) {c} then 1 else 0 := by
  rcases le_total D (sep (boxOf L k x) c) with h | h
  · rw [fderiv_tilt_of_far L lam c h, norm_zero]
    refine le_trans (by norm_num) (Finset.sum_nonneg fun r _ => ?_)
    split_ifs <;> positivity
  · refine (norm_fderiv_tilt_sq L lam D c x).trans ?_
    calc _ = 40 * lam ^ 2 * (k / L) ^ 2 * (1 / (1 + sep (boxOf L k x) c : ℝ) ^ 2) := by ring
      _ ≤ 40 * lam ^ 2 * (k / L) ^ 2 * _ :=
        mul_le_mul_of_nonneg_left (inv_sq_le_sum h) (by positivity)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [mem_boxNear_iff]
        split_ifs <;> ring

/-- The field of the tilt for several particles. -/
theorem field_sum_le [NeZero k] (L lam : ℝ) (D : ℕ) (c : Fin 2 → ZMod k) {n : ℕ}
    (X : Fin n → Plane) : ∑ i, ‖fderiv ℝ (tilt L lam D c) (X i)‖ ^ 2 ≤ ∑ r : Fin (2 * D + 1),
      320 * lam ^ 2 * (k / L) ^ 2 / (1 + (r : ℕ) : ℝ) ^ 3 * boxCount L k (boxNear (r : ℕ) {c}) X := by
  refine (Finset.sum_le_sum fun i _ => field_le_layers L lam D c (X i)).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole, boxCount]

/-! ### Sums over the layers -/

theorem sum_cube_le (N : ℕ) : ∑ r : Fin N, 1 / (1 + (r : ℕ) : ℝ) ^ 3 ≤ 2 := by
  have h : ∀ N : ℕ, ∑ r ∈ Finset.range N, 1 / (1 + r : ℝ) ^ 3 ≤ 2 - 2 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (1 + N : ℝ) ^ 3 ≤ 2 / ((N : ℝ) + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) := by
        have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        rw [show (2 : ℝ) / (N + 1) - 2 / (((N + 1 : ℕ) : ℝ) + 1) = 2 / ((N + 1) * (N + 2)) by
          push_cast; field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
      linarith
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => 1 / (1 + r : ℝ) ^ 3)]
  have : (0 : ℝ) ≤ 2 / (N + 1) := by positivity
  linarith [h N]

theorem sum_area_le (D : ℕ) : ∑ r : Fin (2 * D + 1),
    1 / (1 + (r : ℕ) : ℝ) ^ 3 * (2 * (r : ℕ) + 1) ^ 2 ≤ 8 + 4 * Real.log (1 + D) := by
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => 1 / (1 + r : ℝ) ^ 3 * (2 * r + 1) ^ 2)]
  have h1 : ∀ r ∈ Finset.range (2 * D + 1), 1 / (1 + r : ℝ) ^ 3 * (2 * r + 1) ^ 2 ≤
      4 * ((r + 1 : ℕ) : ℝ)⁻¹ := by
    intro r _
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    calc _ ≤ 1 / (1 + r : ℝ) ^ 3 * (2 * (1 + r)) ^ 2 := by gcongr; linarith
      _ = _ := by push_cast; field_simp; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h2 := harmonic_le_one_add_log (2 * D + 1)
  have h3 : ((harmonic (2 * D + 1) : ℚ) : ℝ) =
      ∑ r ∈ Finset.range (2 * D + 1), ((r + 1 : ℕ) : ℝ)⁻¹ := by
    simp [harmonic]
  rw [h3] at h2
  have h4 : Real.log ((2 * D + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (1 + D) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    linarith
  have h5 := Real.log_two_lt_d9
  linarith

end BoseGas2D.Gas.TiltPrice
