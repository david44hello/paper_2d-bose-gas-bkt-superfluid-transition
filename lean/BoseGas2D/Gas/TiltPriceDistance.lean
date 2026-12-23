-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# A smooth distance on the torus

The function `(k/π)² ∑ sin²(π (x_l - q_l)/L)`, with the center `q` of a box, is smooth and periodic and
comparable with the square of the distance of the boxes, in units of their side.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.TiltPrice

/-- The distance of two boxes, in units of the side. -/
def sep {k : ℕ} (c c' : Fin 2 → ZMod k) : ℕ :=
  Finset.univ.sup fun i => (c i - c' i).valMinAbs.natAbs

theorem sep_comm {k : ℕ} (c c' : Fin 2 → ZMod k) : sep c c' = sep c' c := by
  unfold sep
  congr 1
  funext i
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

theorem sep_self {k : ℕ} [NeZero k] (c : Fin 2 → ZMod k) : sep c c = 0 := by
  simp [sep]

theorem le_sep {k : ℕ} (c c' : Fin 2 → ZMod k) (i : Fin 2) :
    (c i - c' i).valMinAbs.natAbs ≤ sep c c' :=
  Finset.le_sup (f := fun i => (c i - c' i).valMinAbs.natAbs) (Finset.mem_univ i)

theorem exists_eq_sep {k : ℕ} (c c' : Fin 2 → ZMod k) :
    ∃ i, sep c c' = (c i - c' i).valMinAbs.natAbs := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => (c i - c' i).valMinAbs.natAbs
  exact ⟨i, hi⟩

theorem mem_boxNear_iff {k : ℕ} [NeZero k] (r : ℕ) (b c : Fin 2 → ZMod k) :
    b ∈ boxNear r {c} ↔ sep b c ≤ r := by
  simp [boxNear, sep, Finset.sup_le_iff]

/-! ### One coordinate -/

/-- The position of a real number relative to the center of the box `a`, up to a multiple of `k`. -/
theorem exists_position {k : ℕ} [NeZero k] (y : ℝ) (a : ZMod k) :
    ∃ (m : ℤ) (t : ℝ), y - a.val - 1 / 2 = t + m * k ∧
      |t| ≤ (((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs + 1 / 2 ∧
      ((((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs : ℝ) - 1 / 2 ≤ |t| := by
  set e := (((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs with he
  have h1 : ((e : ℤ) : ZMod k) = ((⌊y⌋ - (a.val : ℤ) : ℤ) : ZMod k) := by
    rw [he, ZMod.coe_valMinAbs]
    push_cast
    rw [ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hm' : (⌊y⌋ : ℝ) - a.val - e = k * m := by exact_mod_cast hm
  have h2 : ((e.natAbs : ℕ) : ℝ) = |(e : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : |Int.fract y - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg y, (Int.fract_lt_one y).le]
  refine ⟨m, e + (Int.fract y - 1 / 2), ?_, ?_, ?_⟩
  · have := Int.self_sub_floor y
    linarith
  · rw [h2]
    exact (abs_add_le _ _).trans (by linarith)
  · rw [h2]
    have := abs_sub_abs_le_abs_sub (e : ℝ) (-(Int.fract y - 1 / 2))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith

theorem sin_sq_shift {k : ℕ} [NeZero k] (t : ℝ) (m : ℤ) :
    Real.sin (Real.pi * (t + m * k) / k) ^ 2 = Real.sin (Real.pi * |t| / k) ^ 2 := by
  have hk : (k : ℝ) ≠ 0 := NeZero.ne _
  have h1 : Real.pi * (t + m * k) / k = Real.pi * t / k + m * Real.pi := by
    field_simp
  rw [h1, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm m, zpow_mul]
  norm_num
  rcases abs_choice t with h | h
  · rw [h]
  · rw [h, mul_neg, neg_div, Real.sin_neg, neg_sq]

/-- The upper bound for one coordinate. -/
theorem wave_le {k : ℕ} [NeZero k] (y : ℝ) (a : ZMod k) :
    (k / Real.pi) ^ 2 * Real.sin (Real.pi * (y - a.val - 1 / 2) / k) ^ 2 ≤
      ((((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs + 1 / 2) ^ 2 := by
  obtain ⟨m, t, h, ht, -⟩ := exists_position y a
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hpi := Real.pi_pos
  rw [h, sin_sq_shift]
  calc _ ≤ (k / Real.pi) ^ 2 * (Real.pi * |t| / k) ^ 2 := by
        gcongr ?_ * ?_
        exact Real.sin_sq_le_sq
    _ = |t| ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- The lower bound for one coordinate. -/
theorem le_wave {k : ℕ} [NeZero k] (y : ℝ) (a : ZMod k)
    (h1 : 1 ≤ (((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs) :
    4 / Real.pi ^ 2 * ((((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs - 1 / 2) ^ 2 ≤
      (k / Real.pi) ^ 2 * Real.sin (Real.pi * (y - a.val - 1 / 2) / k) ^ 2 := by
  obtain ⟨m, t, h, ht, ht'⟩ := exists_position y a
  have hd : 2 * (((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs ≤ k := by
    have := ZMod.natAbs_valMinAbs_le (((⌊y⌋ : ℤ) : ZMod k) - a)
    omega
  set d := (((⌊y⌋ : ℤ) : ZMod k) - a).valMinAbs.natAbs
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hpi := Real.pi_pos
  have h1' : (1 : ℝ) ≤ d := by exact_mod_cast h1
  have hd' : 2 * (d : ℝ) ≤ k := by exact_mod_cast hd
  rw [h, sin_sq_shift]
  have h2 : 2 / k * (d - 1 / 2) ≤ Real.sin (Real.pi * |t| / k) := by
    rcases le_total |t| (k / 2) with h3 | h3
    · have h4 : Real.pi * |t| / k ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hk two_pos]
        nlinarith
      have h5 := Real.mul_le_sin (by positivity) h4
      refine le_trans ?_ h5
      rw [show 2 / Real.pi * (Real.pi * |t| / k) = 2 / k * |t| by field_simp]
      gcongr
    · have h4 : Real.pi * (k - |t|) / k ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hk two_pos]
        nlinarith
      have h6 : 0 ≤ Real.pi * (k - |t|) / k :=
        div_nonneg (mul_nonneg hpi.le (by linarith)) hk.le
      have h5 := Real.mul_le_sin h6 h4
      rw [show Real.pi * |t| / k = Real.pi - Real.pi * (k - |t|) / k by field_simp; ring,
        Real.sin_pi_sub]
      refine le_trans ?_ h5
      rw [show 2 / Real.pi * (Real.pi * (k - |t|) / k) = 2 / k * (k - |t|) by field_simp]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc _ = (k / Real.pi) ^ 2 * (2 / k * (d - 1 / 2)) ^ 2 := by field_simp; ring
    _ ≤ _ := by
      have : 0 ≤ 2 / k * ((d : ℝ) - 1 / 2) := mul_nonneg (by positivity) (by linarith)
      gcongr

/-! ### The smooth distance -/

/-- The phase of one coordinate. -/
def phase (L : ℝ) {k : ℕ} (c : Fin 2 → ZMod k) (x : Plane) (l : Fin 2) : ℝ :=
  Real.pi * (x l * k / L - (c l).val - 1 / 2) / k

/-- The square of a smooth distance to the center of the box `c`, in units of the side. -/
def wave (L : ℝ) {k : ℕ} (c : Fin 2 → ZMod k) (x : Plane) : ℝ :=
  ∑ l, (k / Real.pi) ^ 2 * Real.sin (phase L c x l) ^ 2

section

variable {L : ℝ} {k : ℕ}

theorem wave_nonneg (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) : 0 ≤ wave L c x :=
  Finset.sum_nonneg fun l _ => by positivity

theorem contDiff_wave (L : ℝ) (c : Fin 2 → ZMod k) : ContDiff ℝ 3 (wave L c) := by
  unfold wave phase
  fun_prop

theorem wave_periodic [NeZero k] (hL : 0 < L) (c : Fin 2 → ZMod k) (x : Plane) (u : Fin 2 → ℤ) :
    wave L c (x + period L u) = wave L c x := by
  have hk : (k : ℝ) ≠ 0 := NeZero.ne _
  unfold wave
  refine Finset.sum_congr rfl fun l _ => ?_
  have h : phase L c (x + period L u) l = phase L c x l + u l * Real.pi := by
    unfold phase
    rw [PiLp.add_apply, show (period L u) l = L * u l from rfl]
    field_simp
    ring
  rw [h, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast ((-1 : ℝ) ^ u l), ← zpow_mul,
    mul_comm (u l), zpow_mul]
  norm_num

theorem wave_le_sep [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    wave L c x ≤ 2 * (sep (boxOf L k x) c + 1 / 2) ^ 2 := by
  have h : ∀ l ∈ (Finset.univ : Finset (Fin 2)), (k / Real.pi) ^ 2 * Real.sin (phase L c x l) ^ 2 ≤
      ((sep (boxOf L k x) c : ℝ) + 1 / 2) ^ 2 := fun l _ => by
    refine (wave_le (x l * k / L) (c l)).trans ?_
    have h1 : ((((⌊x l * k / L⌋ : ℤ) : ZMod k) - c l).valMinAbs.natAbs : ℝ) ≤
      sep (boxOf L k x) c := by exact_mod_cast le_sep (boxOf L k x) c l
    gcongr
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  simp

theorem sep_le_wave [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    (1 + sep (boxOf L k x) c : ℝ) ^ 2 / 40 ≤ 1 + wave L c x := by
  have hw := wave_nonneg L c x
  rcases Nat.eq_zero_or_pos (sep (boxOf L k x) c) with h0 | h0
  · rw [h0]
    norm_num
    linarith
  · obtain ⟨l, hl⟩ := exists_eq_sep (boxOf L k x) c
    have h1 : (1 : ℝ) ≤ sep (boxOf L k x) c := by exact_mod_cast h0
    have h2 := le_wave (x l * k / L) (c l) (by rw [hl] at h0; exact h0)
    have h3 : (k / Real.pi) ^ 2 * Real.sin (phase L c x l) ^ 2 ≤ wave L c x :=
      Finset.single_le_sum (f := fun l => (k / Real.pi) ^ 2 * Real.sin (phase L c x l) ^ 2)
        (fun l _ => by positivity) (Finset.mem_univ l)
    have h4 : 4 / Real.pi ^ 2 * ((sep (boxOf L k x) c : ℝ) - 1 / 2) ^ 2 ≤ wave L c x := by
      rw [hl]
      exact h2.trans h3
    have h5 : (2 / 5 : ℝ) ≤ 4 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h6 : (2 / 5 : ℝ) * ((sep (boxOf L k x) c : ℝ) - 1 / 2) ^ 2 ≤
        4 / Real.pi ^ 2 * ((sep (boxOf L k x) c : ℝ) - 1 / 2) ^ 2 := by gcongr
    nlinarith

/-! ### The derivative -/

/-- The derivative of the smooth distance in the direction of one coordinate. -/
def waveSlope (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) (l : Fin 2) : ℝ :=
  (k / Real.pi) ^ 2 * (2 * Real.sin (phase L c x l) * Real.cos (phase L c x l) * (Real.pi / L))

theorem hasFDerivAt_wave [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    HasFDerivAt (wave L c)
      (∑ l, waveSlope L c x l • (EuclideanSpace.proj l : Plane →L[ℝ] ℝ)) x := by
  have hk : (k : ℝ) ≠ 0 := NeZero.ne _
  unfold wave
  refine HasFDerivAt.fun_sum fun l _ => ?_
  have h1 : HasFDerivAt (fun y : Plane => y l) (EuclideanSpace.proj l : Plane →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj l : Plane →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (k / Real.pi) ^ 2 *
      Real.sin (Real.pi * (s * k / L - (c l).val - 1 / 2) / k) ^ 2) (waveSlope L c x l) (x l) := by
    have h3 : HasDerivAt (fun s : ℝ => Real.pi * (s * k / L - (c l).val - 1 / 2) / k)
        (Real.pi / L) (x l) := by
      have := (((((hasDerivAt_id (x l)).mul_const (k : ℝ)).div_const L).sub_const
        ((c l).val : ℝ)).sub_const (1 / 2)).const_mul Real.pi |>.div_const (k : ℝ)
      refine this.congr_deriv ?_
      field_simp
    refine ((h3.sin.pow 2).const_mul ((k / Real.pi) ^ 2)).congr_deriv ?_
    simp only [waveSlope, phase]
    norm_num
    ring_nf
    simp
  exact HasDerivAt.comp_hasFDerivAt (f := fun y : Plane => y l) x h2 h1

theorem sum_waveSlope_sq [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    ∑ l, waveSlope L c x l ^ 2 ≤ 4 * (k / L) ^ 2 * wave L c x := by
  have hpi := Real.pi_ne_zero
  unfold wave
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have h : waveSlope L c x l ^ 2 = 4 * (k / L) ^ 2 * ((k / Real.pi) ^ 2 *
      Real.sin (phase L c x l) ^ 2) * Real.cos (phase L c x l) ^ 2 := by
    unfold waveSlope
    field_simp
    ring
  rw [h]
  exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)

theorem norm_fderiv_wave_sq [NeZero k] (L : ℝ) (c : Fin 2 → ZMod k) (x : Plane) :
    ‖∑ l, waveSlope L c x l • (EuclideanSpace.proj l : Plane →L[ℝ] ℝ)‖ ^ 2 ≤
      4 * (k / L) ^ 2 * wave L c x := by
  have h0 : 0 ≤ 4 * (k / L) ^ 2 * wave L c x := mul_nonneg (by positivity) (wave_nonneg L c x)
  rw [← Real.le_sqrt (norm_nonneg _) h0]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  have h1 : (∑ l, waveSlope L c x l • (EuclideanSpace.proj l : Plane →L[ℝ] ℝ)) u =
      ∑ l, waveSlope L c x l * u l := by
    simp
  rw [h1, Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt h0, EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_right (sum_waveSlope_sq L c x) (Finset.sum_nonneg fun l _ => sq_nonneg _))

end

end BoseGas2D.Gas.TiltPrice
