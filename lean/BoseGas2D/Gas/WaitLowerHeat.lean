-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.TiltPrice
import BoseGas2D.Gas.InsertionPeriodic
import BoseGas2D.Gas.FieldBoundBoxes

/-!
# The heat kernel on the boxes of the torus

The periodic heat kernel from a point to the points of a box is bounded by a Gaussian of the distance of
the boxes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.WaitLower

open LoopBounds (pheat measurable_pheat)

/-- A Gaussian bound for the periodic heat kernel. -/
theorem pheat_le_exp {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (z : Plane) :
    pheat L t z ≤ ENNReal.ofReal (2 * Real.exp (-torusNorm L z ^ 2 / (8 * t))) * pheat L (2 * t) 0 := by
  have hpi := Real.pi_pos
  refine le_trans ?_ (mul_le_mul_right (LoopBounds.pheat_le_zero hL (by positivity) z) _)
  unfold pheat
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : torusNorm L z ^ 2 ≤ ‖z + period L u‖ ^ 2 :=
    pow_le_pow_left₀ (Unfold.torusNorm_nonneg L z) (Insertion.torusNorm_le L z u) 2
  set D := torusNorm L z ^ 2
  set r := ‖z + period L u‖ ^ 2 with hr
  have h2 : Real.exp (-r / (4 * t)) ≤ Real.exp (-D / (8 * t)) * Real.exp (-r / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : -D / (8 * t) + -r / (4 * (2 * t)) - -r / (4 * t) = (r - D) / (8 * t) := by
      field_simp
      ring
    have h4 : 0 ≤ (r - D) / (8 * t) := div_nonneg (by linarith) (by positivity)
    linarith
  unfold heat
  rw [← hr]
  calc (4 * Real.pi * t)⁻¹ * Real.exp (-r / (4 * t))
      ≤ (4 * Real.pi * t)⁻¹ * (Real.exp (-D / (8 * t)) * Real.exp (-r / (4 * (2 * t)))) := by
        gcongr
    _ = _ := by field_simp

/-- The distance of two boxes is at most the distance of two of their points, in units of the side,
plus one. -/
theorem boxDist_le {L : ℝ} (hL : 0 < L) (k : ℕ) [NeZero k] (x x' : Plane) :
    (boxDist (boxOf L k x) (boxOf L k x') : ℝ) ≤ torusNorm L (x' - x) / (L / k) + 1 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  obtain ⟨u, hu⟩ := Insertion.exists_torusNorm_eq hL (x' - x)
  set D := torusNorm L (x' - x) with hD
  have hD0 : 0 ≤ D := Unfold.torusNorm_nonneg _ _
  have hs : 0 < L / k := by positivity
  have hcoord : ∀ i : Fin 2,
      ((boxOf L k x i - boxOf L k x' i).valMinAbs.natAbs : ℝ) ≤ D / (L / k) + 1 := by
    intro i
    rw [← FieldBound.boxOf_add_period hL k x' u]
    set a := x i * k / L with ha
    set b := (x' + period L u) i * k / L with hb
    have h1 : boxOf L k x i - boxOf L k (x' + period L u) i = ((⌊a⌋ - ⌊b⌋ : ℤ) : ZMod k) := by
      simp only [boxOf]
      push_cast
      rfl
    rw [h1]
    have h2 : (((⌊a⌋ - ⌊b⌋ : ℤ) : ZMod k).valMinAbs.natAbs : ℝ) ≤ |(⌊a⌋ : ℝ) - ⌊b⌋| := by
      have h3 := FieldBound.natAbs_valMinAbs_intCast_le k (⌊a⌋ - ⌊b⌋)
      calc (((⌊a⌋ - ⌊b⌋ : ℤ) : ZMod k).valMinAbs.natAbs : ℝ) ≤ ((⌊a⌋ - ⌊b⌋).natAbs : ℝ) := by
            exact_mod_cast h3
        _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl
    refine h2.trans ?_
    have h4 : |a - b| ≤ D / (L / k) := by
      have h5 : a - b = -((x' - x + period L u) i) / (L / k) := by
        rw [ha, hb]
        simp only [PiLp.add_apply, PiLp.sub_apply]
        field_simp
        ring
      rw [h5, abs_div, abs_neg, abs_of_pos hs]
      refine div_le_div_of_nonneg_right ?_ hs.le
      rw [hu, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ i
    have h6 := Int.floor_le a
    have h7 := Int.lt_floor_add_one a
    have h8 := Int.floor_le b
    have h9 := Int.lt_floor_add_one b
    rw [abs_le] at h4 ⊢
    constructor <;> linarith [h4.1, h4.2]
  unfold boxDist
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2))
    Finset.univ_nonempty fun i => (boxOf L k x i - boxOf L k x' i).valMinAbs.natAbs
  rw [hi]
  exact hcoord i

/-- The bound for the heat kernel from a point of the box at the distance `d`. -/
@[expose] noncomputable def boxWeight (s t₀ d : ℝ) : ℝ :=
  12 / t₀ * Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀))

theorem boxWeight_nonneg {s t₀ d : ℝ} (ht : 0 < t₀) : 0 ≤ boxWeight s t₀ d := by
  unfold boxWeight; positivity

/-- **The heat kernel on a box.** -/
theorem pheat_le_boxWeight {L t t₀ : ℝ} (hL : 0 < L) (ht₀ : 0 < t₀) (htL : t₀ ≤ L ^ 2) (h1 : t₀ ≤ t)
    (h2 : t ≤ 2 * t₀) (k : ℕ) [NeZero k] (x x' : Plane) :
    pheat L t (x' - x) ≤
      ENNReal.ofReal (boxWeight (L / k) t₀ (boxDist (boxOf L k x) (boxOf L k x'))) := by
  have ht : 0 < t := ht₀.trans_le h1
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hs : 0 < L / k := by positivity
  have hL2 : 0 < L ^ 2 := by positivity
  have hd := boxDist_le hL k x x'
  set D := torusNorm L (x' - x) with hD
  have hD0 : 0 ≤ D := Unfold.torusNorm_nonneg _ _
  set d : ℝ := (boxDist (boxOf L k x) (boxOf L k x') : ℝ) with hdd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set s := L / k with hsdef
  refine (pheat_le_exp hL ht _).trans ?_
  have h3 : pheat L (2 * t) 0 ≤ ENNReal.ofReal (6 / t₀) := by
    refine (LoopBounds.pheat_zero_le' hL (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : (2 * t)⁻¹ ≤ (2 * t₀)⁻¹ := inv_anti₀ (by positivity) (by linarith)
    have h5 : (L ^ 2)⁻¹ ≤ t₀⁻¹ := inv_anti₀ ht₀ htL
    have h6 : 6 / t₀ = 4 * ((2 * t₀)⁻¹ + t₀⁻¹) := by field_simp; norm_num
    rw [h6]
    linarith
  refine (mul_le_mul_right h3 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h7 : d ^ 2 * s ^ 2 ≤ 2 * D ^ 2 + 2 * s ^ 2 := by
    have h8 : d * s ≤ D + s := by
      calc d * s ≤ (D / s + 1) * s := mul_le_mul_of_nonneg_right hd hs.le
        _ = D + s := by field_simp
    have h9 : (d * s) ^ 2 ≤ (D + s) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
    nlinarith [sq_nonneg (D - s)]
  have h10 : Real.exp (-D ^ 2 / (8 * t)) ≤
      Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h11 : D ^ 2 / (16 * t₀) ≤ D ^ 2 / (8 * t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h12 : s ^ 2 / (16 * t₀) + -(d ^ 2 * s ^ 2) / (32 * t₀) + D ^ 2 / (16 * t₀) =
        (2 * D ^ 2 + 2 * s ^ 2 - d ^ 2 * s ^ 2) / (32 * t₀) := by
      field_simp
      ring
    have h13 : 0 ≤ (2 * D ^ 2 + 2 * s ^ 2 - d ^ 2 * s ^ 2) / (32 * t₀) :=
      div_nonneg (by linarith) (by positivity)
    rw [neg_div]
    linarith
  unfold boxWeight
  calc 2 * Real.exp (-D ^ 2 / (8 * t)) * (6 / t₀)
      ≤ 2 * (Real.exp (s ^ 2 / (16 * t₀)) * Real.exp (-(d ^ 2 * s ^ 2) / (32 * t₀))) * (6 / t₀) := by
        gcongr
    _ = _ := by ring

end BoseGas2D.Gas.WaitLower
