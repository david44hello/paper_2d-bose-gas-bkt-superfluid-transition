-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceDefs
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.LoopBoundsHeat

/-!
# Two cells for two points

For a displacement `z` the cell of the point `0` and the cell of the point `z`, rounded to the grid of
the cells, contain the points `a` and `a + z` for all `a` in a rectangle of area at least `s² / 4`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.GridLower

open Planar (Vertex supDist)

/-- The cell of the displacement `z`, rounded to the next vertex. -/
def farVertex (k : ℕ) (s : ℝ) (z : Plane) : Vertex k := ((round (z 0 / s) : ℤ), (round (z 1 / s) : ℤ))

/-- The positions `a` in the first cell with `a + z` in the cell of `z`. -/
def twoCells (k : ℕ) (s : ℝ) (z : Plane) : Set Plane :=
  {a | a ∈ cell (k * s) ∧ boxOf (k * s) k a = vertexBox (0 : Vertex k) ∧
    boxOf (k * s) k (a + z) = vertexBox (farVertex k s z)}

variable {k : ℕ} [NeZero k] {s : ℝ}

theorem boxOf_side (hs : 0 < s) (x : Plane) :
    boxOf (k * s) k x = fun i => ((⌊x i / s⌋ : ℤ) : ZMod k) := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  funext i
  unfold boxOf
  congr 2
  field_simp

omit [NeZero k] in
theorem vertexBox_far (z : Plane) :
    vertexBox (farVertex k s z) = fun i => ((round (z i / s) : ℤ) : ZMod k) := by
  funext i
  fin_cases i <;> rfl

omit [NeZero k] in
theorem vertexBox_zero : vertexBox (0 : Vertex k) = 0 := by
  funext i
  fin_cases i <;> rfl

omit [NeZero k] in
theorem measurableSet_twoCells (z : Plane) : MeasurableSet (twoCells k s z) := by
  refine (LoopBounds.measurableSet_cell _).inter (MeasurableSet.inter ?_ ?_)
  · exact FieldBound.measurableSet_boxOf (k * s) k {vertexBox 0}
  · exact (FieldBound.measurableSet_boxOf (k * s) k {vertexBox (farVertex k s z)}).preimage
      (measurable_id.add_const z)

/-- One coordinate of the positions. -/
theorem coord_bounds (hs : 0 < s) (t a : ℝ)
    (ha : a ∈ Ico (max 0 (-(t - s * round (t / s)))) (max 0 (-(t - s * round (t / s))) + s / 2)) :
    ⌊a / s⌋ = 0 ∧ ⌊(a + t) / s⌋ = round (t / s) := by
  have h1 := abs_le.1 (abs_sub_round (t / s))
  have h2 : t = s * (t / s) := by field_simp
  have h3 : -(s / 2) ≤ t - s * round (t / s) := by
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hs.le]
  have h4 : t - s * round (t / s) ≤ s / 2 := by nlinarith [mul_le_mul_of_nonneg_left h1.2 hs.le]
  obtain ⟨h5, h6⟩ := ha
  have h7 : 0 ≤ a := (le_max_left _ _).trans h5
  have h8 : 0 ≤ a + (t - s * round (t / s)) := by linarith [(le_max_right _ _).trans h5]
  have h9 : a < s ∧ a + (t - s * round (t / s)) < s := by
    rcases le_total 0 (-(t - s * round (t / s))) with h | h
    · rw [max_eq_right h] at h6
      exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left h] at h6
      exact ⟨by linarith, by linarith⟩
  refine ⟨Int.floor_eq_iff.2 ⟨?_, ?_⟩, Int.floor_eq_iff.2 ⟨?_, ?_⟩⟩
  · simpa using div_nonneg h7 hs.le
  · rw [div_lt_iff₀ hs]
    simpa using h9.1
  · rw [le_div_iff₀ hs]
    linarith
  · rw [div_lt_iff₀ hs]
    linarith [h9.2]

/-- The positions have an area at least `s² / 4`. -/
theorem le_volume_twoCells (hs : 0 < s) (z : Plane) :
    ENNReal.ofReal (s ^ 2 / 4) ≤ volume (twoCells k s z) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.one_le
  have h := FieldBound.volume_square (half_pos hs) fun i => max 0 (-(z i - s * round (z i / s)))
  rw [show s ^ 2 / 4 = (s / 2) ^ 2 by ring, ← h]
  refine measure_mono fun a ha => ?_
  have h1 : ∀ i, ⌊a i / s⌋ = 0 ∧ ⌊(a i + z i) / s⌋ = round (z i / s) := fun i =>
    coord_bounds hs (z i) (a i) (ha i)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · have h2 := Int.floor_eq_zero_iff.1 (h1 i).1
    refine ⟨?_, ?_⟩
    · have := mul_nonneg h2.1 hs.le
      rwa [div_mul_cancel₀ _ hs.ne'] at this
    · have := (div_lt_iff₀ hs).1 h2.2
      nlinarith
  · rw [boxOf_side hs, vertexBox_zero]
    funext i
    simp [(h1 i).1]
  · rw [boxOf_side hs, vertexBox_far]
    funext i
    rw [PiLp.add_apply, (h1 i).2]

/-- The positions have an area at most `s²`. -/
theorem volume_twoCells_le (hs : 0 < s) (z : Plane) :
    volume (twoCells k s z) ≤ ENNReal.ofReal (s ^ 2) := by
  rw [← FieldBound.volume_square hs 0]
  refine measure_mono fun a ha i => ?_
  obtain ⟨h1, h2, -⟩ := ha
  have hk : (0 : ℤ) < k := by exact_mod_cast NeZero.pos k
  have h3 : ((⌊a i / s⌋ : ℤ) : ZMod k) = 0 := by
    have := congrFun h2 i
    rwa [boxOf_side hs, vertexBox_zero] at this
  have h4 : (0 : ℤ) ≤ ⌊a i / s⌋ := Int.floor_nonneg.2 (div_nonneg (h1 i).1 hs.le)
  have h5 : ⌊a i / s⌋ < k := by
    refine Int.floor_lt.2 ?_
    rw [div_lt_iff₀ hs]
    exact_mod_cast (h1 i).2
  have h6 : ⌊a i / s⌋ = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt h4 h5 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3)
  have h7 := (Int.floor_eq_zero_iff.1 h6).2
  rw [div_lt_iff₀ hs] at h7
  simp only [Pi.zero_apply, zero_add]
  exact ⟨(h1 i).1, by linarith⟩

/-- The distance of the vertices is not much larger than the distance on the torus. -/
theorem supDist_far_le (hs : 1 ≤ s) (z : Plane) :
    1 + (supDist (0 : Vertex k) (farVertex k s z) : ℝ) ≤ 2 * (1 + torusNorm (k * s) z) := by
  have hs0 : 0 < s := by linarith
  have h1 : ∀ (u : Fin 2 → ℤ) (i : Fin 2),
      ((-((round (z i / s) : ℤ) : ZMod k)).valMinAbs.natAbs : ℝ) ≤ ‖z + period (k * s) u‖ + 1 / 2 := by
    intro u i
    have h2 : (-((round (z i / s) : ℤ) : ZMod k)) = ((-(round (z i / s) + k * u i) : ℤ) : ZMod k) := by
      push_cast
      simp
    have h3 := FieldBound.natAbs_valMinAbs_intCast_le k (-(round (z i / s) + k * u i))
    rw [← h2, Int.natAbs_neg] at h3
    have h4 : (((round (z i / s) + k * u i : ℤ).natAbs : ℕ) : ℝ) =
        |(round (z i / s) : ℝ) + k * u i| := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    have h5 : (round (z i / s) : ℝ) + k * u i =
        (z + period (k * s) u) i / s - (z i / s - round (z i / s)) := by
      have h6 : (z + period (k * s) u) i = z i + k * s * u i := rfl
      rw [h6]
      field_simp
      ring
    have h6 : |(z + period (k * s) u) i / s| ≤ ‖z + period (k * s) u‖ := by
      rw [abs_div, abs_of_pos hs0]
      refine (div_le_self (abs_nonneg _) hs).trans ?_
      exact PiLp.norm_apply_le (z + period (k * s) u) i
    calc _ ≤ (((round (z i / s) + k * u i : ℤ).natAbs : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ |(z + period (k * s) u) i / s| + |z i / s - round (z i / s)| := by
          rw [h4, h5]
          exact abs_sub _ _
      _ ≤ _ := add_le_add h6 (abs_sub_round _)
  have h2 : ∀ u : Fin 2 → ℤ,
      (supDist (0 : Vertex k) (farVertex k s z) : ℝ) - 1 / 2 ≤ ‖z + period (k * s) u‖ := by
    intro u
    unfold supDist farVertex
    rw [Nat.cast_max, sub_le_iff_le_add]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_sub]
    exact max_le (h1 u 0) (h1 u 1)
  have h3 : (supDist (0 : Vertex k) (farVertex k s z) : ℝ) - 1 / 2 ≤ torusNorm (k * s) z :=
    le_ciInf h2
  have h4 : 0 ≤ torusNorm (k * s) z := Real.iInf_nonneg fun _ => norm_nonneg _
  linarith

/-- The decay in terms of the distance on the torus. -/
theorem rpow_torusNorm_le (hs : 1 ≤ s) (z : Plane) :
    1 / 2 * (1 + torusNorm (k * s) z) ^ (-(1 / 2) : ℝ) ≤
      (1 + (supDist (0 : Vertex k) (farVertex k s z) : ℝ)) ^ (-(1 / 2) : ℝ) := by
  have h4 : 0 ≤ torusNorm (k * s) z := Real.iInf_nonneg fun _ => norm_nonneg _
  have h1 := Real.rpow_le_rpow_of_nonpos (z := -(1 / 2)) (by positivity) (supDist_far_le (k := k) hs z)
    (by norm_num)
  refine le_trans ?_ h1
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

theorem rpow_torusNorm_le_one (L : ℝ) (z : Plane) :
    (1 + torusNorm L z) ^ (-(1 / 2) : ℝ) ≤ 1 := by
  have h4 : 0 ≤ torusNorm L z := Real.iInf_nonneg fun _ => norm_nonneg _
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

end BoseGas2D.Gas.GridLower
