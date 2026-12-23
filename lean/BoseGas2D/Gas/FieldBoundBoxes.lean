-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Boxes of the torus

Labels of boxes, neighbouring boxes, the area of a set of boxes, the number of particles that are alone
in a box of a finer grid, and four tilings that catch all pairs at a short distance.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

/-! ### Labels -/

theorem measurable_floors (L : ℝ) (k : ℕ) :
    Measurable fun x : Plane => fun i : Fin 2 => ⌊x i * k / L⌋ :=
  measurable_pi_iff.2 fun i => Int.measurable_floor.comp (by fun_prop)

theorem measurableSet_boxOf (L : ℝ) (k : ℕ) (S : Set (Fin 2 → ZMod k)) :
    MeasurableSet {x : Plane | boxOf L k x ∈ S} :=
  measurable_floors L k (MeasurableSet.of_discrete
    (s := {m : Fin 2 → ℤ | (fun i => (m i : ZMod k)) ∈ S}))

theorem measurableSet_boxOf_eq (L : ℝ) (k : ℕ) :
    MeasurableSet {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} := by
  have h : Measurable fun p : Plane × Plane =>
      ((fun i : Fin 2 => ⌊p.1 i * k / L⌋), fun i : Fin 2 => ⌊p.2 i * k / L⌋) :=
    ((measurable_floors L k).comp measurable_fst).prodMk ((measurable_floors L k).comp measurable_snd)
  exact h (MeasurableSet.of_discrete (s := {m : (Fin 2 → ℤ) × (Fin 2 → ℤ) |
    (fun i => (m.1 i : ZMod k)) = fun i => (m.2 i : ZMod k)}))

theorem boxOf_add_period {L : ℝ} (hL : 0 < L) (k : ℕ) (x : Plane) (u : Fin 2 → ℤ) :
    boxOf L k (x + period L u) = boxOf L k x := by
  funext i
  have h : (x + period L u) i * k / L = x i * k / L + ((u i * k : ℤ) : ℝ) := by
    rw [PiLp.add_apply, period_apply]
    push_cast
    field_simp
  simp only [boxOf]
  rw [h, Int.floor_add_intCast]
  push_cast
  simp

/-! ### Neighbours -/

theorem natAbs_valMinAbs_intCast_le (k : ℕ) [NeZero k] (d : ℤ) :
    ((d : ZMod k)).valMinAbs.natAbs ≤ d.natAbs :=
  ZMod.natAbs_min_of_le_div_two k _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

theorem subset_boxNear {k : ℕ} [NeZero k] (r : ℕ) (B : Finset (Fin 2 → ZMod k)) :
    B ⊆ boxNear r B := by
  intro b hb
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨b, hb, fun i => by simp⟩

theorem card_boxNear_le {k : ℕ} [NeZero k] (r : ℕ) (B : Finset (Fin 2 → ZMod k)) :
    (boxNear r B).card ≤ B.card * (2 * r + 1) ^ 2 := by
  classical
  have h : boxNear r B ⊆ (B ×ˢ Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-r : ℤ) r).image
      fun p => fun i => p.1 i + (p.2 i : ZMod k) := by
    intro c hc
    simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨c', hc', h⟩ := hc
    refine Finset.mem_image.2 ⟨(c', fun i => (c i - c' i).valMinAbs), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨hc', Fintype.mem_piFinset.2 fun i => ?_⟩
      have := h i
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩ <;> simp only <;> omega
    · funext i
      simp
  refine (Finset.card_le_card h).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  gcongr
  omega

theorem exists_shift_lt {L r : ℝ} {z : Plane} (h : torusNorm L z < r) :
    ∃ u : Fin 2 → ℤ, ∀ i, |z i + L * u i| < r := by
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt h
  refine ⟨u, fun i => lt_of_le_of_lt ?_ hu⟩
  have h1 := PiLp.norm_apply_le (z + period L u) i
  rwa [PiLp.add_apply, period_apply, Real.norm_eq_abs] at h1

/-- Scaled coordinates of two points at a short distance. -/
theorem exists_floor_shift {L r : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {x y : Plane}
    (h : torusNorm L (x - y) < r * (L / k)) :
    ∃ u : Fin 2 → ℤ, ∀ i, |x i * k / L - (y i * k / L - (u i * k : ℤ))| < r := by
  obtain ⟨u, hu⟩ := exists_shift_lt h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨u, fun i => ?_⟩
  have h1 : x i * k / L - (y i * k / L - (u i * k : ℤ)) = ((x - y) i + L * u i) * (k / L) := by
    rw [PiLp.sub_apply]
    push_cast
    field_simp
    ring
  rw [h1, abs_mul, abs_of_pos (div_pos hk' hL)]
  calc _ < r * (L / k) * (k / L) := by gcongr; exact hu i
    _ = r := by field_simp

/-- Points closer than the side of a box lie in neighbouring boxes. -/
theorem boxOf_mem_boxNear {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] {B : Finset (Fin 2 → ZMod k)}
    {x y : Plane} (hy : boxOf L k y ∈ B) (h : torusNorm L (x - y) < L / k) :
    boxOf L k x ∈ boxNear 1 B := by
  obtain ⟨u, hu⟩ := exists_floor_shift (r := 1) hL (NeZero.pos k) (by rwa [one_mul])
  simp only [boxNear, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨_, hy, fun i => ?_⟩
  have h1 := hu i
  set s := x i * k / L
  set t := y i * k / L
  have h2 : boxOf L k x i - boxOf L k y i = ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ZMod k) := by
    rw [Int.floor_sub_intCast]
    simp only [boxOf]
    push_cast
    simp [s, t]
  rw [h2]
  refine (natAbs_valMinAbs_intCast_le k _).trans ?_
  have h3 := Int.floor_le s
  have h4 := Int.lt_floor_add_one s
  have h5 := Int.floor_le (t - (u i * k : ℤ))
  have h6 := Int.lt_floor_add_one (t - (u i * k : ℤ))
  obtain ⟨h7, h8⟩ := abs_lt.1 h1
  have h9 : ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) < 2 := by push_cast at *; linarith
  have h10 : (-2 : ℝ) < ((⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ : ℤ) : ℝ) := by push_cast at *; linarith
  have h11 : ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ < 2 := by exact_mod_cast h9
  have h12 : -2 < ⌊s⌋ - ⌊t - (u i * k : ℤ)⌋ := by exact_mod_cast h10
  omega

/-! ### The area of a set of boxes -/

theorem volume_square {a : ℝ} (ha : 0 < a) (q : Fin 2 → ℝ) :
    volume {x : Plane | ∀ i, x i ∈ Ico (q i) (q i + a)} = ENNReal.ofReal (a ^ 2) := by
  have h : {x : Plane | ∀ i, x i ∈ Ico (q i) (q i + a)} =
      (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' (univ.pi fun i => Ico (q i) (q i + a)) := by
    ext x; simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ico, ENNReal.ofReal_pow ha.le]

theorem volume_boxes_le {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (B : Finset (Fin 2 → ZMod k)) :
    volume ({x | boxOf L k x ∈ B} ∩ cell L) ≤ ENNReal.ofReal (B.card * (L / k) ^ 2) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have h : {x | boxOf L k x ∈ B} ∩ cell L ⊆ ⋃ b ∈ B, {x : Plane | ∀ i,
      x i ∈ Ico ((b i).val * (L / k)) ((b i).val * (L / k) + L / k)} := by
    rintro x ⟨hx, hc⟩
    refine mem_iUnion₂.2 ⟨_, hx, fun i => ?_⟩
    have h0 : 0 ≤ ⌊x i * k / L⌋ :=
      Int.floor_nonneg.2 (div_nonneg (mul_nonneg (hc i).1 hk.le) hL.le)
    have h1 : ⌊x i * k / L⌋ < k := by
      rw [Int.floor_lt, div_lt_iff₀ hL]
      push_cast
      nlinarith [(hc i).2]
    have h2 : ((boxOf L k x i).val : ℤ) = ⌊x i * k / L⌋ := by
      simp only [boxOf]
      rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]
    have h3 : ((boxOf L k x i).val : ℝ) = ⌊x i * k / L⌋ := by exact_mod_cast h2
    have h4 := Int.floor_le (x i * k / L)
    have h5 := Int.lt_floor_add_one (x i * k / L)
    have h6 : x i = x i * k / L * (L / k) := by field_simp
    have h7 : 0 < L / k := by positivity
    rw [h3, mem_Ico]
    constructor
    · calc _ ≤ x i * k / L * (L / k) := by gcongr
        _ = x i := h6.symm
    · calc x i = x i * k / L * (L / k) := h6
        _ < (⌊x i * k / L⌋ + 1) * (L / k) := by gcongr
        _ = _ := by ring
  refine (measure_mono h).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.sum_congr rfl fun b _ => volume_square (by positivity : 0 < L / k)
    fun i => ((b i).val : ℝ) * (L / k), Finset.sum_const, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

/-! ### Particles that are alone in a finer box -/

theorem floor_div {L : ℝ} (k : ℕ) {s : ℕ} (hs : 0 < s) (x : ℝ) :
    ⌊x * k / L⌋ = ⌊x * (k * s : ℕ) / L⌋ / s := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp

/-- All but `s²` particles in every box share a box of the finer grid with another one. -/
theorem le_crowded (L : ℝ) {k s n : ℕ} (hs : 0 < s) (B : Finset (Fin 2 → ZMod k))
    (X : Fin n → Plane) (h : ∀ i, boxOf L k (X i) ∈ B) :
    n ≤ crowded L (k * s) X + B.card * s ^ 2 := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun i => ∃ i', i' ≠ i ∧ boxOf L (k * s) (X i') = boxOf L (k * s) (X i)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (Finset.univ.filter fun i => ¬ ∃ i', i' ≠ i ∧
      boxOf L (k * s) (X i') = boxOf L (k * s) (X i)).card ≤
        (B ×ˢ Fintype.piFinset fun _ : Fin 2 => Finset.Ico (0 : ℤ) s).card := by
    refine Finset.card_le_card_of_injOn (fun i => (boxOf L k (X i),
      fun j => ⌊X i j * (k * s : ℕ) / L⌋ % s)) (fun i _ => ?_) ?_
    · refine Finset.mem_product.2 ⟨h i, Fintype.mem_piFinset.2 fun j => ?_⟩
      have hs' : (0 : ℤ) < s := by exact_mod_cast hs
      exact Finset.mem_Ico.2 ⟨Int.emod_nonneg _ hs'.ne', Int.emod_lt_of_pos _ hs'⟩
    · intro i hi i' _ hii
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      by_contra hne
      refine hi.2 ⟨i', fun h => hne h.symm, funext fun j => ?_⟩
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hii
      have h3 := congrFun h3 j
      have h4 := congrFun h4 j
      simp only [boxOf, floor_div k hs, ZMod.intCast_eq_intCast_iff_dvd_sub] at h3 h4 ⊢
      set F := ⌊X i j * (k * s : ℕ) / L⌋
      set F' := ⌊X i' j * (k * s : ℕ) / L⌋
      obtain ⟨d, hd⟩ := h3
      refine ⟨-d, ?_⟩
      have h5 := Int.emod_add_mul_ediv F s
      have h6 := Int.emod_add_mul_ediv F' s
      push_cast
      linear_combination h6 - h5 + h4 - (s : ℤ) * hd
  rw [Finset.card_product, Fintype.card_piFinset] at h2
  simp only [Int.card_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sub_zero,
    Int.toNat_natCast] at h2
  have h3 : crowded L (k * s) X = (Finset.univ.filter fun i => ∃ i', i' ≠ i ∧
      boxOf L (k * s) (X i') = boxOf L (k * s) (X i)).card := by
    unfold crowded; congr!
  rw [h3]
  omega

/-! ### Four tilings -/

theorem floor_tiling {s t : ℝ} (h : |s - t| < 1 / 2) : ⌊s⌋ = ⌊t⌋ ∨ ⌊s + 1 / 2⌋ = ⌊t + 1 / 2⌋ := by
  have key : ∀ s t : ℝ, |s - t| < 1 / 2 → ⌊s⌋ < ⌊t⌋ → ⌊s + 1 / 2⌋ = ⌊t + 1 / 2⌋ := by
    intro s t h hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    have h3 : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast hlt
    have h4 := Int.lt_floor_add_one s
    have h5 := Int.floor_le t
    have h6 : ⌊s + 1 / 2⌋ = ⌊t⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    have h7 : ⌊t + 1 / 2⌋ = ⌊t⌋ := by rw [Int.floor_eq_iff]; constructor <;> linarith
    rw [h6, h7]
  rcases lt_trichotomy ⌊s⌋ ⌊t⌋ with h1 | h1 | h1
  · exact .inr (key s t h h1)
  · exact .inl h1
  · exact .inr (key t s (by rwa [abs_sub_comm]) h1).symm

/-- The four translations by half a side in each direction. -/
noncomputable def halfShift (L : ℝ) (k : ℕ) (e : Fin 2 → Bool) : Plane :=
  WithLp.toLp 2 fun i => if e i then L / k / 2 else 0

/-- Two points at a short distance share a box in at least one of the four tilings. -/
theorem exists_halfShift {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {x y : Plane}
    (h : torusNorm L (x - y) < 1 / 2 * (L / k)) :
    ∃ e, boxOf L k (x + halfShift L k e) = boxOf L k (y + halfShift L k e) := by
  obtain ⟨u, hu⟩ := exists_floor_shift hL hk h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ∀ i, ∃ b : Bool, boxOf L k (x + halfShift L k fun _ => b) i =
      boxOf L k (y + halfShift L k fun _ => b) i := by
    intro i
    rcases floor_tiling (hu i) with h2 | h2
    · refine ⟨false, ?_⟩
      rw [Int.floor_sub_intCast] at h2
      simp [boxOf, halfShift, h2]
    · refine ⟨true, ?_⟩
      rw [sub_add_eq_add_sub, Int.floor_sub_intCast] at h2
      have h3 : ∀ z : Plane, (z + halfShift L k fun _ => true) i * k / L = z i * k / L + 1 / 2 := by
        intro z
        simp only [halfShift, PiLp.add_apply, ite_true]
        field_simp
      simp only [boxOf]
      rw [h3, h3, h2]
      push_cast
      simp
  choose b hb using h1
  refine ⟨b, funext fun i => ?_⟩
  have h2 := hb i
  simpa [boxOf, halfShift] using h2

theorem nearCount_le_sum_crowded {L r : ℝ} (hL : 0 < L) {k k' : ℕ} (hk' : 0 < k')
    (hr : r < 1 / 2 * (L / k')) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) :
    nearCount L r k B X ≤ ∑ e : Fin 2 → Bool, crowded L k' (X + fun _ => halfShift L k' e) := by
  classical
  unfold nearCount crowded
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_biUnion_le (s := Finset.univ))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Pi.add_apply] at hi ⊢
  obtain ⟨-, i', hne, hd⟩ := hi
  obtain ⟨e, he⟩ := exists_halfShift hL hk' (hd.trans_lt hr)
  exact ⟨e, i', hne, he.symm⟩

end BoseGas2D.Gas.FieldBound
