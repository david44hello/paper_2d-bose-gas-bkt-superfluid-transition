-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceTorus
public import BoseGas2D.Gas.ChoicePerm

/-!
# Areas lost by the exclusion
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

variable {ι : Type} [Fintype ι]

/-- At most `K` densities can reach a neighbourhood of a point. -/
def IsSparse (N K : ℕ) (s : ℝ) (h : ι → Plane → ℝ≥0∞) : Prop :=
  ∀ x : Plane, {i | ∃ y, h i y ≠ 0 ∧ torusNorm (N * s) (y - x) ≤ 4 * s}.ncard ≤ K

/-- The part of a cell that is excluded by the other points. -/
theorem volume_conflict_le {N K : ℕ} {s r₀ : ℝ} (hN : 1 ≤ N) (hs : 0 < s) (hr : 0 < r₀) (hrs : r₀ ≤ s)
    {h : ι → Plane → ℝ≥0∞} (hK : IsSparse N K s h) (A : Finset ι) (y : ι → Plane)
    (hy : ∀ i ∈ A, h i (y i) ≠ 0) (q : Fin 2 → ℤ) :
    volume {x | x ∈ planeBox s q ∧ ∃ i ∈ A, torusNorm (N * s) (x - y i) ≤ r₀} ≤
      ENNReal.ofReal (K * (16 * r₀ ^ 2)) := by
  classical
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : s ≤ N * s := by nlinarith
  set A' := A.filter fun i => ∃ x ∈ planeBox s q, torusNorm (N * s) (x - y i) ≤ r₀ with hA'
  have hcard : A'.card ≤ K := by
    refine le_trans ?_ (hK (corner s q))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
    simp only [hA', Finset.coe_filter, Set.mem_setOf_eq] at hi
    obtain ⟨hi, x, hx, hxy⟩ := hi
    refine ⟨y i, hy i hi, ?_⟩
    have h1 := norm_le_of_mem_cell hs (mem_planeBox_iff.1 hx)
    calc torusNorm (N * s) (y i - corner s q)
        = torusNorm (N * s) ((y i - x) + (x - corner s q)) := by congr 1; abel
      _ ≤ torusNorm (N * s) (y i - x) + ‖x - corner s q‖ := torusNorm_triangle _ _ _
      _ ≤ r₀ + 2 * s := by rw [torusNorm_sub_comm]; gcongr
      _ ≤ 4 * s := by linarith
  have hsub : {x | x ∈ planeBox s q ∧ ∃ i ∈ A, torusNorm (N * s) (x - y i) ≤ r₀} ⊆
      ⋃ i ∈ A', {x | x - corner s q ∈ cell (N * s) ∧ torusNorm (N * s) (x - y i) ≤ r₀} := by
    rintro x ⟨hx, i, hi, hxi⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hi, x, hx, hxi⟩))
      ⟨cell_mono hL (mem_planeBox_iff.1 hx), hxi⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ i ∈ A', volume {x | x - corner s q ∈ cell (N * s) ∧ torusNorm (N * s) (x - y i) ≤ r₀} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ A', ENNReal.ofReal (16 * r₀ ^ 2) :=
        Finset.sum_le_sum fun i _ => volume_near_le (by positivity) hr _ _
    _ ≤ K * ENNReal.ofReal (16 * r₀ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg K), ENNReal.ofReal_natCast]

/-! ### Two cells and a translation -/

theorem floor_eq_of_mem_planeBox {s : ℝ} (hs : 0 < s) (x : Plane) :
    x ∈ planeBox s fun l => ⌊x l / s⌋ := fun l => by
  have h1 := Int.floor_le (x l / s)
  have h2 := Int.lt_floor_add_one (x l / s)
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  exact ⟨by linarith, by linarith⟩

theorem boxOf_eq {N : ℕ} [NeZero N] {s : ℝ} (hs : 0 < s) (x : Plane) :
    boxOf (N * s) N x = fun l => ((⌊x l / s⌋ : ℤ) : ZMod N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  funext l
  unfold boxOf
  congr 2
  field_simp

/-- The points of one cell that are moved to another cell by a translation lie in one lift of the
first cell and are moved to one lift of the second cell. -/
theorem exists_lifts {N : ℕ} [NeZero N] (hN : 4 ≤ N) {s : ℝ} (hs : 0 < s) (b b' : Vertex N) (z : Plane)
    {C : Set Plane} (hC : C = {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧
      boxOf (N * s) N (x + z) = vertexBox b'}) (hne : C.Nonempty) :
    ∃ q q' : Fin 2 → ℤ, boxClass N q = b ∧ boxClass N q' = b' ∧
      ∀ x ∈ C, x ∈ planeBox s q ∧ x + z ∈ planeBox s q' := by
  subst hC
  obtain ⟨x₁, h1, h2, h3⟩ := hne
  rw [boxOf_eq hs] at h2 h3
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨fun l => ⌊x₁ l / s⌋, fun l => ⌊(x₁ + z) l / s⌋, boxClass_eq_iff.2 h2, boxClass_eq_iff.2 h3,
    ?_⟩
  rintro x ⟨g1, g2, g3⟩
  rw [boxOf_eq hs] at g2 g3
  have key : ∀ l, ⌊x l / s⌋ = ⌊x₁ l / s⌋ := fun l => by
    have e : ((⌊x l / s⌋ : ℤ) : ZMod N) = ⌊x₁ l / s⌋ := (congrFun g2 l).trans (congrFun h2 l).symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    have b1 : ∀ x : Plane, x ∈ cell (N * s) → 0 ≤ ⌊x l / s⌋ ∧ ⌊x l / s⌋ < N := fun x hx => by
      have := hx l
      constructor
      · exact Int.floor_nonneg.2 (div_nonneg this.1 hs.le)
      · rw [Int.floor_lt, div_lt_iff₀ hs]
        exact_mod_cast this.2
    have b2 := b1 x g1
    have b3 := b1 x₁ h1
    have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
    omega
  have key' : ∀ l, ⌊(x + z) l / s⌋ = ⌊(x₁ + z) l / s⌋ := fun l => by
    have e : ((⌊(x + z) l / s⌋ : ℤ) : ZMod N) = ⌊(x₁ + z) l / s⌋ :=
      (congrFun g3 l).trans (congrFun h3 l).symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    have c1 : |x l / s - x₁ l / s| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor (key l)
    have c2 : (x + z) l / s - (x₁ + z) l / s = x l / s - x₁ l / s := by
      simp only [PiLp.add_apply]; ring
    rw [← c2, abs_lt] at c1
    have d1 := Int.floor_le ((x + z) l / s)
    have d2 := Int.lt_floor_add_one ((x + z) l / s)
    have d3 := Int.floor_le ((x₁ + z) l / s)
    have d4 := Int.lt_floor_add_one ((x₁ + z) l / s)
    have e1 : ((⌊(x + z) l / s⌋ : ℤ) : ℝ) < ⌊(x₁ + z) l / s⌋ + 2 := by linarith
    have e2 : ((⌊(x₁ + z) l / s⌋ : ℤ) : ℝ) < ⌊(x + z) l / s⌋ + 2 := by linarith
    have e1' : ⌊(x + z) l / s⌋ < ⌊(x₁ + z) l / s⌋ + 2 := by exact_mod_cast e1
    have e2' : ⌊(x₁ + z) l / s⌋ < ⌊(x + z) l / s⌋ + 2 := by exact_mod_cast e2
    have := Int.eq_zero_of_abs_lt_dvd e (by rw [abs_lt]; constructor <;> omega)
    omega
  constructor
  · have := floor_eq_of_mem_planeBox hs x
    simpa only [key] using this
  · have := floor_eq_of_mem_planeBox hs (x + z)
    simpa only [key'] using this

theorem measurableSet_overlapRegion (N : ℕ) [NeZero N] (s : ℝ) (b b' : Vertex N) (z : Plane) :
    MeasurableSet {x | x ∈ cell (N * s) ∧ boxOf (N * s) N x = vertexBox b ∧
      boxOf (N * s) N (x + z) = vertexBox b'} := by
  have hb : Measurable (boxOf (N * s) N) := by
    unfold boxOf
    refine measurable_pi_iff.2 fun l => ?_
    exact (measurable_of_countable fun k : ℤ => (k : ZMod N)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (LoopBounds.measurableSet_cell _).inter ((hb (measurableSet_singleton _)).inter
    ((hb.comp (measurable_id.add_const z)) (measurableSet_singleton _)))

end BoseGas2D.Gas.Choice
