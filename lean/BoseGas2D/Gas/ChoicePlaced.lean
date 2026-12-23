-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceExcl
public import BoseGas2D.Gas.ChoiceArea

/-!
# Points that are placed in cells

Some of the points are uniform in the part `P v` of a cell of the class `v`. The density without names
depends on the numbers of the points in the cells only.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

open Planar

/-- The uniform density on the part `P v` of the cell `q` of the class `v`. -/
def block {N : ℕ} (s : ℝ) (P : Vertex N → Set Plane) (q : Fin 2 → ℤ) (x : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / s ^ 2) * (P (boxClass N q)).indicator 1 (x - corner s q)

variable {ι U : Type} [Fintype ι] [Fintype U] {N : ℕ}

/-- The points `κ k` have the uniform density on the cell `q k`, the others the density `f`. -/
def placed (s : ℝ) (P : Vertex N → Set Plane) (κ : U ↪ ι) (f : ι → Plane → ℝ≥0∞)
    (q : U → Fin 2 → ℤ) : ι → Plane → ℝ≥0∞ :=
  Function.extend κ (fun k => block s P (q k)) f

section

variable {s : ℝ} {P : Vertex N → Set Plane} {κ : U ↪ ι} {f : ι → Plane → ℝ≥0∞}

omit [Fintype ι] [Fintype U] in
theorem placed_apply (q : U → Fin 2 → ℤ) (k : U) : placed s P κ f q (κ k) = block s P (q k) :=
  κ.injective.extend_apply _ _ _

omit [Fintype ι] [Fintype U] in
theorem placed_of_notMem (q : U → Fin 2 → ℤ) {i : ι} (hi : i ∉ Set.range κ) :
    placed s P κ f q i = f i :=
  Function.extend_apply' _ _ _ hi

theorem measurable_block (hP : ∀ v, MeasurableSet (P v)) (q : Fin 2 → ℤ) :
    Measurable (block s P q) := by
  have h1 : Measurable fun x : Plane => (P (boxClass N q)).indicator (1 : Plane → ℝ≥0∞) x :=
    measurable_one.indicator (hP _)
  exact (h1.comp (measurable_id.sub_const _)).const_mul _

omit [Fintype ι] [Fintype U] in
theorem measurable_placed (hP : ∀ v, MeasurableSet (P v)) (hf : ∀ i, Measurable (f i))
    (q : U → Fin 2 → ℤ) (i : ι) : Measurable (placed s P κ f q i) := by
  by_cases hi : i ∈ Set.range κ
  · obtain ⟨k, rfl⟩ := hi
    rw [placed_apply]; exact measurable_block hP _
  · rw [placed_of_notMem q hi]; exact hf i

theorem block_ne_zero {q : Fin 2 → ℤ} {x : Plane} (h : block s P q x ≠ 0) :
    x - corner s q ∈ P (boxClass N q) := by
  by_contra hx
  exact h (by rw [block, indicator_of_notMem hx, mul_zero])

theorem block_eq {q : Fin 2 → ℤ} {x : Plane} (h : x - corner s q ∈ P (boxClass N q)) :
    block s P q x = ENNReal.ofReal (1 / s ^ 2) := by
  rw [block, indicator_of_mem h, Pi.one_apply, mul_one]

theorem corner_add (s : ℝ) (q u : Fin 2 → ℤ) :
    corner s (fun l => q l + N * u l) = corner s q + period (N * s) u := by
  ext l
  simp only [corner, period, PiLp.add_apply]
  push_cast; ring

theorem lintegral_block (hs : 0 < s) (hP : ∀ v, MeasurableSet (P v)) (q : Fin 2 → ℤ) :
    ∫⁻ x, block s P q x = ENNReal.ofReal (1 / s ^ 2) * volume (P (boxClass N q)) := by
  have h1 : Measurable fun x : Plane => (P (boxClass N q)).indicator (1 : Plane → ℝ≥0∞) x :=
    measurable_one.indicator (hP _)
  have h2 : Measurable fun x : Plane =>
      (P (boxClass N q)).indicator (1 : Plane → ℝ≥0∞) (x - corner s q) :=
    h1.comp (measurable_id.sub_const _)
  unfold block
  rw [lintegral_const_mul _ h2,
    lintegral_sub_right_eq_self fun x => (P (boxClass N q)).indicator (1 : Plane → ℝ≥0∞) x,
    lintegral_indicator_one (hP _)]

theorem lintegral_block_le_one (hs : 0 < s) (hP : ∀ v, MeasurableSet (P v)) (hPs : ∀ v, P v ⊆ cell s)
    (q : Fin 2 → ℤ) : ∫⁻ x, block s P q x ≤ 1 := by
  rw [lintegral_block hs hP]
  calc _ ≤ ENNReal.ofReal (1 / s ^ 2) * volume (cell s) := by gcongr; exact hPs _
    _ = 1 := by
        rw [LoopBounds.volume_cell hs, ← ENNReal.ofReal_mul (by positivity),
          one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

/-- New names and lifts for the placed points. -/
theorem exists_relabel [DecidableEq ι] (q q' : U → Fin 2 → ℤ) (π : Equiv.Perm U)
    (h : ∀ k, boxClass N (q' k) = boxClass N (q (π k))) :
    ∃ (σ : Equiv.Perm ι) (u : ι → Fin 2 → ℤ),
      (∀ (L r₀ : ℝ), L = N * s → ∀ y, exclusionDensity L r₀ (placed s P κ f q')
        (fun i => y (σ i) + period L (u i)) = exclusionDensity L r₀ (placed s P κ f q) y) ∧
      ∀ y : ι → Plane, ∑ i, (y (σ i) + period (N * s) (u i)) 0 =
        ∑ i, y i 0 + s * ∑ k, ((q' k 0 : ℝ) - q k 0) := by
  classical
  choose w hw using fun k => exists_eq_add_mul (h k).symm
  have hσ1 : ∀ k, π.viaFintypeEmbedding κ (κ k) = κ (π k) := fun k =>
    Equiv.Perm.viaFintypeEmbedding_apply_image π κ k
  have hσ2 : ∀ i ∉ Set.range κ, π.viaFintypeEmbedding κ i = i := fun i hi =>
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range π κ hi
  refine ⟨π.viaFintypeEmbedding κ, Function.extend κ w 0, ?_, fun y => ?_⟩
  · rintro L r₀ rfl y
    refine exclusionDensity_comp _ r₀ _ _ (fun i x => ?_) y
    by_cases hi : i ∈ Set.range κ
    · obtain ⟨k, rfl⟩ := hi
      rw [hσ1, placed_apply, placed_apply, κ.injective.extend_apply, block, block, h k]
      congr 2
      have : q' k = fun l => q (π k) l + N * w k l := funext (hw k)
      rw [this, corner_add]
      abel
    · rw [hσ2 i hi, placed_of_notMem _ hi, placed_of_notMem _ hi, Function.extend_apply' _ _ _ hi,
        Pi.zero_apply, LoopBounds.period_zero, add_zero]
  · simp only [PiLp.add_apply, Finset.sum_add_distrib]
    rw [Equiv.sum_comp (π.viaFintypeEmbedding κ) fun i => y i 0]
    congr 1
    have h1 : ∑ i, period (N * s) (Function.extend κ w 0 i) 0 = ∑ k, period (N * s) (w k) 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map κ)), Finset.sum_map]
      · simp only [κ.injective.extend_apply]
      · intro i _ hi
        have hi' : ¬∃ k, κ k = i := by simpa using hi
        rw [Function.extend_apply' _ _ _ hi', Pi.zero_apply, LoopBounds.period_zero]
        rfl
    have h2 : ∑ k, (q k 0 : ℝ) = ∑ k, (q (π k) 0 : ℝ) := (Equiv.sum_comp π fun k => (q k 0 : ℝ)).symm
    rw [h1, Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hw k 0]
    simp only [period]
    push_cast; ring

end

end BoseGas2D.Gas.Choice
