-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceMarginal
public import BoseGas2D.Gas.ChoicePlaced
public import BoseGas2D.Gas.ChoiceFold

/-!
# The integral over one placed point

A small part of the cell is lost: the complement of the set `P v`, and the disks around the other points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Choice

open Planar

/-- The sets `P v` fill the cells up to the part `τ`, and stay away from the boundary. -/
structure IsShape {N : ℕ} (s r₀ τ : ℝ) (P : Vertex N → Set Plane) : Prop where
  measurable : ∀ v, MeasurableSet (P v)
  subset : ∀ v, P v ⊆ core s r₀
  large : ∀ v, volume (cell s \ P v) ≤ ENNReal.ofReal (τ * s ^ 2)

variable {ι : Type} [Fintype ι] {N K : ℕ} {s r₀ τ η : ℝ} {P : Vertex N → Set Plane}
  {h : ι → Plane → ℝ≥0∞}

/-- The part of a cell that is lost for a placed point. -/
def lost (N : ℕ) (s r₀ : ℝ) (P : Vertex N → Set Plane) (A : Finset ι) (y : ι → Plane)
    (q : Fin 2 → ℤ) : Set Plane :=
  {a | a ∈ planeBox s q ∧ ¬(a - corner s q ∈ P (boxClass N q) ∧
    ∀ i ∈ A, r₀ < torusNorm (N * s) (a - y i))}

theorem volume_lost_le (hN : 1 ≤ N) (hs : 0 < s) (hr : 0 < r₀) (hrs : r₀ ≤ s) (hτ : 0 ≤ τ)
    (hP : IsShape s r₀ τ P) (hK : IsSparse N K s h) (hη : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2)
    (A : Finset ι) (y : ι → Plane) (hy : ∀ i ∈ A, h i (y i) ≠ 0) (q : Fin 2 → ℤ) :
    volume (lost N s r₀ P A y q) ≤ ENNReal.ofReal (η * s ^ 2) := by
  have h1 : lost N s r₀ P A y q ⊆ (fun a => a - corner s q) ⁻¹' (cell s \ P (boxClass N q)) ∪
      {x | x ∈ planeBox s q ∧ ∃ i ∈ A, torusNorm (N * s) (x - y i) ≤ r₀} := by
    rintro a ⟨ha, hn⟩
    by_cases hp : a - corner s q ∈ P (boxClass N q)
    · right
      refine ⟨ha, ?_⟩
      by_contra hc
      push Not at hc
      exact hn ⟨hp, hc⟩
    · exact .inl ⟨mem_planeBox_iff.1 ha, hp⟩
  have h2 : volume ((fun a => a - corner s q) ⁻¹' (cell s \ P (boxClass N q))) =
      volume (cell s \ P (boxClass N q)) := by
    simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-corner s q) _
  calc _ ≤ _ := measure_mono h1
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (τ * s ^ 2) + ENNReal.ofReal (K * (16 * r₀ ^ 2)) := by
        rw [h2]
        exact add_le_add (hP.large _) (volume_conflict_le hN hs hr hrs hK A y hy q)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal hη

theorem volume_planeBox (hs : 0 < s) (q : Fin 2 → ℤ) :
    volume (planeBox s q) = ENNReal.ofReal (s ^ 2) := by
  have h1 : planeBox s q = (fun a => a - corner s q) ⁻¹' cell s := by
    ext a; exact mem_planeBox_iff
  have h2 : volume ((fun a => a - corner s q) ⁻¹' cell s) = volume (cell s) := by
    simpa only [sub_eq_add_neg] using measure_preimage_add_right volume (-corner s q) _
  rw [h1, h2, LoopBounds.volume_cell hs]

theorem measurableSet_lost (hP : IsShape s r₀ τ P) (A : Finset ι) (y : ι → Plane) (q : Fin 2 → ℤ) :
    MeasurableSet (lost N s r₀ P A y q) := by
  refine (measurableSet_planeBox s q).inter (MeasurableSet.inter ?_ ?_).compl
  · exact (hP.measurable _).preimage (measurable_id.sub_const _)
  · have : {a : Plane | ∀ i ∈ A, r₀ < torusNorm (N * s) (a - y i)} =
        ⋂ i ∈ A, (fun a => torusNorm (N * s) (a - y i)) ⁻¹' Ioi r₀ := by ext; simp
    change MeasurableSet {a : Plane | ∀ i ∈ A, r₀ < torusNorm (N * s) (a - y i)}
    rw [this]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_Ioi.preimage
      ((measurable_torusNorm _).comp (measurable_id.sub_const _))

/-- The mass of one placed point. -/
theorem le_lintegral_away_block (hN : 1 ≤ N) (hs : 0 < s) (hr : 0 < r₀) (hrs : r₀ ≤ s) (hτ : 0 ≤ τ)
    (hP : IsShape s r₀ τ P) (hK : IsSparse N K s h) (hη : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2)
    (A : Finset ι) (y : ι → Plane) (hy : ∀ i ∈ A, h i (y i) ≠ 0) (q : Fin 2 → ℤ) :
    ENNReal.ofReal (1 - η) ≤ ∫⁻ a, away (N * s) r₀ A y a * block s P q a := by
  have hη0 : 0 ≤ η := by
    by_contra hc
    push Not at hc
    have : 0 ≤ τ * s ^ 2 + K * (16 * r₀ ^ 2) := by positivity
    nlinarith [sq_pos_of_pos hs]
  have h1 := volume_lost_le hN hs hr hrs hτ hP hK hη A y hy q
  set G := planeBox s q \ lost N s r₀ P A y q with hG
  have hGm : MeasurableSet G := (measurableSet_planeBox s q).diff (measurableSet_lost hP A y q)
  have h2 : ENNReal.ofReal ((1 - η) * s ^ 2) ≤ volume G := by
    have h3 : volume (planeBox s q) ≤ volume G + volume (lost N s r₀ P A y q) := by
      rw [hG, ← measure_diff_add_inter _ (measurableSet_lost hP A y q)]
      gcongr
      exact inter_subset_right
    rw [volume_planeBox hs] at h3
    rw [show (1 - η) * s ^ 2 = s ^ 2 - η * s ^ 2 by ring, ENNReal.ofReal_sub _ (by positivity)]
    exact tsub_le_iff_right.2 (h3.trans (by gcongr))
  have hval : ∀ a ∈ G, away (N * s) r₀ A y a * block s P q a = ENNReal.ofReal (1 / s ^ 2) := by
    rintro a ⟨ha, hn⟩
    have : a - corner s q ∈ P (boxClass N q) ∧ ∀ i ∈ A, r₀ < torusNorm (N * s) (a - y i) := by
      by_contra hc
      exact hn ⟨ha, hc⟩
    rw [away_eq_one this.2, block_eq this.1, one_mul]
  calc ENNReal.ofReal (1 - η) = ENNReal.ofReal (1 / s ^ 2) * ENNReal.ofReal ((1 - η) * s ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / s ^ 2) * volume G := by gcongr
    _ = ∫⁻ _ in G, ENNReal.ofReal (1 / s ^ 2) := by rw [setLIntegral_const]
    _ = ∫⁻ a in G, away (N * s) r₀ A y a * block s P q a :=
        (setLIntegral_congr_fun hGm hval).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- The mass of one placed point with two positions. -/
theorem le_lintegral_two_blocks {n : ℕ} {h : Fin n → Plane → ℝ≥0∞} (hN : 1 ≤ N) (hs : 0 < s)
    (hr : 0 < r₀) (hrs : r₀ ≤ s) (hτ : 0 ≤ τ) (hP : IsShape s r₀ τ P) (hK : IsSparse N K s h)
    (hη : τ * s ^ 2 + K * (16 * r₀ ^ 2) ≤ η * s ^ 2) (hη1 : η ≤ 1 / 16) (y : Fin n → Plane)
    (hy : ∀ i, h i (y i) ≠ 0) (q q' : Fin 2 → ℤ) (z : Plane) {C : Set Plane} (hCm : MeasurableSet C)
    (hC : ∀ x ∈ C, x ∈ planeBox s q ∧ x + z ∈ planeBox s q')
    (hCv : ENNReal.ofReal (s ^ 2 / 4) ≤ volume C) :
    ENNReal.ofReal (1 / 8) ≤ ∫⁻ x in C, (block s P q x * block s P q' (x + z)) ^ (1 / 2 : ℝ) *
      (clear (N * s) r₀ x y * clear (N * s) r₀ (x + z) y) := by
  have hη0 : 0 ≤ η := by
    by_contra hc
    push Not at hc
    have : 0 ≤ τ * s ^ 2 + K * (16 * r₀ ^ 2) := by positivity
    nlinarith [sq_pos_of_pos hs]
  have h1 := volume_lost_le hN hs hr hrs hτ hP hK hη Finset.univ y (fun i _ => hy i) q
  have h1' := volume_lost_le hN hs hr hrs hτ hP hK hη Finset.univ y (fun i _ => hy i) q'
  set B := lost N s r₀ P Finset.univ y q
  set B' := (fun x => x + z) ⁻¹' lost N s r₀ P Finset.univ y q' with hB'
  have h2 : volume B' ≤ ENNReal.ofReal (η * s ^ 2) := by
    rw [hB', measure_preimage_add_right]; exact h1'
  have hBm : MeasurableSet B := measurableSet_lost hP _ y q
  have hBm' : MeasurableSet B' := (measurableSet_lost hP _ y q').preimage (measurable_id.add_const z)
  set G := C \ (B ∪ B') with hG
  have hGm : MeasurableSet G := hCm.diff (hBm.union hBm')
  have h3 : ENNReal.ofReal (1 / 8 * s ^ 2) ≤ volume G := by
    have h4 : volume C ≤ volume G + volume (B ∪ B') := by
      rw [hG, ← measure_diff_add_inter C (hBm.union hBm')]
      gcongr
      exact inter_subset_right
    have h5 : volume (B ∪ B') ≤ ENNReal.ofReal (2 * (η * s ^ 2)) := by
      rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (measure_union_le _ _).trans (add_le_add h1 h2)
    have h6 : ENNReal.ofReal (s ^ 2 / 4 - 2 * (η * s ^ 2)) ≤ volume G := by
      rw [ENNReal.ofReal_sub _ (by positivity)]
      exact tsub_le_iff_right.2 ((hCv.trans h4).trans (by gcongr))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h6
    nlinarith [sq_pos_of_pos hs]
  have hval : ∀ x ∈ G, (block s P q x * block s P q' (x + z)) ^ (1 / 2 : ℝ) *
      (clear (N * s) r₀ x y * clear (N * s) r₀ (x + z) y) = ENNReal.ofReal (1 / s ^ 2) := by
    rintro x ⟨hx, hn⟩
    have g1 : x - corner s q ∈ P (boxClass N q) ∧
        ∀ i ∈ Finset.univ, r₀ < torusNorm (N * s) (x - y i) := by
      by_contra hc
      exact hn (.inl ⟨(hC x hx).1, hc⟩)
    have g2 : x + z - corner s q' ∈ P (boxClass N q') ∧
        ∀ i ∈ Finset.univ, r₀ < torusNorm (N * s) (x + z - y i) := by
      by_contra hc
      exact hn (.inr ⟨(hC x hx).2, hc⟩)
    have e1 : clear (N * s) r₀ x y = 1 := away_eq_one g1.2
    have e2 : clear (N * s) r₀ (x + z) y = 1 := away_eq_one g2.2
    rw [e1, e2, block_eq g1.1, block_eq g2.1, sqrt_mul_self, one_mul, mul_one]
  calc ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / s ^ 2) * ENNReal.ofReal (1 / 8 * s ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; field_simp
    _ ≤ ENNReal.ofReal (1 / s ^ 2) * volume G := by gcongr
    _ = ∫⁻ _ in G, ENNReal.ofReal (1 / s ^ 2) := by rw [setLIntegral_const]
    _ = ∫⁻ x in G, _ := (setLIntegral_congr_fun hGm hval).symm
    _ ≤ _ := lintegral_mono_set diff_subset

end BoseGas2D.Gas.Choice
