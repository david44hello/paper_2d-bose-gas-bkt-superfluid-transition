-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.VariationalDefs
public import BoseGas2D.Gas.Trotter

/-!
# Sums over the lattice and integrals over the cell

An integral over all configurations in the plane is the integral over the cell of the sum over the
lattice translates. The sum of the translates of the free kernel is bounded uniformly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Peierls

variable {ι : Type*} [Fintype ι]

/-- The lattice vector of a configuration. -/
def lat (L : ℝ) (u : ι → Fin 2 → ℤ) : ι → Plane := fun i => period L (u i)

omit [Fintype ι] in
theorem lat_apply (L : ℝ) (u : ι → Fin 2 → ℤ) (i : ι) (k : Fin 2) :
    lat L u i k = L * (u i k : ℝ) := rfl

omit [Fintype ι] in
theorem lat_neg (L : ℝ) (u : ι → Fin 2 → ℤ) : lat L (-u) = -lat L u := by
  funext i; ext k; simp [lat, period]

omit [Fintype ι] in
theorem lat_add (L : ℝ) (u v : ι → Fin 2 → ℤ) : lat L (u + v) = lat L u + lat L v := by
  funext i; ext k; simp [lat, period, mul_add]

omit [Fintype ι] in
theorem lat_comp (L : ℝ) (u : ι → Fin 2 → ℤ) (π : Equiv.Perm ι) :
    lat L u ∘ π = lat L (u ∘ π) := rfl

theorem measurableSet_cells (L : ℝ) : MeasurableSet (cells ι L) := by
  have h : cells ι L = ⋂ i, ⋂ k : Fin 2, (fun X : ι → Plane => X i k) ⁻¹' Ico 0 L := by
    ext X; simp [cells, cell]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun k =>
    (by fun_prop : Measurable fun X : ι → Plane => X i k) measurableSet_Ico

theorem norm_le_of_mem_cell {L : ℝ} {x : Plane} (hx : x ∈ cell L) : ‖x‖ ≤ 2 * L := by
  have h0 := hx 0
  have h1 := hx 1
  have hL : 0 ≤ L := h0.1.trans h0.2.le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

theorem volume_cells_ne_top (L : ℝ) : volume (cells ι L) ≠ ∞ := by
  rcases lt_or_ge L 0 with hL | hL
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · have : cells ι L ⊆ Metric.closedBall 0 0 := fun X _ => by
        rw [Subsingleton.elim X 0]; simp
      exact ((Metric.isBounded_closedBall.subset this).measure_lt_top).ne
    · have : cells ι L = ∅ := by
        ext X
        simp only [cells, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        have := h i 0
        linarith [this.1, this.2]
      simp [this]
  · have : cells ι L ⊆ Metric.closedBall 0 (2 * L) := fun X hX => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
      exact fun i => norm_le_of_mem_cell (hX i)
    exact ((Metric.isBounded_closedBall.subset this).measure_lt_top).ne

instance (L : ℝ) : IsFiniteMeasure ((volume : Measure (ι → Plane)).restrict (cells ι L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (volume_cells_ne_top L).lt_top⟩

theorem volume_cells_pos {L : ℝ} (hL : 0 < L) : 0 < volume (cells ι L) := by
  have hsub : {X : ι → Plane | ∀ i k, X i k ∈ Ioo 0 L} ⊆ cells ι L :=
    fun X hX i k => Ioo_subset_Ico_self (hX i k)
  have hopen : IsOpen {X : ι → Plane | ∀ i k, X i k ∈ Ioo 0 L} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_Ioo.preimage (by fun_prop)
  have hne : {X : ι → Plane | ∀ i k, X i k ∈ Ioo 0 L}.Nonempty :=
    ⟨fun _ => WithLp.toLp 2 fun _ => L / 2, fun i k => by simpa using hL⟩
  exact (hopen.measure_pos volume hne).trans_le (measure_mono hsub)

/-! ### The translates of the cell -/

/-- The translate of the cell by a lattice vector. -/
def tile (ι : Type*) (L : ℝ) (u : ι → Fin 2 → ℤ) : Set (ι → Plane) := {Y | Y - lat L u ∈ cells ι L}

theorem measurableSet_tile (L : ℝ) (u : ι → Fin 2 → ℤ) : MeasurableSet (tile ι L u) :=
  (measurable_id.sub_const (lat L u)) (measurableSet_cells L)

omit [Fintype ι] in
theorem iUnion_tile {L : ℝ} (hL : 0 < L) : ⋃ u, tile ι L u = univ := by
  refine eq_univ_of_forall fun Y => mem_iUnion.2 ⟨fun i k => ⌊Y i k / L⌋, fun i k => ?_⟩
  have h1 := Int.floor_le (Y i k / L)
  have h2 := Int.lt_floor_add_one (Y i k / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  change Y i k - L * (⌊Y i k / L⌋ : ℝ) ∈ Ico 0 L
  constructor <;> nlinarith

omit [Fintype ι] in
theorem disjoint_tile {L : ℝ} (hL : 0 < L) : Pairwise (Function.onFun Disjoint (tile ι L)) := by
  intro u v huv
  refine disjoint_left.2 fun Y hu hv => huv ?_
  funext i k
  have h1 : Y i k - L * (u i k : ℝ) ∈ Ico 0 L := hu i k
  have h2 : Y i k - L * (v i k : ℝ) ∈ Ico 0 L := hv i k
  have h3 : (u i k : ℝ) - v i k < 1 := by
    by_contra hne
    nlinarith [h1.1, h2.2, not_lt.1 hne]
  have h4 : (v i k : ℝ) - u i k < 1 := by
    by_contra hne
    nlinarith [h2.1, h1.2, not_lt.1 hne]
  have h5 : u i k - v i k < 1 := by exact_mod_cast h3
  have h6 : v i k - u i k < 1 := by exact_mod_cast h4
  omega

omit [Fintype ι] in
theorem preimage_tile (L : ℝ) (u : ι → Fin 2 → ℤ) :
    (fun Y : ι → Plane => Y + lat L u) ⁻¹' tile ι L u = cells ι L := by
  ext Y
  simp [tile]

/-- Unfolding for nonnegative functions. -/
theorem lintegral_unfold {L : ℝ} (hL : 0 < L) (F : (ι → Plane) → ℝ≥0∞) :
    ∫⁻ Y, F Y = ∑' u, ∫⁻ Y in cells ι L, F (Y + lat L u) := by
  rw [← setLIntegral_univ, ← iUnion_tile hL,
    lintegral_iUnion (measurableSet_tile L) (disjoint_tile hL)]
  refine tsum_congr fun u => ?_
  rw [← preimage_tile L u, (measurePreserving_add_right volume
    (lat L u)).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)]

/-- Unfolding for integrable functions. -/
theorem hasSum_unfold {L : ℝ} (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : Integrable F) :
    HasSum (fun u => ∫ Y in cells ι L, F (Y + lat L u)) (∫ Y, F Y) := by
  have h := hasSum_integral_iUnion (measurableSet_tile (ι := ι) L) (disjoint_tile hL)
    (hF.integrableOn (s := ⋃ u, tile ι L u))
  rw [iUnion_tile hL, setIntegral_univ] at h
  refine h.congr_fun fun u => ?_
  rw [← preimage_tile L u, (measurePreserving_add_right volume (lat L u)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _)]

/-- Unfolding with the sum inside the integral. -/
theorem integral_tsum_unfold {L : ℝ} (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : Integrable F) :
    ∫ Y in cells ι L, ∑' u, F (Y + lat L u) = ∫ Y, F Y := by
  rw [integral_tsum, (hasSum_unfold hL hF).tsum_eq]
  · exact fun u => ((measurePreserving_add_right volume (lat L u)).integrable_comp_of_integrable
      hF).aestronglyMeasurable.restrict
  · rw [← lintegral_unfold hL fun Y => ‖F Y‖ₑ]
    exact hF.2.ne

end BoseGas2D.Gas.Peierls
