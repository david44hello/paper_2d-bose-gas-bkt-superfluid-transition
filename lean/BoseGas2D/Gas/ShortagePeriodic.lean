-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Shortage: integrals over one more particle, and over the cell

Integrals over the configurations of `n + 1` particles are integrals over the first particle and over
the others. Integrals of periodic functions over the cell do not change under shifts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

/-! ### One more particle -/

/-- The first position and the others. -/
def consEquiv (n : ℕ) : (Fin n → Plane) × Plane ≃ᵐ (Fin (n + 1) → Plane) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0).symm

theorem consEquiv_apply {n : ℕ} (X : Fin n → Plane) (z : Plane) :
    consEquiv n (X, z) = Fin.cons z X := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0).symm (z, X) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem measurePreserving_consEquiv (n : ℕ) : MeasurePreserving (consEquiv n) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0).symm.comp
    Measure.measurePreserving_swap

theorem ae_cons {n : ℕ} {P : (Fin (n + 1) → Plane) → Prop} (hP : ∀ᵐ Y, P Y) :
    ∀ᵐ X : Fin n → Plane, ∀ᵐ z : Plane, P (Fin.cons z X) := by
  have h := Measure.ae_ae_of_ae_prod ((measurePreserving_consEquiv n).quasiMeasurePreserving.ae hP)
  simpa only [consEquiv_apply] using h

theorem preimage_cells (n : ℕ) (L : ℝ) :
    consEquiv n ⁻¹' cells (Fin (n + 1)) L = cells (Fin n) L ×ˢ cell L := by
  ext ⟨X, z⟩
  simp [cells, consEquiv_apply, Fin.forall_fin_succ, and_comm]

theorem measurableSet_cells (n : ℕ) (L : ℝ) : MeasurableSet (cells (Fin n) L) := by
  unfold cells
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (Unfold.measurableSet_cell L).preimage (measurable_pi_apply i)

theorem volume_cells {L : ℝ} (hL : 0 < L) (n : ℕ) :
    volume (cells (Fin n) L) = ENNReal.ofReal (L ^ 2) ^ n := by
  have h : cells (Fin n) L = univ.pi fun _ => cell L := by ext; simp [cells]
  rw [h, volume_pi_pi]
  simp [Unfold.volume_cell hL]

theorem integrableOn_prod {n : ℕ} {L : ℝ} {F : (Fin (n + 1) → Plane) → ℝ}
    (hF : IntegrableOn F (cells (Fin (n + 1)) L)) :
    Integrable (fun p : (Fin n → Plane) × Plane => F (Fin.cons p.2 p.1))
      ((volume.restrict (cells (Fin n) L)).prod (volume.restrict (cell L))) := by
  have h := ((measurePreserving_consEquiv n).integrableOn_comp_preimage
    (consEquiv n).measurableEmbedding).2 hF
  rw [preimage_cells, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  refine h.congr (ae_of_all _ fun p => ?_)
  rw [Function.comp_apply, ← Prod.mk.eta (p := p), consEquiv_apply]

theorem integral_cells_cons {n : ℕ} {L : ℝ} {F : (Fin (n + 1) → Plane) → ℝ}
    (hF : IntegrableOn F (cells (Fin (n + 1)) L)) :
    ∫ Y in cells (Fin (n + 1)) L, F Y =
      ∫ X in cells (Fin n) L, ∫ z in cell L, F (Fin.cons z X) := by
  rw [← (measurePreserving_consEquiv n).setIntegral_preimage_emb (consEquiv n).measurableEmbedding,
    preimage_cells, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← integral_prod _ (integrableOn_prod hF)]
  exact integral_congr_ae (ae_of_all _ fun p => congrArg F (consEquiv_apply p.1 p.2))

theorem isFiniteMeasure_cell {L : ℝ} (hL : 0 < L) :
    IsFiniteMeasure ((volume : Measure Plane).restrict (cell L)) :=
  isFiniteMeasure_restrict.2 (by rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_ne_top)

theorem volume_real_cell {L : ℝ} (hL : 0 < L) : (volume : Measure Plane).real (cell L) = L ^ 2 := by
  rw [Measure.real, Unfold.volume_cell hL, ENNReal.toReal_ofReal (by positivity)]

theorem integrableOn_cell {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : IntegrableOn f (cell L) :=
  Measure.integrableOn_of_bounded (M := M) (by rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_ne_top)
    hf.aestronglyMeasurable (ae_of_all _ hM)

/-- The integral of a periodic function over the cell does not change under a shift. -/
theorem lintegral_cell_shift {L : ℝ} (hL : 0 < L) {f : Plane → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ x u, f (x + period L u) = f x) (a : Plane) :
    ∫⁻ z in cell L, f (z - a) = ∫⁻ z in cell L, f z := by
  have hc := Unfold.measurableSet_cell L
  have hi : Measurable ((cell L).indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hc
  have h1 : ∫⁻ z in cell L, f (z - a) = ∫⁻ z, (cell L).indicator 1 (z + a) * f z := by
    rw [← lintegral_indicator hc, ← lintegral_add_right_eq_self _ a]
    refine lintegral_congr fun z => ?_
    by_cases h : z + a ∈ cell L <;> simp [h]
  rw [h1, Unfold.lintegral_plane_eq hL, ← lintegral_tsum fun u => by fun_prop]
  refine lintegral_congr fun z => ?_
  simp_rw [hp, ENNReal.tsum_mul_right]
  have h2 : ∀ u, z + period L u + a ∈ cell L ↔ (fun i => ⌊(z + a) i / L⌋) = -u := by
    intro u
    rw [← Unfold.sub_period_mem_cell_iff hL, Unfold.period_neg, sub_neg_eq_add, add_right_comm]
  rw [tsum_eq_single (-fun i => ⌊(z + a) i / L⌋)]
  · rw [indicator_of_mem ((h2 _).2 (neg_neg _).symm), Pi.one_apply, one_mul]
  · intro u hu
    refine indicator_of_notMem (fun h => hu ?_) _
    rw [(h2 u).1 h, neg_neg]

theorem integral_cell_shift {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hp : ∀ x u, f (x + period L u) = f x) (a : Plane) :
    ∫ z in cell L, f (z - a) = ∫ z in cell L, f z := by
  have hi : IntegrableOn (fun z => f (z - a)) (cell L) :=
    integrableOn_cell hL (hf.comp (measurable_id.sub_const a)) fun x => hM (x - a)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (integrableOn_cell hL hf hM)]
  rw [lintegral_cell_shift hL (f := fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal
      (fun x u => by rw [hp]) a,
    lintegral_cell_shift hL (f := fun x => ENNReal.ofReal (-f x)) hf.neg.ennreal_ofReal
      (fun x u => by rw [hp]) a]

/-! ### The torus norm -/

theorem torusNorm_le (L : ℝ) (z : Plane) (u : Fin 2 → ℤ) : torusNorm L z ≤ ‖z + period L u‖ :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ u

theorem lipschitz_torusNorm (L : ℝ) : LipschitzWith 1 (torusNorm L) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun u => ?_
  rw [sub_le_iff_le_add]
  refine (torusNorm_le L x u).trans ?_
  have h : x + period L u = (y + period L u) + (x - y) := by abel
  rw [h, dist_eq_norm]
  exact norm_add_le _ _

/-- The shortest distance on the torus is attained. -/
theorem exists_torusNorm_eq {L : ℝ} (hL : 0 < L) (z : Plane) :
    ∃ u, torusNorm L z = ‖z + period L u‖ := by
  refine ⟨-fun i => round (z i / L), le_antisymm (torusNorm_le L z _) (le_ciInf fun u => ?_)⟩
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := round_le (z i / L) (-u i)
  have h1 : ∀ n : ℤ, |z i / L - n| * L = |z i - L * n| := fun n => by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
    congr 1
    field_simp
  have h2 := mul_le_mul_of_nonneg_right h hL.le
  rw [h1, h1] at h2
  simp only [PiLp.add_apply, Unfold.period_apply, Pi.neg_apply, Real.norm_eq_abs]
  push_cast at h2 ⊢
  rw [mul_neg, ← sub_eq_add_neg]
  rw [mul_neg, sub_neg_eq_add] at h2
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

end BoseGas2D.Gas.Shortage
