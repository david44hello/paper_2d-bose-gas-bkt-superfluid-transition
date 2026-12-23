-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LocalEnergyBox

/-!
# Integration over one particle first

The integral over all configurations is an integral over the position of one particle for fixed
positions of the others. The inequality for one particle is integrated and summed over all particles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LocalEnergy

theorem cells_eq_pi (ι : Type*) (L : ℝ) : cells ι L = univ.pi fun _ => cell L := by
  ext X; simp [cells]

theorem measurableSet_cells (ι : Type*) [Countable ι] (L : ℝ) : MeasurableSet (cells ι L) := by
  rw [cells_eq_pi]
  exact MeasurableSet.univ_pi fun _ => LoopBounds.measurableSet_cell L

theorem isBounded_cells (ι : Type*) [Fintype ι] (L : ℝ) : Bornology.IsBounded (cells ι L) := by
  rw [cells_eq_pi]
  exact Bornology.IsBounded.pi fun _ => isBounded_cell L

/-! ### Splitting off one particle -/

/-- The configuration with the point `x` at the place `i` and the points `Y` at the other places. -/
def insert {n : ℕ} (i : Fin (n + 1)) (x : Plane) (Y : Fin n → Plane) : Fin (n + 1) → Plane :=
  i.insertNth x Y

@[simp] theorem insert_same {n : ℕ} (i : Fin (n + 1)) (x : Plane) (Y : Fin n → Plane) :
    insert i x Y i = x := by simp [insert]

@[simp] theorem insert_succAbove {n : ℕ} (i : Fin (n + 1)) (x : Plane) (Y : Fin n → Plane)
    (j : Fin n) : insert i x Y (i.succAbove j) = Y j := by simp [insert]

theorem insert_eq_update {n : ℕ} (i : Fin (n + 1)) (x : Plane) (Y : Fin n → Plane) :
    insert i x Y = Function.update (insert i 0 Y) i x := by
  unfold insert; rw [Fin.update_insertNth]

theorem measurePreserving_insert {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (fun p : Plane × (Fin n → Plane) => insert i p.1 p.2)
      (volume.prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) i).symm

theorem measurableEmbedding_insert {n : ℕ} (i : Fin (n + 1)) :
    MeasurableEmbedding fun p : Plane × (Fin n → Plane) => insert i p.1 p.2 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) i).symm.measurableEmbedding

theorem preimage_cells {n : ℕ} (i : Fin (n + 1)) (L : ℝ) :
    (fun p : Plane × (Fin n → Plane) => insert i p.1 p.2) ⁻¹' cells (Fin (n + 1)) L =
      cell L ×ˢ cells (Fin n) L := by
  ext p
  simp [cells, i.forall_iff_succAbove]

theorem integrable_insert {n : ℕ} (i : Fin (n + 1)) {L : ℝ} {G : (Fin (n + 1) → Plane) → ℝ}
    (hG : IntegrableOn G (cells (Fin (n + 1)) L)) :
    Integrable (fun p : Plane × (Fin n → Plane) => G (insert i p.1 p.2))
      ((volume.restrict (cell L)).prod (volume.restrict (cells (Fin n) L))) := by
  rw [Measure.prod_restrict, ← preimage_cells i]
  exact ((measurePreserving_insert i).integrableOn_comp_preimage (measurableEmbedding_insert i)).2 hG

/-- Fubini's theorem with one particle in the inner integral. -/
theorem integral_cells_insert {n : ℕ} (i : Fin (n + 1)) {L : ℝ} {G : (Fin (n + 1) → Plane) → ℝ}
    (hG : IntegrableOn G (cells (Fin (n + 1)) L)) :
    ∫ X in cells (Fin (n + 1)) L, G X =
      ∫ Y in cells (Fin n) L, ∫ x in cell L, G (insert i x Y) := by
  rw [← (measurePreserving_insert i).setIntegral_preimage_emb (measurableEmbedding_insert i),
    preimage_cells, ← Measure.prod_restrict]
  exact integral_prod_symm _ (integrable_insert i hG)

theorem integrableOn_insert {n : ℕ} (i : Fin (n + 1)) {L : ℝ} {G : (Fin (n + 1) → Plane) → ℝ}
    (hG : IntegrableOn G (cells (Fin (n + 1)) L)) :
    IntegrableOn (fun Y => ∫ x in cell L, G (insert i x Y)) (cells (Fin n) L) :=
  (integrable_insert i hG).integral_prod_right

/-! ### Partial derivatives -/

/-- The square of the gradient in the position of the particle `i`. -/
def partialSq {n : ℕ} (f : (Fin n → Plane) → ℝ) (i : Fin n) (X : Fin n → Plane) : ℝ :=
  ∑ k : Fin 2, (fderiv ℝ f X (Pi.single i (EuclideanSpace.single k 1))) ^ 2

theorem gradSq_eq {n : ℕ} (f : (Fin n → Plane) → ℝ) (X : Fin n → Plane) :
    gradSq f X = ∑ i, partialSq f i X := rfl

theorem partialSq_nonneg {n : ℕ} (f : (Fin n → Plane) → ℝ) (i : Fin n) (X : Fin n → Plane) :
    0 ≤ partialSq f i X := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_partialSq {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    Continuous (partialSq f i) := by
  have := hf.continuous_fderiv one_ne_zero
  unfold partialSq
  fun_prop

theorem norm_sq_dual (φ : Plane →L[ℝ] ℝ) :
    ‖φ‖ ^ 2 = ∑ k : Fin 2, (φ (EuclideanSpace.single k 1)) ^ 2 := by
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual φ
  simp only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs, sq_abs] at h
  exact h

theorem comp_insert_eq {n : ℕ} (f : (Fin (n + 1) → Plane) → ℝ) (i : Fin (n + 1))
    (Y : Fin n → Plane) :
    (fun x => f (insert i x Y)) = fun x => f (Function.update (insert i 0 Y) i x) :=
  funext fun x => congrArg f (insert_eq_update i x Y)

theorem contDiff_insert {n : ℕ} {f : (Fin (n + 1) → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin (n + 1)) (Y : Fin n → Plane) : ContDiff ℝ 1 fun x => f (insert i x Y) := by
  rw [comp_insert_eq]
  exact hf.comp (contDiff_update 1 _ i)

theorem norm_fderiv_insert {n : ℕ} {f : (Fin (n + 1) → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (i : Fin (n + 1)) (Y : Fin n → Plane) (x : Plane) :
    ‖fderiv ℝ (fun x => f (insert i x Y)) x‖ ^ 2 = partialSq f i (insert i x Y) := by
  have h0 := hasFDerivAt_update (𝕜 := ℝ) (E := fun _ : Fin (n + 1) => Plane) (insert i 0 Y) (i := i) x
  have h1 := ((hf.differentiable one_ne_zero
    (Function.update (insert i 0 Y) i x)).hasFDerivAt).comp x h0
  have h2 : fderiv ℝ (fun x => f (Function.update (insert i 0 Y) i x)) x = _ := h1.fderiv
  rw [comp_insert_eq, insert_eq_update i x Y, h2, norm_sq_dual]
  unfold partialSq
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.comp_apply]
  congr 3
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-! ### All particles -/

open Classical in
/-- The indicator of the event that the particle `i` shares its box. -/
def sharedAt (L : ℝ) (k : ℕ) {n : ℕ} (i : Fin n) (X : Fin n → Plane) : ℝ :=
  if ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i) then 1 else 0

theorem crowded_eq (L : ℝ) (k : ℕ) {n : ℕ} (X : Fin n → Plane) :
    (crowded L k X : ℝ) = ∑ i, sharedAt L k i X := by
  unfold crowded sharedAt
  rw [Finset.sum_boole]

theorem abs_sharedAt_le (L : ℝ) (k : ℕ) {n : ℕ} (i : Fin n) (X : Fin n → Plane) :
    |sharedAt L k i X| ≤ 1 := by unfold sharedAt; split_ifs <;> simp

theorem measurable_sharedAt (L : ℝ) (k : ℕ) {n : ℕ} (i : Fin n) : Measurable (sharedAt L k i) := by
  unfold sharedAt
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {X : Fin n → Plane | ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i)} =
      ⋃ i' ∈ {i' | i' ≠ i}, (fun X : Fin n → Plane => (X i', X i)) ⁻¹'
        {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} := by
    ext X; simp
  rw [this]
  exact .biUnion (to_countable _) fun j _ => (measurableSet_boxOf_eq L k).preimage (by fun_prop)

theorem sharedAt_insert (L : ℝ) (k : ℕ) {n : ℕ} (i : Fin (n + 1)) (x : Plane) (Y : Fin n → Plane) :
    sharedAt L k i (insert i x Y) = shared L k Y x := by
  unfold sharedAt shared
  congr 1
  simp only [insert_same, eq_iff_iff]
  constructor
  · rintro ⟨i', hi', h⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi'
    exact ⟨j, by simpa using h⟩
  · rintro ⟨j, h⟩
    exact ⟨i.succAbove j, Fin.succAbove_ne i j, by simpa using h⟩

/-- The repulsion that the particle `i` feels. -/
def field (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin n) (X : Fin n → Plane) : ℝ :=
  ∑ j, if i = j then 0 else repulsion v L m (X i - X j)

theorem energy_eq (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (X : Fin n → Plane) :
    energy v L m X = 2⁻¹ * ∑ i, field v L m i X := rfl

theorem field_insert (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin (n + 1)) (x : Plane)
    (Y : Fin n → Plane) : field v L m i (insert i x Y) = ∑ j, repulsion v L m (x - Y j) := by
  unfold field
  rw [Fin.sum_univ_succAbove _ i]
  simp only [↓reduceIte, insert_same, insert_succAbove, zero_add]
  exact Finset.sum_congr rfl fun j _ => ite_eq_right (Fin.succAbove_ne i j).symm

theorem field_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin n) (X : Fin n → Plane) :
    0 ≤ field v L m i X := by
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_rfl
  · exact repulsion_nonneg _ _ _ _

theorem abs_field_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin n) (X : Fin n → Plane) :
    |field v L m i X| ≤ n * m := by
  rw [abs_of_nonneg (field_nonneg _ _ _ _ _)]
  refine (Finset.sum_le_card_nsmul _ _ (m : ℝ) fun j _ => ?_).trans (by simp)
  split_ifs
  · positivity
  · exact repulsion_le _ _ _ _

theorem measurable_field {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin n) :
    Measurable (field v L m i) := by
  unfold field
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  split_ifs
  · exact measurable_const
  · exact (measurable_repulsion hv L m).comp (by fun_prop)

theorem integrableOn_shared {L : ℝ} (k : ℕ) {n : ℕ} (i : Fin n) {f : (Fin n → Plane) → ℝ}
    (hf : Continuous f) : IntegrableOn (fun X => sharedAt L k i X * f X ^ 2) (cells (Fin n) L) :=
  integrableOn_bounded (isBounded_cells _ L) (hf.pow 2) (measurable_sharedAt L k i)
    (abs_sharedAt_le L k i)

theorem integrableOn_partialSq {L : ℝ} {n : ℕ} (i : Fin n) {f : (Fin n → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) : IntegrableOn (partialSq f i) (cells (Fin n) L) := by
  simpa using integrableOn_bounded (μ := volume) (isBounded_cells (Fin n) L)
    (continuous_partialSq hf i) (measurable_const (a := (1 : ℝ))) (C := 1) (by simp)

theorem integrableOn_field {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (m : ℕ) {n : ℕ} (i : Fin n)
    {f : (Fin n → Plane) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun X => field v L m i X * f X ^ 2) (cells (Fin n) L) :=
  integrableOn_bounded (isBounded_cells _ L) (hf.pow 2) (measurable_field hv L m i)
    (abs_field_le v L m i)

/-- The inequality for the particle `i`, integrated over the others. -/
theorem integral_shared_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {c a₀ : ℝ} (hc : 0 < c)
    (hS : ∀ (a : ℝ) (q y : Plane) (f : Plane → ℝ), a₀ ≤ a → y ∈ square q a → ContDiff ℝ 1 f →
      c * ∫ x in square q a, f x ^ 2 ≤ a ^ 2 * Real.log a *
        ∫ x in square q a, (‖fderiv ℝ f x‖ ^ 2 + minorant v ‖x - y‖ * f x ^ 2))
    {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 4 ≤ k) (ha : a₀ ≤ L / k) (ha1 : 1 < a₀) {m : ℕ} (hm : 1 ≤ m)
    {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    c * ∫ X in cells (Fin n) L, sharedAt L k i X * f X ^ 2 ≤ (L / k) ^ 2 * Real.log (L / k) *
      ∫ X in cells (Fin n) L, (partialSq f i X + field v L m i X * f X ^ 2) := by
  obtain _ | n := n
  · exact i.elim0
  have h1 := integrableOn_shared (L := L) k i hf.continuous
  have h2 : IntegrableOn (fun X => partialSq f i X + field v L m i X * f X ^ 2)
      (cells (Fin (n + 1)) L) :=
    (integrableOn_partialSq i hf).add (integrableOn_field hv m i hf.continuous)
  rw [integral_cells_insert i h1, integral_cells_insert i h2, ← integral_const_mul,
    ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_insert i h1).const_mul _)
    ((integrableOn_insert i h2).const_mul _) (measurableSet_cells _ L) fun Y hY => ?_
  simp_rw [sharedAt_insert, field_insert, ← norm_fderiv_insert hf]
  exact one_particle hv hc hS hL hk ha ha1 hm hY (contDiff_insert hf i Y)

theorem local_energy_aux {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) :
    ∃ c a₀ : ℝ, 0 < c ∧ 1 < a₀ ∧ ∀ (L : ℝ) (k : ℕ), 0 < L → 4 ≤ k → a₀ ≤ L / k →
      ∀ (m n : ℕ) (f : (Fin n → Plane) → ℝ), 1 ≤ m → ContDiff ℝ 1 f →
        ∫ X in cells (Fin n) L, c / ((L / k) ^ 2 * Real.log (L / k)) * crowded L k X * f X ^ 2 ≤
          ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) := by
  obtain ⟨c, a₀, hc, ha1, hS⟩ := exists_square_bound hv
  refine ⟨c / 4, a₀, by positivity, ha1, fun L k hL hk ha m n f hm hf => ?_⟩
  have hlog : 0 < Real.log (L / k) := Real.log_pos (by linarith)
  have hLk : 0 < L / k := by linarith
  have key := fun i => integral_shared_le hv.measurable hc hS hL hk ha ha1 hm hf i
  set A : ℝ := (L / k) ^ 2 * Real.log (L / k) with hAdef
  have hA : 0 < A := by positivity
  have hP := fun i => integrableOn_partialSq (L := L) i hf
  have hF := fun i => integrableOn_field (L := L) hv.measurable m i hf.continuous
  have hPF : ∀ i, IntegrableOn (fun X => partialSq f i X + field v L m i X * f X ^ 2)
      (cells (Fin n) L) := fun i => (hP i).add (hF i)
  have e1 : ∫ X in cells (Fin n) L, c / 4 / A * crowded L k X * f X ^ 2 =
      1 / 4 / A * ∑ i, c * ∫ X in cells (Fin n) L, sharedAt L k i X * f X ^ 2 := by
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => integrableOn_shared k i hf.continuous,
      ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only
    rw [crowded_eq, ← Finset.sum_mul]
    ring
  have e2 : ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) =
      1 / 4 * (∑ i, ∫ X in cells (Fin n) L, partialSq f i X) +
        1 / 4 * ∑ i, ∫ X in cells (Fin n) L, (partialSq f i X + field v L m i X * f X ^ 2) := by
    rw [← integral_finsetSum _ fun i _ => hP i, ← integral_finsetSum _ fun i _ => hPF i,
      ← integral_const_mul, ← integral_const_mul, ← integral_add
        ((integrable_finsetSum _ fun i _ => hP i).const_mul _)
        ((integrable_finsetSum _ fun i _ => hPF i).const_mul _)]
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only
    rw [gradSq_eq, energy_eq, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [e1, e2]
  have h3 : 0 ≤ ∑ i, ∫ X in cells (Fin n) L, partialSq f i X :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun X => partialSq_nonneg f i X
  calc 1 / 4 / A * ∑ i, c * ∫ X in cells (Fin n) L, sharedAt L k i X * f X ^ 2
      ≤ 1 / 4 / A * ∑ i, A * ∫ X in cells (Fin n) L,
          (partialSq f i X + field v L m i X * f X ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => key i) (by positivity)
    _ = 1 / 4 * ∑ i, ∫ X in cells (Fin n) L, (partialSq f i X + field v L m i X * f X ^ 2) := by
        rw [← Finset.mul_sum]
        field_simp
    _ ≤ _ := by linarith

end BoseGas2D.Gas.LocalEnergy
