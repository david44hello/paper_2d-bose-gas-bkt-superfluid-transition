-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.PairBound
public import BoseGas2D.Gas.LoopBoundsHeat

/-!
# One particle in its box

The cell is cut into the boxes of the grid. In a box that contains another particle the energy of the
first one is bounded from below by the inequality for two particles in a square.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LocalEnergy

/-! ### Distances on the torus -/

theorem bddBelow_norm (L : ℝ) (z : Plane) :
    BddBelow (range fun u : Fin 2 → ℤ => ‖z + period L u‖) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩

theorem measurable_torusNorm (L : ℝ) : Measurable (torusNorm L) := by
  unfold torusNorm
  exact Measurable.iInf fun u => by fun_prop

/-- A shift by a multiple of the period does not make a short coordinate shorter. -/
theorem abs_le_abs_add {L s : ℝ} (hL : 0 < L) (hs : |s| ≤ L / 2) (m : ℤ) : |s| ≤ |s + L * m| := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h2 : L ≤ |L * m| := by
    rw [abs_mul, abs_of_pos hL]
    exact le_mul_of_one_le_right hL.le h1
  have h3 : |L * m| ≤ |s + L * m| + |s| := by
    calc |L * m| = |(s + L * m) - s| := by ring_nf
      _ ≤ _ := abs_sub _ _
  linarith

theorem torusNorm_eq_norm {L : ℝ} (hL : 0 < L) {z : Plane} (hz : ∀ i, |z i| ≤ L / 2) :
    torusNorm L z = ‖z‖ := by
  refine le_antisymm ?_ (le_ciInf fun u => ?_)
  · have h := ciInf_le (bddBelow_norm L z) 0
    simp only [LoopBounds.period_zero, add_zero] at h
    exact h
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h := abs_le_abs_add hL (hz i) (u i)
    have : (z + period L u) i = z i + L * u i := rfl
    rw [this]
    gcongr

theorem abs_sub_le_of_mem_square {q x y : Plane} {a : ℝ} (hx : x ∈ square q a) (hy : y ∈ square q a)
    (i : Fin 2) : |(x - y) i| ≤ a := by
  obtain ⟨h1, h2⟩ := hx i
  obtain ⟨h3, h4⟩ := hy i
  have : (x - y) i = x i - y i := rfl
  rw [this, abs_le]
  constructor <;> linarith

/-- The repulsion of two particles, truncated at the height `m`. -/
def repulsion (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (z : Plane) : ℝ := (min (v (torusNorm L z)) m).toReal

theorem repulsion_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (z : Plane) : 0 ≤ repulsion v L m z :=
  ENNReal.toReal_nonneg

theorem repulsion_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (z : Plane) : repulsion v L m z ≤ m := by
  unfold repulsion
  refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
  simp

theorem measurable_repulsion {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable (repulsion v L m) :=
  ((hv.comp (measurable_torusNorm L)).min measurable_const).ennreal_toReal

theorem minorant_nonneg (v : ℝ → ℝ≥0∞) (r : ℝ) : 0 ≤ minorant v r := ENNReal.toReal_nonneg

/-- In one box the minorant is below the repulsion on the torus. -/
theorem minorant_le_repulsion {L a : ℝ} (hL : 0 < L) (ha : a ≤ L / 2) (v : ℝ → ℝ≥0∞) {m : ℕ}
    (hm : 1 ≤ m) {q x y : Plane} (hx : x ∈ square q a) (hy : y ∈ square q a) :
    minorant v ‖x - y‖ ≤ repulsion v L m (x - y) := by
  unfold minorant repulsion
  rw [torusNorm_eq_norm hL fun i => (abs_sub_le_of_mem_square hx hy i).trans ha]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)) ?_
  gcongr
  exact_mod_cast hm

/-! ### The boxes of the cell -/

/-- The lower left corner of a box. -/
def corner (L : ℝ) {k : ℕ} (b : Fin 2 → Fin k) : Plane := WithLp.toLp 2 fun i => (b i : ℝ) * (L / k)

/-- A box as a subset of the cell. -/
def box (L : ℝ) {k : ℕ} (b : Fin 2 → Fin k) : Set Plane := square (corner L b) (L / k)

theorem measurableSet_square (q : Plane) (a : ℝ) : MeasurableSet (square q a) := by
  have : square q a = ⋂ i : Fin 2, (fun x : Plane => x i) ⁻¹' Ico (q i) (q i + a) := by
    ext; simp [square]
  rw [this]
  exact .iInter fun i => measurableSet_Ico.preimage (by fun_prop)

theorem mem_box_iff {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (b : Fin 2 → Fin k) (x : Plane) :
    x ∈ box L b ↔ ∀ i, ⌊x i * k / L⌋ = (b i : ℕ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [box, square, corner, mem_setOf_eq, mem_Ico]
  refine forall_congr' fun i => ?_
  rw [Int.floor_eq_iff, le_div_iff₀ hL, div_lt_iff₀ hL]
  push_cast
  have e1 : (b i : ℝ) * (L / k) = b i * L / k := by ring
  have e2 : (b i : ℝ) * (L / k) + L / k = (b i + 1) * L / k := by ring
  rw [e2, e1, div_le_iff₀ hk', lt_div_iff₀ hk']

theorem box_subset_cell {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) (b : Fin 2 → Fin k) :
    box L b ⊆ cell L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  intro x hx i
  obtain ⟨h1, h2⟩ := hx i
  have h3 : ((b i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast (b i).2
  have h4 : (0 : ℝ) ≤ (b i : ℕ) * (L / k) := by positivity
  have h5 : ((b i : ℕ) + 1 : ℝ) * (L / k) ≤ L := by
    calc _ ≤ (k : ℝ) * (L / k) := by gcongr
      _ = L := by field_simp
  have h6 : corner L b i = (b i : ℕ) * (L / k) := rfl
  constructor <;> linarith

/-- Every point of the cell lies in one of the boxes. -/
theorem iUnion_box {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) :
    ⋃ b : Fin 2 → Fin k, box L b = cell L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine subset_antisymm (iUnion_subset fun b => box_subset_cell hL hk b) fun x hx => ?_
  have h0 : ∀ i, 0 ≤ ⌊x i * k / L⌋ := fun i =>
    Int.floor_nonneg.2 (div_nonneg (mul_nonneg (hx i).1 hk'.le) hL.le)
  have h1 : ∀ i, ⌊x i * k / L⌋ < k := fun i => by
    rw [Int.floor_lt, div_lt_iff₀ hL]
    push_cast
    nlinarith [(hx i).2]
  refine mem_iUnion.2 ⟨fun i => ⟨⌊x i * k / L⌋.toNat, by have := h0 i; have := h1 i; omega⟩, ?_⟩
  exact (mem_box_iff hL hk _ x).2 fun i => (Int.toNat_of_nonneg (h0 i)).symm

theorem pairwise_disjoint_box {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) :
    Pairwise (Function.onFun Disjoint fun b : Fin 2 → Fin k => box L b) := by
  intro b b' hbb
  refine Set.disjoint_left.2 fun x h1 h2 => hbb ?_
  have h1 := (mem_box_iff hL hk b x).1 h1
  have h2 := (mem_box_iff hL hk b' x).1 h2
  exact funext fun i => Fin.ext (by exact_mod_cast (h1 i).symm.trans (h2 i))

/-- Two points of the cell with the same label lie in the same box. -/
theorem mem_box_of_boxOf_eq {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {b : Fin 2 → Fin k}
    {x y : Plane} (hx : x ∈ box L b) (hy : y ∈ cell L) (h : boxOf L k y = boxOf L k x) :
    y ∈ box L b := by
  rw [← iUnion_box hL hk] at hy
  obtain ⟨b', hb'⟩ := mem_iUnion.1 hy
  suffices b' = b by rwa [this] at hb'
  have h1 := (mem_box_iff hL hk b x).1 hx
  have h2 := (mem_box_iff hL hk b' y).1 hb'
  funext i
  have h3 := congrFun h i
  simp only [boxOf, h1, h2, Int.cast_natCast] at h3
  have h4 := congrArg ZMod.val h3
  rw [ZMod.val_natCast_of_lt (b' i).2, ZMod.val_natCast_of_lt (b i).2] at h4
  exact Fin.ext h4

theorem boxOf_eq_of_mem_box {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 0 < k) {b : Fin 2 → Fin k}
    {x y : Plane} (hx : x ∈ box L b) (hy : y ∈ box L b) : boxOf L k y = boxOf L k x := by
  have h1 := (mem_box_iff hL hk b x).1 hx
  have h2 := (mem_box_iff hL hk b y).1 hy
  funext i
  simp only [boxOf, h1, h2]

/-! ### Integrals over bounded sets -/

theorem isBounded_cell (L : ℝ) : Bornology.IsBounded (cell L) := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := √(2 * L ^ 2))).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff]
  exact Real.le_sqrt_of_sq_le (LoopBounds.norm_sq_le_of_mem_cell hx)

theorem volume_cell_ne_top (L : ℝ) : volume (cell L) ≠ ∞ := (isBounded_cell L).measure_lt_top.ne

theorem integrableOn_bounded {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {s : Set E} (hs : Bornology.IsBounded s) {g h : E → ℝ} (hg : Continuous g) (hh : Measurable h)
    {C : ℝ} (hC : ∀ x, |h x| ≤ C) : IntegrableOn (fun x => h x * g x) s μ := by
  have hgi : IntegrableOn g s μ :=
    (hg.continuousOn.integrableOn_compact hs.isCompact_closure).mono_set subset_closure
  exact hgi.bdd_mul hh.aestronglyMeasurable (.of_forall hC)

theorem integrableOn_cell {L : ℝ} {g h : Plane → ℝ} (hg : Continuous g) (hh : Measurable h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) : IntegrableOn (fun x => h x * g x) (cell L) :=
  integrableOn_bounded (isBounded_cell L) hg hh hC

/-! ### The energy of one particle -/

open Classical in
/-- The indicator of the event that one of the points `Y` lies in the box of `x`. -/
def shared (L : ℝ) (k : ℕ) {n : ℕ} (Y : Fin n → Plane) (x : Plane) : ℝ :=
  if ∃ j, boxOf L k (Y j) = boxOf L k x then 1 else 0

theorem shared_nonneg (L : ℝ) (k : ℕ) {n : ℕ} (Y : Fin n → Plane) (x : Plane) :
    0 ≤ shared L k Y x := by unfold shared; split_ifs <;> norm_num

theorem shared_le_one (L : ℝ) (k : ℕ) {n : ℕ} (Y : Fin n → Plane) (x : Plane) :
    shared L k Y x ≤ 1 := by unfold shared; split_ifs <;> norm_num

theorem measurable_boxOf (L : ℝ) (k : ℕ) (i : Fin 2) (c : ZMod k) :
    MeasurableSet {x : Plane | boxOf L k x i = c} := by
  have : Measurable fun x : Plane => ⌊x i * k / L⌋ := Int.measurable_floor.comp (by fun_prop)
  exact this (MeasurableSet.of_discrete (s := {m : ℤ | (m : ZMod k) = c}))

theorem measurableSet_boxOf_eq (L : ℝ) (k : ℕ) :
    MeasurableSet {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} := by
  have h : ∀ i : Fin 2, Measurable fun p : Plane × Plane => (⌊p.1 i * k / L⌋, ⌊p.2 i * k / L⌋) :=
    fun i => (Int.measurable_floor.comp (by fun_prop)).prodMk (Int.measurable_floor.comp (by fun_prop))
  have : {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} = ⋂ i : Fin 2,
      (fun p : Plane × Plane => (⌊p.1 i * k / L⌋, ⌊p.2 i * k / L⌋)) ⁻¹'
        {m : ℤ × ℤ | (m.1 : ZMod k) = m.2} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_preimage, funext_iff, boxOf]
  rw [this]
  exact .iInter fun i => h i (MeasurableSet.of_discrete)

theorem measurable_shared (L : ℝ) (k : ℕ) {n : ℕ} :
    Measurable fun p : (Fin n → Plane) × Plane => shared L k p.1 p.2 := by
  unfold shared
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {p : (Fin n → Plane) × Plane | ∃ j, boxOf L k (p.1 j) = boxOf L k p.2} = ⋃ j,
      (fun p : (Fin n → Plane) × Plane => (p.1 j, p.2)) ⁻¹'
        {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} := by
    ext p; simp
  rw [this]
  exact .iUnion fun j => (measurableSet_boxOf_eq L k).preimage (by fun_prop)

/-- **One particle.** The other particles are fixed at the points `Y`. -/
theorem one_particle {v : ℝ → ℝ≥0∞} (hv : Measurable v) {c a₀ : ℝ} (hc : 0 < c)
    (hS : ∀ (a : ℝ) (q y : Plane) (f : Plane → ℝ), a₀ ≤ a → y ∈ square q a → ContDiff ℝ 1 f →
      c * ∫ x in square q a, f x ^ 2 ≤ a ^ 2 * Real.log a *
        ∫ x in square q a, (‖fderiv ℝ f x‖ ^ 2 + minorant v ‖x - y‖ * f x ^ 2))
    {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 4 ≤ k) (ha : a₀ ≤ L / k) (ha1 : 1 < a₀) {m n : ℕ} (hm : 1 ≤ m)
    {Y : Fin n → Plane} (hY : ∀ j, Y j ∈ cell L) {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) :
    c * ∫ x in cell L, shared L k Y x * f x ^ 2 ≤ (L / k) ^ 2 * Real.log (L / k) *
      ∫ x in cell L, (‖fderiv ℝ f x‖ ^ 2 + (∑ j, repulsion v L m (x - Y j)) * f x ^ 2) := by
  have hk0 : 0 < k := by omega
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have ha2 : L / k ≤ L / 2 := by gcongr; linarith
  have hlog : 0 ≤ Real.log (L / k) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ (L / k) ^ 2 * Real.log (L / k) := by positivity
  have hf2 : Continuous fun x => f x ^ 2 := hf.continuous.pow 2
  have hd : Continuous fun x => ‖fderiv ℝ f x‖ ^ 2 := (hf.continuous_fderiv one_ne_zero).norm.pow 2
  have hms : Measurable fun x => shared L k Y x := (measurable_shared L k).comp measurable_prodMk_left
  have hmr : Measurable fun x => ∑ j, repulsion v L m (x - Y j) :=
    Finset.measurable_fun_sum _ fun j _ => (measurable_repulsion hv L m).comp (by fun_prop)
  have hbr : ∀ x, |∑ j, repulsion v L m (x - Y j)| ≤ n * m := by
    intro x
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => repulsion_nonneg _ _ _ _)]
    refine (Finset.sum_le_card_nsmul _ _ (m : ℝ) fun j _ => repulsion_le _ _ _ _).trans ?_
    simp
  have hi1 : IntegrableOn (fun x => shared L k Y x * f x ^ 2) (cell L) :=
    integrableOn_cell hf2 hms (C := 1) fun x => by
      rw [abs_of_nonneg (shared_nonneg _ _ _ _)]; exact shared_le_one _ _ _ _
  have hi2 : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) (cell L) := by
    simpa using integrableOn_cell (L := L) hd (measurable_const (a := (1 : ℝ))) (C := 1) (by simp)
  have hi3 : IntegrableOn (fun x => (∑ j, repulsion v L m (x - Y j)) * f x ^ 2) (cell L) :=
    integrableOn_cell hf2 hmr hbr
  have hi4 : IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2 +
      (∑ j, repulsion v L m (x - Y j)) * f x ^ 2) (cell L) := hi2.add hi3
  rw [← iUnion_box hL hk0] at hi1 hi4 ⊢
  have hmb : ∀ b : Fin 2 → Fin k, MeasurableSet (box L b) := fun b => measurableSet_square _ _
  rw [integral_iUnion_fintype hmb (pairwise_disjoint_box hL hk0) fun b =>
      hi1.mono_set (subset_iUnion _ b),
    integral_iUnion_fintype hmb (pairwise_disjoint_box hL hk0) fun b =>
      hi4.mono_set (subset_iUnion _ b), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hib := hi4.mono_set (subset_iUnion (fun b => box L b) b)
  have hpos : 0 ≤ ∫ x in box L b,
      (‖fderiv ℝ f x‖ ^ 2 + (∑ j, repulsion v L m (x - Y j)) * f x ^ 2) := by
    refine integral_nonneg fun x => add_nonneg (sq_nonneg _) (mul_nonneg ?_ (sq_nonneg _))
    exact Finset.sum_nonneg fun j _ => repulsion_nonneg _ _ _ _
  by_cases hj : ∃ j, Y j ∈ box L b
  · obtain ⟨j, hj⟩ := hj
    have h1 : ∫ x in box L b, shared L k Y x * f x ^ 2 = ∫ x in box L b, f x ^ 2 := by
      refine setIntegral_congr_fun (hmb b) fun x hx => ?_
      have : shared L k Y x = 1 := ite_eq_left ⟨j, boxOf_eq_of_mem_box hL hk0 hx hj⟩
      simp only [this, one_mul]
    rw [h1]
    refine (hS (L / k) (corner L b) (Y j) f ha hj hf).trans (mul_le_mul_of_nonneg_left ?_ hA)
    refine integral_mono_of_nonneg (.of_forall fun x => add_nonneg (sq_nonneg _)
      (mul_nonneg (minorant_nonneg _ _) (sq_nonneg _))) hib ?_
    refine (ae_restrict_iff' (hmb b)).2 (.of_forall fun x hx => ?_)
    have h2 : minorant v ‖x - Y j‖ ≤ ∑ j, repulsion v L m (x - Y j) :=
      (minorant_le_repulsion hL ha2 v hm hx hj).trans
        (Finset.single_le_sum (f := fun j => repulsion v L m (x - Y j))
          (fun j _ => repulsion_nonneg _ _ _ _) (Finset.mem_univ j))
    have h3 := sq_nonneg (f x)
    simp only
    gcongr
  · have h1 : ∫ x in box L b, shared L k Y x * f x ^ 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have : shared L k Y x = 0 := by
        refine ite_eq_right ?_
        rintro ⟨j, h⟩
        exact hj ⟨j, mem_box_of_boxOf_eq hL hk0 hx (hY j) h⟩
      rw [this, zero_mul]
    rw [h1, mul_zero]
    exact mul_nonneg hA hpos

end BoseGas2D.Gas.LocalEnergy
