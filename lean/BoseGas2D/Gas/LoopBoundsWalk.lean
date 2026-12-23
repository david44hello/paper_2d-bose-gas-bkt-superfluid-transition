-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopBoundsBlocks
public import BoseGas2D.Gas.Sausage

/-!
# The contact area of a block

A path on the torus is the projection of a walk in the plane. The area of the starting points from
which an independent walk meets a given path is bounded by the area swept out by the difference of
two walks, and this area has exponential moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.LoopBounds

/-! ### The law of the steps -/

/-- The law of one step. -/
def stepOne (τ : ℝ) : Measure Plane := volume.withDensity fun z => ENNReal.ofReal (heat τ z)

theorem isProbabilityMeasure_stepOne {τ : ℝ} (hτ : 0 < τ) : IsProbabilityMeasure (stepOne τ) := by
  refine ⟨?_⟩
  unfold stepOne
  rw [withDensity_apply _ .univ, setLIntegral_univ, lintegral_heat hτ]

theorem isProbabilityMeasure_stepLaw {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    IsProbabilityMeasure (stepLaw τ n) := by
  haveI := isProbabilityMeasure_stepOne hτ
  change IsProbabilityMeasure (Measure.pi fun _ => stepOne τ)
  infer_instance

theorem lintegral_stepOne (τ : ℝ) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(stepOne τ) = ∫⁻ z, ENNReal.ofReal (heat τ z) * f z := by
  unfold stepOne
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem lintegral_stepLaw_succ {τ : ℝ} (hτ : 0 < τ) {n : ℕ} {F : (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ζ, F ζ ∂(stepLaw τ (n + 1)) =
      ∫⁻ z, ∫⁻ ζ, F (Fin.cons z ζ) ∂(stepLaw τ n) ∂(stepOne τ) := by
  haveI := isProbabilityMeasure_stepOne hτ
  exact lintegral_pi_succ (ν := stepOne τ) hF

theorem measurable_cons {T : Type*} [MeasurableSpace T] {n : ℕ} {f : T → Plane}
    {g : T → Fin n → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => (Fin.cons (f a) (g a) : Fin (n + 1) → Plane) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using hf
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply i).comp hg

/-! ### Positions of the walk -/

theorem walkAt_zero {n : ℕ} (ζ : Fin n → Plane) : walkAt ζ 0 = 0 := by simp [walkAt]

theorem walkAt_cons {n : ℕ} (z : Plane) (ζ : Fin n → Plane) (k : ℕ) :
    walkAt (Fin.cons z ζ : Fin (n + 1) → Plane) (k + 1) = z + walkAt ζ k := by
  unfold walkAt
  rw [Fin.sum_univ_succ]
  simp

theorem walkAt_sub {n : ℕ} (ζ ζ' : Fin n → Plane) (k : ℕ) :
    walkAt (ζ - ζ') k = walkAt ζ k - walkAt ζ' k := by
  unfold walkAt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem measurable_walkAt {n : ℕ} (k : ℕ) : Measurable fun ζ : Fin n → Plane => walkAt ζ k := by
  unfold walkAt
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

/-- The path of a walk that starts at `x`. -/
def walkPath (x : Plane) {n : ℕ} (ζ : Fin (n + 1) → Plane) : Fin (n + 1) → Plane :=
  fun l => x + walkAt ζ l

theorem measurable_walkPath {T : Type*} [MeasurableSpace T] {n : ℕ} {f : T → Plane}
    {g : T → Fin (n + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => walkPath (f a) (g a) :=
  measurable_pi_iff.2 fun l => hf.add ((measurable_walkAt _).comp hg)

theorem cons_walk (x : Plane) {n : ℕ} (ζ : Fin (n + 1) → Plane) :
    (Fin.cons x (fun i : Fin n => x + walkAt ζ (i + 1)) : Fin (n + 1) → Plane) = walkPath x ζ := by
  funext l
  refine Fin.cases ?_ (fun i => ?_) l
  · simp [walkPath, walkAt_zero]
  · simp [walkPath]

/-! ### Paths on the torus are projections of walks -/

theorem inner_cons_cons (L h : ℝ) {n : ℕ} (x y : Plane) (w : Fin n → Plane) :
    inner L h (Fin.cons x (Fin.cons y w) : Fin (n + 2) → Plane) =
      hop L h x y * inner L h (Fin.cons y w : Fin (n + 1) → Plane) := by
  unfold inner
  rw [Fin.prod_univ_succ]
  rfl

/-- The inner points of a block with periodic weights are the points of a walk in the plane. -/
theorem lintegral_inner_walk {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (n : ℕ) (x : Plane)
    {F : (Fin n → Plane) → ℝ≥0∞} (hF : Measurable F)
    (hp : ∀ (u : Fin n → Fin 2 → ℤ) y, F (fun i => y i + period L (u i)) = F y) :
    ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) * F w
        ∂(Measure.pi fun _ => volume.restrict (cell L)) =
      ∫⁻ ζ, F (fun i => x + walkAt ζ (i + 1)) ∂(stepLaw h (n + 1)) := by
  haveI := isProbabilityMeasure_stepLaw hh
  induction n generalizing x with
  | zero =>
    have h1 : ∀ ζ : Fin (0 + 1) → Plane,
        F (fun i : Fin 0 => x + walkAt ζ (i + 1)) = F Fin.elim0 := fun ζ =>
      congrArg F (Subsingleton.elim _ _)
    simp_rw [h1]
    rw [lintegral_pi_zero, lintegral_const, measure_univ, mul_one]
    simp [inner]
  | succ n ih =>
    have hm1 : Measurable fun w : Fin (n + 1) → Plane =>
        inner L h (Fin.cons x w : Fin (n + 2) → Plane) * F w :=
      ((measurable_inner L h).comp (measurable_cons measurable_const measurable_id)).mul hF
    rw [lintegral_pi_succ hm1]
    have hstep : ∀ y : Plane, ∫⁻ w : Fin n → Plane,
        inner L h (Fin.cons x (Fin.cons y w) : Fin (n + 2) → Plane) * F (Fin.cons y w)
          ∂(Measure.pi fun _ => volume.restrict (cell L)) =
        pheat L h (y - x) * ∫⁻ ζ, F (Fin.cons y fun i => y + walkAt ζ (i + 1))
          ∂(stepLaw h (n + 1)) := by
      intro y
      rw [← ih y (F := fun w => F (Fin.cons y w))
        (hF.comp (measurable_cons measurable_const measurable_id)) ?_, ← lintegral_const_mul]
      · refine lintegral_congr fun w => ?_
        rw [inner_cons_cons, mul_assoc]
        rfl
      · exact ((measurable_inner L h).comp (measurable_cons measurable_const measurable_id)).mul
          (hF.comp (measurable_cons measurable_const measurable_id))
      · intro u w
        rw [← hp (Fin.cons 0 u) (Fin.cons y w)]
        congr 1
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [period_zero]
        · simp
    simp_rw [hstep]
    have hm2 : Measurable fun p : Plane × (Fin (n + 1) → Plane) =>
        F (Fin.cons p.1 fun i => p.1 + walkAt p.2 (i + 1)) := by
      refine hF.comp (measurable_cons measurable_fst (measurable_pi_iff.2 fun i => ?_))
      exact measurable_fst.add ((measurable_walkAt _).comp measurable_snd)
    have hm3 : Measurable fun y : Plane => ∫⁻ ζ, F (Fin.cons y fun i => y + walkAt ζ (i + 1))
        ∂(stepLaw h (n + 1)) := hm2.lintegral_prod_right'
    rw [lintegral_cell_pheat_mul hL h x hm3 ?_]
    · rw [← lintegral_add_right_eq_self _ x]
      simp_rw [add_sub_cancel_right]
      rw [← lintegral_stepOne h (f := fun z => ∫⁻ ζ, F (Fin.cons (z + x) fun i =>
        z + x + walkAt ζ (i + 1)) ∂(stepLaw h (n + 1))) (hm3.comp (measurable_id.add_const x)),
        lintegral_stepLaw_succ hh]
      · refine lintegral_congr fun z => lintegral_congr fun ζ => ?_
        congr 1
        funext i
        rw [walkAt_cons]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [walkAt_zero, add_comm]
        · simp only [Fin.cons_succ, Fin.val_succ]
          abel
      · exact hF.comp (measurable_pi_iff.2 fun i => measurable_const.add (measurable_walkAt _))
    · intro u y
      refine lintegral_congr fun ζ => ?_
      rw [← hp (fun _ => u) (Fin.cons y fun i => y + walkAt ζ (i + 1))]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.cons_succ]
        abel

/-! ### The difference of two walks -/

theorem lintegral_stepOne_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {g : Plane → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z', ∫⁻ z, g (z' - z) ∂(stepOne s) ∂(stepOne t) = ∫⁻ z, g z ∂(stepOne (s + t)) := by
  haveI := isProbabilityMeasure_stepOne hs
  have hm : Measurable fun p : Plane × Plane => g (p.1 - p.2) := by fun_prop
  rw [lintegral_stepOne t hm.lintegral_prod_right', lintegral_stepOne (s + t) hg]
  calc ∫⁻ z', ENNReal.ofReal (heat t z') * ∫⁻ z, g (z' - z) ∂(stepOne s)
      = ∫⁻ z', ∫⁻ z, ENNReal.ofReal (heat t z') * (ENNReal.ofReal (heat s z) * g (z' - z)) := by
        refine lintegral_congr fun z' => ?_
        rw [lintegral_stepOne s (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    _ = ∫⁻ z, ∫⁻ z', ENNReal.ofReal (heat t z') * (ENNReal.ofReal (heat s z) * g (z' - z)) := by
        rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (heat t (w + z)) * (ENNReal.ofReal (heat s z) * g w) := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_add_right_eq_self _ z]
        simp_rw [add_sub_cancel_right]
    _ = ∫⁻ w, ∫⁻ z, ENNReal.ofReal (heat t (w + z)) * (ENNReal.ofReal (heat s z) * g w) := by
        rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
    _ = ∫⁻ w, ENNReal.ofReal (heat (s + t) w) * g w := by
        refine lintegral_congr fun w => ?_
        have h1 := lintegral_heat_mul_heat hs ht 0 (-w)
        rw [sub_zero, heat_neg] at h1
        rw [← h1, ← lintegral_mul_const _ (by fun_prop)]
        refine lintegral_congr fun z => ?_
        rw [sub_zero, ← heat_neg t (w + z), neg_add, ← sub_eq_add_neg]
        ring

theorem lintegral_stepLaw_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (n : ℕ)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ζ', ∫⁻ ζ, g (ζ' - ζ) ∂(stepLaw s n) ∂(stepLaw t n) = ∫⁻ ζ, g ζ ∂(stepLaw (s + t) n) := by
  have hst : 0 < s + t := by positivity
  haveI := isProbabilityMeasure_stepLaw hs
  haveI := isProbabilityMeasure_stepLaw ht
  haveI := isProbabilityMeasure_stepLaw hst
  haveI := isProbabilityMeasure_stepOne hs
  haveI := isProbabilityMeasure_stepOne ht
  induction n with
  | zero =>
    have h1 : ∀ ζ : Fin 0 → Plane, g ζ = g 0 := fun ζ => congrArg g (Subsingleton.elim _ _)
    have h2 : ∀ ζ' ζ : Fin 0 → Plane, g (ζ' - ζ) = g 0 := fun _ _ => h1 _
    simp_rw [h2, h1]
    simp
  | succ n ih =>
    have hm : Measurable fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) =>
      g (p.1 - p.2) := by fun_prop
    have hcm : Measurable fun p : Plane × (Fin n → Plane) =>
        g (Fin.cons p.1 p.2 : Fin (n + 1) → Plane) :=
      hg.comp (measurable_cons measurable_fst measurable_snd)
    rw [lintegral_stepLaw_succ ht hm.lintegral_prod_right', lintegral_stepLaw_succ hst hg,
      ← lintegral_stepOne_sub hs ht (hcm.lintegral_prod_right')]
    refine lintegral_congr fun z' => ?_
    have h1 : ∀ ζ' : Fin n → Plane, ∫⁻ ζ, g (Fin.cons z' ζ' - ζ) ∂(stepLaw s (n + 1)) =
        ∫⁻ z, ∫⁻ ζ, g (Fin.cons (z' - z) (ζ' - ζ)) ∂(stepLaw s n) ∂(stepOne s) := by
      intro ζ'
      rw [lintegral_stepLaw_succ hs (by fun_prop)]
      refine lintegral_congr fun z => lintegral_congr fun ζ => ?_
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simp_rw [h1]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun z => ?_
      exact ih (g := fun ζ => g (Fin.cons (z' - z) ζ))
        (hg.comp (measurable_cons measurable_const measurable_id))
    · refine Measurable.aemeasurable ?_
      refine Measurable.lintegral_prod_right' (f := fun p : ((Fin n → Plane) × Plane) ×
        (Fin n → Plane) => g (Fin.cons (z' - p.1.2) (p.1.1 - p.2) : Fin (n + 1) → Plane)) ?_
      exact hg.comp (measurable_cons (by fun_prop) (by fun_prop))

/-! ### Contacts -/

theorem measurable_torusNorm (L : ℝ) : Measurable (torusNorm L) := by
  unfold torusNorm
  exact Measurable.iInf fun u => by fun_prop

theorem torusNorm_add_period (L : ℝ) (z : Plane) (u : Fin 2 → ℤ) :
    torusNorm L (z + period L u) = torusNorm L z := by
  unfold torusNorm
  rw [← (Equiv.addLeft u).iInf_comp (g := fun u' => ‖z + period L u'‖)]
  refine iInf_congr fun u' => ?_
  rw [Equiv.coe_addLeft, period_add, add_assoc]

theorem exists_norm_le_of_torusNorm_le {L ρ : ℝ} {z : Plane} (h : torusNorm L z ≤ ρ) :
    ∃ u : Fin 2 → ℤ, ‖z + period L u‖ ≤ ρ + 1 := by
  obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (h.trans_lt (lt_add_one ρ))
  exact ⟨u, hu.le⟩

open Classical in
/-- The indicator of a contact of two blocks. -/
def meets (L ρ : ℝ) {n : ℕ} (y y' : Fin (n + 1) → Plane) : ℝ≥0∞ :=
  if ∃ l, torusNorm L (y l - y' l) ≤ ρ then 1 else 0

theorem measurable_meets (L ρ : ℝ) {n : ℕ} :
    Measurable (Function.uncurry (meets L ρ (n := n))) := by
  unfold meets Function.uncurry
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) |
      ∃ l, torusNorm L (p.1 l - p.2 l) ≤ ρ} =
      ⋃ l, (fun p : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) =>
        torusNorm L (p.1 l - p.2 l)) ⁻¹' Iic ρ := by
    ext p; simp
  rw [this]
  exact .iUnion fun l => measurableSet_Iic.preimage ((measurable_torusNorm L).comp (by fun_prop))

theorem measurable_meets_left (L ρ : ℝ) {n : ℕ} (y' : Fin (n + 1) → Plane) :
    Measurable fun y => meets L ρ y y' :=
  measurable_kernel_comp (measurable_meets L ρ) (f := fun y => y) (g := fun _ => y')
    measurable_id measurable_const

theorem meets_le_one (L ρ : ℝ) {n : ℕ} (y y' : Fin (n + 1) → Plane) : meets L ρ y y' ≤ 1 := by
  unfold meets; split_ifs <;> simp

theorem one_le_meets {L ρ : ℝ} {n : ℕ} {y y' : Fin (n + 1) → Plane}
    (h : ∃ l, torusNorm L (y l - y' l) ≤ ρ) : 1 ≤ meets L ρ y y' := by
  unfold meets; rw [ite_eq_left h]

theorem meets_right_period (L ρ : ℝ) {n : ℕ} (y y' : Fin (n + 1) → Plane)
    (u : Fin (n + 1) → Fin 2 → ℤ) :
    meets L ρ y (fun l => y' l + period L (u l)) = meets L ρ y y' := by
  unfold meets
  have : ∀ l, torusNorm L (y l - (y' l + period L (u l))) = torusNorm L (y l - y' l) := by
    intro l
    rw [← torusNorm_add_period L (y l - y' l) (-u l), period_neg]
    congr 1
    abel
  simp_rw [this]

theorem meets_left_period (L ρ : ℝ) {n : ℕ} (y y' : Fin (n + 1) → Plane)
    (u : Fin (n + 1) → Fin 2 → ℤ) :
    meets L ρ (fun l => y l + period L (u l)) y' = meets L ρ y y' := by
  unfold meets
  simp_rw [add_sub_right_comm, torusNorm_add_period]

/-- The weight of the blocks that meet a given block. -/
def area (L h ρ : ℝ) {n : ℕ} (y' : Fin (n + 1) → Plane) : ℝ≥0∞ :=
  ∫⁻ y, inner L h y * meets L ρ y y' ∂(cellLegs L n)

theorem measurable_area (L h ρ : ℝ) {n : ℕ} : Measurable (area L h ρ (n := n)) := by
  unfold area
  refine Measurable.lintegral_prod_left' (f := fun p : (Fin (n + 1) → Plane) ×
    (Fin (n + 1) → Plane) => inner L h p.1 * meets L ρ p.1 p.2) ?_
  exact ((measurable_inner L h).comp measurable_fst).mul (measurable_meets L ρ)

theorem area_period (L h ρ : ℝ) {n : ℕ} (y' : Fin (n + 1) → Plane)
    (u : Fin (n + 1) → Fin 2 → ℤ) :
    area L h ρ (fun l => y' l + period L (u l)) = area L h ρ y' := by
  unfold area
  simp_rw [meets_right_period]

theorem lintegral_inner_cons {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (n : ℕ) (x : Plane) :
    ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane)
        ∂(Measure.pi fun _ => volume.restrict (cell L)) = 1 := by
  haveI := isProbabilityMeasure_stepLaw hh (n + 1)
  have := lintegral_inner_walk hL hh n x (F := fun _ => 1) measurable_const fun _ _ => rfl
  simpa using this

theorem area_ne_top {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (ρ : ℝ) {n : ℕ}
    (y' : Fin (n + 1) → Plane) : area L h ρ y' ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (L ^ 2)) ENNReal.ofReal_ne_top ?_
  unfold area
  calc ∫⁻ y, inner L h y * meets L ρ y y' ∂(cellLegs L n)
      ≤ ∫⁻ y, inner L h y ∂(cellLegs L n) := by
        refine lintegral_mono fun y => ?_
        exact mul_le_of_le_one_right' (meets_le_one L ρ y y')
    _ = ENNReal.ofReal (L ^ 2) := by
        rw [lintegral_cellLegs L (measurable_inner L h)]
        simp_rw [lintegral_inner_cons hL hh]
        rw [setLIntegral_const, volume_cell hL, one_mul]

/-- For two given walks, the area of the starting points on the torus with a contact is at most the
area swept out by the difference in the plane. -/
theorem lintegral_meets_le {L : ℝ} (hL : 0 < L) (ρ : ℝ) {n : ℕ} (x₀ : Plane)
    (ζ ζ' : Fin (n + 1) → Plane) :
    ∫⁻ x in cell L, meets L ρ (walkPath x ζ) (walkPath x₀ ζ') ≤ sweptArea (ρ + 1) (ζ' - ζ) := by
  set B : Set Plane := ⋃ k : Fin (n + 1), Metric.closedBall (walkAt (ζ' - ζ) k) (ρ + 1) with hB
  have hBm : MeasurableSet B := .iUnion fun k => Metric.isClosed_closedBall.measurableSet
  have hind : Measurable (B.indicator (1 : Plane → ℝ≥0∞)) := measurable_one.indicator hBm
  calc ∫⁻ x in cell L, meets L ρ (walkPath x ζ) (walkPath x₀ ζ')
      ≤ ∫⁻ x in cell L, ∑' u : Fin 2 → ℤ, B.indicator 1 (x + period L u - x₀) := by
        refine lintegral_mono fun x => ?_
        unfold meets
        split_ifs with h
        · obtain ⟨l, hl⟩ := h
          obtain ⟨u, hu⟩ := exists_norm_le_of_torusNorm_le hl
          refine le_trans ?_ (ENNReal.le_tsum u)
          rw [indicator_of_mem]
          · rfl
          · refine mem_iUnion.2 ⟨l, ?_⟩
            rw [mem_closedBall_iff_norm, walkAt_sub]
            refine le_trans (le_of_eq ?_) hu
            unfold walkPath
            congr 1
            abel
        · exact zero_le
    _ = volume B := by
        rw [lintegral_tsum fun u => by fun_prop,
          ← lintegral_eq_tsum_cell hL fun x => B.indicator 1 (x - x₀),
          lintegral_sub_right_eq_self (fun x => B.indicator (1 : Plane → ℝ≥0∞) x),
          lintegral_indicator_one hBm]
    _ = sweptArea (ρ + 1) (ζ' - ζ) := rfl

theorem area_walkPath_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (ρ : ℝ) {n : ℕ} (x₀ : Plane)
    (ζ' : Fin (n + 1) → Plane) :
    area L h ρ (walkPath x₀ ζ') ≤ ∫⁻ ζ, sweptArea (ρ + 1) (ζ' - ζ) ∂(stepLaw h (n + 1)) := by
  haveI := isProbabilityMeasure_stepLaw hh (n + 1)
  have hmm := measurable_meets_left L ρ (n := n)
  unfold area
  have hm0 : Measurable fun y : Fin (n + 1) → Plane =>
      inner L h y * meets L ρ y (walkPath x₀ ζ') := by
    have := hmm (walkPath x₀ ζ')
    fun_prop
  rw [lintegral_cellLegs L hm0]
  have h1 : ∀ x, ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      meets L ρ (Fin.cons x w) (walkPath x₀ ζ') ∂(Measure.pi fun _ => volume.restrict (cell L)) =
      ∫⁻ ζ, meets L ρ (walkPath x ζ) (walkPath x₀ ζ') ∂(stepLaw h (n + 1)) := by
    intro x
    rw [lintegral_inner_walk hL hh n x (F := fun w => meets L ρ (Fin.cons x w) (walkPath x₀ ζ'))
      ((hmm _).comp (measurable_cons measurable_const measurable_id))]
    · simp_rw [cons_walk]
    · intro u w
      rw [← meets_left_period L ρ (Fin.cons x w) (walkPath x₀ ζ') (Fin.cons 0 u)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [period_zero]
      · simp
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · exact lintegral_mono fun ζ => lintegral_meets_le hL ρ x₀ ζ ζ'
  · refine Measurable.aemeasurable ?_
    exact (hmm _).comp (measurable_walkPath measurable_fst measurable_snd)

/-! ### Exponential moments -/

theorem measurable_sweptArea (R : ℝ) (n : ℕ) :
    Measurable fun ζ : Fin n → Plane => sweptArea R ζ := by
  have hs : MeasurableSet {p : (Fin n → Plane) × Plane | ∃ k : Fin n, dist p.2 (walkAt p.1 k) ≤ R} := by
    have : {p : (Fin n → Plane) × Plane | ∃ k : Fin n, dist p.2 (walkAt p.1 k) ≤ R} =
        ⋃ k : Fin n, (fun p : (Fin n → Plane) × Plane => dist p.2 (walkAt p.1 k)) ⁻¹' Iic R := by
      ext p; simp
    rw [this]
    refine .iUnion fun k => measurableSet_Iic.preimage ?_
    exact measurable_snd.dist ((measurable_walkAt _).comp measurable_fst)
  have h := measurable_measure_prodMk_left (ν := (volume : Measure Plane)) hs
  convert h using 2 with ζ
  unfold sweptArea
  congr 1
  ext x
  simp

theorem sweptArea_le (R : ℝ) {n : ℕ} (ζ : Fin n → Plane) :
    sweptArea R ζ ≤ n * volume (Metric.closedBall (0 : Plane) R) := by
  unfold sweptArea
  refine (measure_iUnion_le _).trans ?_
  simp_rw [Measure.addHaar_closedBall_center]
  simp

theorem mul_closedBall_ne_top (R : ℝ) (n : ℕ) :
    (n : ℝ≥0∞) * volume (Metric.closedBall (0 : Plane) R) ≠ ∞ :=
  ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) measure_closedBall_lt_top.ne

/-- Jensen's inequality for the exponential function. -/
theorem exp_mul_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {K : ℝ≥0∞} (hK : K ≠ ∞) (hXK : ∀ ω, X ω ≤ K) {a : ℝ≥0∞}
    (ha : a ≤ ∫⁻ ω, X ω ∂μ) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (Real.exp (c * a.toReal)) ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (X ω).toReal)) ∂μ := by
  have hXt : ∀ ω, X ω < ∞ := fun ω => (hXK ω).trans_lt hK.lt_top
  have hXr : ∀ ω, (X ω).toReal ≤ K.toReal := fun ω => ENNReal.toReal_mono hK (hXK ω)
  have hm : Measurable fun ω => c * (X ω).toReal := by fun_prop
  have hi1 : Integrable (fun ω => c * (X ω).toReal) μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable (c * K.toReal) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hXr ω) hc
  have hi2 : Integrable (fun ω => Real.exp (c * (X ω).toReal)) μ := by
    refine Integrable.of_bound hm.exp.aestronglyMeasurable (Real.exp (c * K.toReal))
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hXr ω) hc)
  have hint : ∫⁻ ω, X ω ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hK ((lintegral_mono hXK).trans ?_)
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (.of_forall fun _ => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hj := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ => mem_univ _) hi1 hi2
  refine le_trans (Real.exp_le_exp.2 ?_) hj
  rw [integral_const_mul, integral_toReal hX.aemeasurable (.of_forall hXt)]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hint ha) hc

/-- **Exponential moments of the contact area** for blocks with a given first point. -/
theorem lintegral_exp_area_le {L h ρ c : ℝ} (hL : 0 < L) (hh : 0 < h) (hc : 0 ≤ c) {n : ℕ}
    (hs : ∫⁻ ζ, ENNReal.ofReal (Real.exp (c * (sweptArea (ρ + 1) ζ).toReal))
      ∂(stepLaw (h + h) (n + 1)) ≤ 2) (x : Plane) :
    ∫⁻ w : Fin n → Plane, inner L h (Fin.cons x w : Fin (n + 1) → Plane) *
      ENNReal.ofReal (Real.exp (c * (area L h ρ (Fin.cons x w : Fin (n + 1) → Plane)).toReal))
        ∂(Measure.pi fun _ => volume.restrict (cell L)) ≤ 2 := by
  haveI := isProbabilityMeasure_stepLaw hh (n + 1)
  have hma := measurable_area L h ρ (n := n)
  have hmc : Measurable fun w : Fin n → Plane => (Fin.cons x w : Fin (n + 1) → Plane) :=
    measurable_cons measurable_const measurable_id
  have hmA : Measurable fun w : Fin n → Plane => area L h ρ (Fin.cons x w : Fin (n + 1) → Plane) :=
    hma.comp hmc
  have hmS := measurable_sweptArea (ρ + 1) (n + 1)
  rw [lintegral_inner_walk hL hh n x (F := fun w => ENNReal.ofReal (Real.exp
    (c * (area L h ρ (Fin.cons x w : Fin (n + 1) → Plane)).toReal))) (by fun_prop)]
  · simp_rw [cons_walk]
    refine le_trans ?_ hs
    rw [← lintegral_stepLaw_sub hh hh (n + 1) (g := fun ζ => ENNReal.ofReal (Real.exp
      (c * (sweptArea (ρ + 1) ζ).toReal))) (by fun_prop)]
    refine lintegral_mono fun ζ' => ?_
    refine exp_mul_le_lintegral (X := fun ζ => sweptArea (ρ + 1) (ζ' - ζ)) ?_
      (mul_closedBall_ne_top (ρ + 1) (n + 1)) (fun ζ => sweptArea_le _ _)
      (area_walkPath_le hL hh ρ x ζ') hc
    exact hmS.comp (measurable_const.sub measurable_id)
  · intro u w
    rw [← area_period L h ρ (Fin.cons x w) (Fin.cons 0 u)]
    congr 5
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [period_zero]
    · simp

end BoseGas2D.Gas.LoopBounds
