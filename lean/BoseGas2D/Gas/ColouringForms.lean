-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial

/-!
# The energy as a bilinear form

The scalar product and the energy of continuously differentiable functions on the torus are symmetric
bilinear forms. The scalar product is definite on periodic functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Gas.Colouring

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The cell -/

theorem measurableSet_cell (L : ℝ) : MeasurableSet (cell L) := by
  unfold cell
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (by fun_prop)

omit [DecidableEq ι] in
theorem measurableSet_cells (L : ℝ) : MeasurableSet (cells ι L) := by
  unfold cells
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_cell L).preimage (measurable_pi_apply i)

theorem norm_le_of_mem_cell {L : ℝ} (hL : 0 < L) {x : Plane} (hx : x ∈ cell L) : ‖x‖ ≤ 2 * L := by
  have h0 := hx 0
  have h1 := hx 1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

omit [DecidableEq ι] in
theorem cells_subset_closedBall {L : ℝ} (hL : 0 < L) :
    cells ι L ⊆ Metric.closedBall (0 : ι → Plane) (2 * L) := by
  intro X hX
  rw [mem_closedBall_zero_iff]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => norm_le_of_mem_cell hL (hX i)

omit [DecidableEq ι] in
theorem integrableOn_cells {L : ℝ} (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : Continuous F) :
    IntegrableOn F (cells ι L) :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * L))).mono_set
    (cells_subset_closedBall hL)

omit [DecidableEq ι] in
theorem integrableOn_cells_mul {L : ℝ} (hL : 0 < L) {U F : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) (hF : Continuous F) :
    IntegrableOn (fun X => U X * F X) (cells ι L) := by
  obtain ⟨B, hB⟩ := hB
  exact (integrableOn_cells hL hF).bdd_mul hU.aestronglyMeasurable (.of_forall hB)

theorem convex_cell (L : ℝ) : Convex ℝ (cell L) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Ico 0 L) (hx i) (hy i) ha hb hab

omit [DecidableEq ι] in
/-- The cell is in the closure of its interior. -/
theorem cells_subset_closure_interior {L : ℝ} (hL : 0 < L) :
    cells ι L ⊆ closure (interior (cells ι L)) := by
  have hc : Convex ℝ (cells ι L) := fun X hX Y hY a b ha hb hab i =>
    convex_cell L (hX i) (hY i) ha hb hab
  have hn : (interior (cells ι L)).Nonempty := by
    refine ⟨fun _ => WithLp.toLp 2 fun _ => L / 2, mem_interior.2
      ⟨{X | ∀ i k, X i k ∈ Ioo 0 L}, fun X hX i k => Ioo_subset_Ico_self (hX i k), ?_, ?_⟩⟩
    · simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
        isOpen_Ioo.preimage (by fun_prop)
    · intro i k
      simp only [mem_Ioo]
      constructor <;> linarith
  rw [hc.closure_interior_eq_closure_of_nonempty_interior hn]
  exact subset_closure

theorem exists_mem_cell {L : ℝ} (hL : 0 < L) (x : Plane) : ∃ u, x + period L u ∈ cell L := by
  refine ⟨fun i => -⌊x i / L⌋, fun i => ?_⟩
  have h1 := Int.floor_le (x i / L)
  have h2 := Int.lt_floor_add_one (x i / L)
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  simp only [PiLp.add_apply, period, mem_Ico]
  push_cast
  constructor <;> nlinarith

omit [DecidableEq ι] in
/-- A continuous periodic function of norm zero vanishes. -/
theorem eq_zero_of_integral_sq {L : ℝ} (hL : 0 < L) {f : (ι → Plane) → ℝ} (hf : Continuous f)
    (hp : IsPeriodic L f) (h : ∫ X in cells ι L, f X * f X = 0) : f = 0 := by
  have h1 : (fun X => f X * f X) =ᵐ[volume.restrict (cells ι L)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun X => mul_self_nonneg _)
      (integrableOn_cells hL (hf.mul hf))).1 h
  have h2 : EqOn (fun X => f X * f X) 0 (cells ι L) :=
    Measure.eqOn_of_ae_eq h1 (hf.mul hf).continuousOn continuousOn_const
      (cells_subset_closure_interior hL)
  funext X
  choose u hu using fun i => exists_mem_cell hL (X i)
  rw [← hp X u]
  exact mul_self_eq_zero.1 (h2 hu)

/-! ### The gradient -/

/-- The derivative in the coordinate `k` of the particle `i`. -/
def pd (i : ι) (k : Fin 2) (f : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  fderiv ℝ f X (Pi.single i (EuclideanSpace.single k 1))

/-- The scalar product of two gradients. -/
def gdot (f g : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ := ∑ i, ∑ k, pd i k f X * pd i k g X

theorem gradSq_eq_gdot (f : (ι → Plane) → ℝ) (X : ι → Plane) : gradSq f X = gdot f f X := by
  simp [gradSq, gdot, pd, sq]

theorem continuous_pd (i : ι) (k : Fin 2) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (pd i k f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_gdot {f g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (gdot f g) := by
  unfold gdot
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (continuous_pd i k hf).mul (continuous_pd i k hg)

theorem pd_add (i : ι) (k : Fin 2) {f g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (X : ι → Plane) : pd i k (f + g) X = pd i k f X + pd i k g X := by
  unfold pd
  rw [fderiv_add (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  rfl

theorem pd_smul (i : ι) (k : Fin 2) (c : ℝ) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (X : ι → Plane) : pd i k (c • f) X = c * pd i k f X := by
  unfold pd
  rw [fderiv_const_smul (hf.differentiable (by simp) X)]
  rfl

theorem gdot_add {f f' g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f')
    (X : ι → Plane) : gdot (f + f') g X = gdot f g X + gdot f' g X := by
  simp only [gdot, pd_add _ _ hf hf', add_mul, Finset.sum_add_distrib]

theorem gdot_smul (c : ℝ) {f g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (X : ι → Plane) :
    gdot (c • f) g X = c * gdot f g X := by
  simp only [gdot, pd_smul _ _ c hf, mul_assoc, Finset.mul_sum]

theorem gdot_comm (f g : (ι → Plane) → ℝ) (X : ι → Plane) : gdot f g X = gdot g f X := by
  simp only [gdot, mul_comm]

/-! ### The two forms -/

/-- The scalar product in `L²` of the torus. -/
def ip (L : ℝ) (f g : (ι → Plane) → ℝ) : ℝ := ∫ X in cells ι L, f X * g X

/-- The bilinear form of the energy. -/
def en (L : ℝ) (U f g : (ι → Plane) → ℝ) : ℝ :=
  ∫ X in cells ι L, (gdot f g X + U X * (f X * g X))

omit [DecidableEq ι] in
theorem ip_self (L : ℝ) (f : (ι → Plane) → ℝ) : ip L f f = ∫ X in cells ι L, f X ^ 2 := by
  simp [ip, sq]

theorem en_self (L : ℝ) (U f : (ι → Plane) → ℝ) : en L U f f = formEnergy L U f := by
  simp [en, formEnergy, gradSq_eq_gdot, sq]

omit [DecidableEq ι] in
theorem ip_comm (L : ℝ) (f g : (ι → Plane) → ℝ) : ip L f g = ip L g f := by
  simp only [ip, mul_comm]

theorem en_comm (L : ℝ) (U f g : (ι → Plane) → ℝ) : en L U f g = en L U g f := by
  simp only [en, gdot_comm f g, mul_comm (f _)]

omit [DecidableEq ι] in
theorem ip_self_nonneg (L : ℝ) (f : (ι → Plane) → ℝ) : 0 ≤ ip L f f :=
  integral_nonneg fun _ => mul_self_nonneg _

variable (ι) in
/-- The continuously differentiable functions. -/
def smooth : Submodule ℝ ((ι → Plane) → ℝ) where
  carrier := {f | ContDiff ℝ 1 f}
  add_mem' {f g} hf hg := by
    simp only [mem_ofPred_eq] at hf hg ⊢
    exact hf.add hg
  zero_mem' := by
    simp only [mem_ofPred_eq]
    exact contDiff_const (c := (0 : ℝ))
  smul_mem' c f hf := by
    simp only [mem_ofPred_eq] at hf ⊢
    exact hf.const_smul c

theorem integrableOn_en {L : ℝ} (hL : 0 < L) {U f g : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    IntegrableOn (fun X => gdot f g X + U X * (f X * g X)) (cells ι L) :=
  (integrableOn_cells hL (continuous_gdot hf hg)).add
    (integrableOn_cells_mul hL hU hB (hf.continuous.mul hg.continuous))

omit [DecidableEq ι] in
theorem ip_add {L : ℝ} (hL : 0 < L) {f f' g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) : ip L (f + f') g = ip L f g + ip L f' g := by
  have h1 : IntegrableOn (fun X => f X * g X) (cells ι L) :=
    integrableOn_cells hL (hf.continuous.mul hg.continuous)
  have h2 : IntegrableOn (fun X => f' X * g X) (cells ι L) :=
    integrableOn_cells hL (hf'.continuous.mul hg.continuous)
  unfold ip
  rw [← integral_add h1 h2]
  simp only [Pi.add_apply, add_mul]

omit [DecidableEq ι] in
theorem ip_smul (L c : ℝ) (f g : (ι → Plane) → ℝ) : ip L (c • f) g = c * ip L f g := by
  unfold ip
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem en_add {L : ℝ} (hL : 0 < L) {U : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) {f f' g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) :
    en L U (f + f') g = en L U f g + en L U f' g := by
  unfold en
  rw [← integral_add (integrableOn_en hL hU hB hf hg) (integrableOn_en hL hU hB hf' hg)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [gdot_add hf hf', Pi.add_apply]
  ring

theorem en_smul (L c : ℝ) (U : (ι → Plane) → ℝ) {f g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    en L U (c • f) g = c * en L U f g := by
  unfold en
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [gdot_smul c hf, Pi.smul_apply, smul_eq_mul]
  ring

variable (ι) in
/-- The scalar product as a bilinear form. -/
def ipL {L : ℝ} (hL : 0 < L) : smooth ι →ₗ[ℝ] smooth ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ip L (f : (ι → Plane) → ℝ) g)
    (fun f f' g => ip_add hL f.2 f'.2 g.2) (fun c f g => ip_smul L c (f : (ι → Plane) → ℝ) g)
    (fun f g g' => by
      rw [ip_comm, ip_comm L (f : (ι → Plane) → ℝ), ip_comm L (f : (ι → Plane) → ℝ)]
      exact ip_add hL g.2 g'.2 f.2)
    (fun c f g => by
      rw [ip_comm, ip_comm L (f : (ι → Plane) → ℝ)]
      exact ip_smul L c (g : (ι → Plane) → ℝ) f)

/-- The energy as a bilinear form. -/
def enL {L : ℝ} (hL : 0 < L) {U : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) : smooth ι →ₗ[ℝ] smooth ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => en L U (f : (ι → Plane) → ℝ) g)
    (fun f f' g => en_add hL hU hB f.2 f'.2 g.2) (fun c f g => en_smul L c U f.2)
    (fun f g g' => by
      rw [en_comm, en_comm L U (f : (ι → Plane) → ℝ), en_comm L U (f : (ι → Plane) → ℝ)]
      exact en_add hL hU hB g.2 g'.2 f.2)
    (fun c f g => by
      rw [en_comm, en_comm L U (f : (ι → Plane) → ℝ)]
      exact en_smul L c U g.2)

omit [DecidableEq ι] in
@[simp] theorem ipL_apply {L : ℝ} (hL : 0 < L) (f g : smooth ι) :
    ipL ι hL f g = ip L (f : (ι → Plane) → ℝ) g := rfl

@[simp] theorem enL_apply {L : ℝ} (hL : 0 < L) {U : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) (f g : smooth ι) :
    enL hL hU hB f g = en L U (f : (ι → Plane) → ℝ) g := rfl

theorem en_mono {L : ℝ} (hL : 0 < L) {U U' f : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) (hU' : Measurable U') (hB' : ∃ B, ∀ X, |U' X| ≤ B)
    (hf : ContDiff ℝ 1 f) (h : ∀ X, f X ≠ 0 → U X ≤ U' X) : en L U f f ≤ en L U' f f := by
  refine integral_mono (integrableOn_en hL hU hB hf hf) (integrableOn_en hL hU' hB' hf hf)
    fun X => ?_
  rcases eq_or_ne (f X) 0 with h0 | h0
  · simp [h0]
  · have := mul_le_mul_of_nonneg_right (h X h0) (mul_self_nonneg (f X))
    simpa using this

/-! ### Two groups of particles, and other names for the particles -/

/-- Restriction to some of the particles, as a linear map. -/
def resL (σ : κ → ι) : (ι → Plane) →L[ℝ] (κ → Plane) :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (σ a)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem resL_apply (σ : κ → ι) (X : ι → Plane) : resL σ X = X ∘ σ := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem contDiff_comp {F : (κ → Plane) → ℝ} (hF : ContDiff ℝ 1 F) (σ : κ → ι) :
    ContDiff ℝ 1 fun X : ι → Plane => F (X ∘ σ) := hF.comp (resL σ).contDiff

omit [DecidableEq κ] in
theorem pd_comp {F : (κ → Plane) → ℝ} (hF : ContDiff ℝ 1 F) (σ : κ → ι) (i : ι) (k : Fin 2)
    (X : ι → Plane) : pd i k (fun X => F (X ∘ σ)) X =
      fderiv ℝ F (X ∘ σ) ((Pi.single i (EuclideanSpace.single k 1) : ι → Plane) ∘ σ) := by
  unfold pd
  have h := ((hF.differentiable (by simp) (X ∘ σ)).hasFDerivAt).comp X (resL σ).hasFDerivAt
  rw [HasFDerivAt.fderiv (f := fun X : ι → Plane => F (X ∘ σ)) h]
  rfl

/-- The product of functions of two groups of particles. -/
def tens (f : (ι → Plane) → ℝ) (g : (κ → Plane) → ℝ) : (ι ⊕ κ → Plane) → ℝ :=
  fun X => f (X ∘ Sum.inl) * g (X ∘ Sum.inr)

omit [DecidableEq ι] [DecidableEq κ] in
theorem contDiff_tens {f : (ι → Plane) → ℝ} {g : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 (tens f g) :=
  (hf.comp (resL (Sum.inl : ι → ι ⊕ κ)).contDiff).mul
    (hg.comp (resL (Sum.inr : κ → ι ⊕ κ)).contDiff)

theorem pd_mul (i : ι) (k : Fin 2) {f g : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (X : ι → Plane) :
    pd i k (fun X => f X * g X) X = pd i k f X * g X + f X * pd i k g X := by
  unfold pd
  rw [fderiv_fun_mul (hf.differentiable (by simp) X) (hg.differentiable (by simp) X)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem pd_tens_inl {f : (ι → Plane) → ℝ} {g : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : ι) (k : Fin 2) (X : ι ⊕ κ → Plane) :
    pd (Sum.inl i) k (tens f g) X = pd i k f (X ∘ Sum.inl) * g (X ∘ Sum.inr) := by
  unfold tens
  rw [pd_mul _ _ (contDiff_comp hf Sum.inl) (contDiff_comp hg Sum.inr), pd_comp hf, pd_comp hg]
  have h1 : (Pi.single (Sum.inl i) (EuclideanSpace.single k 1) : ι ⊕ κ → Plane) ∘ Sum.inl =
      Pi.single i (EuclideanSpace.single k 1) := by
    funext a; simp [Pi.single_apply]
  have h2 : (Pi.single (Sum.inl i) (EuclideanSpace.single k 1) : ι ⊕ κ → Plane) ∘ Sum.inr = 0 := by
    funext a; simp
  rw [h1, h2, map_zero, mul_zero, add_zero]
  rfl

theorem pd_tens_inr {f : (ι → Plane) → ℝ} {g : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (i : κ) (k : Fin 2) (X : ι ⊕ κ → Plane) :
    pd (Sum.inr i) k (tens f g) X = f (X ∘ Sum.inl) * pd i k g (X ∘ Sum.inr) := by
  unfold tens
  rw [pd_mul _ _ (contDiff_comp hf Sum.inl) (contDiff_comp hg Sum.inr), pd_comp hf, pd_comp hg]
  have h1 : (Pi.single (Sum.inr i) (EuclideanSpace.single k 1) : ι ⊕ κ → Plane) ∘ Sum.inr =
      Pi.single i (EuclideanSpace.single k 1) := by
    funext a; simp [Pi.single_apply]
  have h2 : (Pi.single (Sum.inr i) (EuclideanSpace.single k 1) : ι ⊕ κ → Plane) ∘ Sum.inl = 0 := by
    funext a; simp
  rw [h1, h2, map_zero, zero_mul, zero_add]
  rfl

theorem gdot_tens {f f' : (ι → Plane) → ℝ} {g g' : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) (hg' : ContDiff ℝ 1 g') (X : ι ⊕ κ → Plane) :
    gdot (tens f g) (tens f' g') X =
      gdot f f' (X ∘ Sum.inl) * (g (X ∘ Sum.inr) * g' (X ∘ Sum.inr)) +
        f (X ∘ Sum.inl) * f' (X ∘ Sum.inl) * gdot g g' (X ∘ Sum.inr) := by
  unfold gdot
  rw [Fintype.sum_sum_type]
  simp only [pd_tens_inl hf hg, pd_tens_inl hf' hg', pd_tens_inr hf hg, pd_tens_inr hf' hg',
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- Fubini's theorem for two groups of particles. -/
theorem integral_cells_sum (L : ℝ) (F : (ι → Plane) → ℝ) (G : (κ → Plane) → ℝ) :
    ∫ X in cells (ι ⊕ κ) L, F (X ∘ Sum.inl) * G (X ∘ Sum.inr) =
      (∫ X in cells ι L, F X) * ∫ X in cells κ L, G X := by
  have h := volume_measurePreserving_sumPiEquivProdPi fun _ : ι ⊕ κ => Plane
  have hc : cells (ι ⊕ κ) L = (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => Plane) ⁻¹'
      (cells ι L ×ˢ cells κ L) := by
    ext X
    simp only [cells, mem_ofPred_eq, mem_preimage, mem_prod, Sum.forall]
    rfl
  rw [← setIntegral_prod_mul, ← Measure.volume_eq_prod, hc,
    ← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem ip_tens (L : ℝ) (f f' : (ι → Plane) → ℝ) (g g' : (κ → Plane) → ℝ) :
    ip L (tens f g) (tens f' g') = ip L f f' * ip L g g' := by
  unfold ip
  rw [← integral_cells_sum]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only [tens]
  ring

theorem en_tens {L : ℝ} (hL : 0 < L) {U₁ : (ι → Plane) → ℝ} {U₂ : (κ → Plane) → ℝ}
    (hU₁ : Measurable U₁) (hB₁ : ∃ B, ∀ X, |U₁ X| ≤ B) (hU₂ : Measurable U₂)
    (hB₂ : ∃ B, ∀ X, |U₂ X| ≤ B) {f f' : (ι → Plane) → ℝ} {g g' : (κ → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) (hf' : ContDiff ℝ 1 f') (hg : ContDiff ℝ 1 g) (hg' : ContDiff ℝ 1 g') :
    en L (fun X => U₁ (X ∘ Sum.inl) + U₂ (X ∘ Sum.inr)) (tens f g) (tens f' g') =
      en L U₁ f f' * ip L g g' + ip L f f' * en L U₂ g g' := by
  unfold en ip
  rw [← integral_cells_sum, ← integral_cells_sum, ← integral_add]
  · refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [gdot_tens hf hf' hg hg']
    simp only [tens]
    ring
  · have h1 : IntegrableOn (fun X : ι ⊕ κ → Plane =>
        gdot f f' (X ∘ Sum.inl) * (g (X ∘ Sum.inr) * g' (X ∘ Sum.inr)) +
        U₁ (X ∘ Sum.inl) * (f (X ∘ Sum.inl) * f' (X ∘ Sum.inl) *
          (g (X ∘ Sum.inr) * g' (X ∘ Sum.inr)))) (cells (ι ⊕ κ) L) := by
      refine (integrableOn_cells hL ?_).add (integrableOn_cells_mul hL
        (U := fun X : ι ⊕ κ → Plane => U₁ (X ∘ Sum.inl)) ?_ ?_ ?_)
      · exact ((continuous_gdot hf hf').comp (resL Sum.inl).continuous).mul
          ((hg.continuous.mul hg'.continuous).comp (resL Sum.inr).continuous)
      · exact hU₁.comp (resL Sum.inl).continuous.measurable
      · exact hB₁.imp fun B hB X => hB _
      · exact ((hf.continuous.mul hf'.continuous).comp (resL Sum.inl).continuous).mul
          ((hg.continuous.mul hg'.continuous).comp (resL Sum.inr).continuous)
    refine h1.congr (.of_forall fun X => ?_)
    simp only
    ring
  · have h1 : IntegrableOn (fun X : ι ⊕ κ → Plane =>
        f (X ∘ Sum.inl) * f' (X ∘ Sum.inl) * gdot g g' (X ∘ Sum.inr) +
        U₂ (X ∘ Sum.inr) * (f (X ∘ Sum.inl) * f' (X ∘ Sum.inl) *
          (g (X ∘ Sum.inr) * g' (X ∘ Sum.inr)))) (cells (ι ⊕ κ) L) := by
      refine (integrableOn_cells hL ?_).add (integrableOn_cells_mul hL
        (U := fun X : ι ⊕ κ → Plane => U₂ (X ∘ Sum.inr)) ?_ ?_ ?_)
      · exact ((hf.continuous.mul hf'.continuous).comp (resL Sum.inl).continuous).mul
          ((continuous_gdot hg hg').comp (resL Sum.inr).continuous)
      · exact hU₂.comp (resL Sum.inr).continuous.measurable
      · exact hB₂.imp fun B hB X => hB _
      · exact ((hf.continuous.mul hf'.continuous).comp (resL Sum.inl).continuous).mul
          ((hg.continuous.mul hg'.continuous).comp (resL Sum.inr).continuous)
    refine h1.congr (.of_forall fun X => ?_)
    simp only
    ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- New names for the particles. -/
theorem integral_cells_equiv (L : ℝ) (σ : κ ≃ ι) (F : (κ → Plane) → ℝ) :
    ∫ X in cells ι L, F (X ∘ σ) = ∫ Y in cells κ L, F Y := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) σ).symm
  have hc : cells ι L = (MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) σ).symm ⁻¹' cells κ L := by
    ext X
    simp only [cells, mem_ofPred_eq, mem_preimage]
    exact ⟨fun h i => h (σ i), fun h i => by
      have := h (σ.symm i)
      rwa [show (MeasurableEquiv.piCongrLeft (fun _ : ι => Plane) σ).symm X (σ.symm i) = X (σ (σ.symm i))
        from rfl, σ.apply_symm_apply] at this⟩
  rw [hc, ← h.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
  rfl

theorem gdot_equiv (σ : κ ≃ ι) {f g : (κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (X : ι → Plane) :
    gdot (fun X => f (X ∘ σ)) (fun X => g (X ∘ σ)) X = gdot f g (X ∘ σ) := by
  unfold gdot
  rw [← σ.sum_comp]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have h1 : (Pi.single (σ i) (EuclideanSpace.single k 1) : ι → Plane) ∘ σ =
      Pi.single i (EuclideanSpace.single k 1) := by
    funext a; simp [Pi.single_apply]
  rw [pd_comp hf, pd_comp hg, h1]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem ip_equiv (L : ℝ) (σ : κ ≃ ι) (f g : (κ → Plane) → ℝ) :
    ip L (fun X => f (X ∘ σ)) (fun X => g (X ∘ σ)) = ip L f g :=
  integral_cells_equiv L σ fun Y => f Y * g Y

theorem en_equiv (L : ℝ) (σ : κ ≃ ι) (U : (κ → Plane) → ℝ) {f g : (κ → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    en L (fun X => U (X ∘ σ)) (fun X => f (X ∘ σ)) (fun X => g (X ∘ σ)) = en L U f g := by
  unfold en
  simp only [gdot_equiv σ hf hg]
  exact integral_cells_equiv L σ fun Y => gdot f g Y + U Y * (f Y * g Y)

end BoseGas2D.Gas.Colouring
