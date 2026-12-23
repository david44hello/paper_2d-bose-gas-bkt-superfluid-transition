-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionHole

/-!
# Insertion: the square integral of the hole

The integral of the square of the hole over the position of the first particle, as a function of the
other positions, and its derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-- The square integral of the hole over the first position. -/
def holeArea (L : ℝ) (k : Plane → ℝ) {n : ℕ} (X : Fin n → Plane) : ℝ :=
  ∫ z in cell L, hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2

section Area

variable {L : ℝ} {k : Plane → ℝ} {n : ℕ}

theorem measurable_cons_left (X : Fin n → Plane) :
    Measurable fun z : Plane => (Fin.cons z X : Fin (n + 1) → Plane) :=
  Unfold.measurable_cons measurable_id measurable_const

theorem measurable_hole_cons (hk : IsCut L k) (X : Fin n → Plane) :
    Measurable fun z : Plane => hole k (Fin.cons z X : Fin (n + 1) → Plane) :=
  (hole_tame hk).continuous.measurable.comp (measurable_cons_left X)

theorem abs_hole_le_one (hk : IsCut L k) (Y : Fin (n + 1) → Plane) : |hole k Y| ≤ 1 := by
  rw [abs_of_nonneg (hole_nonneg hk Y)]
  exact hole_le_one hk Y

theorem integrableOn_hole_sq (hL : 0 < L) (hk : IsCut L k) (X : Fin n → Plane) :
    IntegrableOn (fun z => hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2) (cell L) := by
  refine integrableOn_cell hL ((measurable_hole_cons hk X).pow_const 2) (M := 1) fun z => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_hole_le_one hk _)

theorem isCut_measurable (hk : IsCut L k) : Measurable k := by
  obtain ⟨C, hC⟩ := hk.lipschitz
  exact hC.continuous.measurable

theorem abs_cut_le (hk : IsCut L k) (w : Plane) : |k w| ≤ 1 := by
  rw [abs_of_nonneg (hk.nonneg w)]; exact hk.le_one w

theorem le_holeArea (hL : 0 < L) (hk : IsCut L k) {α : ℝ} (hα : ∫ z in cell L, k z ≤ α)
    (X : Fin n → Plane) : L ^ 2 - 2 * (n * α) ≤ holeArea L k X := by
  have hm := isCut_measurable hk
  have hi : ∀ i : Fin n, IntegrableOn (fun z => k (z - X i)) (cell L) := fun i =>
    integrableOn_cell hL (hm.comp (measurable_id.sub_const _)) fun z => abs_cut_le hk _
  have := isFiniteMeasure_cell hL
  have hi1 : IntegrableOn (fun _ : Plane => (1 : ℝ)) (cell L) := integrable_const _
  have hi2 : IntegrableOn (fun z => 2 * ∑ i : Fin n, k (z - X i)) (cell L) :=
    (integrable_finsetSum _ fun i _ => hi i).const_mul 2
  have h1 : ∫ z in cell L, (1 - 2 * ∑ i : Fin n, k (z - X i)) =
      L ^ 2 - 2 * (n * ∫ z in cell L, k z) := by
    rw [integral_sub hi1 hi2, integral_const_mul, integral_finsetSum _ fun i _ => hi i,
      setIntegral_const, volume_real_cell hL]
    simp_rw [integral_cell_shift hL hm (abs_cut_le hk) hk.period]
    simp
  have h2 : ∫ z in cell L, (1 - 2 * ∑ i : Fin n, k (z - X i)) ≤ holeArea L k X := by
    refine integral_mono (hi1.sub hi2) (integrableOn_hole_sq hL hk X) fun z => ?_
    have h3 := one_sub_sum_le_hole hk (Fin.cons z X : Fin (n + 1) → Plane)
    simp only [Fin.cons_zero, Fin.cons_succ] at h3
    simp only
    nlinarith [sq_nonneg (1 - hole k (Fin.cons z X : Fin (n + 1) → Plane))]
  have h3 := mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem holeArea_lipschitz (hL : 0 < L) (hk : IsCut L k) :
    ∃ C, LipschitzWith C (holeArea L k : (Fin n → Plane) → ℝ) := by
  obtain ⟨⟨C, hC⟩, -⟩ := (hole_tame (n := n) hk).mul (hole_tame hk)
  refine ⟨_, LipschitzWith.of_dist_le' (K := C * L ^ 2) fun X X' => ?_⟩
  rw [holeArea, holeArea, Real.dist_eq, ← Real.norm_eq_abs,
    ← integral_sub (integrableOn_hole_sq hL hk X) (integrableOn_hole_sq hL hk X')]
  have h : ∀ z ∈ cell L, ‖hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 -
      hole k (Fin.cons z X' : Fin (n + 1) → Plane) ^ 2‖ ≤ C * dist X X' := fun z _ => by
    have h1 := hC.dist_le_mul (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons z X')
    rw [Real.dist_eq, ← sq, ← sq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.2)
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simpa using dist_le_pi_dist X X' i
  refine (norm_setIntegral_le_of_norm_le_const (by
    rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_lt_top) h).trans (le_of_eq ?_)
  rw [volume_real_cell hL]
  ring

theorem holeArea_periodic (hk : IsCut L k) (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    holeArea L k (fun i => X i + period L (u i)) = holeArea L k X := by
  rw [holeArea, holeArea]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := hole_periodic hk (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 u)
  simp only at h ⊢
  rw [← h]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Unfold.period_zero]

theorem hole_cons_comp (z : Plane) (X : Fin n → Plane) (σ : Equiv.Perm (Fin n)) :
    hole k (Fin.cons z (X ∘ σ) : Fin (n + 1) → Plane) =
      hole k (Fin.cons z X : Fin (n + 1) → Plane) := by
  rw [hole, hole]
  simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  congr 1
  exact σ.iSup_comp (g := fun i => k (z - X i))

theorem holeArea_comp (X : Fin n → Plane) (σ : Equiv.Perm (Fin n)) :
    holeArea L k (X ∘ σ) = holeArea L k X := by
  rw [holeArea, holeArea]
  simp_rw [hole_cons_comp]

/-! ### Derivatives -/

theorem exists_fderiv_hole_le (hk : IsCut L k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Y v : Fin (n + 1) → Plane), |fderiv ℝ (hole k) Y v| ≤ C * ‖v‖ :=
  (hole_tame hk).exists_fderiv_le

theorem measurable_fderiv_hole (X : Fin n → Plane) (v : Fin (n + 1) → Plane) :
    Measurable fun z : Plane => fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) v :=
  (measurable_fderiv_apply_const ℝ (hole k) v).comp (measurable_cons_left X)

/-- The derivative of the square integral. -/
theorem fderiv_holeArea (hL : 0 < L) (hk : IsCut L k) {X : Fin n → Plane}
    (hA : DifferentiableAt ℝ (holeArea L k) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)),
      DifferentiableAt ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)) (w : Fin n → Plane) :
    fderiv ℝ (holeArea L k) X w = ∫ z in cell L, 2 * (hole k (Fin.cons z X : Fin (n + 1) → Plane) *
      fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)) := by
  have := isFiniteMeasure_cell hL
  obtain ⟨⟨C, hC⟩, -⟩ := (hole_tame (n := n) hk).mul (hole_tame hk)
  have h1 := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict (cell L))
    (F := fun (s : ℝ) z => hole k (Fin.cons z (X + s • w) : Fin (n + 1) → Plane) ^ 2) (x₀ := 0)
    (s := univ) (bound := fun _ => C * ‖w‖)
    (F' := fun z => 2 * (hole k (Fin.cons z X : Fin (n + 1) → Plane) *
      fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)))
    univ_mem
    (Eventually.of_forall fun s =>
      ((measurable_hole_cons hk (X + s • w)).pow_const 2).aestronglyMeasurable)
    (integrableOn_hole_sq hL hk _)
    (((measurable_hole_cons hk X).mul (measurable_fderiv_hole X _)).const_mul 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_) (integrable_const _) (hd.mono fun z hz => ?_)
  · have h2 : HasDerivAt (fun s : ℝ => holeArea L k (X + s • w)) (fderiv ℝ (holeArea L k) X w) 0 :=
      hA.hasFDerivAt.hasLineDerivAt w
    exact h2.unique h1.2
  · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun s s' => ?_)
    have h2 := hC.dist_le_mul (Fin.cons z (X + s • w) : Fin (n + 1) → Plane)
      (Fin.cons z (X + s' • w))
    rw [← sq, ← sq] at h2
    refine h2.trans ?_
    have h3 : dist (Fin.cons z (X + s • w) : Fin (n + 1) → Plane) (Fin.cons z (X + s' • w)) ≤
        ‖w‖ * dist s s' := by
      rw [cons_add_smul, cons_add_smul, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_cons_zero_le w) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 C.2).trans (le_of_eq ?_)
    simp
    ring
  · have h2 : HasDerivAt (fun s : ℝ => hole k ((Fin.cons z X : Fin (n + 1) → Plane) +
        s • (Fin.cons 0 w : Fin (n + 1) → Plane)))
        (fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)) 0 :=
      hz.hasFDerivAt.hasLineDerivAt _
    have h3 := h2.pow 2
    simp_rw [cons_add_smul]
    convert! h3 using 1
    simp
    ring

/-- Points where the hole and all cutoffs are differentiable. -/
def IsGood (k : Plane → ℝ) {n : ℕ} (Y : Fin (n + 1) → Plane) : Prop :=
  DifferentiableAt ℝ (hole k) Y ∧ ∀ i : Fin n, DifferentiableAt ℝ k (Y 0 - Y i.succ)

theorem ae_isGood (hL : 0 < L) (hk : IsCut L k) :
    ∀ᵐ X : Fin n → Plane, DifferentiableAt ℝ (holeArea L k) X ∧
      ∀ᵐ z ∂(volume.restrict (cell L)), IsGood k (Fin.cons z X : Fin (n + 1) → Plane) := by
  obtain ⟨⟨C, hC⟩, -⟩ := hole_tame (n := n) hk
  obtain ⟨C', hC'⟩ := hk.lipschitz
  obtain ⟨C'', hC''⟩ := holeArea_lipschitz (n := n) hL hk
  have h1 : ∀ᵐ X : Fin n → Plane, ∀ᵐ z : Plane,
      DifferentiableAt ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) :=
    ae_cons hC.ae_differentiableAt
  filter_upwards [h1, hC''.ae_differentiableAt] with X hX hX'
  refine ⟨hX', ae_restrict_of_ae ?_⟩
  have h2 : ∀ i : Fin n, ∀ᵐ z : Plane, DifferentiableAt ℝ k (z - X i) := fun i =>
    (measurePreserving_sub_right (volume : Measure Plane) (X i)).quasiMeasurePreserving.ae
      hC'.ae_differentiableAt
  filter_upwards [hX, ae_all_iff.2 h2] with z hz hz'
  exact ⟨hz, by simpa using hz'⟩

theorem gradP_period (hk : IsCut L k) (w : Plane) (u : Fin 2 → ℤ) :
    gradP k (w + period L u) = gradP k w := by
  have h : fderiv ℝ k (w + period L u) = fderiv ℝ k w := by
    rw [← fderiv_comp_add_right]
    congr 1
    funext x
    exact hk.period x u
  rw [gradP, gradP, h]

theorem exists_gradP_le (hk : IsCut L k) : ∃ M, ∀ w, |gradP k w| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := IsTame.exists_fderiv_le (f := k) ⟨hk.lipschitz, 1, abs_cut_le hk⟩
  refine ⟨∑ j : Fin 2, (C * ‖(EuclideanSpace.single j 1 : Plane)‖) ^ 2, fun w => ?_⟩
  rw [abs_of_nonneg (gradP_nonneg _ _), gradP]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2

theorem exists_gradSq_le {f : (Fin n → Plane) → ℝ} (hf : IsTame f) : ∃ M, ∀ X, |gradSq f X| ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_fderiv_le
  refine ⟨∑ i : Fin n, ∑ j : Fin 2,
    (C * ‖(Pi.single i (EuclideanSpace.single j 1) : Fin n → Plane)‖) ^ 2, fun X => ?_⟩
  rw [abs_of_nonneg (gradSq_nonneg _ _), gradSq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2

theorem integrableOn_gradSq_hole (hL : 0 < L) (hk : IsCut L k) (X : Fin n → Plane) :
    IntegrableOn (fun z => gradSq (hole k) (Fin.cons z X : Fin (n + 1) → Plane)) (cell L) := by
  obtain ⟨M, hM⟩ := exists_gradSq_le (hole_tame (n := n) hk)
  exact integrableOn_cell hL ((measurable_gradSq _).comp (measurable_cons_left X)) fun z => hM _

/-- The Dirichlet integral of the hole over the first position. -/
theorem integral_gradSq_hole_le (hL : 0 < L) (hk : IsCut L k) {δ : ℝ}
    (hδ : ∫ z in cell L, gradP k z ≤ δ) {X : Fin n → Plane}
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), IsGood k (Fin.cons z X : Fin (n + 1) → Plane)) :
    ∫ z in cell L, gradSq (hole k) (Fin.cons z X : Fin (n + 1) → Plane) ≤ 2 * (n * δ) := by
  obtain ⟨M, hM⟩ := exists_gradP_le hk
  have hm := measurable_gradP k
  have hi : ∀ i : Fin n, IntegrableOn (fun z => gradP k (z - X i)) (cell L) := fun i =>
    integrableOn_cell hL (hm.comp (measurable_id.sub_const _)) fun z => hM _
  calc _ ≤ ∫ z in cell L, 2 * ∑ i : Fin n, gradP k (z - X i) := by
        refine integral_mono_ae (integrableOn_gradSq_hole hL hk X)
          ((integrable_finsetSum _ fun i _ => hi i).const_mul 2) (hd.mono fun z hz => ?_)
        simpa using gradSq_hole_le hz.1 hz.2
    _ = 2 * (n * ∫ z in cell L, gradP k z) := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
        simp_rw [integral_cell_shift hL hm hM (gradP_period hk)]
        simp
    _ ≤ _ := by gcongr

end Area

end BoseGas2D.Gas.Insertion
