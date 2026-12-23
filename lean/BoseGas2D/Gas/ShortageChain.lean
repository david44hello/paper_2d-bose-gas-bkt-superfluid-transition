-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageFiber

/-!
# Shortage: a state of many particles in one orbital

The particles are added one after the other. Each one is in the orbital `f` and keeps away from the
particles before it, by the factor `hole k`. The kinetic energy is at most the sum of the Dirichlet
integrals of the orbital and of the cutoffs.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

/-- An orbital with the maximal density `M` and the kinetic energy `e`. -/
structure IsOrbital (L : ℝ) (f : Plane → ℝ) (M e : ℝ) : Prop where
  tame : IsTame f
  differentiable : Differentiable ℝ f
  period : ∀ w u, f (w + period L u) = f w
  sq_le : ∀ w, f w ^ 2 ≤ M
  norm : ∫ z in cell L, f z ^ 2 = 1
  energy : ∫ z in cell L, gradP f z ≤ e

/-- One particle in the orbital `f` that keeps away from the others. -/
def pocket (f k : Plane → ℝ) {n : ℕ} (Y : Fin (n + 1) → Plane) : ℝ := f (Y 0) * hole k Y

section Pocket

variable {L M e : ℝ} {f k : Plane → ℝ} {n : ℕ}

theorem pocket_tame (hf : IsOrbital L f M e) (hk : IsCut L k) :
    IsTame (pocket f k : (Fin (n + 1) → Plane) → ℝ) :=
  (hf.tame.comp ⟨1, lipschitz_head⟩).mul (hole_tame hk)

theorem pocket_periodic (hf : IsOrbital L f M e) (hk : IsCut L k) :
    IsPeriodic L (pocket f k : (Fin (n + 1) → Plane) → ℝ) := fun Y u => by
  rw [pocket, pocket, hole_periodic hk Y u, hf.period]

theorem IsCut.isBdd (hk : IsCut L k) : IsBdd k := by
  obtain ⟨C, hC⟩ := hk.lipschitz
  refine ⟨hC.continuous.measurable, 1, fun w => ?_⟩
  rw [abs_of_nonneg (hk.nonneg w)]
  exact hk.le_one w

theorem IsBdd.shift {g : Plane → ℝ} (hg : IsBdd g) (a : Plane) : IsBdd fun z => g (z - a) :=
  hg.comp (measurable_id.sub_const a)

theorem IsBdd.integral_shift (hL : 0 < L) {g : Plane → ℝ} (hg : IsBdd g)
    (hp : ∀ x u, g (x + period L u) = g x) (a : Plane) :
    ∫ z in cell L, g (z - a) = ∫ z in cell L, g z := by
  obtain ⟨hm, B, hB⟩ := hg
  exact integral_cell_shift hL hm hB hp a

/-- Most of the orbital is left over. -/
theorem le_area_pocket (hL : 0 < L) (hf : IsOrbital L f M e) (hk : IsCut L k) {α : ℝ}
    (hα : ∫ z in cell L, k z ≤ α) (X : Fin n → Plane) :
    1 - 2 * M * (n * α) ≤ area L (pocket f k) X := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (hf.sq_le 0)
  have hi := fun i : Fin n => hk.isBdd.shift (X i)
  have b1 := hf.tame.isBdd.sq
  have b2 : IsBdd fun z => 2 * M * ∑ i : Fin n, k (z - X i) :=
    (isBdd_const _).mul (isBdd_sum _ fun i _ => hi i)
  have h1 : ∫ z in cell L, (f z ^ 2 - 2 * M * ∑ i : Fin n, k (z - X i)) =
      1 - 2 * M * (n * ∫ z in cell L, k z) := by
    rw [integral_sub (b1.integrableOn_cell hL) (b2.integrableOn_cell hL), integral_const_mul,
      integral_finsetSum _ fun i _ => (hi i).integrableOn_cell hL, hf.norm]
    simp_rw [hk.isBdd.integral_shift hL hk.period]
    simp
  have h2 : ∫ z in cell L, (f z ^ 2 - 2 * M * ∑ i : Fin n, k (z - X i)) ≤
      area L (pocket f k) X := by
    refine integral_mono ((b1.integrableOn_cell hL).sub (b2.integrableOn_cell hL))
      (((pocket_tame hf hk).isBdd.cons_left X).sq.integrableOn_cell hL) fun z => ?_
    have h3 := one_sub_sum_le_hole hk (Fin.cons z X : Fin (n + 1) → Plane)
    have h4 : 0 ≤ ∑ i : Fin n, k (z - X i) := Finset.sum_nonneg fun i _ => hk.nonneg _
    simp only [pocket, Fin.cons_zero, Fin.cons_succ, mul_pow] at h3 ⊢
    set s := ∑ i : Fin n, k (z - X i)
    have h5 : 1 - 2 * s ≤ hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 := by
      nlinarith [sq_nonneg (1 - hole k (Fin.cons z X : Fin (n + 1) → Plane))]
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (f z))
    have h7 := mul_le_mul_of_nonneg_right (hf.sq_le z) h4
    linarith
  have h3 := mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg (α := ℝ) n)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * M)
  linarith

theorem gradSq_pocket_le (hf : IsOrbital L f M e) (hk : IsCut L k) {Y : Fin (n + 1) → Plane}
    (hd : DifferentiableAt ℝ (hole k) Y) :
    gradSq (pocket f k) Y ≤ 2 * gradP f (Y 0) + 2 * M * gradSq (hole k) Y := by
  have hD : ∀ v, fderiv ℝ (pocket f k) Y v =
      fderiv ℝ f (Y 0) (v 0) * hole k Y + f (Y 0) * fderiv ℝ (hole k) Y v := fun v => by
    have h1 : HasFDerivAt (fun Y' : Fin (n + 1) → Plane => f (Y' 0))
        ((fderiv ℝ f (Y 0)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) 0)) Y :=
      HasFDerivAt.comp Y (g := f) (hf.differentiable (Y 0)).hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) 0).hasFDerivAt
    have h2 : HasFDerivAt (pocket f k) _ Y := h1.mul hd.hasFDerivAt
    rw [h2.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
    ring
  have h0 := hole_nonneg hk Y
  have h1 := hole_le_one hk Y
  have hle : ∀ v, fderiv ℝ (pocket f k) Y v ^ 2 ≤
      2 * fderiv ℝ f (Y 0) (v 0) ^ 2 + 2 * M * fderiv ℝ (hole k) Y v ^ 2 := fun v => by
    rw [hD]
    have h2 : (fderiv ℝ f (Y 0) (v 0) * hole k Y) ^ 2 ≤ fderiv ℝ f (Y 0) (v 0) ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ h0 h1)
    have h3 : (f (Y 0) * fderiv ℝ (hole k) Y v) ^ 2 ≤ M * fderiv ℝ (hole k) Y v ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hf.sq_le _) (sq_nonneg _)
    nlinarith [sq_nonneg (fderiv ℝ f (Y 0) (v 0) * hole k Y - f (Y 0) * fderiv ℝ (hole k) Y v)]
  rw [gradSq_cons, gradSq_cons, mul_add, ← add_assoc, gradP, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · simpa using hle (Fin.cons (EuclideanSpace.single j 1) 0)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simpa using hle (Fin.cons 0 (Pi.single i (EuclideanSpace.single j 1)))

/-- The Dirichlet integral over the first position. -/
theorem integral_gradSq_pocket_le (hL : 0 < L) (hf : IsOrbital L f M e) (hk : IsCut L k) {δ : ℝ}
    (hδ : ∫ z in cell L, gradP k z ≤ δ) :
    ∀ᵐ X : Fin n → Plane, ∫ z in cell L, gradSq (pocket f k) (Fin.cons z X) ≤
      2 * e + 4 * M * (n * δ) := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (hf.sq_le 0)
  have hkt : IsTame k := ⟨hk.lipschitz, hk.isBdd.2⟩
  obtain ⟨C, hC⟩ := (hole_tame (n := n) hk).1
  obtain ⟨C', hC'⟩ := hk.lipschitz
  have hgp : ∀ w u, gradP k (w + period L u) = gradP k w := fun w u => by
    have h : fderiv ℝ k (w + period L u) = fderiv ℝ k w := by
      rw [← fderiv_comp_add_right]
      congr 1
      funext x
      exact hk.period x u
    rw [gradP, gradP, h]
  filter_upwards [ae_cons hC.ae_differentiableAt] with X hX
  have h2 : ∀ i : Fin n, ∀ᵐ z : Plane, DifferentiableAt ℝ k (z - X i) := fun i =>
    (measurePreserving_sub_right (volume : Measure Plane) (X i)).quasiMeasurePreserving.ae
      hC'.ae_differentiableAt
  have hi := fun i : Fin n => hkt.isBdd_gradP.shift (X i)
  have b1 : IsBdd fun z => 2 * gradP f z := (isBdd_const _).mul hf.tame.isBdd_gradP
  have b2 : IsBdd fun z => 4 * M * ∑ i : Fin n, gradP k (z - X i) :=
    (isBdd_const _).mul (isBdd_sum _ fun i _ => hi i)
  calc _ ≤ ∫ z in cell L, (2 * gradP f z + 4 * M * ∑ i : Fin n, gradP k (z - X i)) := by
        refine integral_mono_ae (((pocket_tame hf hk).isBdd_gradSq.cons_left X).integrableOn_cell hL)
          ((b1.add b2).integrableOn_cell hL) (ae_restrict_of_ae ?_)
        filter_upwards [hX, ae_all_iff.2 h2] with z hz hz'
        have h3 := gradSq_pocket_le hf hk hz
        have h4 := gradSq_hole_le hz (by simpa using hz')
        simp only [Fin.cons_zero, Fin.cons_succ] at h3 h4 ⊢
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * M)
        linarith
    _ = 2 * (∫ z in cell L, gradP f z) + 4 * M * (n * ∫ z in cell L, gradP k z) := by
        rw [integral_add (b1.integrableOn_cell hL) (b2.integrableOn_cell hL), integral_const_mul,
          integral_const_mul, integral_finsetSum _ fun i _ => (hi i).integrableOn_cell hL]
        simp_rw [hkt.isBdd_gradP.integral_shift hL hgp]
        simp
    _ ≤ _ := by
        have := hf.energy
        gcongr

end Pocket

/-- **Particles in one orbital that keep away from each other.** -/
theorem exists_chain {L M e : ℝ} (hL : 0 < L) {f k : Plane → ℝ} (hf : IsOrbital L f M e)
    (hk : IsCut L k) {α δ : ℝ} (hα : ∫ z in cell L, k z ≤ α) (hδ : ∫ z in cell L, gradP k z ≤ δ)
    {N : ℕ} (hN : 4 * M * (N * α) ≤ 1) : ∀ n ≤ N, ∃ ψ : (Fin n → Plane) → ℝ, IsTame ψ ∧
      IsPeriodic L ψ ∧ ∫ X in cells (Fin n) L, ψ X ^ 2 = 1 ∧
      ∫ X in cells (Fin n) L, gradSq ψ X ≤ n * (4 * e + 8 * M * (N * δ)) ∧
      ∀ X, ψ X ≠ 0 → (∀ i, f (X i) ≠ 0) ∧ ∀ i j, i < j → k (X i - X j) ≠ 1 := by
  have hM : 0 ≤ M := (sq_nonneg _).trans (hf.sq_le 0)
  have hα0 : 0 ≤ α := (integral_nonneg fun z => hk.nonneg z).trans hα
  have hδ0 : 0 ≤ δ := (integral_nonneg fun z => gradP_nonneg k z).trans hδ
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ => 1, isTame_const 1, fun _ _ => rfl, ?_, ?_, fun X _ =>
      ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
    · have h1 : cells (Fin 0) L = univ := by ext X; simp [cells]
      rw [h1, Measure.restrict_univ, volume_pi, Measure.pi_of_empty _ 0]
      simp
    · simp [gradSq]
  | succ n ih =>
    intro hn
    obtain ⟨ψ, hψ, hψp, hψ1, hψg, hψs⟩ := ih (by omega)
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (by omega : n ≤ N)
    have ha : ∀ X : Fin n → Plane, 1 / 2 ≤ area L (pocket f k) X := fun X => by
      refine le_trans ?_ (le_area_pocket hL hf hk hα X)
      have h1 : 2 * M * (n * α) ≤ 2 * M * (N * α) := by gcongr
      linarith
    have hP := pocket_tame (n := n) hf hk
    refine ⟨grow L (pocket f k) ψ, grow_tame hL hP one_half_pos ha hψ,
      grow_periodic (pocket_periodic hf hk) hψp, ?_, ?_, fun Y hY => ?_⟩
    · rw [integral_grow_sq hL hP one_half_pos ha hψ, hψ1]
    · refine (integral_gradSq_grow_le hL hP one_half_pos ha hψ
        (integral_gradSq_pocket_le hL hf hk hδ)).trans ?_
      rw [hψ1]
      have h1 : M * (n * δ) ≤ M * (N * δ) := by gcongr
      push_cast
      linarith
    · have h1 : ψ (Fin.tail Y) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hY)
      have h2 : f (Y 0) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hY)
      have h3 : hole k Y ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hY)
      obtain ⟨h4, h5⟩ := hψs _ h1
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases h2 (fun i => ?_) i
        exact h4 i
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
        induction i using Fin.cases with
        | zero => exact fun h => h3 (hole_eq_zero hk h)
        | succ i => exact h5 i j (Fin.succ_lt_succ_iff.1 hij)

end BoseGas2D.Gas.Shortage
