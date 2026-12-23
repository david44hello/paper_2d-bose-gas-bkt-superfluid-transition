-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionTrial

/-!
# Insertion: norms and energies of the trial functions

Summed over the waves, the energies of the trial functions exceed the energy of the old function only
by the energy of the waves and of the hole.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-! ### Bounded measurable functions -/

/-- Bounded measurable functions. -/
def IsBdd {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ M, ∀ x, |f x| ≤ M

section Bdd

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {f g : E → ℝ}

theorem IsBdd.add (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x + g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  exact ⟨hf.add hg, Mf + Mg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

theorem IsBdd.mul (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x * g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  refine ⟨hf.mul hg, Mf * Mg, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) ((abs_nonneg _).trans (hMf x))

theorem isBdd_const (c : ℝ) : IsBdd fun _ : E => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem IsBdd.sq (hf : IsBdd f) : IsBdd fun x => f x ^ 2 := by
  simp_rw [pow_two]
  exact hf.mul hf

theorem IsBdd.comp (hf : IsBdd f) {h : E' → E} (hh : Measurable h) : IsBdd fun x => f (h x) := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  exact ⟨hf.comp hh, Mf, fun x => hMf _⟩

theorem isBdd_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsBdd (f a)) :
    IsBdd fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBdd_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem IsBdd.integrable (hf : IsBdd f) (μ : Measure E) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, M, hM⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)

end Bdd

theorem IsTame.isBdd {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → ℝ} (hf : IsTame f) : IsBdd f := ⟨hf.continuous.measurable, hf.2⟩

theorem IsTame.isBdd_gradSq {n : ℕ} {f : (Fin n → Plane) → ℝ} (hf : IsTame f) :
    IsBdd (gradSq f) := ⟨measurable_gradSq f, exists_gradSq_le hf⟩

theorem isFiniteMeasure_cells {L : ℝ} (hL : 0 < L) (n : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin n → Plane)).restrict (cells (Fin n) L)) :=
  isFiniteMeasure_restrict.2 (by
    rw [volume_cells hL]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem IsBdd.integrableOn_cells {L : ℝ} (hL : 0 < L) {n : ℕ} {f : (Fin n → Plane) → ℝ}
    (hf : IsBdd f) : IntegrableOn f (cells (Fin n) L) := by
  have := isFiniteMeasure_cells hL n
  exact hf.integrable _

theorem IsBdd.integrableOn_cell {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : IsBdd f) :
    IntegrableOn f (cell L) := by
  have := isFiniteMeasure_cell hL
  exact hf.integrable _

theorem IsBdd.cons_left {n : ℕ} {f : (Fin (n + 1) → Plane) → ℝ} (hf : IsBdd f) (X : Fin n → Plane) :
    IsBdd fun z => f (Fin.cons z X) := hf.comp (measurable_cons_left X)

section Fiber

variable {L : ℝ} {k : Plane → ℝ} {n : ℕ} {ψ : (Fin n → Plane) → ℝ} {a : ℝ} {M : ℕ}

theorem isBdd_hole (hk : IsCut L k) : IsBdd (hole k : (Fin (n + 1) → Plane) → ℝ) :=
  (hole_tame hk).isBdd

theorem isBdd_fderiv_hole (hk : IsCut L k) (v : Fin (n + 1) → Plane) :
    IsBdd fun Y : Fin (n + 1) → Plane => fderiv ℝ (hole k) Y v := by
  obtain ⟨C, -, hC⟩ := exists_fderiv_hole_le (n := n) hk
  exact ⟨measurable_fderiv_apply_const ℝ (hole k) v, C * ‖v‖, fun Y => hC Y v⟩

/-- The normalization of the hole projects its derivatives in the old positions. -/
theorem integral_old_direction_le (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) {X : Fin n → Plane}
    (hψ : DifferentiableAt ℝ ψ X) (hAd : DifferentiableAt ℝ (holeArea L k) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), IsGood k (Fin.cons z X : Fin (n + 1) → Plane))
    (w : Fin n → Plane) :
    ∫ z in cell L, (fderiv ℝ (amp L k ψ) X w * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
        amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)) ^ 2 ≤
      fderiv ℝ ψ X w ^ 2 + a⁻¹ * ψ X ^ 2 * ∫ z in cell L,
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w) ^ 2 := by
  have h0 : 0 < holeArea L k X := ha.trans_le (hA X)
  have hH := (isBdd_hole (n := n) hk).cons_left X
  have hD := (isBdd_fderiv_hole (n := n) hk (Fin.cons 0 w)).cons_left X
  have hDA := fderiv_holeArea hL hk hAd (hd.mono fun z hz => hz.1) w
  have hq := amp_sq_le (ψ := ψ) ha hA X
  have hF := fderiv_amp hψ hAd h0 w
  set Da := fderiv ℝ (amp L k ψ) X w with hDadef
  set I := ∫ z in cell L, fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
    (Fin.cons 0 w) ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have h1 : ∀ z, (Da * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
        amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)) ^ 2 =
      (Da ^ 2 * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 +
        Da * amp L k ψ X * (2 * (hole k (Fin.cons z X : Fin (n + 1) → Plane) *
          fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)))) +
        amp L k ψ X ^ 2 *
          fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w) ^ 2 := fun z => by
    ring
  have b1 := (isBdd_const (Da ^ 2)).mul hH.sq
  have b2 := (isBdd_const (Da * amp L k ψ X)).mul ((isBdd_const 2).mul (hH.mul hD))
  have i1 := b1.integrableOn_cell hL
  have i2 := b2.integrableOn_cell hL
  have i3 := ((isBdd_const (amp L k ψ X ^ 2)).mul hD.sq).integrableOn_cell hL
  have h2 : ∫ z in cell L, (Da * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
        amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 w)) ^ 2 =
      Da ^ 2 * holeArea L k X + Da * amp L k ψ X * fderiv ℝ (holeArea L k) X w +
        amp L k ψ X ^ 2 * I := by
    simp_rw [h1]
    rw [integral_add ((b1.add b2).integrableOn_cell hL) i3, integral_add i1 i2, integral_const_mul (Da ^ 2),
      integral_const_mul (Da * amp L k ψ X), integral_const_mul (amp L k ψ X ^ 2), ← hDA, ← hI,
      holeArea]
  rw [h2]
  have hr : (√(holeArea L k X))⁻¹ ^ 2 * holeArea L k X = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have hqI := mul_le_mul_of_nonneg_right hq hI0
  have hamp : amp L k ψ X = ψ X * (√(holeArea L k X))⁻¹ := rfl
  set r := (√(holeArea L k X))⁻¹
  set A := holeArea L k X
  set dA := fderiv ℝ (holeArea L k) X w
  set P := fderiv ℝ ψ X w
  have h3 : Da ^ 2 * A + Da * amp L k ψ X * dA = P ^ 2 - (2⁻¹ * ψ X * r ^ 2 * dA) ^ 2 := by
    rw [hF, hamp]
    linear_combination (P - 2⁻¹ * ψ X * r ^ 2 * dA) ^ 2 * hr
  rw [h3]
  have := sq_nonneg (2⁻¹ * ψ X * r ^ 2 * dA)
  linarith

/-- The square integral of the trial functions over the first position. -/
theorem integral_sum_trial_sq (ha : 0 < a) (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X)
    (X : Fin n → Plane) :
    ∫ z in cell L, ∑ j : WaveIndex M, trial L k ψ j (Fin.cons z X) ^ 2 =
      (Fintype.card (WaveIndex M) : ℝ) * ψ X ^ 2 := by
  simp_rw [sum_trial_sq]
  rw [integral_const_mul, integral_const_mul, ← holeArea, amp_sq_mul_area ha hA]

/-- **The energy over the first position.** -/
theorem integral_fiber_energy_le (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) (hψt : IsTame ψ) {κ δ : ℝ}
    (hκ : (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ κ) (hδ : ∫ z in cell L, gradP k z ≤ δ)
    {U' : (Fin (n + 1) → Plane) → ℝ} (hU' : IsBdd U') {X : Fin n → Plane} {U : ℝ}
    (hU : ∀ z, U' (Fin.cons z X) * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 =
      U * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2)
    (hψ : DifferentiableAt ℝ ψ X) (hAd : DifferentiableAt ℝ (holeArea L k) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), IsGood k (Fin.cons z X : Fin (n + 1) → Plane)) :
    ∫ z in cell L, ∑ j : WaveIndex M, (gradSq (trial L k ψ j) (Fin.cons z X) +
        U' (Fin.cons z X) * trial L k ψ j (Fin.cons z X) ^ 2) ≤
      (Fintype.card (WaveIndex M) : ℝ) *
        (gradSq ψ X + U * ψ X ^ 2 + (κ + a⁻¹ * (2 * (n * δ))) * ψ X ^ 2) := by
  have h0 : 0 < holeArea L k X := ha.trans_le (hA X)
  set N : ℝ := (Fintype.card (WaveIndex M) : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hH := (isBdd_hole (n := n) hk).cons_left X
  have hD := fun v => (isBdd_fderiv_hole (n := n) hk v).cons_left X
  have hT := fun j : WaveIndex M => trial_tame hL hk ha hA hψt j
  -- abbreviations for the directions
  set v₀ : Fin 2 → Fin (n + 1) → Plane := fun e => Fin.cons (EuclideanSpace.single e 1) 0 with hv₀
  set w₁ : Fin n → Fin 2 → Fin n → Plane := fun i e => Pi.single i (EuclideanSpace.single e 1)
    with hw₁
  have b1 : IsBdd fun z => ∑ j : WaveIndex M, (gradSq (trial L k ψ j) (Fin.cons z X) +
      U' (Fin.cons z X) * trial L k ψ j (Fin.cons z X) ^ 2) :=
    isBdd_sum _ fun j _ => ((hT j).isBdd_gradSq.cons_left X).add
      ((hU'.cons_left X).mul ((hT j).isBdd.cons_left X).sq)
  have b2 : IsBdd fun z => κ * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 +
      ∑ e : Fin 2, fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2 :=
    ((isBdd_const κ).mul hH.sq).add (isBdd_sum _ fun e _ => (hD (v₀ e)).sq)
  have b3 : ∀ i e, IsBdd fun z =>
      (fderiv ℝ (amp L k ψ) X (w₁ i e) * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
        amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
          (Fin.cons 0 (w₁ i e))) ^ 2 := fun i e =>
    (((isBdd_const _).mul hH).add ((isBdd_const _).mul (hD _))).sq
  have b4 := isBdd_sum Finset.univ fun i _ => isBdd_sum Finset.univ fun e _ => b3 i e
  have b5 : IsBdd fun z => U * amp L k ψ X ^ 2 * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 :=
    (isBdd_const _).mul hH.sq
  have b6 := (isBdd_const (E := Plane) (amp L k ψ X ^ 2)).mul b2
  -- the integrand is bounded for almost every first position
  have h1 : ∫ z in cell L, ∑ j : WaveIndex M, (gradSq (trial L k ψ j) (Fin.cons z X) +
        U' (Fin.cons z X) * trial L k ψ j (Fin.cons z X) ^ 2) ≤
      ∫ z in cell L, N * ((amp L k ψ X ^ 2 *
        (κ * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 +
          ∑ e : Fin 2, fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2) +
        ∑ i, ∑ e,
          (fderiv ℝ (amp L k ψ) X (w₁ i e) * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
            amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
              (Fin.cons 0 (w₁ i e))) ^ 2) +
        U * amp L k ψ X ^ 2 * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2) := by
    refine integral_mono_ae (b1.integrableOn_cell hL)
      (((isBdd_const N).mul ((b6.add b4).add b5)).integrableOn_cell hL) (hd.mono fun z hz => ?_)
    have h2 := sum_gradSq_trial_le (M := M) hκ (hasFDerivAt_amp hψ hAd h0).differentiableAt hz.1
    have h3 : ∑ j : WaveIndex M, U' (Fin.cons z X) * trial L k ψ j (Fin.cons z X) ^ 2 =
        N * (U * amp L k ψ X ^ 2 * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2) := by
      rw [← Finset.mul_sum, sum_trial_sq, ← hN]
      linear_combination N * amp L k ψ X ^ 2 * hU z
    simp only
    rw [Finset.sum_add_distrib, h3, mul_add N]
    exact add_le_add_left h2 _
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ hN0
  -- the integral of the bound
  have h4 : ∫ z in cell L, (κ * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 +
      ∑ e : Fin 2, fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2) =
      κ * holeArea L k X + ∑ e : Fin 2, ∫ z in cell L,
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2 := by
    rw [integral_add (((isBdd_const κ).mul hH.sq).integrableOn_cell hL)
      ((isBdd_sum _ fun e _ => (hD (v₀ e)).sq).integrableOn_cell hL), integral_const_mul,
      integral_finsetSum _ fun e _ => (hD (v₀ e)).sq.integrableOn_cell hL, holeArea]
  rw [integral_add ((b6.add b4).integrableOn_cell hL) (b5.integrableOn_cell hL),
    integral_add (b6.integrableOn_cell hL) (b4.integrableOn_cell hL), integral_const_mul,
    integral_const_mul, h4, ← holeArea,
    integral_finsetSum _ fun i _ =>
      (isBdd_sum Finset.univ fun e _ => b3 i e).integrableOn_cell hL]
  simp_rw [integral_finsetSum Finset.univ fun e _ => (b3 _ e).integrableOn_cell hL]
  have h5 : ∑ i, ∑ e, ∫ z in cell L,
      (fderiv ℝ (amp L k ψ) X (w₁ i e) * hole k (Fin.cons z X : Fin (n + 1) → Plane) +
        amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
          (Fin.cons 0 (w₁ i e))) ^ 2 ≤
      gradSq ψ X + a⁻¹ * ψ X ^ 2 * ∑ i, ∑ e, ∫ z in cell L,
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 (w₁ i e)) ^ 2 := by
    rw [gradSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => integral_old_direction_le hL hk ha hA hψ hAd hd (w₁ i e)
  have h6 : (∑ e : Fin 2, ∫ z in cell L,
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2) +
      ∑ i, ∑ e, ∫ z in cell L,
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 (w₁ i e)) ^ 2 ≤
      2 * (n * δ) := by
    refine le_trans (le_of_eq ?_) (integral_gradSq_hole_le hL hk hδ hd)
    simp_rw [gradSq_cons]
    have b7 := fun i : Fin n => isBdd_sum Finset.univ fun (e : Fin 2) _ =>
      (hD (Fin.cons 0 (w₁ i e))).sq
    have b8 := isBdd_sum Finset.univ fun (e : Fin 2) _ => (hD (v₀ e)).sq
    have b9 := isBdd_sum Finset.univ fun (i : Fin n) _ => b7 i
    rw [integral_add (b8.integrableOn_cell hL) (b9.integrableOn_cell hL),
      integral_finsetSum _ fun e _ => (hD (v₀ e)).sq.integrableOn_cell hL,
      integral_finsetSum _ fun i _ => (b7 i).integrableOn_cell hL]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun e _ => (hD (Fin.cons 0 (w₁ i e))).sq.integrableOn_cell hL]
  set S₁ := ∑ e : Fin 2, ∫ z in cell L,
    fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (v₀ e) ^ 2
  set S₂ := ∑ i, ∑ e, ∫ z in cell L,
    fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 (w₁ i e)) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun e _ => integral_nonneg fun z => sq_nonneg _
  have h7 := amp_sq_mul_area (ψ := ψ) ha hA X
  have h8 := mul_le_mul_of_nonneg_right (amp_sq_le (ψ := ψ) ha hA X) hS₁
  have h9 := mul_le_mul_of_nonneg_left h6
    (mul_nonneg (inv_nonneg.2 ha.le) (sq_nonneg (ψ X)))
  calc _ ≤ amp L k ψ X ^ 2 * (κ * holeArea L k X + S₁) +
        (gradSq ψ X + a⁻¹ * ψ X ^ 2 * S₂) + U * amp L k ψ X ^ 2 * holeArea L k X :=
        add_le_add_left (add_le_add_right h5 _) _
    _ = gradSq ψ X + (κ + U) * (amp L k ψ X ^ 2 * holeArea L k X) + amp L k ψ X ^ 2 * S₁ +
        a⁻¹ * ψ X ^ 2 * S₂ := by ring
    _ ≤ _ := by rw [h7]; linarith

/-- **The energies of the trial functions.** -/
theorem sum_formEnergy_trial_le (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) (hψt : IsTame ψ) (hψ : Differentiable ℝ ψ)
    {κ δ : ℝ} (hκ : (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ κ)
    (hδ : ∫ z in cell L, gradP k z ≤ δ)
    {U' : (Fin (n + 1) → Plane) → ℝ} (hU' : IsBdd U') {U : (Fin n → Plane) → ℝ} (hUb : IsBdd U)
    (hU : ∀ X z, U' (Fin.cons z X) * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 =
      U X * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2) :
    ∑ j : WaveIndex M, formEnergy L U' (trial L k ψ j) ≤ (Fintype.card (WaveIndex M) : ℝ) *
      (formEnergy L U ψ + (κ + a⁻¹ * (2 * (n * δ))) * ∫ X in cells (Fin n) L, ψ X ^ 2) := by
  have hT := fun j : WaveIndex M => trial_tame hL hk ha hA hψt j
  have b0 : ∀ j : WaveIndex M, IsBdd fun Y => gradSq (trial L k ψ j) Y +
      U' Y * trial L k ψ j Y ^ 2 := fun j =>
    (hT j).isBdd_gradSq.add (hU'.mul (hT j).isBdd.sq)
  have b1 := isBdd_sum Finset.univ fun j _ => b0 j
  have b2 : IsBdd fun X => gradSq ψ X + U X * ψ X ^ 2 :=
    hψt.isBdd_gradSq.add (hUb.mul hψt.isBdd.sq)
  have b3 : IsBdd fun X => (κ + a⁻¹ * (2 * (n * δ))) * ψ X ^ 2 := (isBdd_const _).mul hψt.isBdd.sq
  unfold formEnergy
  rw [← integral_finsetSum _ fun j _ => (b0 j).integrableOn_cells hL,
    integral_cells_cons (b1.integrableOn_cells hL), ← integral_const_mul,
    ← integral_add (b2.integrableOn_cells hL) (b3.integrableOn_cells hL), ← integral_const_mul]
  refine integral_mono_ae (integrableOn_prod (b1.integrableOn_cells hL)).integral_prod_left
    (((isBdd_const _).mul (b2.add b3)).integrableOn_cells hL) ?_
  filter_upwards [ae_restrict_of_ae (ae_isGood (n := n) hL hk)] with X hX
  exact integral_fiber_energy_le hL hk ha hA hψt hκ hδ hU' (hU X) (hψ X) hX.1 hX.2

theorem sum_integral_trial_sq (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) (hψt : IsTame ψ) :
    ∑ j : WaveIndex M, ∫ Y in cells (Fin (n + 1)) L, trial L k ψ j Y ^ 2 =
      (Fintype.card (WaveIndex M) : ℝ) * ∫ X in cells (Fin n) L, ψ X ^ 2 := by
  have hT := fun j : WaveIndex M => (trial_tame hL hk ha hA hψt j).isBdd.sq
  rw [← integral_finsetSum _ fun j _ => (hT j).integrableOn_cells hL,
    integral_cells_cons ((isBdd_sum Finset.univ fun j _ => hT j).integrableOn_cells hL),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun X => integral_sum_trial_sq ha hA X)

/-- **The Bessel bound.** -/
theorem integral_sum_trial_sq_le (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) {r : ℕ} {φ : Fin r → (Fin n → Plane) → ℝ}
    (hφt : ∀ l, IsTame (φ l))
    (hφ : ∀ l l', ∫ X in cells (Fin n) L, φ l X * φ l' X = if l = l' then 1 else 0)
    (c : WaveIndex M × Fin r → ℝ) :
    ∫ Y in cells (Fin (n + 1)) L, (∑ p, c p * trial L k (φ p.2) p.1 Y) ^ 2 ≤
      a⁻¹ * L ^ 2 * ∑ p, c p ^ 2 := by
  have hT := fun p : WaveIndex M × Fin r => trial_tame hL hk ha hA (hφt p.2) p.1
  have b1 : IsBdd fun Y : Fin (n + 1) → Plane => (∑ p, c p * trial L k (φ p.2) p.1 Y) ^ 2 :=
    (isBdd_sum _ fun p _ => (isBdd_const (c p)).mul (hT p).isBdd).sq
  set d : WaveIndex M → (Fin n → Plane) → ℝ := fun j X => ∑ l, c (j, l) * φ l X with hd
  have bd : ∀ j, IsBdd (d j) := fun j =>
    isBdd_sum _ fun l _ => (isBdd_const (c (j, l))).mul (hφt l).isBdd
  -- the sum over the family for a fixed pair of positions
  have h1 : ∀ X z, (∑ p, c p * trial L k (φ p.2) p.1 (Fin.cons z X)) ^ 2 ≤
      a⁻¹ * (∑ j, d j X * wave L j z) ^ 2 := by
    intro X z
    have h2 : ∑ p, c p * trial L k (φ p.2) p.1 (Fin.cons z X) =
        (√(holeArea L k X))⁻¹ * hole k (Fin.cons z X : Fin (n + 1) → Plane) *
          ∑ j, d j X * wave L j z := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hd, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [trial_cons, amp]
      ring
    have h3 := ha.trans_le (hA X)
    rw [h2, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [mul_pow, inv_pow, Real.sq_sqrt h3.le]
    have h4 : hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 ≤ 1 :=
      pow_le_one₀ (hole_nonneg hk _) (hole_le_one hk _)
    calc _ ≤ (holeArea L k X)⁻¹ * 1 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 h3.le)
      _ ≤ _ := by rw [mul_one]; exact inv_anti₀ ha (hA X)
  have h5 : ∀ j, ∫ X in cells (Fin n) L, d j X ^ 2 = ∑ l, c (j, l) ^ 2 := by
    intro j
    have h6 : ∀ X, d j X ^ 2 = ∑ l, ∑ l', c (j, l) * c (j, l') * (φ l X * φ l' X) := fun X => by
      rw [sq, hd, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring
    have hi : ∀ l l', IntegrableOn (fun X => c (j, l) * c (j, l') * (φ l X * φ l' X))
        (cells (Fin n) L) := fun l l' =>
      ((isBdd_const _).mul ((hφt l).isBdd.mul (hφt l').isBdd)).integrableOn_cells hL
    simp_rw [h6]
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hi l l']
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun l' _ => hi l l']
    simp_rw [integral_const_mul, hφ]
    simp [sq]
  have bsum : IsBdd fun X => L ^ 2 * ∑ j, d j X ^ 2 :=
    (isBdd_const _).mul (isBdd_sum _ fun j _ => (bd j).sq)
  have bw : ∀ j : WaveIndex M, IsBdd (wave L j) := fun j =>
    ⟨measurable_wave j, √2, abs_wave_le j⟩
  rw [integral_cells_cons (b1.integrableOn_cells hL)]
  calc _ ≤ ∫ X in cells (Fin n) L, a⁻¹ * (L ^ 2 * ∑ j, d j X ^ 2) := by
        refine integral_mono (integrableOn_prod (b1.integrableOn_cells hL)).integral_prod_left
          (((isBdd_const _).mul bsum).integrableOn_cells hL) fun X => ?_
        have b7 : IsBdd fun z => a⁻¹ * (∑ j, d j X * wave L j z) ^ 2 :=
          (isBdd_const _).mul (isBdd_sum _ fun j _ => (isBdd_const (d j X)).mul (bw j)).sq
        refine (integral_mono ((b1.cons_left X).integrableOn_cell hL) (b7.integrableOn_cell hL)
          fun z => h1 X z).trans (le_of_eq ?_)
        rw [integral_const_mul, integral_sum_wave_sq hL]
    _ = _ := by
        rw [integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun j _ => (bd j).sq.integrableOn_cells hL,
          Fintype.sum_prod_type (f := fun p : WaveIndex M × Fin r => c p ^ 2)]
        simp_rw [h5]
        ring

end Fiber

end BoseGas2D.Gas.Insertion
