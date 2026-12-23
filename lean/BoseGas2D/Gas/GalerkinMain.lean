-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinTrace

/-!
# The upper bound for the trace

The vectors of the finite-dimensional spaces are finite combinations of waves, hence finite sums of
products, and their energy is the quadratic form of the abstract theorem.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoseGas2D.Gas.Galerkin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ℝ} {U : (ι → Plane) → ℝ} {B : ℝ}

/-! ### Combinations of waves as functions -/

/-- A finite combination of waves. -/
def combo (L : ℝ) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) (X : ι → Plane) : ℝ :=
  ∑ n ∈ s, d n * wave L n X

omit [DecidableEq ι] in
theorem continuous_combo (L : ℝ) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) :
    Continuous (combo L s d) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_wave L n)

omit [DecidableEq ι] in
theorem abs_combo_le (hL : 0 < L) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ)
    (X : ι → Plane) : |combo L s d X| ≤ ∑ n ∈ s, |d n| * (2 * norming ι L) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_wave_le hL n X) (abs_nonneg _)

omit [DecidableEq ι] in
theorem combo_periodic (hL : L ≠ 0) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) :
    IsPeriodic L (combo L s d) := fun X u =>
  Finset.sum_congr rfl fun n _ => by rw [wave_periodic hL n X u]

theorem combo_invariant {G : Subgroup (Equiv.Perm ι)} (L : ℝ) (N : ℕ)
    {d : (ι → Fin 2 → ℤ) → ℝ} (hd : ∀ π ∈ G, ∀ n, d (n ∘ π) = d n) :
    IsInvariant G (combo L (box ι N) d) := by
  intro π hπ X
  unfold combo
  rw [← sum_box_comp N π]
  exact Finset.sum_congr rfl fun n _ => by rw [hd π hπ, wave_perm]

omit [DecidableEq ι] in
theorem memLp_combo (hL : 0 < L) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) :
    MemLp (combo L s d) 2 (volume.restrict (cells ι L)) :=
  memLp_cells (continuous_combo L s d).measurable (abs_combo_le hL s d)

omit [DecidableEq ι] in
theorem toLp_combo (hL : 0 < L) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) :
    (memLp_combo hL s d).toLp _ = ∑ n ∈ s, d n • waveVec hL n := by
  refine Lp.ext ?_
  have h1 : ∀ n : s, waveVec hL (n : ι → Fin 2 → ℤ) =ᵐ[volume.restrict (cells ι L)] wave L n :=
    fun n => (memLp_wave hL _).coeFn_toLp
  have h2 : ∀ n : s, (d n • waveVec hL (n : ι → Fin 2 → ℤ) : CellSpace ι L)
      =ᵐ[volume.restrict (cells ι L)] d n • (waveVec hL (n : ι → Fin 2 → ℤ) : CellSpace ι L) :=
    fun n => Lp.coeFn_smul _ _
  filter_upwards [(memLp_combo hL s d).coeFn_toLp, ae_all_iff.2 h1, ae_all_iff.2 h2,
    Lp.coeFn_finsetSum s fun n => d n • waveVec hL n] with X h3 h4 h5 h6
  rw [h3, h6, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [h5 ⟨n, hn⟩, Pi.smul_apply, h4 ⟨n, hn⟩, smul_eq_mul]

/-! ### The energy -/

omit [DecidableEq ι] in
theorem fderiv_combo (L : ℝ) (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ)
    (X V : ι → Plane) : fderiv ℝ (combo L s d) X V =
      ∑ n ∈ s, d n * phase L n V * wave L (-n) X := by
  have hd : ∀ n : ι → Fin 2 → ℤ, DifferentiableAt ℝ (wave L n) X := fun n =>
    ((contDiff_wave L n (k := 1)).differentiable one_ne_zero) X
  have h := HasFDerivAt.fun_sum (u := s) (A := fun n X => d n * wave L n X)
    (A' := fun n => d n • fderiv ℝ (wave L n) X) (x := X)
    fun n _ => (hd n).hasFDerivAt.const_mul (d n)
  have h2 : HasFDerivAt (combo L s d) _ X := h
  rw [h2.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_apply, fderiv_wave, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem integral_sq_sum_wave_neg (hL : 0 < L) (s : Finset (ι → Fin 2 → ℤ))
    (c : (ι → Fin 2 → ℤ) → ℝ) :
    ∫ X in cells ι L, (∑ n ∈ s, c n * wave L (-n) X) ^ 2 = ∑ n ∈ s, c n ^ 2 := by
  classical
  have hN := norming_pos (ι := ι) hL
  have hi : ∀ n m : ι → Fin 2 → ℤ, Integrable (fun X => c n * c m * (wave L (-n) X * wave L (-m) X))
      (volume.restrict (cells ι L)) := fun n m => by
    refine Integrable.const_mul (integrable_cells_of_continuous
      ((continuous_wave L _).mul (continuous_wave L _))
      (c := 2 * norming ι L * (2 * norming ι L)) fun X => ?_) _
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (abs_wave_le hL _ X) (abs_wave_le hL _ X) (norm_nonneg _) (by positivity)
  have h1 : ∀ X, (∑ n ∈ s, c n * wave L (-n) X) ^ 2 =
      ∑ n ∈ s, ∑ m ∈ s, c n * c m * (wave L (-n) X * wave L (-m) X) := by
    intro X
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi n m]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [integral_finsetSum _ fun m _ => hi n m]
  simp_rw [integral_const_mul, integral_wave_mul_wave hL, neg_inj]
  rw [Finset.sum_eq_single n]
  · simp [sq]
  · intro m _ hm
    simp [hm.symm]
  · exact fun h => absurd hn h

/-- The energy of a combination of waves. -/
theorem formEnergy_combo (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (s : Finset (ι → Fin 2 → ℤ)) (d : (ι → Fin 2 → ℤ) → ℝ) :
    formEnergy L U (combo L s d) = ∑ n ∈ s, eigen L n * d n ^ 2 +
      ⟪potential L hU hB ((memLp_combo hL s d).toLp _), (memLp_combo hL s d).toLp _⟫ := by
  let g : ι → Fin 2 → (ι → Plane) → ℝ := fun i k X =>
    ∑ n ∈ s, d n * (2 * Real.pi / L * (n i k : ℝ)) * wave L (-n) X
  have hgrad : ∀ X, gradSq (combo L s d) X = ∑ i, ∑ k, g i k X ^ 2 := by
    intro X
    unfold gradSq
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_combo]
    simp_rw [phase_single]
    rfl
  have hgi : ∀ i k, Integrable (fun X => g i k X ^ 2) (volume.restrict (cells ι L)) := by
    intro i k
    have hc : Continuous (g i k) :=
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_wave L (-n))
    refine (memLp_cells (L := L) hc.measurable
      (b := ∑ n ∈ s, |d n * (2 * Real.pi / L * (n i k : ℝ))| * (2 * norming ι L))
        fun X => ?_).integrable_sq
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_wave_le hL _ X) (abs_nonneg _)
  have hf := memLp_combo hL s d
  have hUf : MemLp (fun X => U X * combo L s d X) 2 (volume.restrict (cells ι L)) :=
    memLp_cells (hU.mul (continuous_combo L s d).measurable)
      (abs_mul_potential_le hB (abs_combo_le hL s d))
  have hpot : ⟪potential L hU hB (hf.toLp _), hf.toLp _⟫ =
      ∫ X in cells ι L, U X * combo L s d X ^ 2 := by
    rw [potential_toLp hU hB hf hUf, inner_toLp]
    congr 1 with X
    ring
  have hpi : Integrable (fun X => U X * combo L s d X ^ 2) (volume.restrict (cells ι L)) := by
    refine (hf.integrable_sq.bdd_mul (c := B) hU.aestronglyMeasurable (ae_of_all _ hB))
  unfold formEnergy
  simp_rw [hgrad]
  rw [integral_add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hgi i k) hpi,
    ← hpot]
  congr 1
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hgi i k]
  simp_rw [integral_finsetSum _ fun k _ => hgi _ k, g, integral_sq_sum_wave_neg hL]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold eigen
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ### The theorem -/

/-- The bound for the trace from the bounds in the finite-dimensional spaces. -/
theorem symTrace_le_of_spaces {G : Subgroup (Equiv.Perm ι)} [Fintype G] (hL : 0 < L)
    (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U) (hUG : IsInvariant G U)
    {τ : ℝ} (hτ : 0 < τ) {C : ℝ}
    (h : ∀ N (r : ℕ) (φ : Fin r → CellSpace ι L), (∀ a, φ a ∈ waveSpace G hL N) →
      Orthonormal ℝ φ → ∑ a, Real.exp (-(2 * τ) *
        (⟪kinetic hL N (φ a), φ a⟫ + ⟪potential L hU hB (φ a), φ a⟫)) ≤ C) :
    symTrace L G U (2 * τ) ≤ C := by
  refine symTrace_le_of_sum_le hL hU hB hUp hUG hτ fun M => ?_
  rw [← Finset.sum_coe_sort (box ι M) fun n => ‖symPath G hL hU hB n τ‖ ^ 2]
  exact sum_norm_sq_le (W := waveSpace G hL) (A := kinetic hL) (V := potential L hU hB)
    (w := fun n : box ι M => symPath G hL hU hB n) (fun N x hx => kinetic_mem hL N hx)
    (fun N x _ y _ => kinetic_symm hL N x y) (fun N x _ => kinetic_nonneg hL N x)
    (inner_potential hU hB) (Trotter.bound_nonneg hB) (norm_potential_le hU hB)
    (fun n => continuous_symPath hL hU hB n) hτ
    (fun n N x hx s hs => hasDerivAt_symPath hL hU hB hUp hx n hs.1)
    (fun N x hx => bessel_symPath hL hU hB (box ι M) hx)
    (fun n s => tendsto_starProjection_symPath hL hU hB hUG n s) h

/-- Without particles every normalized family consists of one function with the values `±1`. -/
theorem sum_exp_le_of_isEmpty [IsEmpty ι] (G : Subgroup (Equiv.Perm ι)) {t C : ℝ}
    (h : ∀ (r : ℕ) (φ : Fin r → (ι → Plane) → ℝ), (∀ a, IsProductSum L (φ a)) →
      (∀ a, IsPeriodic L (φ a)) → (∀ a, IsInvariant G (φ a)) →
      (∀ a a', ∫ X in cells ι L, φ a X * φ a' X = if a = a' then 1 else 0) →
        ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ C)
    (r : ℕ) (φ : Fin r → (ι → Plane) → ℝ)
    (ho : ∀ a a', ∫ X in cells ι L, φ a X * φ a' X = if a = a' then 1 else 0) :
    ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ C := by
  have hcells : cells ι L = univ := eq_univ_of_forall fun X i => isEmptyElim i
  have hint : ∀ f : (ι → Plane) → ℝ, ∫ X in cells ι L, f X = f default := by
    intro f
    rw [hcells, setIntegral_univ, volume_pi, Measure.pi_of_empty _ default, integral_dirac]
  simp_rw [hint] at ho
  have hsq : ∀ a, φ a default ^ 2 = 1 := fun a => by simpa [sq] using ho a a
  have he : ∀ a, formEnergy L U (φ a) = formEnergy L U (fun _ : ι → Plane => (1 : ℝ)) := by
    intro a
    unfold formEnergy gradSq
    rw [hint, hint, hsq a]
    simp
  simp_rw [he]
  refine h r (fun _ _ => 1) (fun _ => ?_) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun a a' => ?_
  · exact ⟨1, fun _ _ _ => 1, fun _ _ => contDiff_const, fun _ _ _ _ => rfl, by simp⟩
  · rw [hint]
    by_cases haa : a = a'
    · simp [haa]
    · have h1 := ho a a'
      rw [ite_eq_right haa] at h1
      have h2 := hsq a
      have h3 := hsq a'
      have h4 : (φ a default * φ a' default) ^ 2 = 1 := by rw [mul_pow, h2, h3, one_mul]
      rw [h1] at h4
      norm_num at h4

/-- **Upper bound.** If the sums over all finite orthonormal families of functions with the symmetry
`G` that are finite sums of products are at most `C`, so is the trace. -/
theorem main {L : ℝ} (hL : 0 < L) (G : Subgroup (Equiv.Perm ι)) [Fintype G]
    {U : (ι → Plane) → ℝ} (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hUp : IsPeriodic L U)
    (hUG : IsInvariant G U) {t : ℝ} (ht : 0 < t) {C : ℝ}
    (h : ∀ (r : ℕ) (φ : Fin r → (ι → Plane) → ℝ), (∀ a, IsProductSum L (φ a)) →
      (∀ a, IsPeriodic L (φ a)) → (∀ a, IsInvariant G (φ a)) →
      (∀ a a', ∫ X in cells ι L, φ a X * φ a' X = if a = a' then 1 else 0) →
        ∑ a, Real.exp (-t * formEnergy L U (φ a)) ≤ C) :
    symTrace L G U t ≤ C := by
  have ht2 : 2 * (t / 2) = t := by ring
  rw [← ht2]
  refine symTrace_le_of_spaces hL hU hB hUp hUG (half_pos ht) fun N r φ hφ ho => ?_
  rw [ht2]
  let d : Fin r → (ι → Fin 2 → ℤ) → ℝ := fun a n => ⟪waveVec hL n, φ a⟫
  have hd : ∀ a, ∀ π ∈ G, ∀ n, d a (n ∘ π) = d a n := fun a π hπ n =>
    inner_comp_of_mem hL (hφ a) hπ n
  have hrep : ∀ a, (memLp_combo hL (box ι N) (d a)).toLp _ = φ a := fun a => by
    rw [toLp_combo]
    exact (eq_sum_of_mem hL (hφ a)).symm
  have hen : ∀ a, ⟪kinetic hL N (φ a), φ a⟫ + ⟪potential L hU hB (φ a), φ a⟫ =
      formEnergy L U (combo L (box ι N) (d a)) := by
    intro a
    rw [formEnergy_combo hL hU hB, hrep, inner_kinetic]
    congr 1
    exact Finset.sum_congr rfl fun n _ => by simp only [d]; ring
  have hort : ∀ a a', ∫ X in cells ι L, combo L (box ι N) (d a) X * combo L (box ι N) (d a') X =
      if a = a' then 1 else 0 := by
    intro a a'
    rw [← inner_toLp (memLp_combo hL _ _) (memLp_combo hL _ _), hrep, hrep]
    exact orthonormal_iff_ite.1 ho a a'
  simp_rw [hen]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact sum_exp_le_of_isEmpty G h r _ hort
  · exact h r _ (fun a => isProductSum_waves hL.ne' _ _) (fun a => combo_periodic hL.ne' _ _)
      (fun a => combo_invariant L N (hd a)) hort

end BoseGas2D.Gas.Galerkin
