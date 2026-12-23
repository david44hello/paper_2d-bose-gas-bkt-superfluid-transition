-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GalerkinAbstract
public import BoseGas2D.Gas.GalerkinEvolution

/-!
# The finite-dimensional spaces of symmetric waves

The space with the index `N` is spanned by the averages over the group `G` of the waves whose
frequencies are bounded by `N`. The hypotheses of the abstract Galerkin theorem hold for the averages
of the paths of the waves.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoseGas2D.Gas.Galerkin

variable {ι : Type*} [Fintype ι] {L : ℝ} {U : (ι → Plane) → ℝ} {B : ℝ}

/-! ### Boxes of frequencies -/

/-- The frequencies with all components in `[-N, N]`. -/
def box (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → Fin 2 → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N

variable [DecidableEq ι]

theorem mem_box {N : ℕ} {n : ι → Fin 2 → ℤ} : n ∈ box ι N ↔ ∀ i k, |n i k| ≤ N := by
  simp [box, abs_le]

theorem comp_mem_box {N : ℕ} {n : ι → Fin 2 → ℤ} (π : Equiv.Perm ι) :
    n ∘ π ∈ box ι N ↔ n ∈ box ι N := by
  rw [mem_box, mem_box]
  exact ⟨fun h i k => by simpa using h (π.symm i) k, fun h i k => h (π i) k⟩

theorem tendsto_box : Tendsto (box ι) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N hMN n hn => ?_) fun n => ?_
  · rw [mem_box] at hn ⊢
    exact fun i k => (hn i k).trans (by exact_mod_cast hMN)
  · refine ⟨∑ i, ∑ k, (n i k).natAbs, mem_box.2 fun i k => ?_⟩
    have h1 : (n i k).natAbs ≤ ∑ k, (n i k).natAbs :=
      Finset.single_le_sum (f := fun k => (n i k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    have h2 : ∑ k, (n i k).natAbs ≤ ∑ i, ∑ k, (n i k).natAbs :=
      Finset.single_le_sum (f := fun i => ∑ k, (n i k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2

/-- Sums over a box are invariant under permutations of the particles. -/
theorem sum_box_comp {M : Type*} [AddCommMonoid M] (N : ℕ) (π : Equiv.Perm ι)
    (f : (ι → Fin 2 → ℤ) → M) : ∑ n ∈ box ι N, f (n ∘ π) = ∑ n ∈ box ι N, f n := by
  refine Finset.sum_bij' (fun n _ => n ∘ π) (fun n _ => n ∘ π.symm)
    (fun n hn => (comp_mem_box π).2 hn) (fun n hn => (comp_mem_box π.symm).2 hn)
    (fun n _ => ?_) (fun n _ => ?_) fun n _ => rfl
  · funext i
    simp
  · funext i
    simp

/-! ### The waves as vectors -/

omit [DecidableEq ι] in
theorem inner_waveVec (hL : 0 < L) (n m : ι → Fin 2 → ℤ) :
    ⟪waveVec hL n, waveVec hL m⟫ = if n = m then 1 else 0 := by
  unfold waveVec
  rw [inner_toLp, integral_wave_mul_wave hL]

omit [DecidableEq ι] in
theorem orthonormal_waveVec(hL : 0 < L) : Orthonormal ℝ (waveVec (ι := ι) hL) :=
  orthonormal_iff_ite.2 (inner_waveVec hL)

/-- The operator `-Δ` cut to the box. -/
def kinetic (hL : 0 < L) (N : ℕ) : CellSpace ι L →ₗ[ℝ] CellSpace ι L :=
  ∑ n ∈ box ι N, eigen L n • ((innerₛₗ ℝ (waveVec hL n)).smulRight (waveVec hL n))

theorem kinetic_apply (hL : 0 < L) (N : ℕ) (x : CellSpace ι L) :
    kinetic hL N x = ∑ n ∈ box ι N, (eigen L n * ⟪waveVec hL n, x⟫) • waveVec hL n := by
  simp [kinetic, LinearMap.sum_apply, smul_smul]

theorem inner_kinetic (hL : 0 < L) (N : ℕ) (x y : CellSpace ι L) :
    ⟪kinetic hL N x, y⟫ =
      ∑ n ∈ box ι N, eigen L n * ⟪waveVec hL n, x⟫ * ⟪waveVec hL n, y⟫ := by
  rw [kinetic_apply, sum_inner]
  simp_rw [inner_smul_left]
  rfl

theorem kinetic_waveVec (hL : 0 < L) {N : ℕ} {m : ι → Fin 2 → ℤ} (hm : m ∈ box ι N) :
    kinetic hL N (waveVec hL m) = eigen L m • waveVec hL m := by
  rw [kinetic_apply, Finset.sum_eq_single m]
  · rw [inner_waveVec]
    simp
  · intro n _ hn
    rw [inner_waveVec]
    simp [hn]
  · exact fun h => absurd hm h

variable (G : Subgroup (Equiv.Perm ι)) [Fintype G]

/-! ### Averages over the group -/

/-- The average over the group of a family that is indexed by the frequencies. -/
def average {E : Type*} [AddCommGroup E] [Module ℝ E] (f : (ι → Fin 2 → ℤ) → E)
    (n : ι → Fin 2 → ℤ) : E :=
  (Fintype.card G : ℝ)⁻¹ • ∑ π : G, f (n ∘ (π : Equiv.Perm ι))

variable {G}

omit [Fintype ι] [DecidableEq ι] in
theorem sum_group_mul_left {E : Type*} [AddCommMonoid E] (f : Equiv.Perm ι → E) (σ : G) :
    ∑ π : G, f ((σ : Equiv.Perm ι) * π) = ∑ π : G, f π :=
  Equiv.sum_comp (Equiv.mulLeft σ) fun π : G => f π

omit [Fintype ι] [DecidableEq ι] in
theorem average_const {E : Type*} [AddCommGroup E] [Module ℝ E] {f : (ι → Fin 2 → ℤ) → E}
    {n : ι → Fin 2 → ℤ} (h : ∀ π ∈ G, f (n ∘ π) = f n) : average G f n = f n := by
  unfold average
  have : ∀ π : G, f (n ∘ (π : Equiv.Perm ι)) = f n := fun π => h π π.2
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

omit [DecidableEq ι] in
theorem inner_average_right (x : CellSpace ι L)
    (f : (ι → Fin 2 → ℤ) → CellSpace ι L) (n : ι → Fin 2 → ℤ) :
    ⟪x, average G f n⟫ = average G (fun n => ⟪x, f n⟫) n := by
  unfold average
  rw [inner_smul_right, inner_sum, smul_eq_mul]

omit [DecidableEq ι] in
theorem inner_average_left (x : CellSpace ι L)
    (f : (ι → Fin 2 → ℤ) → CellSpace ι L) (n : ι → Fin 2 → ℤ) :
    ⟪average G f n, x⟫ = average G (fun n => ⟪f n, x⟫) n := by
  unfold average
  rw [inner_smul_left, sum_inner, smul_eq_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- A pairing that is invariant under simultaneous permutations is, after averaging in the second
index, invariant in the first index. -/
theorem average_pairing {b : (ι → Fin 2 → ℤ) → (ι → Fin 2 → ℤ) → ℝ}
    (hb : ∀ σ ∈ G, ∀ m n, b (m ∘ σ) (n ∘ σ) = b m n) {σ : Equiv.Perm ι} (hσ : σ ∈ G)
    (m n : ι → Fin 2 → ℤ) : average G (b (m ∘ σ)) n = average G (b m) n := by
  unfold average
  congr 1
  have h1 : ∀ π : G, b (m ∘ σ) (n ∘ (π : Equiv.Perm ι)) =
      b m (n ∘ ((π : Equiv.Perm ι) * (σ⁻¹ : Equiv.Perm ι))) := by
    intro π
    rw [← hb σ hσ m]
    congr 1
    funext i
    simp
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.mulRight (⟨σ, hσ⟩⁻¹ : G)) fun π : G => b m (n ∘ (π : Equiv.Perm ι))

/-! ### The spaces -/

variable (G) in
/-- The span of the averages of the waves in the box. -/
def waveSpace (hL : 0 < L) (N : ℕ) : Submodule ℝ (CellSpace ι L) :=
  Submodule.span ℝ (average G (waveVec hL) '' (box ι N : Set (ι → Fin 2 → ℤ)))

instance (hL : 0 < L) (N : ℕ) : FiniteDimensional ℝ (waveSpace G hL N) :=
  FiniteDimensional.span_of_finite ℝ ((box ι N).finite_toSet.image _)

theorem average_mem_waveSpace (hL : 0 < L) {N : ℕ} {n : ι → Fin 2 → ℤ} (hn : n ∈ box ι N) :
    average G (waveVec hL) n ∈ waveSpace G hL N :=
  Submodule.subset_span ⟨n, hn, rfl⟩

omit [DecidableEq ι] in
theorem inner_waveVec_comp(hL : 0 < L) (σ : Equiv.Perm ι) (m n : ι → Fin 2 → ℤ) :
    ⟪waveVec hL (m ∘ σ), waveVec hL (n ∘ σ)⟫ = ⟪waveVec hL m, waveVec hL n⟫ := by
  rw [inner_waveVec, inner_waveVec]
  have : m ∘ σ = n ∘ σ ↔ m = n := σ.surjective.injective_comp_right.eq_iff
  simp only [this]

/-- The coefficients of the vectors in the spaces are invariant. -/
theorem inner_comp_of_mem (hL : 0 < L) {N : ℕ} {x : CellSpace ι L} (hx : x ∈ waveSpace G hL N)
    {σ : Equiv.Perm ι} (hσ : σ ∈ G) (m : ι → Fin 2 → ℤ) :
    ⟪waveVec hL (m ∘ σ), x⟫ = ⟪waveVec hL m, x⟫ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, _, rfl⟩ := hx
    rw [inner_average_right, inner_average_right]
    exact average_pairing (b := fun m n => ⟪waveVec hL m, waveVec hL n⟫)
      (fun σ _ m n => inner_waveVec_comp hL σ m n) hσ m n
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
  | smul c x _ hx => rw [inner_smul_right, inner_smul_right, hx]

/-- The spaces lie in the span of the waves in the box. -/
theorem waveSpace_le (hL : 0 < L) (N : ℕ) :
    waveSpace G hL N ≤ Submodule.span ℝ (waveVec hL '' (box ι N : Set (ι → Fin 2 → ℤ))) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, hn, rfl⟩
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => Submodule.subset_span ?_)
  exact ⟨_, (comp_mem_box _).2 hn, rfl⟩

/-- A combination of waves with invariant coefficients lies in the space. -/
theorem sum_mem_waveSpace (hL : 0 < L) (N : ℕ) {c : (ι → Fin 2 → ℤ) → ℝ}
    (hc : ∀ π ∈ G, ∀ n, c (n ∘ π) = c n) :
    ∑ n ∈ box ι N, c n • waveVec hL n ∈ waveSpace G hL N := by
  have h : ∑ n ∈ box ι N, c n • waveVec hL n =
      ∑ n ∈ box ι N, c n • average G (waveVec hL) n := by
    have h1 : ∀ π : G, ∑ n ∈ box ι N, c n • waveVec hL (n ∘ (π : Equiv.Perm ι)) =
        ∑ n ∈ box ι N, c n • waveVec hL n := by
      intro π
      rw [← sum_box_comp N (π : Equiv.Perm ι) fun n => c n • waveVec hL n]
      exact Finset.sum_congr rfl fun n _ => by rw [hc π π.2]
    unfold average
    simp_rw [smul_comm (c _), Finset.smul_sum (r := c _)]
    rw [← Finset.smul_sum, Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  rw [h]
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (average_mem_waveSpace hL hn)

theorem eq_sum_of_mem_span (hL : 0 < L) {N : ℕ} {x : CellSpace ι L}
    (hx : x ∈ Submodule.span ℝ (waveVec hL '' (box ι N : Set (ι → Fin 2 → ℤ)))) :
    x = ∑ n ∈ box ι N, ⟪waveVec hL n, x⟫ • waveVec hL n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [Finset.sum_eq_single m]
    · rw [inner_waveVec]
      simp
    · intro n _ hn
      rw [inner_waveVec]
      simp [hn]
    · exact fun h => absurd hm h
  | zero => simp
  | add x y _ _ hx hy =>
    simp_rw [inner_add_right, add_smul]
    rw [Finset.sum_add_distrib, ← hx, ← hy]
  | smul c x _ hx =>
    simp_rw [inner_smul_right, mul_smul]
    rw [← Finset.smul_sum, ← hx]

theorem eq_sum_of_mem (hL : 0 < L) {N : ℕ} {x : CellSpace ι L} (hx : x ∈ waveSpace G hL N) :
    x = ∑ n ∈ box ι N, ⟪waveVec hL n, x⟫ • waveVec hL n :=
  eq_sum_of_mem_span hL (waveSpace_le hL N hx)

/-! ### The hypotheses of the abstract theorem -/

theorem kinetic_mem (hL : 0 < L) (N : ℕ) {x : CellSpace ι L} (hx : x ∈ waveSpace G hL N) :
    kinetic hL N x ∈ waveSpace G hL N := by
  rw [kinetic_apply]
  refine sum_mem_waveSpace hL N (c := fun n => eigen L n * ⟪waveVec hL n, x⟫) fun π hπ n => ?_
  rw [eigen_perm, inner_comp_of_mem hL hx hπ]

theorem kinetic_symm (hL : 0 < L) (N : ℕ) (x y : CellSpace ι L) :
    ⟪kinetic hL N x, y⟫ = ⟪x, kinetic hL N y⟫ := by
  rw [← real_inner_comm x, inner_kinetic, inner_kinetic]
  exact Finset.sum_congr rfl fun n _ => by ring

theorem kinetic_nonneg (hL : 0 < L) (N : ℕ) (x : CellSpace ι L) : 0 ≤ ⟪kinetic hL N x, x⟫ := by
  rw [inner_kinetic]
  refine Finset.sum_nonneg fun n _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (eigen_nonneg L n) (mul_self_nonneg _)

omit [DecidableEq ι] in
theorem evolve_perm{π : Equiv.Perm ι} (hUπ : ∀ X, U (X ∘ π) = U X) (t : ℝ)
    (g : (ι → Plane) → ℝ) (X : ι → Plane) :
    evolve U t g (X ∘ π) = evolve U t (fun Y => g (Y ∘ π)) X := by
  unfold evolve
  rw [← (measurePreserving_permEquiv π).integral_comp']
  congr 1 with Y
  rw [permEquiv_apply, boundedKernel_perm hUπ]

omit [DecidableEq ι] in
theorem path_perm(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) {π : Equiv.Perm ι}
    (hUπ : ∀ X, U (X ∘ π) = U X) (n : ι → Fin 2 → ℤ) (s : ℝ) (X : ι → Plane) :
    path U L (n ∘ π) s (X ∘ π) = path U L n s X := by
  rcases le_or_gt s 0 with hs | hs
  · rw [path_of_nonpos U L _ hs, path_of_nonpos U L _ hs, wave_perm]
  · rw [path_of_pos hL hU hB _ hs, path_of_pos hL hU hB _ hs, evolve_perm hUπ]
    simp_rw [wave_perm]

omit [DecidableEq ι] in
theorem setIntegral_cells_perm(L : ℝ) (π : Equiv.Perm ι) (f : (ι → Plane) → ℝ) :
    ∫ X in cells ι L, f (X ∘ π) = ∫ X in cells ι L, f X := by
  have h := (measurePreserving_permEquiv (ι := ι) π).setIntegral_preimage_emb
    (permEquiv π).measurableEmbedding f (cells ι L)
  have h1 : permEquiv π ⁻¹' cells ι L = cells ι L := by
    ext X
    simp only [mem_preimage, permEquiv_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  rw [h1] at h
  simpa only [permEquiv_apply] using h

omit [DecidableEq ι] in
theorem inner_waveVec_pathVec_comp(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    {π : Equiv.Perm ι} (hUπ : ∀ X, U (X ∘ π) = U X) (m n : ι → Fin 2 → ℤ) (s : ℝ) :
    ⟪waveVec hL (m ∘ π), pathVec hL hU hB (n ∘ π) s⟫ = ⟪waveVec hL m, pathVec hL hU hB n s⟫ := by
  unfold waveVec pathVec
  rw [inner_toLp, inner_toLp, ← setIntegral_cells_perm L π]
  simp_rw [wave_perm, path_perm hL hU hB hUπ]

variable (G) in
/-- The average of the paths. -/
def symPath (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ) (s : ℝ) :
    CellSpace ι L := average G (fun n => pathVec hL hU hB n s) n

omit [DecidableEq ι] in
theorem continuous_symPath(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) : Continuous (symPath G hL hU hB n) := by
  have h : Continuous fun s => ∑ π : G, pathVec hL hU hB (n ∘ (π : Equiv.Perm ι)) s :=
    continuous_finsetSum _ fun π _ => continuous_pathVec hL hU hB _
  exact h.const_smul (Fintype.card G : ℝ)⁻¹

theorem hasDerivAt_inner_span (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) {N : ℕ} {x : CellSpace ι L}
    (hx : x ∈ Submodule.span ℝ (waveVec hL '' (box ι N : Set (ι → Fin 2 → ℤ))))
    (n : ι → Fin 2 → ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ⟪pathVec hL hU hB n s, x⟫)
      (-⟪pathVec hL hU hB n s, kinetic hL N x + potential L hU hB x⟫) s := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    rw [kinetic_waveVec hL hm]
    exact hasDerivAt_inner_pathVec hL hU hB hUp n m hs
  | zero => simpa using hasDerivAt_const s (0 : ℝ)
  | add x y _ _ hx hy =>
    simp_rw [inner_add_right]
    refine (hx.add hy).congr_deriv ?_
    rw [map_add, map_add]
    simp only [inner_add_right]
    ring
  | smul c x _ hx =>
    simp_rw [inner_smul_right]
    refine (hx.const_mul c).congr_deriv ?_
    rw [map_smul, map_smul]
    simp only [inner_add_right, inner_smul_right]
    ring

theorem hasDerivAt_symPath (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUp : IsPeriodic L U) {N : ℕ} {x : CellSpace ι L} (hx : x ∈ waveSpace G hL N)
    (n : ι → Fin 2 → ℤ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ⟪symPath G hL hU hB n s, x⟫)
      (-⟪symPath G hL hU hB n s, kinetic hL N x + potential L hU hB x⟫) s := by
  unfold symPath
  simp_rw [inner_average_left]
  unfold average
  simp_rw [smul_eq_mul]
  refine ((HasDerivAt.fun_sum fun (π : G) _ => hasDerivAt_inner_span hL hU hB hUp
    (waveSpace_le hL N hx) (n ∘ (π : Equiv.Perm ι)) hs).const_mul _).congr_deriv ?_
  rw [Finset.sum_neg_distrib]
  ring

omit [DecidableEq ι] in
theorem symPath_zero(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) : symPath G hL hU hB n 0 = average G (waveVec hL) n := by
  unfold symPath
  simp_rw [pathVec_of_nonpos hL hU hB _ le_rfl]

theorem bessel_symPath (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (F : Finset (ι → Fin 2 → ℤ)) {N : ℕ} {x : CellSpace ι L} (hx : x ∈ waveSpace G hL N) :
    ∑ n : F, ⟪symPath G hL hU hB n 0, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 : ∀ n, ⟪symPath G hL hU hB n 0, x⟫ = ⟪waveVec hL n, x⟫ := by
    intro n
    rw [symPath_zero, inner_average_left]
    exact average_const (f := fun n => ⟪waveVec hL n, x⟫) fun π hπ => inner_comp_of_mem hL hx hπ n
  simp_rw [h1]
  rw [Finset.sum_coe_sort F fun n => ⟪waveVec hL n, x⟫ ^ 2]
  have h := (orthonormal_waveVec (ι := ι) hL).sum_inner_products_le x (s := F)
  simpa using h

/-! ### Approximation -/

omit [DecidableEq ι] in
theorem norm_sq_sub_sum(hL : 0 < L) (F : Finset (ι → Fin 2 → ℤ)) (x : CellSpace ι L) :
    ‖x - ∑ n ∈ F, ⟪waveVec hL n, x⟫ • waveVec hL n‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ n ∈ F, ⟪waveVec hL n, x⟫ ^ 2 := by
  have h1 : ⟪x, ∑ n ∈ F, ⟪waveVec hL n, x⟫ • waveVec hL n⟫ = ∑ n ∈ F, ⟪waveVec hL n, x⟫ ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [inner_smul_right, real_inner_comm, sq]
  have h2 : ‖∑ n ∈ F, ⟪waveVec hL n, x⟫ • waveVec hL n‖ ^ 2 = ∑ n ∈ F, ⟪waveVec hL n, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, (orthonormal_waveVec hL).inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [sq]
  rw [norm_sub_sq_real, h1, h2]
  ring

/-- Bounded functions are approximated by their expansions in the waves. -/
theorem tendsto_sum_box (hL : 0 < L) {g : (ι → Plane) → ℝ} (hg : Measurable g) {b : ℝ}
    (hb : ∀ X, |g X| ≤ b) :
    Tendsto (fun N => ∑ n ∈ box ι N, ⟪waveVec hL n, (memLp_cells (L := L) hg hb).toLp g⟫ •
      waveVec hL n) atTop (𝓝 ((memLp_cells (L := L) hg hb).toLp g)) := by
  set x := (memLp_cells (L := L) hg hb).toLp g
  have h1 : ∀ n, ⟪waveVec hL n, x⟫ = ∫ X in cells ι L, wave L n X * g X := fun n => by
    unfold waveVec
    rw [inner_toLp]
  have h2 : ‖x‖ ^ 2 = ∫ X in cells ι L, g X ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp]
    simp_rw [sq]
  have h3 : Tendsto (fun N => ∑ n ∈ box ι N, ⟪waveVec hL n, x⟫ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
    rw [h2]
    simp_rw [h1]
    exact (hasSum_sq_wave hL hg hb).comp tendsto_box
  have h4 : Tendsto (fun N => ‖x - ∑ n ∈ box ι N, ⟪waveVec hL n, x⟫ • waveVec hL n‖ ^ 2) atTop
      (𝓝 0) := by
    simp_rw [norm_sq_sub_sum hL]
    have := (tendsto_const_nhds (x := ‖x‖ ^ 2)).sub h3
    rwa [sub_self] at this
  have h5 := h4.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h5
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h5.congr fun N => norm_sub_rev _ _)

variable (G) in
/-- The average of the paths as a function. -/
def symFun (U : (ι → Plane) → ℝ) (L : ℝ) (n : ι → Fin 2 → ℤ) (s : ℝ) (X : ι → Plane) : ℝ :=
  average G (fun n => path U L n s X) n

omit [DecidableEq ι] in
theorem measurable_symFun(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) : Measurable (symFun G U L n s) := by
  have h : Measurable fun X => ∑ π : G, path U L (n ∘ (π : Equiv.Perm ι)) s X :=
    Finset.measurable_sum _ fun π _ => measurable_path hL hU hB _ s
  exact h.const_smul (Fintype.card G : ℝ)⁻¹

omit [DecidableEq ι] in
theorem abs_symFun_le(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (n : ι → Fin 2 → ℤ) (s : ℝ) (X : ι → Plane) :
    |symFun G U L n s X| ≤ Real.exp (2 * B * |s|) * (2 * norming ι L) := by
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold symFun average
  rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ => abs_path_le hL hU hB _ s X).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem symPath_eq(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B) (n : ι → Fin 2 → ℤ)
    (s : ℝ) : symPath G hL hU hB n s =
      (memLp_cells (L := L) (measurable_symFun (G := G) hL hU hB n s)
        (abs_symFun_le hL hU hB n s)).toLp _ := by
  refine Lp.ext ?_
  have h1 : ∀ π : G, pathVec hL hU hB (n ∘ (π : Equiv.Perm ι)) s
      =ᵐ[volume.restrict (cells ι L)] path U L (n ∘ (π : Equiv.Perm ι)) s := fun π =>
    (memLp_path hL hU hB _ s).coeFn_toLp
  filter_upwards [(memLp_cells (L := L) (measurable_symFun (G := G) hL hU hB n s)
    (abs_symFun_le hL hU hB n s)).coeFn_toLp, ae_all_iff.2 h1,
    Lp.coeFn_smul (Fintype.card G : ℝ)⁻¹
      (∑ π : G, pathVec hL hU hB (n ∘ (π : Equiv.Perm ι)) s),
    Lp.coeFn_finsetSum Finset.univ fun π : G => pathVec hL hU hB (n ∘ (π : Equiv.Perm ι)) s]
    with X h2 h3 h4 h5
  rw [h2]
  unfold symPath average
  rw [h4, Pi.smul_apply, h5, Finset.sum_apply]
  simp_rw [h3]
  rfl

omit [DecidableEq ι] in
theorem inner_waveVec_symPath_comp(hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUG : IsInvariant G U) {σ : Equiv.Perm ι} (hσ : σ ∈ G) (m n : ι → Fin 2 → ℤ) (s : ℝ) :
    ⟪waveVec hL (m ∘ σ), symPath G hL hU hB n s⟫ = ⟪waveVec hL m, symPath G hL hU hB n s⟫ := by
  unfold symPath
  rw [inner_average_right, inner_average_right]
  exact average_pairing (b := fun m n => ⟪waveVec hL m, pathVec hL hU hB n s⟫)
    (fun π hπ m n => inner_waveVec_pathVec_comp hL hU hB (hUG π hπ) m n s) hσ m n

theorem tendsto_starProjection_symPath (hL : 0 < L) (hU : Measurable U) (hB : ∀ X, |U X| ≤ B)
    (hUG : IsInvariant G U) (n : ι → Fin 2 → ℤ) (s : ℝ) :
    Tendsto (fun N => (waveSpace G hL N).starProjection (symPath G hL hU hB n s)) atTop
      (𝓝 (symPath G hL hU hB n s)) := by
  set x := symPath G hL hU hB n s with hx
  let y : ℕ → CellSpace ι L := fun N => ∑ m ∈ box ι N, ⟪waveVec hL m, x⟫ • waveVec hL m
  have hy : Tendsto y atTop (𝓝 x) := by
    have := tendsto_sum_box hL (measurable_symFun (G := G) hL hU hB n s)
      (abs_symFun_le hL hU hB n s)
    rwa [← symPath_eq] at this
  have hyW : ∀ N, (waveSpace G hL N).starProjection (y N) = y N := fun N =>
    Submodule.starProjection_eq_self_iff.2 (sum_mem_waveSpace hL N fun π hπ m =>
      inner_waveVec_symPath_comp hL hU hB hUG hπ m n s)
  have hz : Tendsto (fun N => 2 * ‖y N - x‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun N => ?_) hz)
  have h1 : (waveSpace G hL N).starProjection x - x =
      -(waveSpace G hL N).starProjection (y N - x) + (y N - x) := by
    rw [map_sub, hyW]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have := (waveSpace G hL N).norm_starProjection_apply_le (y N - x)
  linarith

end BoseGas2D.Gas.Galerkin
