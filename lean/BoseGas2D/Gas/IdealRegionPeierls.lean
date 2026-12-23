-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Trial
public import BoseGas2D.Gas.IdealRegionDirichlet
public import BoseGas2D.Gas.IdealRegionSum

/-!
# Peierls sums in a region are bounded by the free gas of loops in the region

A trial function vanishes when a particle is outside the region. By Bessel's inequality a sum over
trial functions is bounded by the trace of the symmetrized heat kernel over the configurations in
the region.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.IdealRegion

open LoopBounds

/-! ### One function -/

theorem formEnergy_zero (L : ℝ) {n : ℕ} (ξ : (Fin n → Plane) → ℝ) :
    formEnergy L 0 ξ = ∫ X, gradSq ξ X ∂(cellPi L n) := by
  unfold formEnergy
  rw [restrict_cells]
  simp

/-- A term of a Peierls sum is at most the quadratic form of the heat kernel. -/
theorem peierlsTerm_le_formK {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {n : ℕ} {ξ : (Fin n → Plane) → ℝ}
    (hξ : ContDiff ℝ 1 ξ) (hp : IsPeriodic L ξ) :
    peierlsTerm L 0 t ξ ≤ formK (cellPi L n) (torusKernel L t) ξ := by
  have := isFiniteMeasure_cellPi hL n
  have hs : ∀ j : ℕ, 0 < t / 2 ^ j := fun j => by positivity
  have h := exp_energy_le_formK (μ := cellPi L n) (K := fun j => torusKernel L (t / 2 ^ j)) (t := t)
    (fun j => bdd_torusKernel hL (hs j) n) (fun j X Y => ?_) (bdd_of_periodic hL hξ.continuous hp)
    (E := ∫ X, gradSq ξ X ∂(cellPi L n)) fun j => norm_sub_energy_le_formK hL (hs j) hξ hp
  · simp only [pow_zero, div_one] at h
    unfold peierlsTerm
    rw [formEnergy_zero, restrict_cells]
    exact h
  · have e : t / 2 ^ j = t / 2 ^ (j + 1) + t / 2 ^ (j + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [integral_torusKernel_mul hL (hs _) (hs _), ← e]

/-! ### Relabelling -/

theorem integral_cellPi_comp (L : ℝ) {n : ℕ} (π : Equiv.Perm (Fin n)) (F : (Fin n → Plane) → ℝ) :
    ∫ Y, F (Y ∘ π) ∂(cellPi L n) = ∫ Y, F Y ∂(cellPi L n) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin n => volume.restrict (cell L)) π.symm
  have he := (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) π.symm).measurableEmbedding
  have h2 : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Plane) π.symm :
      (Fin n → Plane) → Fin n → Plane) = fun Y => Y ∘ π := by
    funext Y i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [h2] at h1 he
  exact h1.integral_comp he F

/-! ### The symmetrized kernel in the region -/

/-- The configurations in the region. -/
def region (D : Set Plane) (n : ℕ) : Set (Fin n → Plane) := {X | ∀ i, X i ∈ D}

theorem measurableSet_region {D : Set Plane} (hD : MeasurableSet D) (n : ℕ) :
    MeasurableSet (region D n) := by
  have : region D n = univ.pi fun _ => D := by ext X; simp [region]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => hD

/-- The indicator of the region. -/
def ind (D : Set Plane) {n : ℕ} (X : Fin n → Plane) : ℝ := (region D n).indicator (fun _ => 1) X

theorem bdd_ind {D : Set Plane} (hD : MeasurableSet D) (n : ℕ) : Bdd (ind D (n := n)) := by
  refine ⟨measurable_const.indicator (measurableSet_region hD n), 1, fun X => ?_⟩
  unfold ind indicator
  split_ifs <;> simp

theorem ind_sq (D : Set Plane) {n : ℕ} (X : Fin n → Plane) : ind D X ^ 2 = ind D X := by
  unfold ind indicator
  split_ifs <;> simp

/-- The symmetrized kernel, restricted to the region in the second variable. -/
def symKernel (L t : ℝ) (D : Set Plane) {n : ℕ} (Q Y : Fin n → Plane) : ℝ :=
  ind D Y * ((n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), torusKernel L t Q (Y ∘ π))

theorem bdd_perm {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Bdd fun p : (Fin n → Plane) × (Fin n → Plane) => torusKernel L t p.1 (p.2 ∘ π) := by
  refine (bdd_torusKernel hL ht n).comp
    (r := fun p : (Fin n → Plane) × (Fin n → Plane) => (p.1, p.2 ∘ π)) ?_
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun i => ?_)
  exact (measurable_pi_apply (π i)).comp measurable_snd

theorem bdd_symKernel {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} (hD : MeasurableSet D)
    (n : ℕ) : Bdd (Function.uncurry (symKernel L t D (n := n))) :=
  ((bdd_ind hD n).comp measurable_snd).mul
    ((Bdd.const _).mul (Bdd.sum _ fun π => bdd_perm hL ht π))

/-- On symmetric functions in the region the symmetrized kernel acts as the heat kernel. -/
theorem integral_symKernel {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} {n : ℕ}
    {ξ : (Fin n → Plane) → ℝ} (hξ : Bdd ξ) (hinv : ∀ (π : Equiv.Perm (Fin n)) X, ξ (X ∘ π) = ξ X)
    (hD0 : ∀ X ∉ region D n, ξ X = 0) (Q : Fin n → Plane) :
    ∫ Y, symKernel L t D Q Y * ξ Y ∂(cellPi L n) = opK (cellPi L n) (torusKernel L t) ξ Q := by
  have := isFiniteMeasure_cellPi hL n
  have h1 : ∀ Y, symKernel L t D Q Y * ξ Y =
      (n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), torusKernel L t Q (Y ∘ π) * ξ (Y ∘ π) := by
    intro Y
    simp_rw [hinv]
    unfold symKernel ind indicator
    split_ifs with h
    · rw [one_mul, ← Finset.sum_mul, mul_assoc]
    · rw [hD0 Y h]; simp
  have hb : ∀ π : Equiv.Perm (Fin n), Bdd fun Y => torusKernel L t Q (Y ∘ π) * ξ (Y ∘ π) := by
    intro π
    simp_rw [hinv]
    exact ((bdd_perm hL ht π).comp (r := fun Y => (Q, Y)) measurable_prodMk_left).mul hξ
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun π _ => (hb π).integrable _]
  simp_rw [integral_cellPi_comp L _ fun Y => torusKernel L t Q Y * ξ Y]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rfl

/-- The square integral of the symmetrized kernel over the first variable. -/
theorem integral_symKernel_sq {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (D : Set Plane) {n : ℕ}
    (Y : Fin n → Plane) : ∫ Q, symKernel L t D Q Y ^ 2 ∂(cellPi L n) =
      ind D Y * ((n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), torusKernel L (t + t) Y (Y ∘ π)) := by
  have := isFiniteMeasure_cellPi hL n
  have hb : ∀ π σ : Equiv.Perm (Fin n), Bdd fun Q : Fin n → Plane =>
      torusKernel L t Q (Y ∘ π) * torusKernel L t Q (Y ∘ σ) := fun π σ =>
    ((bdd_torusKernel hL ht n).comp (r := fun Q => (Q, Y ∘ π)) measurable_prodMk_right).mul
      ((bdd_torusKernel hL ht n).comp (r := fun Q => (Q, Y ∘ σ)) measurable_prodMk_right)
  have h1 : ∀ Q, symKernel L t D Q Y ^ 2 = ind D Y * ((n ! : ℝ)⁻¹ ^ 2 *
      ∑ π : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n),
        torusKernel L t Q (Y ∘ π) * torusKernel L t Q (Y ∘ σ)) := by
    intro Q
    unfold symKernel
    rw [mul_pow, ind_sq, mul_pow, pow_two (∑ π : Equiv.Perm (Fin n), _), Finset.sum_mul_sum]
  simp_rw [h1]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun π _ =>
    (Bdd.sum _ fun σ => hb π σ).integrable _]
  have h2 : ∀ π : Equiv.Perm (Fin n), ∫ Q, ∑ σ : Equiv.Perm (Fin n),
      torusKernel L t Q (Y ∘ π) * torusKernel L t Q (Y ∘ σ) ∂(cellPi L n) =
        ∑ σ : Equiv.Perm (Fin n), torusKernel L (t + t) Y (Y ∘ σ) := by
    intro π
    rw [integral_finsetSum _ fun σ _ => (hb π σ).integrable _]
    simp_rw [integral_torusKernel_mul hL ht ht]
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have : Y ∘ (Equiv.mulRight π σ : Equiv.Perm (Fin n)) = (Y ∘ σ) ∘ π := by
      funext i; simp
    rw [this, torusKernel_comp]
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n ! : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Bessel's inequality for the heat kernel.** -/
theorem sum_formK_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} (hD : MeasurableSet D)
    {n : ℕ} {α : Type*} [Fintype α] {ξ : α → (Fin n → Plane) → ℝ} (hξ : ∀ a, Bdd (ξ a))
    (hinv : ∀ a (π : Equiv.Perm (Fin n)) X, ξ a (X ∘ π) = ξ a X)
    (hD0 : ∀ a, ∀ X ∉ region D n, ξ a X = 0)
    (hb : ∀ c : α → ℝ, ∫ X, (∑ a, c a * ξ a X) ^ 2 ∂(cellPi L n) ≤ ∑ a, c a ^ 2) :
    ∑ a, formK (cellPi L n) (torusKernel L t) (ξ a) ≤ ∫ Y, ind D Y *
      ((n ! : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π)) ∂(cellPi L n) := by
  have := isFiniteMeasure_cellPi hL n
  have ht2 : 0 < t / 2 := by positivity
  have hK := bdd_torusKernel hL ht2 n
  have hS := bdd_symKernel hL ht2 hD n
  have e : t / 2 + t / 2 = t := by ring
  have h1 : ∀ a, formK (cellPi L n) (torusKernel L t) (ξ a) =
      ∫ Q, (∫ Y, symKernel L (t / 2) D Q Y * ξ a Y ∂(cellPi L n)) ^ 2 ∂(cellPi L n) := by
    intro a
    simp_rw [integral_symKernel hL ht2 (hξ a) (hinv a) (hD0 a)]
    refine (integral_opK_sq hK (fun X Y => ?_) (hξ a)).symm
    rw [integral_torusKernel_mul hL ht2 ht2, e]
  have hbi : ∀ a, Bdd fun Q => ∫ Y, symKernel L (t / 2) D Q Y * ξ a Y ∂(cellPi L n) := fun a =>
    (hS.mul ((hξ a).comp measurable_snd)).integral _
  have hS2 : Bdd (Function.uncurry fun Q Y : Fin n → Plane => symKernel L (t / 2) D Q Y ^ 2) := hS.sq
  simp_rw [h1]
  rw [← integral_finsetSum _ fun a _ => (hbi a).sq.integrable _]
  calc _ ≤ ∫ Q, ∫ Y, symKernel L (t / 2) D Q Y ^ 2 ∂(cellPi L n) ∂(cellPi L n) := by
        refine integral_mono ((Bdd.sum _ fun a => (hbi a).sq).integrable _)
          ((hS2.integral _).integrable _) fun Q => ?_
        exact sum_sq_integral_le hξ hb (hS.comp (r := fun Y => (Q, Y)) measurable_prodMk_left)
    _ = ∫ Y, ∫ Q, symKernel L (t / 2) D Q Y ^ 2 ∂(cellPi L n) ∂(cellPi L n) :=
        integral_integral_swap (hS2.integrable _)
    _ = _ := by simp_rw [integral_symKernel_sq hL ht2, e]

/-! ### The free gas of loops -/

theorem restrict_region {L : ℝ} {D : Set Plane} (hD : MeasurableSet D) (n : ℕ) :
    (cellPi L n).restrict (region D n) = Measure.pi fun _ => volume.restrict (D ∩ cell L) := by
  have : region D n = univ.pi fun _ => D := by ext X; simp [region]
  rw [this]
  unfold cellPi
  rw [Measure.restrict_pi_pi]
  simp_rw [Measure.restrict_restrict hD]

theorem ofReal_trace {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} (hD : MeasurableSet D)
    (n : ℕ) : ENNReal.ofReal (∫ Y, ind D Y * ((n ! : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π)) ∂(cellPi L n)) =
      freePart (volume.restrict (D ∩ cell L)) (hop L t) (fun _ => 1) n := by
  have := isFiniteMeasure_cellPi hL n
  have hb : ∀ π : Equiv.Perm (Fin n), Bdd fun Y : Fin n → Plane => torusKernel L t Y (Y ∘ π) :=
    fun π => (bdd_perm hL ht π).comp (r := fun Y => (Y, Y)) (measurable_id.prodMk measurable_id)
  have hB : Bdd fun Y : Fin n → Plane => ind D Y * ((n ! : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π)) :=
    (bdd_ind hD n).mul ((Bdd.const _).mul (Bdd.sum _ hb))
  have hsum0 : ∀ Y : Fin n → Plane, 0 ≤ ∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π) :=
    fun Y => Finset.sum_nonneg fun π _ => torusKernel_nonneg _ _ _ _
  have hi0 : ∀ Y : Fin n → Plane, 0 ≤ ind D Y := fun Y => by
    unfold ind indicator; split_ifs <;> norm_num
  rw [ofReal_integral_eq_lintegral_ofReal (hB.integrable _) (.of_forall fun Y =>
    mul_nonneg (hi0 Y) (mul_nonneg (by positivity) (hsum0 Y)))]
  have hfac : ENNReal.ofReal (n ! : ℝ)⁻¹ = (n ! : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  have hlinks : ∀ Y : Fin n → Plane, ENNReal.ofReal
      (∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π)) =
        ∑ π : Equiv.Perm (Fin n), links (hop L t) π Y := by
    intro Y
    rw [ENNReal.ofReal_sum_of_nonneg fun π _ => torusKernel_nonneg _ _ _ _]
    exact Finset.sum_congr rfl fun π _ => ofReal_torusKernel hL ht _ _
  have hterm : ∀ Y : Fin n → Plane, ENNReal.ofReal (ind D Y * ((n ! : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), torusKernel L t Y (Y ∘ π))) =
        (region D n).indicator (fun Y => (n ! : ℝ≥0∞)⁻¹ *
          ∑ π : Equiv.Perm (Fin n), links (hop L t) π Y) Y := by
    intro Y
    unfold ind indicator
    split_ifs
    · rw [one_mul, ENNReal.ofReal_mul (by positivity), hfac, hlinks]
    · simp
  simp_rw [hterm]
  rw [lintegral_indicator (measurableSet_region hD n), restrict_region hD]
  unfold freePart
  simp only [Finset.prod_const_one, mul_one]
  rw [lintegral_const_mul]
  refine Finset.measurable_fun_sum _ fun π _ => ?_
  unfold links
  fun_prop

/-- **Trial sums in a region** are at most the free partition function of the region. -/
theorem boseRegion_le_freePart {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane}
    (hD : MeasurableSet D) (n : ℕ) :
    boseRegion L n D 0 t ≤ freePart (volume.restrict (D ∩ cell L)) (hop L t) (fun _ => 1) n := by
  unfold boseRegion regionTrace
  refine iSup_le fun r => iSup_le fun ξ => iSup_le fun hξ => iSup_le fun hb => ?_
  have hsm : ∀ a, ContDiff ℝ 1 (ξ a) := by
    intro a
    obtain ⟨s, g, hg, -, -, h⟩ := (hξ a).1
    rw [h]
    refine ContDiff.sum fun l _ => contDiff_prod fun i _ => ?_
    exact (hg l i).comp (contDiff_apply ℝ (fun _ : Fin n => Plane) i)
  have hper : ∀ a, IsPeriodic L (ξ a) := by
    intro a X u
    obtain ⟨s, g, -, hg, -, h⟩ := (hξ a).1
    rw [h]
    exact Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun i _ => hg l i _ _
  have hzero : ∀ a, ∀ X ∉ region D n, ξ a X = 0 := by
    intro a X hX
    obtain ⟨s, g, -, -, hg, h⟩ := (hξ a).1
    simp only [region, mem_setOf_eq, not_forall] at hX
    obtain ⟨i, hi⟩ := hX
    rw [h]
    exact Finset.sum_eq_zero fun l _ => Finset.prod_eq_zero (Finset.mem_univ i) (hg l i _ hi)
  have hinv : ∀ a (π : Equiv.Perm (Fin n)) X, ξ a (X ∘ π) = ξ a X := fun a π X =>
    (hξ a).2 π (Subgroup.mem_top π) X
  have hbdd : ∀ a, Bdd (ξ a) := fun a => bdd_of_periodic hL (hsm a).continuous (hper a)
  rw [← ofReal_trace hL ht hD]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Finset.sum_le_sum fun a _ => peierlsTerm_le_formK hL ht (hsm a) (hper a)).trans ?_
  refine sum_formK_le hL ht hD hbdd hinv hzero fun c => ?_
  have h := hb c
  rwa [restrict_cells] at h

theorem ideal_region_aux {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {D : Set Plane} (hD : MeasurableSet D)
    (n : ℕ) : ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 t ≤
      ENNReal.ofReal (Real.exp (4 * (volume (D ∩ cell L)).toReal * (1 / t + 1 / L ^ 2))) :=
  (Finset.sum_le_sum fun i _ => mul_le_mul_right (boseRegion_le_freePart hL ht hD i) _).trans
    (sum_region_freePart_le hL ht D n)

end BoseGas2D.Gas.IdealRegion
