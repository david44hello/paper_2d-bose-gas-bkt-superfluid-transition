-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.UnfoldHeat

/-!
# Functions and regions for the field bound

Integrals of periodic functions over the cell, continuously differentiable periodic functions, and the
comparison of region partition functions term by term.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

variable {ι : Type*}

/-! ### The cells -/

theorem cells_eq_pi (L : ℝ) : cells ι L = univ.pi fun _ => cell L := by
  ext X; simp [cells]

theorem exists_shift {L : ℝ} (hL : 0 < L) (X : ι → Plane) :
    ∃ u : ι → Fin 2 → ℤ, (fun i => X i + period L (u i)) ∈ cells ι L := by
  refine ⟨fun i k => -⌊X i k / L⌋, fun i => ?_⟩
  have h := (sub_period_mem_cell_iff hL (X i) (fun k => ⌊X i k / L⌋)).2 rfl
  rwa [sub_eq_add_neg, ← period_neg] at h

theorem shift_unique {L : ℝ} (hL : 0 < L) (X : ι → Plane) {u u' : ι → Fin 2 → ℤ}
    (h : (fun i => X i + period L (u i)) ∈ cells ι L)
    (h' : (fun i => X i + period L (u' i)) ∈ cells ι L) : u = u' := by
  funext i
  have h1 : X i - period L (-u i) ∈ cell L := by simpa [period_neg] using h i
  have h2 : X i - period L (-u' i) ∈ cell L := by simpa [period_neg] using h' i
  rw [sub_period_mem_cell_iff hL] at h1 h2
  exact neg_injective (h1.symm.trans h2)

variable [Fintype ι]

theorem measurableSet_cells (L : ℝ) : MeasurableSet (cells ι L) := by
  rw [cells_eq_pi]
  exact MeasurableSet.univ_pi fun _ => measurableSet_cell L

theorem volume_cells {L : ℝ} (hL : 0 < L) :
    volume (cells ι L) = ENNReal.ofReal (L ^ 2) ^ Fintype.card ι := by
  rw [cells_eq_pi, volume_pi_pi]
  simp [volume_cell hL]

theorem volume_cells_lt_top {L : ℝ} (hL : 0 < L) : volume (cells ι L) < ∞ := by
  rw [volume_cells hL]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem isBounded_cells {L : ℝ} (hL : 0 < L) : Bornology.IsBounded (cells ι L) := by
  refine (Metric.isBounded_closedBall (x := (0 : ι → Plane)) (r := 2 * L)).subset fun X hX => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_plane]
  have h0 := hX i 0
  have h1 := hX i 1
  rw [mem_Ico] at h0 h1
  nlinarith

/-! ### Changes of the positions -/

/-- The lattice of the periods. -/
noncomputable def lattice (ι : Type*) (L : ℝ) : AddSubgroup (ι → Plane) where
  carrier := range fun (u : ι → Fin 2 → ℤ) i => period L (u i)
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨u', rfl⟩
    exact ⟨u + u', by funext i; simp [period_add]⟩
  zero_mem' := ⟨0, by funext i; simp [period_zero]⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨-u, by funext i; simp [period_neg]⟩

instance (L : ℝ) : Countable (lattice ι L) := (countable_range _).to_subtype

theorem isAddFundamentalDomain {L : ℝ} (hL : 0 < L) (Z : ι → Plane) :
    IsAddFundamentalDomain (lattice ι L) ((fun X => X - Z) ⁻¹' cells ι L) := by
  refine IsAddFundamentalDomain.mk'
    ((measurableSet_cells L).preimage (measurable_sub_const Z)).nullMeasurableSet fun X => ?_
  obtain ⟨u, hu⟩ := exists_shift hL (X - Z)
  refine ⟨⟨_, u, rfl⟩, ?_, ?_⟩
  · have h : (fun i => (X - Z) i + period L (u i)) = (fun i => period L (u i)) + X - Z := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; abel
    rw [h] at hu
    exact hu
  · rintro ⟨_, u', rfl⟩ hu'
    have h : (fun i => (X - Z) i + period L (u' i)) = (fun i => period L (u' i)) + X - Z := by
      funext i; simp only [Pi.add_apply, Pi.sub_apply]; abel
    have hu'' : (fun i => (X - Z) i + period L (u' i)) ∈ cells ι L := by
      rw [h]; exact hu'
    rw [shift_unique hL _ hu hu'']

/-- Integrals of periodic functions over the cell do not change under translations. -/
theorem setIntegral_translate {L : ℝ} (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : IsPeriodic L F)
    (Z : ι → Plane) : ∫ X in cells ι L, F (X + Z) = ∫ X in cells ι L, F X := by
  have hinv : ∀ (g : lattice ι L) (X : ι → Plane), F (g +ᵥ X) = F X := by
    rintro ⟨_, u, rfl⟩ X
    rw [← hF X u]
    congr 1
    funext i
    exact add_comm _ _
  have h1 := (isAddFundamentalDomain hL Z).setIntegral_eq (isAddFundamentalDomain hL 0) hinv
  have h2 := (measurePreserving_add_right (volume : Measure (ι → Plane)) Z).setIntegral_preimage_emb
    (MeasurableEquiv.addRight Z).measurableEmbedding F ((fun X => X - Z) ⁻¹' cells ι L)
  have h3 : (fun X => X + Z) ⁻¹' ((fun X => X - Z) ⁻¹' cells ι L) = cells ι L := by
    ext X; simp
  rw [h3] at h2
  rw [h2, h1]
  congr 2
  ext X; simp

/-! ### Bounds -/

/-- Continuous periodic functions are bounded. -/
theorem exists_bound {E : Type*} [SeminormedAddCommGroup E] {L : ℝ} (hL : 0 < L)
    {F : (ι → Plane) → E} (hF : Continuous F)
    (hp : ∀ (X : ι → Plane) (u : ι → Fin 2 → ℤ), F (fun i => X i + period L (u i)) = F X) :
    ∃ C, ∀ X, ‖F X‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isBounded_cells (ι := ι) hL).isCompact_closure.exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨C, fun X => ?_⟩
  obtain ⟨u, hu⟩ := exists_shift hL X
  rw [← hp X u]
  exact hC _ (subset_closure hu)

theorem integrableOn_of_bound {L : ℝ} (hL : 0 < L) {F : (ι → Plane) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ X, |F X| ≤ C) : IntegrableOn F (cells ι L) :=
  Measure.integrableOn_of_bounded (volume_cells_lt_top hL).ne hF.aestronglyMeasurable
    (ae_of_all _ hC)

/-- Continuously differentiable periodic functions. -/
structure IsNice (L : ℝ) (f : (ι → Plane) → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 f
  periodic : IsPeriodic L f

namespace IsNice

variable {L : ℝ} {f g : (ι → Plane) → ℝ}

theorem differentiable (hf : IsNice L f) : Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

theorem continuous (hf : IsNice L f) : Continuous f := hf.contDiff.continuous

theorem bound (hL : 0 < L) (hf : IsNice L f) : ∃ C, ∀ X, |f X| ≤ C :=
  exists_bound hL hf.continuous hf.periodic

theorem fderiv_periodic (hf : IsNice L f) (X : ι → Plane) (u : ι → Fin 2 → ℤ) :
    fderiv ℝ f (fun i => X i + period L (u i)) = fderiv ℝ f X := by
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := X) (fun i => period L (u i))
  have h2 : (fun X => f (X + fun i => period L (u i))) = f := funext fun X => hf.periodic X u
  rw [h2] at h
  exact h.symm

theorem const (L c : ℝ) : IsNice L fun _ : ι → Plane => c := ⟨contDiff_const, fun _ _ => rfl⟩

theorem mul (hf : IsNice L f) (hg : IsNice L g) : IsNice L fun X => f X * g X :=
  ⟨hf.contDiff.mul hg.contDiff, fun X u => by simp only [hf.periodic X u, hg.periodic X u]⟩

theorem sq (hf : IsNice L f) : IsNice L fun X => f X ^ 2 :=
  ⟨hf.contDiff.pow 2, fun X u => by simp only [hf.periodic X u]⟩

theorem const_mul (hf : IsNice L f) (c : ℝ) : IsNice L fun X => c * f X := (const L c).mul hf

theorem sum {α : Type*} (s : Finset α) {f : α → (ι → Plane) → ℝ} (hf : ∀ a ∈ s, IsNice L (f a)) :
    IsNice L fun X => ∑ a ∈ s, f a X :=
  ⟨ContDiff.sum fun a ha => (hf a ha).contDiff,
    fun X u => Finset.sum_congr rfl fun a ha => (hf a ha).periodic X u⟩

theorem prod {α : Type*} (s : Finset α) {f : α → (ι → Plane) → ℝ}
    (hf : ∀ a ∈ s, IsNice L (f a)) : IsNice L fun X => ∏ a ∈ s, f a X :=
  ⟨contDiff_prod fun a ha => (hf a ha).contDiff,
    fun X u => Finset.prod_congr rfl fun a ha => (hf a ha).periodic X u⟩

theorem translate (hf : IsNice L f) (Z : ι → Plane) : IsNice L fun X => f (X + Z) := by
  refine ⟨hf.contDiff.comp (contDiff_id.add contDiff_const), fun X u => ?_⟩
  rw [← hf.periodic (X + Z) u]
  congr 1
  funext i
  simp only [Pi.add_apply]
  abel

theorem integrableOn (hL : 0 < L) (hf : IsNice L f) : IntegrableOn f (cells ι L) := by
  obtain ⟨C, hC⟩ := hf.bound hL
  exact integrableOn_of_bound hL hf.continuous.measurable hC

theorem integrableOn_mul (hL : 0 < L) (hf : IsNice L f) {U : (ι → Plane) → ℝ} (hU : Measurable U)
    {B : ℝ} (hB : ∀ X, |U X| ≤ B) : IntegrableOn (fun X => U X * f X) (cells ι L) := by
  obtain ⟨C, hC⟩ := hf.bound hL
  refine integrableOn_of_bound hL (hU.mul hf.continuous.measurable) (C := B * C) fun X => ?_
  rw [abs_mul]
  exact mul_le_mul (hB X) (hC X) (abs_nonneg _) ((abs_nonneg _).trans (hB X))

variable [DecidableEq ι]

theorem gradSq_continuous (hf : IsNice L f) : Continuous (gradSq f) := by
  have h := hf.contDiff.continuous_fderiv one_ne_zero
  unfold gradSq
  fun_prop

theorem gradSq_periodic (hf : IsNice L f) : IsPeriodic L (gradSq f) := fun X u => by
  simp only [gradSq, hf.fderiv_periodic X u]

theorem integrableOn_gradSq (hL : 0 < L) (hf : IsNice L f) :
    IntegrableOn (gradSq f) (cells ι L) := by
  obtain ⟨C, hC⟩ := exists_bound hL hf.gradSq_continuous hf.gradSq_periodic
  exact integrableOn_of_bound hL hf.gradSq_continuous.measurable hC

theorem integrableOn_energy (hL : 0 < L) (hf : IsNice L f) {U : (ι → Plane) → ℝ}
    (hU : Measurable U) {B : ℝ} (hB : ∀ X, |U X| ≤ B) :
    IntegrableOn (fun X => gradSq f X + U X * f X ^ 2) (cells ι L) :=
  (hf.integrableOn_gradSq hL).add (hf.sq.integrableOn_mul hL hU hB)

end IsNice

/-- Trial functions are continuously differentiable and periodic. -/
theorem isNice_of_isTrial [DecidableEq ι] {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : IsTrial L D f) : IsNice L f := by
  obtain ⟨r, g, hg, hp, -, rfl⟩ := hf
  refine IsNice.sum _ fun l _ => IsNice.prod _ fun i _ => ⟨?_, fun X u => hp l i (X i) (u i)⟩
  exact (hg l i).comp (contDiff_apply ℝ (fun _ => Plane) i)

/-- Trial functions vanish when a particle is outside its region. -/
theorem isTrial_eq_zero {L : ℝ} {D : ι → Set Plane} {f : (ι → Plane) → ℝ}
    (hf : IsTrial L D f) {X : ι → Plane} {i : ι} (hi : X i ∉ D i) : f X = 0 := by
  obtain ⟨r, g, hg, hp, h0, rfl⟩ := hf
  exact Finset.sum_eq_zero fun l _ => Finset.prod_eq_zero (Finset.mem_univ i) (h0 l i _ hi)

theorem gradSq_translate [DecidableEq ι] (f : (ι → Plane) → ℝ) (Z X : ι → Plane) :
    gradSq (fun X => f (X + Z)) X = gradSq f (X + Z) := by
  simp only [gradSq, fderiv_comp_add_right]

theorem gradSq_nonneg [DecidableEq ι] (f : (ι → Plane) → ℝ) (X : ι → Plane) : 0 ≤ gradSq f X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq_nonneg (L : ℝ) (f : (ι → Plane) → ℝ) : 0 ≤ ∫ X in cells ι L, f X ^ 2 :=
  integral_nonneg fun _ => sq_nonneg _

/-! ### Region partition functions -/

theorem le_boseRegion {L : ℝ} {n : ℕ} {D : Set Plane} {U : (Fin n → Plane) → ℝ}
    {t : ℝ} {r : ℕ} {ξ : Fin r → (Fin n → Plane) → ℝ}
    (h : ∀ a, IsTrial L (fun _ => D) (ξ a) ∧ IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (ξ a))
    (hb : IsBessel L ξ) :
    ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤ boseRegion L n D U t :=
  le_iSup_of_le r (le_iSup_of_le ξ (le_iSup_of_le h (le_iSup_of_le hb le_rfl)))

theorem boseRegion_le {L : ℝ} {n : ℕ} {D : Set Plane} {U : (Fin n → Plane) → ℝ}
    {t : ℝ} {C : ℝ≥0∞} (h : ∀ (r : ℕ) (ξ : Fin r → (Fin n → Plane) → ℝ),
      (∀ a, IsTrial L (fun _ => D) (ξ a) ∧ IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (ξ a)) →
        IsBessel L ξ → ENNReal.ofReal (∑ a, peierlsTerm L U t (ξ a)) ≤ C) :
    boseRegion L n D U t ≤ C :=
  iSup_le fun r => iSup_le fun ξ => iSup_le fun h1 => iSup_le fun h2 => h r ξ h1 h2

/-- Comparison of two region partition functions term by term. -/
theorem boseRegion_le_mul {L : ℝ} {n : ℕ} {D : Set Plane} {U U' : (Fin n → Plane) → ℝ}
    {t t' A : ℝ} (hA : 0 ≤ A) (h : ∀ f, IsTrial L (fun _ : Fin n => D) f →
      peierlsTerm L U t f ≤ A * peierlsTerm L U' t' f) :
    boseRegion L n D U t ≤ ENNReal.ofReal A * boseRegion L n D U' t' := by
  refine boseRegion_le fun r ξ h1 h2 => ?_
  calc _ ≤ ENNReal.ofReal (A * ∑ a, peierlsTerm L U' t' (ξ a)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => h _ (h1 a).1
    _ = ENNReal.ofReal A * ENNReal.ofReal (∑ a, peierlsTerm L U' t' (ξ a)) :=
        ENNReal.ofReal_mul hA
    _ ≤ _ := by gcongr; exact le_boseRegion h1 h2

/-- A lower bound for the energy gives an upper bound for the Peierls term. -/
theorem peierlsTerm_le {L : ℝ} {n : ℕ} {U f : (Fin n → Plane) → ℝ} {t s : ℝ} (ht : 0 < t)
    (h : 2⁻¹ * formEnergy L 0 f + s * ∫ X in cells (Fin n) L, f X ^ 2 ≤ formEnergy L U f) :
    peierlsTerm L U t f ≤ Real.exp (-(t * s)) * peierlsTerm L 0 (t / 2) f := by
  unfold peierlsTerm
  rcases (normSq_nonneg L f).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0.le
    set N := ∫ X in cells (Fin n) L, f X ^ 2
    have h1 : 2⁻¹ * (formEnergy L 0 f / N) + s ≤ formEnergy L U f / N := by
      rw [le_div_iff₀ h0, add_mul, mul_assoc, div_mul_cancel₀ _ h0.ne']
      exact h
    nlinarith

theorem formEnergy_zero {L : ℝ} {n : ℕ} (f : (Fin n → Plane) → ℝ) :
    formEnergy L 0 f = ∫ X in cells (Fin n) L, gradSq f X := by
  simp [formEnergy]

/-- In the empty region there is only the state without particles. -/
theorem boseRegion_empty {L : ℝ} {n : ℕ} (hn : n ≠ 0) (U : (Fin n → Plane) → ℝ) (t : ℝ) :
    boseRegion L n ∅ U t = 0 := by
  refine le_antisymm (boseRegion_le fun r ξ h1 _ => ?_) bot_le
  have h : ∀ a, ξ a = 0 := fun a => funext fun X =>
    isTrial_eq_zero (i := ⟨0, Nat.pos_of_ne_zero hn⟩) (h1 a).1 (notMem_empty _)
  simp [h, peierlsTerm]

end BoseGas2D.Gas.FieldBound
