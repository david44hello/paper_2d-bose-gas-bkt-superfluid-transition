-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LowDefs
public import BoseGas2D.Gas.Trotter
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Insertion: symmetry and integrals over one more particle

The trace over the functions that are symmetric in all particles but the first one is at most `n + 1`
times the trace over the symmetric functions. Integrals over the configurations of `n + 1` particles
are integrals over the first particle and over the others.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Insertion

/-! ### Symmetry -/

theorem boundedKernel_nonneg {ι : Type*} [Fintype ι] {U : (ι → Plane) → ℝ} (hU : Measurable U)
    {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hU0 : ∀ X, 0 ≤ U X) {t : ℝ} (ht : 0 < t) (X Y : ι → Plane) :
    0 ≤ boundedKernel U t X Y :=
  ge_of_tendsto' (tendsto_gridKernel hU hB ht X Y) fun j => (gridKernel_nonneg_le hU hU0 ht j X Y).1

/-- The permutations that fix the first particle. -/
def fixZero (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1))) :=
  MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (0 : Fin (n + 1))

theorem mem_fixZero {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} : π ∈ fixZero n ↔ π 0 = 0 := Iff.rfl

theorem factorial_le_card_fixZero (n : ℕ) [Fintype (fixZero n)] :
    (n + 1)! ≤ (n + 1) * Fintype.card (fixZero n) := by
  have h := (fixZero n).card_mul_index
  have h1 : (fixZero n).index ≤ n + 1 := by
    rw [fixZero, MulAction.index_stabilizer]
    refine (Set.ncard_le_card _).trans ?_
    simp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  rw [← h, mul_comm]
  exact Nat.mul_le_mul_right _ h1

theorem symTrace_fixZero_le (L : ℝ) {n : ℕ} [Fintype (fixZero n)]
    {U : (Fin (n + 1) → Plane) → ℝ} (hU : Measurable U)
    {B : ℝ} (hB : ∀ X, |U X| ≤ B) (hU0 : ∀ X, 0 ≤ U X) {t : ℝ} (ht : 0 < t) :
    symTrace L (fixZero n) U t ≤ ((n + 1 : ℕ) : ℝ) * boseTrace L (n + 1) U t := by
  classical
  unfold boseTrace symTrace
  set I : Equiv.Perm (Fin (n + 1)) → ℝ := fun π => ∫ X in cells (Fin (n + 1)) L,
    ∑' u : Fin (n + 1) → Fin 2 → ℤ, boundedKernel U t X fun i => X (π i) + period L (u i) with hI
  have hI0 : ∀ π, 0 ≤ I π := fun π => integral_nonneg fun X => tsum_nonneg fun u =>
    boundedKernel_nonneg hU hB hU0 ht _ _
  have h1 : ∑ π : fixZero n, I π ≤ ∑ π, I π := by
    have h := Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ fixZero n)) I
    refine h.symm.le.trans (Finset.sum_le_univ_sum_of_nonneg hI0)
  have h2 : ∑ π : (⊤ : Subgroup (Equiv.Perm (Fin (n + 1)))), I π = ∑ π, I π :=
    Equiv.sum_comp Subgroup.topEquiv.toEquiv I
  have h3 : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin (n + 1)))) = (n + 1)! := by
    rw [Fintype.card_congr Subgroup.topEquiv.toEquiv, Fintype.card_perm, Fintype.card_fin]
  have h4 : (((n + 1)! : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Fintype.card (fixZero n) := by
    exact_mod_cast factorial_le_card_fixZero n
  have h5 : (0 : ℝ) < Fintype.card (fixZero n) := by exact_mod_cast Fintype.card_pos
  have h6 : (0 : ℝ) < ((n + 1)! : ℕ) := by exact_mod_cast (n + 1).factorial_pos
  have h7 : (0 : ℝ) ≤ ∑ π, I π := Finset.sum_nonneg fun π _ => hI0 π
  have h8 : (Fintype.card (fixZero n) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1)! : ℕ) : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h5 h6, one_mul]
    exact h4
  calc _ ≤ (Fintype.card (fixZero n) : ℝ)⁻¹ * ∑ π, I π :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h5.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right h8 h7
    _ = _ := by rw [mul_assoc, ← h2]; congr!; exact h3.symm

/-- Permutations that fix the first particle permute the others. -/
theorem exists_perm_tail {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : π ∈ fixZero n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, π i.succ = (σ i).succ := by
  rw [mem_fixZero] at hπ
  refine ⟨(Equiv.Perm.decomposeFin π).2, fun i => ?_⟩
  have h := congrArg (fun f : Equiv.Perm (Fin (n + 1)) => f i.succ)
    (Equiv.Perm.decomposeFin.symm_apply_apply π)
  have h0 : (Equiv.Perm.decomposeFin π).1 = 0 := by
    have h' := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin π).1
      (Equiv.Perm.decomposeFin π).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply, hπ] at h'
    exact h'.symm
  rw [← Prod.mk.eta (p := Equiv.Perm.decomposeFin π), h0] at h
  simpa using h.symm

/-! ### One more particle -/

/-- The first position and the others. -/
def consEquiv (n : ℕ) : (Fin n → Plane) × Plane ≃ᵐ (Fin (n + 1) → Plane) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => Plane) 0).symm

theorem consEquiv_apply {n : ℕ} (X : Fin n → Plane) (z : Plane) :
    consEquiv n (X, z) = Fin.cons z X := by
  change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0).symm (z, X) = _
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem measurePreserving_consEquiv (n : ℕ) : MeasurePreserving (consEquiv n) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Plane) 0).symm.comp
    Measure.measurePreserving_swap

theorem ae_cons {n : ℕ} {P : (Fin (n + 1) → Plane) → Prop} (hP : ∀ᵐ Y, P Y) :
    ∀ᵐ X : Fin n → Plane, ∀ᵐ z : Plane, P (Fin.cons z X) := by
  have h := Measure.ae_ae_of_ae_prod ((measurePreserving_consEquiv n).quasiMeasurePreserving.ae hP)
  simpa only [consEquiv_apply] using h

theorem preimage_cells (n : ℕ) (L : ℝ) :
    consEquiv n ⁻¹' cells (Fin (n + 1)) L = cells (Fin n) L ×ˢ cell L := by
  ext ⟨X, z⟩
  simp [cells, consEquiv_apply, Fin.forall_fin_succ, and_comm]

theorem measurableSet_cells (n : ℕ) (L : ℝ) : MeasurableSet (cells (Fin n) L) := by
  unfold cells
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (Unfold.measurableSet_cell L).preimage (measurable_pi_apply i)

theorem volume_cells {L : ℝ} (hL : 0 < L) (n : ℕ) :
    volume (cells (Fin n) L) = ENNReal.ofReal (L ^ 2) ^ n := by
  have h : cells (Fin n) L = univ.pi fun _ => cell L := by ext; simp [cells]
  rw [h, volume_pi_pi]
  simp [Unfold.volume_cell hL]

theorem integrableOn_prod {n : ℕ} {L : ℝ} {F : (Fin (n + 1) → Plane) → ℝ}
    (hF : IntegrableOn F (cells (Fin (n + 1)) L)) :
    Integrable (fun p : (Fin n → Plane) × Plane => F (Fin.cons p.2 p.1))
      ((volume.restrict (cells (Fin n) L)).prod (volume.restrict (cell L))) := by
  have h := ((measurePreserving_consEquiv n).integrableOn_comp_preimage
    (consEquiv n).measurableEmbedding).2 hF
  rw [preimage_cells, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  refine h.congr (ae_of_all _ fun p => ?_)
  rw [Function.comp_apply, ← Prod.mk.eta (p := p), consEquiv_apply]

theorem integral_cells_cons {n : ℕ} {L : ℝ} {F : (Fin (n + 1) → Plane) → ℝ}
    (hF : IntegrableOn F (cells (Fin (n + 1)) L)) :
    ∫ Y in cells (Fin (n + 1)) L, F Y =
      ∫ X in cells (Fin n) L, ∫ z in cell L, F (Fin.cons z X) := by
  rw [← (measurePreserving_consEquiv n).setIntegral_preimage_emb (consEquiv n).measurableEmbedding,
    preimage_cells, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← integral_prod _ (integrableOn_prod hF)]
  exact integral_congr_ae (ae_of_all _ fun p => congrArg F (consEquiv_apply p.1 p.2))

end BoseGas2D.Gas.Insertion
