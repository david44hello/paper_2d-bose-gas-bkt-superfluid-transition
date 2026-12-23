-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.PieceDefs
import BoseGas2D.Gas.LoopGasSplit
import BoseGas2D.Gas.UnfoldLegs
import BoseGas2D.Gas.PeierlsLattice

/-!
# Free points and spectators as two groups of variables

The free points are indexed by a type `κ` and the spectators by a type `τ`. The density of a piece
is the weight of the spectators times a product density with an exclusion of the free points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.PieceBounds

open Planar (Edge Dir Mask Vertex)

variable {ι κ τ : Type} {N : ℕ}

/-- The configuration with the free points `x` and the spectators `η`. -/
def glue (e : κ ⊕ τ ≃ ι) (x : κ → Plane) (η : τ → Plane) : ι → Plane := Sum.elim x η ∘ e.symm

@[simp] theorem glue_inl (e : κ ⊕ τ ≃ ι) (x : κ → Plane) (η : τ → Plane) (j : κ) :
    glue e x η (e (.inl j)) = x j := by simp [glue]

@[simp] theorem glue_inr (e : κ ⊕ τ ≃ ι) (x : κ → Plane) (η : τ → Plane) (j : τ) :
    glue e x η (e (.inr j)) = η j := by simp [glue]

theorem glue_self (e : κ ⊕ τ ≃ ι) (y : ι → Plane) :
    glue e (fun j => y (e (.inl j))) (fun j => y (e (.inr j))) = y := by
  funext i
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp

theorem measurable_glue {γ : Type*} [MeasurableSpace γ] (e : κ ⊕ τ ≃ ι) {f : γ → κ → Plane}
    {g : γ → τ → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => glue e (f c) (g c) := by
  refine measurable_pi_iff.2 fun i => ?_
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s with
  | inl j => simpa using measurable_pi_iff.1 hf j
  | inr j => simpa using measurable_pi_iff.1 hg j

/-- Integrals over all points. -/
theorem lintegral_glue [Fintype ι] [Fintype κ] [Fintype τ] (e : κ ⊕ τ ≃ ι)
    {f : (ι → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y = ∫⁻ η : τ → Plane, ∫⁻ x : κ → Plane, f (glue e x η) := by
  have h1 := lintegral_comp_relabel (ν := (volume : Measure Plane)) e
    fun w : κ ⊕ τ → Plane => f (w ∘ e.symm)
  have h2 := lintegral_sum_type (ν := (volume : Measure Plane)) (ι := κ) (κ := τ)
    (h := fun w : κ ⊕ τ → Plane => f (w ∘ e.symm)) (hf.comp (by fun_prop))
  have h3 : ∀ w : ι → Plane, (w ∘ e) ∘ e.symm = w := fun w => by funext i; simp
  simp only [h3] at h1
  exact h1.trans h2

/-! ### The data of a piece at given spectators -/

/-- The weight of the spectators. -/
def specWeight (P : Piece ι N) (e : κ ⊕ τ ≃ ι) (η : τ → Plane) : ℝ≥0∞ := P.weight (glue e 0 η)

/-- The densities of the free points. -/
def specLaw (P : Piece ι N) (e : κ ⊕ τ ≃ ι) (η : τ → Plane) (j : κ) : Plane → ℝ≥0∞ :=
  P.law (glue e 0 η) (e (.inl j))

/-- The flagged vertices. -/
def specFlag (P : Piece ι N) (e : κ ⊕ τ ≃ ι) (η : τ → Plane) : Finset (Vertex N) :=
  P.flag (glue e 0 η)

/-- The index of the free points and of the spectators. -/
def IsSplit (P : Piece ι N) (e : κ ⊕ τ ≃ ι) : Prop :=
  (∀ j, e (.inl j) ∈ P.free) ∧ ∀ j, e (.inr j) ∉ P.free

theorem exists_isSplit {n : ℕ} (P : Piece (Fin n) N) (h : P.free.Nonempty) :
    ∃ (m t : ℕ) (e : Fin (m + 1) ⊕ Fin t ≃ Fin n), IsSplit P e := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card {i // i ∈ P.free} = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rw [Fintype.card_coe]
    exact h.card_pos.ne'
  refine ⟨m, Fintype.card {i // i ∉ P.free},
    (Equiv.sumCongr (Fintype.equivFinOfCardEq hm).symm (Fintype.equivFin _).symm).trans
      (Equiv.sumCompl (· ∈ P.free)), fun j => ?_, fun j => ?_⟩
  · simp
  · simpa using ((Fintype.equivFin {i // i ∉ P.free}).symm j).2

section Split

variable {P : Piece ι N} {e : κ ⊕ τ ≃ ι} {K M₁ : ℕ} {s r₀ ν lam : ℝ} {a : ι → Fin 2 → ℤ}

theorem IsSplit.mem_iff (hsp : IsSplit P e) (i : ι) : i ∈ P.free ↔ ∃ j, e (.inl j) = i := by
  constructor
  · intro hi
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · exact ⟨j, rfl⟩
    · exact absurd hi (hsp.2 j)
  · rintro ⟨j, rfl⟩
    exact hsp.1 j

theorem IsSplit.outside (hsp : IsSplit P e) (hP : IsPiece K M₁ s r₀ ν lam a P) (x : κ → Plane)
    (η : τ → Plane) : P.weight (glue e x η) = specWeight P e η ∧
      (∀ j, P.law (glue e x η) (e (.inl j)) = specLaw P e η j) ∧
        P.flag (glue e x η) = specFlag P e η := by
  have h := hP.outside (glue e x η) (glue e 0 η) fun i hi => by
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · exact absurd (hsp.1 j) hi
    · simp
  exact ⟨h.1, fun j => congrFun h.2.1 _, h.2.2⟩

/-- The density of a piece at given spectators. -/
theorem IsSplit.density_glue [Fintype ι] [Fintype κ] (hsp : IsSplit P e)
    (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ : ℝ) (x : κ → Plane) (η : τ → Plane) :
    P.density L ρ (glue e x η) = specWeight P e η * exclusionDensity L ρ (specLaw P e η) x := by
  classical
  obtain ⟨h1, h2, _⟩ := hsp.outside hP x η
  have hc : (∀ i ∈ P.free, ∀ i' ∈ P.free, i ≠ i' →
      ρ < torusNorm L (glue e x η i - glue e x η i')) ↔
        ∀ j j', j ≠ j' → ρ < torusNorm L (x j - x j') := by
    constructor
    · intro h j j' hj
      simpa using h _ (hsp.1 j) _ (hsp.1 j') fun he => hj (by simpa using he)
    · intro h i hi i' hi' hne
      obtain ⟨j, rfl⟩ := (hsp.mem_iff i).1 hi
      obtain ⟨j', rfl⟩ := (hsp.mem_iff i').1 hi'
      simpa using h j j' fun he => hne (by rw [he])
  have hp : ∏ i ∈ P.free, P.law (glue e x η) i (glue e x η i) =
      ∏ j, specLaw P e η j (x j) := by
    refine (Finset.prod_bij (fun j _ => e (.inl j)) (fun j _ => hsp.1 j) (fun j _ j' _ h => ?_)
      (fun i hi => ?_) fun j _ => ?_).symm
    · simpa using h
    · obtain ⟨j, hj⟩ := (hsp.mem_iff i).1 hi
      exact ⟨j, Finset.mem_univ _, hj⟩
    · rw [h2, glue_inl]
  unfold Piece.density exclusionDensity
  rw [h1, hp]
  by_cases h : ∀ j j', j ≠ j' → ρ < torusNorm L (x j - x j')
  · rw [ite_eq_left h, ite_eq_left (hc.2 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.1 h'), mul_zero]

/-! ### Measurability -/

theorem measurable_specWeight (hP : IsPiece K M₁ s r₀ ν lam a P) (e : κ ⊕ τ ≃ ι) :
    Measurable (specWeight P e) :=
  hP.measurable_weight.comp (measurable_glue e measurable_const measurable_id)

theorem measurable_specLaw (hP : IsPiece K M₁ s r₀ ν lam a P) (e : κ ⊕ τ ≃ ι) (j : κ) :
    Measurable fun q : (τ → Plane) × Plane => specLaw P e q.1 j q.2 :=
  (hP.measurable_law (e (.inl j))).comp
    ((measurable_glue e measurable_const measurable_fst).prodMk measurable_snd)

theorem measurableSet_exclusion [Finite κ] (L ρ : ℝ) :
    MeasurableSet {x : κ → Plane | ∀ j j', j ≠ j' → ρ < torusNorm L (x j - x j')} := by
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun j' =>
    MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt measurable_const ((Unfold.measurable_torusNorm L).comp (by fun_prop))

/-- The density of the free points, together with the spectators. -/
theorem measurable_exclusionDensity [Fintype κ] {γ : Type*} [MeasurableSpace γ] (L ρ : ℝ)
    {h : γ → κ → Plane → ℝ≥0∞} (hh : ∀ j, Measurable fun q : γ × Plane => h q.1 j q.2) :
    Measurable fun q : γ × (κ → Plane) => exclusionDensity L ρ (h q.1) q.2 := by
  unfold exclusionDensity
  refine Measurable.ite ((measurableSet_exclusion L ρ).preimage measurable_snd)
    (Finset.measurable_fun_prod _ fun j _ => ?_) measurable_const
  exact (hh j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_exclusionDensity_at [Fintype κ] (L ρ : ℝ) {h : κ → Plane → ℝ≥0∞}
    (hh : ∀ j, Measurable (h j)) : Measurable (exclusionDensity L ρ h) := by
  unfold exclusionDensity
  exact Measurable.ite (measurableSet_exclusion L ρ)
    (Finset.measurable_fun_prod _ fun j _ => (hh j).comp (measurable_pi_apply j)) measurable_const

theorem measurable_specLaw_at (hP : IsPiece K M₁ s r₀ ν lam a P) (e : κ ⊕ τ ≃ ι) (η : τ → Plane)
    (j : κ) : Measurable (specLaw P e η j) :=
  (hP.measurable_law (e (.inl j))).comp (f := fun x : Plane => (glue e 0 η, x))
    (measurable_const.prodMk measurable_id)

theorem measurable_density [Fintype ι] (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ : ℝ) :
    Measurable (P.density L ρ) := by
  unfold Piece.density
  refine Measurable.ite ?_ (hP.measurable_weight.mul (Finset.measurable_fun_prod _ fun i _ => ?_))
    measurable_const
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun i' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt measurable_const ((Unfold.measurable_torusNorm L).comp (by fun_prop))
  · exact (hP.measurable_law i).comp (measurable_id.prodMk (measurable_pi_apply i))

theorem measurable_flag_comp [NeZero N] (hP : IsPiece K M₁ s r₀ ν lam a P)
    (c : Finset (Vertex N) → ℝ≥0∞) : Measurable fun y => c (P.flag y) := by
  have h : (fun y => c (P.flag y)) =
      fun y => ∑ F, {y | P.flag y = F}.indicator (fun _ => c F) y := by
    classical
    funext y
    simp [indicator, Finset.sum_ite_eq]
  rw [h]
  exact Finset.measurable_fun_sum _ fun F _ => measurable_const.indicator (hP.measurable_flag F)

/-- A sum over the sets of flagged vertices as an integral over all points. -/
theorem sum_mass_mul [Fintype ι] [NeZero N] (hP : IsPiece K M₁ s r₀ ν lam a P) (L ρ : ℝ)
    (c : Finset (Vertex N) → ℝ≥0∞) :
    ∑ F, P.mass L ρ F * c F = ∫⁻ y, P.density L ρ y * c (P.flag y) := by
  classical
  have hD := measurable_density hP L ρ
  have h1 : ∀ F, P.mass L ρ F * c F =
      ∫⁻ y, {y | P.flag y = F}.indicator (fun y => P.density L ρ y * c F) y := by
    intro F
    rw [Piece.mass, ← lintegral_mul_const _ hD, lintegral_indicator (hP.measurable_flag F)]
  simp_rw [h1]
  rw [← lintegral_finsetSum _ fun F _ => (hD.mul_const _).indicator (hP.measurable_flag F)]
  refine lintegral_congr fun y => ?_
  simp [indicator, Finset.sum_ite_eq]

end Split

end BoseGas2D.Gas.PieceBounds
