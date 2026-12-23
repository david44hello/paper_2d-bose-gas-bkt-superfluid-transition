-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageSymm

/-!
# Shortage: insertion of many particles at once

A symmetric Lipschitz state of `κ` particles in one region is multiplied with the trial functions of the
other particles in a disjoint region. The products are symmetrized.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

open TrialBasic (tensor block block_nonempty symm symmFactor IsGood isGood_tensor restr restr_single
  restr_single_of_ne normSq_tensor isNice_of_isTrial isTrial_eq_zero normSq_nonneg)

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] {L : ℝ}

/-! ### Products of Lipschitz functions of two groups -/

omit [Fintype ι] [Fintype κ] in
theorem lipschitz_restr [Fintype ι] [Fintype κ] (j : κ → ι) :
    LipschitzWith 1 fun X : ι → Plane => fun a => X (j a) :=
  LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_le_iff dist_nonneg).2 fun a => dist_le_pi_dist X Y (j a)

theorem tensor_tame (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ} (hf : IsTame f)
    (hg : IsTame g) : IsTame (tensor e f g) :=
  (hf.comp ⟨1, lipschitz_restr fun a => e (.inl a)⟩).mul
    (hg.comp ⟨1, lipschitz_restr fun b => e (.inr b)⟩)

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem tensor_periodic (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ}
    (hf : IsPeriodic L f) (hg : IsPeriodic L g) : IsPeriodic L (tensor e f g) := fun X u =>
  congrArg₂ (· * ·) (hf (fun a => X (e (.inl a))) fun a => u (e (.inl a)))
    (hg (fun b => X (e (.inr b))) fun b => u (e (.inr b)))

/-- Almost every configuration of the first group. -/
theorem ae_left (e : κ ⊕ μ ≃ ι) {P : (κ → Plane) → Prop} (hP : ∀ᵐ X, P X) :
    ∀ᵐ X : ι → Plane, P fun a => X (e (.inl a)) := by
  have h1 := (volume_measurePreserving_sumPiEquivProdPi (fun _ : κ ⊕ μ => Plane)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : ι => Plane) e).symm
  have h2 : ∀ᵐ p : (κ → Plane) × (μ → Plane), P p.1 :=
    Measure.quasiMeasurePreserving_fst.ae hP
  exact h1.quasiMeasurePreserving.ae h2

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

theorem gradSq_tensor (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ} {g : (μ → Plane) → ℝ} {X : ι → Plane}
    (hf : DifferentiableAt ℝ f fun a => X (e (.inl a))) (hg : Differentiable ℝ g) :
    gradSq (tensor e f g) X =
      gradSq f (fun a => X (e (.inl a))) * g (fun b => X (e (.inr b))) ^ 2 +
        f (fun a => X (e (.inl a))) ^ 2 * gradSq g (fun b => X (e (.inr b))) := by
  have h1 : HasFDerivAt (fun X : ι → Plane => f fun a => X (e (.inl a)))
      ((fderiv ℝ f fun a => X (e (.inl a))).comp (restr fun a => e (.inl a))) X :=
    HasFDerivAt.comp X (g := f) (f := restr fun a : κ => e (.inl a)) hf.hasFDerivAt
      (restr fun a : κ => e (.inl a)).hasFDerivAt
  have h := (h1.mul (TrialBasic.hasFDerivAt_restr hg (fun b => e (.inr b)) X)).fderiv
  have h' : fderiv ℝ (tensor e f g) X = _ := h
  unfold gradSq
  rw [h', ← e.sum_comp, Fintype.sum_sum_type, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := restr_single (j := fun a : κ => e (.inl a))
      (e.injective.comp Sum.inl_injective) a (EuclideanSpace.single k 1)
    have h2 := restr_single_of_ne (j := fun b : μ => e (.inr b)) (i := e (.inl a))
      (fun b hb => Sum.inr_ne_inl (e.injective hb)) (EuclideanSpace.single k 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, h1, h2, map_zero, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := restr_single (j := fun b : μ => e (.inr b))
      (e.injective.comp Sum.inr_injective) b (EuclideanSpace.single k 1)
    have h2 := restr_single_of_ne (j := fun a : κ => e (.inl a)) (i := e (.inr b))
      (fun a ha => Sum.inl_ne_inr (e.injective ha)) (EuclideanSpace.single k 1)
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, h1, h2, map_zero, smul_eq_mul]
    ring

/-- The energy of a product, when the potential energy of the first group vanishes. -/
theorem formEnergy_tensor_le (hL : 0 < L) (e : κ ⊕ μ ≃ ι) {f : (κ → Plane) → ℝ}
    {g : (μ → Plane) → ℝ} (hf : IsTame f) (hg : IsTame g) (hgd : Differentiable ℝ g)
    {U : (ι → Plane) → ℝ} {U₂ : (μ → Plane) → ℝ} (hU : IsBdd U) (hU₂ : IsBdd U₂)
    (h : ∀ X : ι → Plane, f (fun a => X (e (.inl a))) ≠ 0 → g (fun b => X (e (.inr b))) ≠ 0 →
      U X ≤ U₂ fun b => X (e (.inr b))) :
    formEnergy L U (tensor e f g) ≤ (∫ X in cells κ L, gradSq f X) * (∫ X in cells μ L, g X ^ 2) +
      (∫ X in cells κ L, f X ^ 2) * formEnergy L U₂ g := by
  have hT := tensor_tame e hf hg
  have b1 : IsBdd fun X : ι → Plane =>
      gradSq f (fun a => X (e (.inl a))) * g (fun b => X (e (.inr b))) ^ 2 :=
    (hf.isBdd_gradSq.comp (by fun_prop)).mul (hg.isBdd.comp (by fun_prop)).sq
  have b2' : IsBdd fun X₂ : μ → Plane => gradSq g X₂ + U₂ X₂ * g X₂ ^ 2 :=
    hg.isBdd_gradSq.add (hU₂.mul hg.isBdd.sq)
  have b2 : IsBdd fun X : ι → Plane => f (fun a => X (e (.inl a))) ^ 2 *
      (gradSq g (fun b => X (e (.inr b))) +
        U₂ (fun b => X (e (.inr b))) * g (fun b => X (e (.inr b))) ^ 2) :=
    (hf.isBdd.comp (by fun_prop)).sq.mul
      (b2'.comp (h := fun X : ι → Plane => fun b => X (e (.inr b)))
      (by fun_prop))
  unfold formEnergy
  rw [← TrialBasic.setIntegral_mul_split e (gradSq f) fun X => g X ^ 2,
    ← TrialBasic.setIntegral_mul_split e (fun X => f X ^ 2) fun X => gradSq g X + U₂ X * g X ^ 2,
    ← integral_add (b1.integrableOn_cells hL) (b2.integrableOn_cells hL)]
  obtain ⟨C, hC⟩ := hf.1
  refine integral_mono_ae ((hT.isBdd_gradSq.add (hU.mul hT.isBdd.sq)).integrableOn_cells hL)
    ((b1.add b2).integrableOn_cells hL) (ae_restrict_of_ae ?_)
  filter_upwards [ae_left e hC.ae_differentiableAt] with X hX
  rw [gradSq_tensor e hX hgd]
  have h1 : U X * tensor e f g X ^ 2 ≤
      U₂ (fun b => X (e (.inr b))) * tensor e f g X ^ 2 := by
    by_cases h0 : tensor e f g X = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (h X (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0))
        (sq_nonneg _)
  refine (add_le_add_right h1 _).trans (le_of_eq ?_)
  simp only [tensor]
  ring

/-! ### Peierls sums of Lipschitz functions -/

theorem isBdd_of_isPotential {n : ℕ} {U : (Fin n → Plane) → ℝ} (hU : IsPotential L U) : IsBdd U :=
  ⟨hU.measurable, hU.bounded⟩

theorem sum_peierlsTerm_tame_le (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) {α : Type*} [Fintype α]
    {ξ : α → (Fin n → Plane) → ℝ} (hξ : ∀ a, IsTame (ξ a)) (hp : ∀ a, IsPeriodic L (ξ a))
    (hG : ∀ a, IsInvariant (⊤ : Subgroup (Equiv.Perm (Fin n))) (ξ a)) (hb : IsBessel L ξ) :
    ∑ a, peierlsTerm L U t (ξ a) ≤ boseTrace L n U t := by
  classical
  obtain ⟨B, hB⟩ := hU.bounded
  have h := sum_exp_energy_le_symTrace hL (⊤ : Subgroup (Equiv.Perm (Fin n))) hU.measurable hB
    hU.periodic (fun π _ X => hU.symm π X) ht ξ (fun a => (hξ a).1) hp hG (b := 1) zero_le_one
    (fun c => (hb c).trans_eq (one_mul _).symm)
  rw [one_mul] at h
  unfold boseTrace peierlsTerm
  convert h

/-- **Insertion of many particles at once.** -/
theorem boseRegion_le_insert (hL : 0 < L) {i l n : ℕ} (e : Fin i ⊕ Fin l ≃ Fin n)
    {U : (Fin n → Plane) → ℝ} {U₂ : (Fin l → Plane) → ℝ} (hU : IsPotential L U)
    (hU₂ : IsPotential L U₂) {t : ℝ} (ht : 0 < t) {D₁ D₂ : Set Plane} (hD : Disjoint D₁ D₂)
    {Ψ : (Fin i → Plane) → ℝ} (hΨ : IsTame Ψ) (hΨp : IsPeriodic L Ψ)
    (hΨs : ∀ (π : Equiv.Perm (Fin i)) X, Ψ (X ∘ π) = Ψ X)
    (hΨ1 : ∫ X in cells (Fin i) L, Ψ X ^ 2 = 1) {E : ℝ}
    (hΨE : ∫ X in cells (Fin i) L, gradSq Ψ X ≤ E) (hΨD : ∀ X, Ψ X ≠ 0 → ∀ a, X a ∈ D₁)
    (hsum : ∀ X : Fin n → Plane, Ψ (fun a => X (e (.inl a))) ≠ 0 → (∀ b, X (e (.inr b)) ∈ D₂) →
      U X ≤ U₂ fun b => X (e (.inr b))) :
    boseRegion L l D₂ U₂ t ≤ ENNReal.ofReal (Real.exp (t * E) * boseTrace L n U t) := by
  refine TrialBasic.regionTrace_le fun r η hη hb => ENNReal.ofReal_le_ofReal ?_
  have hn := fun b => isNice_of_isTrial (hη b).1
  have hηt : ∀ b, IsTame (η b) := fun b => ⟨(hn b).lipschitz hL, (hn b).bound hL⟩
  have hTt := fun b => tensor_tame e hΨ (hηt b)
  have hUb := isBdd_of_isPotential hU
  have hgood : ∀ b, IsGood e D₁ (tensor e Ψ (η b)) := fun b => by
    refine isGood_tensor e hD hΨs (fun σ => (hη b).2 σ (Subgroup.mem_top σ)) hΨD fun X hX j => ?_
    by_contra hj
    exact hX (isTrial_eq_zero (hη b).1 hj)
  set ζ : Fin r → (Fin n → Plane) → ℝ := fun b X =>
    symmFactor (block e) * symm (tensor e Ψ (η b)) X with hζ
  have hζn : ∀ b, ∫ X in cells (Fin n) L, ζ b X ^ 2 = ∫ X in cells (Fin l) L, η b X ^ 2 := fun b => by
    rw [hζ, normSq_symmFactor hL (block_nonempty e) (hgood b).isBlock (hTt b).isBdd,
      normSq_tensor, hΨ1, one_mul]
  have hbessel : IsBessel L ζ := by
    intro c
    have h1 : ∀ X, ∑ b, c b * ζ b X =
        symmFactor (block e) * symm (tensor e Ψ fun Y => ∑ b, c b * η b Y) X := fun X => by
      simp only [hζ, TrialBasic.symm, tensor, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun b _ => by ring
    have h2 : (tensor e Ψ fun Y => ∑ b, c b * η b Y) = fun X => ∑ b, c b * tensor e Ψ (η b) X := by
      funext X
      simp only [tensor, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h3 : IsGood e D₁ (tensor e Ψ fun Y => ∑ b, c b * η b Y) := h2 ▸ IsGood.sum hgood c
    have h4 : IsTame fun Y => ∑ b, c b * η b Y :=
      isTame_sum _ fun b _ => (isTame_const _).mul (hηt b)
    simp_rw [h1]
    rw [normSq_symmFactor hL (block_nonempty e) h3.isBlock (tensor_tame e hΨ h4).isBdd,
      normSq_tensor, hΨ1, one_mul]
    exact hb c
  have hterm : ∀ b, peierlsTerm L U₂ t (η b) ≤ Real.exp (t * E) * peierlsTerm L U t (ζ b) := by
    intro b
    have h1 : formEnergy L U (ζ b) ≤ E * (∫ X in cells (Fin l) L, η b X ^ 2) +
        formEnergy L U₂ (η b) := by
      refine (formEnergy_symmFactor hL (block_nonempty e) (hgood b).isBlock (hTt b) hUb
        hU.symm).trans_le ((formEnergy_tensor_le hL e hΨ (hηt b) (hn b).differentiable hUb
          (isBdd_of_isPotential hU₂) fun X h1 h2 => hsum X h1 fun j => ?_).trans ?_)
      · by_contra hj
        exact h2 (isTrial_eq_zero (hη b).1 hj)
      · rw [hΨ1, one_mul]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hΨE (normSq_nonneg L _)) _
    unfold peierlsTerm
    rw [hζn b]
    have h0 := normSq_nonneg L (η b)
    set N := ∫ X in cells (Fin l) L, η b X ^ 2
    rcases h0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h0.le
      have h2 : formEnergy L U (ζ b) / N ≤ E + formEnergy L U₂ (η b) / N := by
        rw [div_le_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']
        exact h1
      nlinarith
  calc _ ≤ ∑ b, Real.exp (t * E) * peierlsTerm L U t (ζ b) := Finset.sum_le_sum fun b _ => hterm b
    _ = Real.exp (t * E) * ∑ b, peierlsTerm L U t (ζ b) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine sum_peierlsTerm_tame_le hL hU ht (fun b => (isTame_const _).mul (symm_tame (hTt b)))
        (fun b X u => ?_) (fun b π hπ X => ?_) hbessel
      · exact congrArg (symmFactor (block e) * ·)
          (symm_periodic (tensor_periodic e hΨp (hn b).periodic) X u)
      · exact congrArg (symmFactor (block e) * ·)
          (TrialBasic.isInvariant_symm (tensor e Ψ (η b)) ⊤ π hπ X)

end BoseGas2D.Gas.Shortage
