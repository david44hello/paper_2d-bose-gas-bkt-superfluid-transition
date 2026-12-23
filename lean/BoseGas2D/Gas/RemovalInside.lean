-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
public import BoseGas2D.Gas.RemovalHalf

/-!
# Removal of particles in a crowded region

In a symmetric state every particle has the same share of the energy. So the last `r` of `j + r` particles
have at least the fraction `r/(j + r)` of the kinetic energy and of the interaction, and half of their
kinetic energy is left over.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold Colouring

section Share

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The interaction of two particles. -/
@[expose] noncomputable def pairW (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (a b : ι) (X : ι → Plane) : ℝ :=
  if a = b then 0 else (min (v (torusNorm L (X a - X b))) m).toReal

theorem energy_eq (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι → Plane) :
    energy v L m X = 2⁻¹ * ∑ a, ∑ b, pairW v L m a b X := rfl

omit [Fintype ι] in
theorem pairW_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (a b : ι) (X : ι → Plane) :
    0 ≤ pairW v L m a b X := by
  unfold pairW
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

omit [Fintype ι] in
theorem pairW_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (a b : ι) (X : ι → Plane) :
    pairW v L m a b X ≤ m := by
  unfold pairW
  split_ifs
  · exact Nat.cast_nonneg m
  · refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
    simp

omit [Fintype ι] in
theorem measurable_pairW {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) (a b : ι) :
    Measurable (pairW v L m a b) := by
  unfold pairW
  split_ifs
  · exact measurable_const
  · exact ((hv.comp (by fun_prop)).min measurable_const).ennreal_toReal

/-- The share of one particle of half of the energy. -/
@[expose] noncomputable def share (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (f : (ι → Plane) → ℝ) (a : ι)
    (X : ι → Plane) : ℝ :=
  2⁻¹ * ∑ k, pd a k f X * pd a k f X + 4⁻¹ * (∑ b, pairW v L m a b X) * (f X * f X)

theorem sum_share (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (f : (ι → Plane) → ℝ) (X : ι → Plane) :
    ∑ a, share v L m f a X = 2⁻¹ * (gdot f f X + energy v L m X * (f X * f X)) := by
  unfold share
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, energy_eq]
  unfold gdot
  ring

theorem share_perm (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ (σ : Equiv.Perm ι) X, f (X ∘ σ) = f X) (σ : Equiv.Perm ι) (a : ι) (X : ι → Plane) :
    share v L m f (σ a) X = share v L m f a (X ∘ σ) := by
  have h1 : ∀ k, pd (σ a) k f X = pd a k f (X ∘ σ) := fun k => by
    have h := pd_comp hf (σ : ι → ι) (σ a) k X
    simp only [hs] at h
    have h2 : (Pi.single (σ a) (EuclideanSpace.single k 1) : ι → Plane) ∘ σ =
        Pi.single a (EuclideanSpace.single k 1) := by
      funext b; simp [Pi.single_apply]
    rw [h2] at h
    exact h
  have h2 : ∑ b, pairW v L m (σ a) b X = ∑ b, pairW v L m a b (X ∘ σ) := by
    rw [← Equiv.sum_comp σ fun b => pairW v L m (σ a) b X]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pairW, Function.comp_apply, σ.injective.eq_iff]
  unfold share
  simp only [h1, h2, hs]

theorem integrableOn_share {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (hL : 0 < L) (m : ℕ)
    {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (a : ι) :
    IntegrableOn (share v L m f a) (cells ι L) := by
  unfold share
  refine (integrableOn_cells hL ?_).add (integrableOn_cells_mul hL
    ((Finset.measurable_fun_sum _ fun b _ => measurable_pairW hv L m a b).const_mul 4⁻¹)
    ⟨4⁻¹ * ∑ _b : ι, (m : ℝ), fun X => ?_⟩ (hf.continuous.mul hf.continuous))
  · exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
      (continuous_pd a k hf).mul (continuous_pd a k hf))
  · rw [abs_of_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun b _ =>
      pairW_nonneg v L m a b X))]
    gcongr
    exact pairW_le v L m a _ X

/-- In a symmetric state all particles have the same share. -/
theorem integral_share_eq (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {f : (ι → Plane) → ℝ}
    (hf : ContDiff ℝ 1 f) (hs : ∀ (σ : Equiv.Perm ι) X, f (X ∘ σ) = f X) (a b : ι) :
    ∫ X in cells ι L, share v L m f a X = ∫ X in cells ι L, share v L m f b X := by
  rw [← integral_cells_equiv L (Equiv.swap b a) (share v L m f b)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have h := share_perm v L m hf hs (Equiv.swap b a) b X
  rw [Equiv.swap_apply_left] at h
  exact h

/-- **The share of the second group.** -/
theorem integral_share_inr {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (hL : 0 < L) (m : ℕ)
    {f : (ι ⊕ κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : ∀ (σ : Equiv.Perm (ι ⊕ κ)) X, f (X ∘ σ) = f X) :
    (Fintype.card (ι ⊕ κ) : ℝ) * ∫ X in cells (ι ⊕ κ) L, ∑ a : κ, share v L m f (Sum.inr a) X =
      Fintype.card κ * (2⁻¹ * en L (energy v L m) f f) := by
  have h1 : 2⁻¹ * en L (energy v L m) f f =
      ∑ a, ∫ X in cells (ι ⊕ κ) L, share v L m f a X := by
    rw [← integral_finsetSum _ fun a _ => integrableOn_share hv hL m hf a]
    simp only [sum_share]
    rw [integral_const_mul]
    rfl
  rw [h1, integral_finsetSum _ fun a _ => integrableOn_share hv hL m hf _]
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨a₀⟩⟩
  · simp
  · rw [Finset.sum_congr rfl fun a _ => integral_share_eq v L m hf hs (Sum.inr a) (Sum.inr a₀),
      Finset.sum_congr rfl fun a _ => integral_share_eq v L m hf hs a (Sum.inr a₀),
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul]
    ring

/-- The pairs that meet the second group. -/
theorem energy_inl_add_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (X : ι ⊕ κ → Plane) :
    energy v L m (X ∘ Sum.inl) + 4⁻¹ * ∑ a : κ, ∑ b, pairW v L m (Sum.inr a) b X ≤
      energy v L m X := by
  rw [energy_eq, energy_eq, Fintype.sum_sum_type]
  have h1 : ∑ a, ∑ b, pairW v L m a b (X ∘ Sum.inl) ≤ ∑ a : ι, ∑ b, pairW v L m (Sum.inl a) b X := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Fintype.sum_sum_type]
    refine le_add_of_le_of_nonneg (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      (Finset.sum_nonneg fun b _ => pairW_nonneg v L m _ _ X)
    simp only [pairW, Function.comp_apply, Sum.inl.injEq]
  have h2 : 0 ≤ ∑ a : κ, ∑ b, pairW v L m (Sum.inr a) b X :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => pairW_nonneg v L m _ _ X
  linarith

/-- **The energy without the second group.** -/
theorem en_remove_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (hL : 0 < L) (m : ℕ)
    {f : (ι ⊕ κ → Plane) → ℝ} (hf : ContDiff ℝ 1 f)
    {W : (ι ⊕ κ → Plane) → ℝ}
    {W₁ : (ι → Plane) → ℝ} (hW : Measurable W) (hWB : ∃ B, ∀ X, |W X| ≤ B) (hW₁ : Measurable W₁)
    (hW₁B : ∃ B, ∀ X, |W₁ X| ≤ B) {w : ℝ} (hWW : ∀ X, W X ≤ W₁ (X ∘ Sum.inl) + w)
    {E B : ℝ} (hE : ∀ X : ι ⊕ κ → Plane, |energy v L m X| ≤ E)
    (hB : ∀ X : ι → Plane, |energy v L m X| ≤ B) :
    en L (fun X => energy v L m (X ∘ Sum.inl) - W₁ (X ∘ Sum.inl)) f f - 2⁻¹ * kinR L f f +
        (∫ X in cells (ι ⊕ κ) L, ∑ a : κ, share v L m f (Sum.inr a) X) - w * ip L f f ≤
      en L (fun X => energy v L m X - W X) f f := by
  have hsub : ∀ {γ : Type _} {U V : γ → ℝ}, (∃ B, ∀ X, |U X| ≤ B) → (∃ B, ∀ X, |V X| ≤ B) →
      ∃ B, ∀ X, |U X - V X| ≤ B := by
    rintro γ U V ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
    exact ⟨B₁ + B₂, fun X => (abs_sub _ _).trans (add_le_add (h₁ X) (h₂ X))⟩
  have hrm : Measurable fun X : ι ⊕ κ → Plane => X ∘ Sum.inl :=
    (resL (Sum.inl : ι → ι ⊕ κ)).continuous.measurable
  have i1 := integrableOn_en hL (U := fun X : ι ⊕ κ → Plane =>
      energy v L m (X ∘ Sum.inl) - W₁ (X ∘ Sum.inl))
    (((measurable_energy hv L m).comp hrm).sub (hW₁.comp hrm))
    (hsub ⟨B, fun X => hB _⟩ (hW₁B.imp fun B hB X => hB _)) hf hf
  have i2 : IntegrableOn (fun X => 2⁻¹ * gdotR f f X) (cells (ι ⊕ κ) L) :=
    integrableOn_cells hL (continuous_const.mul (continuous_gdotR hf hf))
  have i3 : IntegrableOn (fun X => ∑ a : κ, share v L m f (Sum.inr a) X) (cells (ι ⊕ κ) L) :=
    integrable_finsetSum _ fun a _ => integrableOn_share hv hL m hf _
  have i4 : IntegrableOn (fun X => w * (f X * f X)) (cells (ι ⊕ κ) L) :=
    integrableOn_cells hL (continuous_const.mul (hf.continuous.mul hf.continuous))
  have i5 := integrableOn_en hL (U := fun X : ι ⊕ κ → Plane => energy v L m X - W X)
    ((measurable_energy hv L m).sub hW) (hsub ⟨E, hE⟩ hWB) hf hf
  have i12 : IntegrableOn (fun X => gdot f f X +
      (energy v L m (X ∘ Sum.inl) - W₁ (X ∘ Sum.inl)) * (f X * f X) - 2⁻¹ * gdotR f f X)
      (cells (ι ⊕ κ) L) := i1.sub i2
  have i123 : IntegrableOn (fun X => gdot f f X +
      (energy v L m (X ∘ Sum.inl) - W₁ (X ∘ Sum.inl)) * (f X * f X) - 2⁻¹ * gdotR f f X +
      ∑ a : κ, share v L m f (Sum.inr a) X) (cells (ι ⊕ κ) L) := i12.add i3
  unfold en kinR ip
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2, ← integral_add i12 i3,
    ← integral_sub i123 i4]
  refine integral_mono (i123.sub i4) i5 fun X => ?_
  have h1 : ∑ a : κ, share v L m f (Sum.inr a) X = 2⁻¹ * gdotR f f X +
      4⁻¹ * (∑ a : κ, ∑ b, pairW v L m (Sum.inr a) b X) * (f X * f X) := by
    unfold share gdotR
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_right (energy_inl_add_le v L m X) (mul_self_nonneg (f X))
  have h3 := mul_le_mul_of_nonneg_right (hWW X) (mul_self_nonneg (f X))
  simp only [h1]
  linarith

end Share

/-! ### Removal in a region -/

/-- In a small number of boxes most of the particles are in crowded boxes. -/
theorem crowded_norm_ge {L : ℝ} (hL : 0 < L) {k s n : ℕ} (hs : 0 < s) {D : Set Plane}
    {N : Finset (Fin 2 → ZMod k)} (hD : ∀ x ∈ D, boxOf L k x ∈ N) {f : (Fin n → Plane) → ℝ}
    (hf : IsTrial L (fun _ => D) f) :
    (n - N.card * s ^ 2 : ℝ) * ∫ X in cells (Fin n) L, f X ^ 2 ≤
      ∫ X in cells (Fin n) L, crowded L (k * s) X * f X ^ 2 := by
  have hn := isNice_of_isTrial hf
  rw [← integral_const_mul]
  refine integral_mono ((hn.sq.integrableOn hL).const_mul _) (hn.sq.integrableOn_mul hL
    (measurable_crowded L (k * s) n) fun X => crowded_le L (k * s) _) fun X => ?_
  simp only
  by_cases hX : ∀ i, X i ∈ D
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h4 := le_crowded L hs N X fun i => hD _ (hX i)
    have h5 : (n : ℝ) ≤ crowded L (k * s) X + N.card * s ^ 2 := by exact_mod_cast h4
    linarith
  · push Not at hX
    obtain ⟨i, hi⟩ := hX
    rw [isTrial_eq_zero (i := i) hf hi]
    simp

theorem pterm_shift {t N Q E c : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) (h : Q + c * N ≤ E) :
    pterm t N E ≤ Real.exp (-(t * c)) * pterm t N Q := by
  refine (pterm_anti ht hN h).trans (le_of_eq ?_)
  unfold pterm
  rcases eq_or_ne N 0 with h0 | h0
  · simp [h0]
  · rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- New names for the particles of a trial function. -/
theorem isTrial_relabel {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ℝ} {D : Set Plane}
    {f : (κ → Plane) → ℝ} (hf : IsTrial L (fun _ => D) f) (σ : κ ≃ ι) :
    IsTrial L (fun _ : ι => D) fun X => f (X ∘ σ) := by
  obtain ⟨r, g, h1, h2, h3, rfl⟩ := hf
  refine ⟨r, fun l i => g l (σ.symm i), fun l i => h1 l _, fun l i => h2 l _, fun l i => h3 l _, ?_⟩
  funext X
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← σ.prod_comp]
  simp

theorem isBessel_relabel {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α] {L : ℝ}
    {ξ : α → (κ → Plane) → ℝ} (h : IsBessel L ξ) (σ : κ ≃ ι) :
    IsBessel L fun a (X : ι → Plane) => ξ a (X ∘ σ) := fun c =>
  (integral_cells_equiv L σ fun Y => (∑ a, c a * ξ a Y) ^ 2).le.trans (h c)

theorem boxCount_relabel_le (L : ℝ) (k : ℕ) (N : Finset (Fin 2 → ZMod k)) {j r : ℕ}
    (X : Fin j ⊕ Fin r → Plane) :
    (boxCount L k N (X ∘ (finSumFinEquiv : Fin j ⊕ Fin r ≃ Fin (j + r)).symm) : ℝ) ≤
      boxCount L k N (X ∘ Sum.inl) + r := by
  have h : ∀ {n : ℕ} (Y : Fin n → Plane),
      (boxCount L k N Y : ℝ) = ∑ i, if boxOf L k (Y i) ∈ N then (1 : ℝ) else 0 := fun Y => by
    unfold boxCount
    rw [Finset.sum_boole]
  rw [h, h, ← (finSumFinEquiv : Fin j ⊕ Fin r ≃ Fin (j + r)).sum_comp, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  split_ifs <;> norm_num

/-- **Removal inside.** In a region that is small for `j + r` particles, `r` particles can be taken away.
Each of them had an energy of the order `c'`, and they leave an ideal gas behind. -/
theorem remove_inside {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L t c' q : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hc' : 0 ≤ c') (hq : 0 ≤ q) {k s k' m j r : ℕ} (hs : 0 < s)
    (hloc : ∀ f : (Fin (j + r) → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin (j + r)) L, c' * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin (j + r)) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {D : Set Plane} {N₀ : Finset (Fin 2 → ZMod k)} (hD : ∀ x ∈ D, boxOf L k x ∈ N₀)
    (hN : 2 * (N₀.card * s ^ 2 : ℝ) ≤ j + r) (N : Finset (Fin 2 → ZMod k')) :
    boseRegion L (j + r) D (fun X => energy v L m X - q * boxCount L k' N X) t ≤
      ENNReal.ofReal (Real.exp (-(t * ((c' / 2 - q) * r)))) *
        (boseRegion L j D (fun X => energy v L m X - q * boxCount L k' N X) t *
          boseRegion L r D 0 (t / 2)) := by
  have hPE := isPotential_energy hv L m
  have hPN := fun n => isPotential_const_mul (isPotential_boxCount hL k' N n) q
  refine boseRegion_le fun R ξ h1 h2 => ?_
  set σ : Fin j ⊕ Fin r ≃ Fin (j + r) := finSumFinEquiv
  let ξ' : Fin R → (Fin j ⊕ Fin r → Plane) → ℝ := fun a X => ξ a (X ∘ σ.symm)
  have hT : ∀ a, IsTrial L (fun _ => D) (ξ' a) := fun a => isTrial_relabel (h1 a).1 σ.symm
  have hmem : ∀ a, ξ' a ∈ trialSpan L (Sum.elim (fun _ : Fin j => D) fun _ : Fin r => D) := fun a => by
    have : (Sum.elim (fun _ : Fin j => D) fun _ : Fin r => D) = fun _ => D := by
      funext i; rcases i with i | i <;> rfl
    rw [this]
    exact isTrial_mem (hT a)
  have hsm : ∀ a, ContDiff ℝ 1 (ξ' a) := fun a => (isNice_of_isTrial (hT a)).contDiff
  have hsym : ∀ a (π : Equiv.Perm (Fin j ⊕ Fin r)) X, ξ' a (X ∘ π) = ξ' a X := fun a π X => by
    have h3 := (h1 a).2 (σ.symm.trans (π.trans σ)) (Subgroup.mem_top _) (X ∘ σ.symm)
    refine Eq.trans (congrArg (ξ a) ?_) h3
    funext i
    simp
  have hmain := sum_pterm_half_le hL (⊤ : Subgroup (Equiv.Perm (Fin j)))
    (⊤ : Subgroup (Equiv.Perm (Fin r))) (D₁ := fun _ => D) (D₂ := fun _ => D) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (isPotential_sub (hPE j) (hPN j)).measurable
    (isPotential_sub (hPE j) (hPN j)).bounded (t := t) ξ' hmem (isBessel_relabel h2 σ.symm)
    fun a π₁ _ π₂ _ X => hsym a _ X
  have hterm : ∀ a, peierlsTerm L (fun X => energy v L m X - q * boxCount L k' N X) t (ξ a) ≤
      Real.exp (-(t * ((c' / 2 - q) * r))) * pterm t (ip L (ξ' a) (ξ' a))
        (en L (fun X => energy v L m (X ∘ Sum.inl) - q * boxCount L k' N (X ∘ Sum.inl)) (ξ' a) (ξ' a) -
          2⁻¹ * kinR L (ξ' a) (ξ' a)) := by
    intro a
    have hn := isNice_of_isTrial (h1 a).1
    have e1 : ip L (ξ' a) (ξ' a) = ip L (ξ a) (ξ a) := ip_equiv L σ.symm (ξ a) (ξ a)
    have e2 : ∀ U : (Fin (j + r) → Plane) → ℝ,
        en L (fun X => U (X ∘ σ.symm)) (ξ' a) (ξ' a) = en L U (ξ a) (ξ a) := fun U =>
      en_equiv L σ.symm U hn.contDiff hn.contDiff
    have hN0 : 0 ≤ ip L (ξ' a) (ξ' a) := ip_self_nonneg L _
    rw [peierlsTerm_eq, ← e1, ← e2]
    refine pterm_shift ht.le hN0 ?_
    -- the share of the last particles
    obtain ⟨B₁, hB₁⟩ := (hPE j).bounded
    obtain ⟨B₂, hB₂⟩ := (hPE (j + r)).bounded
    have hrm : Measurable fun X : Fin j ⊕ Fin r → Plane => X ∘ σ.symm :=
      (resL (σ.symm : Fin (j + r) → Fin j ⊕ Fin r)).continuous.measurable
    have hee : ∀ X : Fin j ⊕ Fin r → Plane, energy v L m (X ∘ σ.symm) = energy v L m X := fun X =>
      energy_comp_equiv v L m σ.symm X
    have h3 := en_remove_le hv hL m (hsm a)
      (W := fun X => q * boxCount L k' N (X ∘ σ.symm)) (W₁ := fun X => q * boxCount L k' N X)
      ((hPN (j + r)).measurable.comp hrm) ((hPN (j + r)).bounded.imp fun B hB X => hB _)
      (hPN j).measurable (hPN j).bounded (w := q * r)
      (fun X => by
        have := mul_le_mul_of_nonneg_left (boxCount_relabel_le L k' N X) hq
        linarith) (E := B₂) (fun X => by rw [← hee]; exact hB₂ _) hB₁
    simp only [← hee] at h3 ⊢
    have h4 := integral_share_inr hv hL m (hsm a) (hsym a)
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at h4
    have e3 : en L (energy v L m) (ξ' a) (ξ' a) = en L (energy v L m) (ξ a) (ξ a) := by
      rw [← e2]
      simp only [hee]
    rw [e3] at h4
    -- the local energy
    have h5 : c' * ((j + r) / 2) * ip L (ξ' a) (ξ' a) ≤ 2⁻¹ * en L (energy v L m) (ξ a) (ξ a) := by
      have h6 := hloc _ hn.contDiff hn.periodic
      have h7 := crowded_norm_ge hL hs hD (h1 a).1
      have h8 : ∫ X in cells (Fin (j + r)) L, (gradSq (ξ a) X / 2 + energy v L m X / 2 * ξ a X ^ 2) =
          2⁻¹ * en L (energy v L m) (ξ a) (ξ a) := by
        rw [en_self, formEnergy, ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun X => by simp only; ring)
      have h9 : ∫ X in cells (Fin (j + r)) L, c' * crowded L (k * s) X * ξ a X ^ 2 =
          c' * ∫ X in cells (Fin (j + r)) L, crowded L (k * s) X * ξ a X ^ 2 := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun X => by simp only; ring)
      rw [h8, h9] at h6
      refine le_trans ?_ h6
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h7) hc'
      rw [e1, ip_self]
      refine mul_le_mul_of_nonneg_right ?_ (normSq_nonneg L _)
      push_cast
      linarith
    set S := ∫ X in cells (Fin j ⊕ Fin r) L, ∑ a_1 : Fin r, share v L m (ξ' a) (Sum.inr a_1) X
    have h10 : c' / 2 * r * ip L (ξ' a) (ξ' a) ≤ S := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr
        have : S = 0 := by simp [S]
        rw [this]
        simp
      · have hjr : (0 : ℝ) < j + r := by positivity
        have h11 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) r)
        rw [← h4] at h11
        refine le_of_mul_le_mul_left ?_ hjr
        linarith
    linarith
  calc ENNReal.ofReal (∑ a, peierlsTerm L (fun X => energy v L m X - q * boxCount L k' N X) t (ξ a))
      ≤ ENNReal.ofReal (Real.exp (-(t * ((c' / 2 - q) * r))) * ∑ a, pterm t (ip L (ξ' a) (ξ' a))
        (en L (fun X => energy v L m (X ∘ Sum.inl) - q * boxCount L k' N (X ∘ Sum.inl)) (ξ' a) (ξ' a) -
          2⁻¹ * kinR L (ξ' a) (ξ' a))) := by
        rw [Finset.mul_sum]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ => hterm a)
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul' le_rfl hmain

end BoseGas2D.Gas.Removal
