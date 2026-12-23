-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.FieldBoundTools
public import BoseGas2D.Gas.FieldBoundBoxes

/-!
# Potentials of the field bound

The interaction and the counts of particles are admitted potentials, the interaction of two groups of
particles is at least the sum of the interactions of the groups, and the energy of functions in a region
is bounded from below by the number of particles.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FieldBound

open Unfold

/-! ### Admitted potentials -/

theorem isPotential_const (L : ℝ) (n : ℕ) (c : ℝ) : IsPotential L fun _ : Fin n → Plane => c :=
  ⟨measurable_const, ⟨|c|, fun _ => le_rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem isPotential_sub {L : ℝ} {n : ℕ} {U W : (Fin n → Plane) → ℝ} (hU : IsPotential L U)
    (hW : IsPotential L W) : IsPotential L fun X => U X - W X where
  measurable := hU.measurable.sub hW.measurable
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    obtain ⟨B', hB'⟩ := hW.bounded
    exact ⟨B + B', fun X => (abs_sub _ _).trans (add_le_add (hB X) (hB' X))⟩
  periodic := fun X u => by simp only [hU.periodic X u, hW.periodic X u]
  symm := fun π X => by simp only [hU.symm π X, hW.symm π X]

theorem isPotential_const_mul {L : ℝ} {n : ℕ} {U : (Fin n → Plane) → ℝ} (hU : IsPotential L U)
    (c : ℝ) : IsPotential L fun X => c * U X where
  measurable := hU.measurable.const_mul c
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    refine ⟨|c| * B, fun X => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB X) (abs_nonneg c)
  periodic := fun X u => by simp only [hU.periodic X u]
  symm := fun π X => by simp only [hU.symm π X]

/-- The number of particles with a property. -/
theorem isPotential_count (L : ℝ) {n : ℕ} {P : Fin n → (Fin n → Plane) → Prop}
    [∀ X, DecidablePred fun i => P i X] (hm : ∀ i, MeasurableSet {X | P i X})
    (hp : ∀ i (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ),
      P i (fun i => X i + period L (u i)) ↔ P i X)
    (hs : ∀ i (X : Fin n → Plane) (π : Equiv.Perm (Fin n)), P i (X ∘ π) ↔ P (π i) X) :
    IsPotential L fun X => ((Finset.univ.filter fun i => P i X).card : ℝ) where
  measurable := by
    simp_rw [← Finset.sum_boole]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hm i) measurable_const measurable_const
  bounded := by
    refine ⟨n, fun X => ?_⟩
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  periodic := fun X u => by simp only [hp]
  symm := fun π X => by
    simp only [hs]
    exact_mod_cast Finset.card_equiv π fun i => by simp

theorem isPotential_boxCount {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) (n : ℕ) :
    IsPotential L fun X : Fin n → Plane => (boxCount L k B X : ℝ) := by
  unfold boxCount
  refine isPotential_count L (fun i => ?_) (fun i X u => ?_) fun i X π => Iff.rfl
  · exact (measurableSet_boxOf L k (B : Set (Fin 2 → ZMod k))).preimage (measurable_pi_apply i)
  · rw [boxOf_add_period hL]

theorem isPotential_nearCount {L : ℝ} (hL : 0 < L) (r : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k))
    (n : ℕ) : IsPotential L fun X : Fin n → Plane => (nearCount L r k B X : ℝ) := by
  classical
  unfold nearCount
  refine isPotential_count L (fun i => ?_) (fun i X u => ?_) fun i X π => ?_
  · refine ((measurableSet_boxOf L k (B : Set (Fin 2 → ZMod k))).preimage
      (measurable_pi_apply i)).inter ?_
    have : {X : Fin n → Plane | ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r} =
        ⋃ i' ∈ {i' | i' ≠ i}, (fun X : Fin n → Plane => torusNorm L (X i - X i')) ⁻¹' Iic r := by
      ext X; simp
    change MeasurableSet {X : Fin n → Plane | ∃ i', i' ≠ i ∧ torusNorm L (X i - X i') ≤ r}
    rw [this]
    exact .biUnion (to_countable _) fun i' _ => measurableSet_Iic.preimage (by fun_prop)
  · have h : ∀ i', X i + period L (u i) - (X i' + period L (u i')) =
        X i - X i' + period L (u i - u i') := fun i' => by
      rw [sub_eq_add_neg (u i), period_add, period_neg]; abel
    simp only [boxOf_add_period hL, h, torusNorm_add_period]
  · refine and_congr Iff.rfl ?_
    refine ⟨fun ⟨i', h1, h2⟩ => ⟨π i', π.injective.ne h1, h2⟩, fun ⟨i', h1, h2⟩ =>
      ⟨π.symm i', fun h => h1 (by rw [← h, Equiv.apply_symm_apply]), ?_⟩⟩
    simpa using h2

theorem measurable_crowded (L : ℝ) (k n : ℕ) :
    Measurable fun X : Fin n → Plane => (crowded L k X : ℝ) := by
  classical
  unfold crowded
  simp_rw [← Finset.sum_boole]
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  have : {X : Fin n → Plane | ∃ i', i' ≠ i ∧ boxOf L k (X i') = boxOf L k (X i)} =
      ⋃ i' ∈ {i' | i' ≠ i}, (fun X : Fin n → Plane => (X i', X i)) ⁻¹'
        {p : Plane × Plane | boxOf L k p.1 = boxOf L k p.2} := by
    ext X; simp
  rw [this]
  exact .biUnion (to_countable _) fun i' _ => (measurableSet_boxOf_eq L k).preimage (by fun_prop)

theorem crowded_le (L : ℝ) (k : ℕ) {n : ℕ} (X : Fin n → Plane) : |(crowded L k X : ℝ)| ≤ n := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  unfold crowded
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem crowded_periodic {L : ℝ} (hL : 0 < L) (k n : ℕ) :
    IsPeriodic L fun X : Fin n → Plane => (crowded L k X : ℝ) := fun X u => by
  simp only [crowded, boxOf_add_period hL]

/-! ### The interaction -/

section Energy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ)

theorem energy_comp_equiv (e : κ ≃ ι) (X : ι → Plane) :
    energy v L m (X ∘ e) = energy v L m X := by
  unfold energy
  congr 1
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Function.comp_apply, e.injective.eq_iff]

theorem energy_periodic : IsPeriodic L (energy v L m : (ι → Plane) → ℝ) := fun X u => by
  have h : ∀ i j, X i + period L (u i) - (X j + period L (u j)) =
      X i - X j + period L (u i - u j) := fun i j => by
    rw [sub_eq_add_neg (u i), period_add, period_neg]; abel
  simp only [energy, h, torusNorm_add_period]

theorem energy_translate (X : ι → Plane) (z : Plane) :
    energy v L m (X + fun _ => z) = energy v L m X := by
  simp only [energy, Pi.add_apply, add_sub_add_right_eq_sub]

theorem energy_le (X : ι → Plane) :
    energy v L m X ≤ 2⁻¹ * ∑ _i : ι, ∑ _j : ι, (m : ℝ) := by
  unfold energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by norm_num)
  split_ifs
  · exact Nat.cast_nonneg m
  · refine (ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right _ _)).trans ?_
    simp

theorem energy_add_le (X : ι ⊕ κ → Plane) :
    energy v L m (X ∘ Sum.inl) + energy v L m (X ∘ Sum.inr) ≤ energy v L m X := by
  unfold energy
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun i _ => ?_)
  · rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, Sum.inl.injEq, reduceCtorEq, ite_false]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  · rw [Fintype.sum_sum_type]
    simp only [Function.comp_apply, Sum.inr.injEq, reduceCtorEq, ite_false]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)

/-- The interaction of the first two of three groups of particles. -/
theorem energy_split_le {n₀ n₁ n₂ n : ℕ} (σ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (X : Fin n → Plane) :
    energy v L m (fun a => X (σ (Sum.inl a))) + energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) ≤
      energy v L m X := by
  have h1 := energy_add_le v L m (X ∘ σ)
  have h2 := energy_add_le v L m ((X ∘ σ) ∘ Sum.inr)
  have h3 := energy_nonneg v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inr)
  rw [energy_comp_equiv] at h1
  have h4 : energy v L m (fun a => X (σ (Sum.inl a))) = energy v L m ((X ∘ σ) ∘ Sum.inl) := rfl
  have h5 : energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) =
    energy v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inl) := rfl
  rw [h4, h5]
  linarith

end Energy

theorem isPotential_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m n : ℕ) :
    IsPotential L (energy v L m : (Fin n → Plane) → ℝ) where
  measurable := measurable_energy hv L m
  bounded := ⟨_, fun X => by rw [abs_of_nonneg (energy_nonneg v L m X)]; exact energy_le v L m X⟩
  periodic := energy_periodic v L m
  symm := fun π X => energy_comp_equiv v L m π X

/-! ### Lower bounds for the energy of functions -/

theorem formEnergy_sub {L : ℝ} (hL : 0 < L) {n : ℕ} {U W f : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (hW : IsPotential L W) (hf : IsNice L f) (b : ℝ) :
    formEnergy L (fun X => U X - W X - b) f =
      formEnergy L U f - (∫ X in cells (Fin n) L, W X * f X ^ 2) -
        b * ∫ X in cells (Fin n) L, f X ^ 2 := by
  obtain ⟨B, hB⟩ := hU.bounded
  obtain ⟨B', hB'⟩ := hW.bounded
  have h1 := hf.integrableOn_energy hL hU.measurable hB
  have h2 := hf.sq.integrableOn_mul hL hW.measurable hB'
  have h3 := hf.sq.integrableOn hL
  have h12 : IntegrableOn (fun X => gradSq f X + U X * f X ^ 2 - W X * f X ^ 2)
    (cells (Fin n) L) := h1.sub h2
  unfold formEnergy
  rw [← integral_const_mul, ← integral_sub h1 h2, ← integral_sub h12 (h3.const_mul b)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only
  ring

theorem formEnergy_zero_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L : ℝ} (hL : 0 < L) (m : ℕ) {n : ℕ}
    {f : (Fin n → Plane) → ℝ} (hf : IsNice L f) :
    formEnergy L 0 f ≤ formEnergy L (energy v L m) f := by
  obtain ⟨B, hB⟩ := (isPotential_energy hv L m n).bounded
  rw [formEnergy_zero]
  refine integral_mono (hf.integrableOn_gradSq hL)
    (hf.integrableOn_energy hL (measurable_energy hv L m) hB) fun X => ?_
  exact le_add_of_nonneg_right (mul_nonneg (energy_nonneg v L m X) (sq_nonneg _))

/-- The energy of crowded boxes of a translated grid. -/
theorem crowded_energy_le {v : ℝ → ℝ≥0∞} {L c' : ℝ} (hL : 0 < L) {k m n : ℕ}
    (hloc : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c' * crowded L k X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {f : (Fin n → Plane) → ℝ} (hf : IsNice L f) (z : Plane) :
    c' * ∫ X in cells (Fin n) L, crowded L k (X + fun _ => z) * f X ^ 2 ≤
      2⁻¹ * formEnergy L (energy v L m) f := by
  have hg := hf.translate (-fun _ => z)
  have h1 := hloc _ hg.contDiff hg.periodic
  rw [← setIntegral_translate hL (F := fun X => c' * crowded L k X * f (X + -fun _ => z) ^ 2)
      (fun X u => by
        have e1 := crowded_periodic hL k n X u
        have e2 := hg.periodic X u
        simp only at e1 e2 ⊢
        rw [e1, e2]) (fun _ => z),
    ← setIntegral_translate hL (F := fun X => gradSq (fun X => f (X + -fun _ => z)) X / 2 +
        energy v L m X / 2 * f (X + -fun _ => z) ^ 2)
      (fun X u => by
        have e1 := hg.gradSq_periodic X u
        have e2 := hg.periodic X u
        have e3 := energy_periodic v L m X u
        simp only at e1 e2 e3 ⊢
        rw [e1, e2, e3]) (fun _ => z)] at h1
  simp only [gradSq_translate, add_neg_cancel_right, energy_translate] at h1
  unfold formEnergy
  rw [← integral_const_mul, ← integral_const_mul]
  refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
  · exact integral_congr_ae (ae_of_all _ fun X => by simp only; ring)
  · exact integral_congr_ae (ae_of_all _ fun X => by simp only; ring)

/-- **Energy in a region.** The functions live in a set `N` of boxes. A quarter of the energy pays for
the field `W`, the crowded boxes of a finer grid give a price for every particle but a few. -/
theorem formEnergy_region_ge {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L c' Λ b : ℝ} (hL : 0 < L)
    (hc' : 0 ≤ c') {k s m n : ℕ} (hs : 0 < s)
    (hloc : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c' * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {D : Set Plane} {N : Finset (Fin 2 → ZMod k)}
    (hD : ∀ x ∈ D, boxOf L k x ∈ N) {f : (Fin n → Plane) → ℝ} (hf : IsTrial L (fun _ => D) f)
    (hWf : ∫ X in cells (Fin n) L, W X * f X ^ 2 ≤
      4⁻¹ * formEnergy L (energy v L m) f + Λ * ∫ X in cells (Fin n) L, f X ^ 2) :
    2⁻¹ * formEnergy L 0 f + (2⁻¹ * c' * (n - N.card * s ^ 2) - Λ - b) *
      ∫ X in cells (Fin n) L, f X ^ 2 ≤ formEnergy L (fun X => energy v L m X - W X - b) f := by
  have hn := isNice_of_isTrial hf
  rw [formEnergy_sub hL (isPotential_energy hv L m n) hW hn]
  have h1 := formEnergy_zero_le hv hL m hn
  have h2 := crowded_energy_le hL hloc hn 0
  have h3 : (n - N.card * s ^ 2 : ℝ) * ∫ X in cells (Fin n) L, f X ^ 2 ≤
      ∫ X in cells (Fin n) L, crowded L (k * s) (X + fun _ => 0) * f X ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono ((hn.sq.integrableOn hL).const_mul _) (hn.sq.integrableOn_mul hL
      ((measurable_crowded L (k * s) n).comp (by fun_prop)) fun X => crowded_le L (k * s) _)
      fun X => ?_
    simp only
    by_cases hX : ∀ i, X i ∈ D
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h4 := le_crowded L hs N (X + fun _ => 0) fun i => by
        simpa using hD _ (hX i)
      have h5 : (n : ℝ) ≤ crowded L (k * s) (X + fun _ => 0) + N.card * s ^ 2 := by exact_mod_cast h4
      linarith
    · push Not at hX
      obtain ⟨i, hi⟩ := hX
      rw [isTrial_eq_zero (i := i) hf hi]
      simp
  have h4 := mul_le_mul_of_nonneg_left h3 hc'
  linarith

end BoseGas2D.Gas.FieldBound
