-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitUpperStep
public import BoseGas2D.Gas.RareArmsField

/-!
# The sum over the number of waiting particles

If no step leads from the torus to the waiting state or back, every particle stays on the torus or in
the state for the whole period. The partition function is a sum over the number of waiting particles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds RareArms

/-- Steps without a passage keep a leg on the torus or in the state. -/
theorem legProd_eq_zero {g : Site Unit → Site Unit → ℝ≥0∞}
    (h₁ : ∀ x, g (Sum.inl x) (Sum.inr ()) = 0) (h₂ : ∀ x, g (Sum.inr ()) (Sum.inl x) = 0) {j : ℕ}
    {ξ : Fin (j + 1) → Site Unit} (hξ : ξ ∉ goodLegs Finset.univ j) (ξ' : Fin (j + 1) → Site Unit) :
    legProd (fun _ => g) ξ ξ' = 0 := by
  by_contra hne
  refine hξ ?_
  have hstep : ∀ k : Fin j, g (ξ k.castSucc) (ξ k.succ) ≠ 0 := by
    intro k h0
    refine hne ?_
    unfold legProd
    rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, zero_mul]
  rcases h0 : ξ 0 with x | s
  · left
    intro k _
    induction k using Fin.induction with
    | zero => exact ⟨x, h0.symm⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih (mem_univ _)
      have h1 := hstep k
      rw [← hy] at h1
      rcases h2 : ξ k.succ with z | s
      · exact ⟨z, rfl⟩
      · rw [h2, h₁] at h1; exact absurd rfl h1
  · right
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_singleton_iff]
    refine ⟨s, funext fun k => ?_⟩
    change ξ k = Sum.inr s
    induction k using Fin.induction with
    | zero => exact h0
    | succ k ih =>
      have h1 := hstep k
      rw [ih] at h1
      rcases h2 : ξ k.succ with z | s'
      · rw [h2, h₂] at h1; exact absurd rfl h1
      · rfl

/-- The recursion for one isolated point, solved. -/
theorem part_add_dirac_sum {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν]
    {M : S → S → ℝ≥0∞} {E : S → S → ℝ} (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) {s₀ : S} (hs : MeasurableSet {s₀}) (hν : ν {s₀} = 0)
    (hMl : ∀ x ≠ s₀, M s₀ x = 0) (hl : ∀ x, E s₀ x = 0) (hr : ∀ x, E x s₀ = 0) (n : ℕ) :
    part (ν + Measure.dirac s₀) M E n =
      ∑ i ∈ Finset.range (n + 1), M s₀ s₀ ^ i * part ν M E (n - i) := by
  induction n with
  | zero => simp [part_zero]
  | succ n ih =>
    rw [part_add_dirac hM hE hs hν hMl hl hr, ih, Finset.sum_range_succ' _ (n + 1), add_comm,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right, pow_succ']
      ring
    · simp

/-- **The sum over the number of waiting particles.** -/
theorem part_split {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m j : ℕ)
    {g : Site Unit → Site Unit → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (h₁ : ∀ x, g (Sum.inl x) (Sum.inr ()) = 0) (h₂ : ∀ x, g (Sum.inr ()) (Sum.inl x) = 0) (n : ℕ) :
    part (siteLegs L Unit j) (legProd fun _ => g) (RareArms.sitePair v L h m) n =
      ∑ i ∈ Finset.range (n + 1), (g (Sum.inr ()) (Sum.inr ()) ^ (j + 1)) ^ i *
        part (cellLegs L j) (fun w w' => legProd (fun _ => g)
          (inlLeg w : Fin (j + 1) → Site Unit) (inlLeg w')) (legEnergy v L h m) (n - i) := by
  classical
  set M : (Fin (j + 1) → Site Unit) → (Fin (j + 1) → Site Unit) → ℝ≥0∞ :=
    legProd fun _ => g with hMdef
  set R : Set (Fin (j + 1) → Site Unit) := goodLegs Finset.univ j with hR
  have hMm : Measurable (Function.uncurry M) :=
    measurable_legProd (g := fun _ => g) (fun _ => hg) measurable_fst measurable_snd
  have hzero : ∀ x ∉ R, ∀ y, M x y = 0 := fun x hx y => legProd_eq_zero h₁ h₂ hx y
  have hRm : MeasurableSet R := measurableSet_goodLegs _ _
  set M' : (Fin (j + 1) → Site Unit) → (Fin (j + 1) → Site Unit) → ℝ≥0∞ :=
    fun x y => M x y * R.indicator 1 y with hM'def
  have hM'm : Measurable (Function.uncurry M') :=
    hMm.mul ((measurable_one.indicator hRm).comp measurable_snd)
  have hwR : waitLeg j () ∈ R := Or.inr (by simp)
  have hval : M' (waitLeg j ()) (waitLeg j ()) = g (Sum.inr ()) (Sum.inr ()) ^ (j + 1) := by
    rw [hM'def]
    simp only [indicator_of_mem hwR, Pi.one_apply, mul_one, hMdef, legProd, waitLeg,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_succ]
  have hν : ((cellLegs L j).map inlLeg) {waitLeg (σ := Unit) j ()} = 0 := by
    rw [Measure.map_apply (measurable_inlLeg j) (measurableSet_singleton _)]
    have h1 : inlLeg ⁻¹' {waitLeg (σ := Unit) j ()} = (∅ : Set (Fin (j + 1) → Plane)) := by
      ext w
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hw
      exact Sum.inl_ne_inr (congrFun hw 0)
    rw [h1, measure_empty]
  have hMl : ∀ x ≠ waitLeg j (), M' (waitLeg j ()) x = 0 := by
    intro x hx
    by_cases hxR : x ∈ R
    · have h1 : g (Sum.inr ()) (x 0) = 0 := by
        rcases hxR with h2 | h2
        · obtain ⟨y, hy⟩ := h2 0 (mem_univ _)
          rw [← hy, h₂]
        · simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_singleton_iff] at h2
          obtain ⟨s', rfl⟩ := h2
          exact absurd rfl hx
      have h2 : M (waitLeg j ()) x = 0 := by
        rw [hMdef, legProd]
        change _ * g (Sum.inr ()) (x 0) = 0
        rw [h1, mul_zero]
      rw [hM'def]
      simp only [h2, zero_mul]
    · rw [hM'def]
      simp only [indicator_of_notMem hxR, mul_zero]
  have hl : ∀ x, RareArms.sitePair v L h m (waitLeg j ()) x = 0 := fun x => by
    simp [RareArms.sitePair, waitLeg]
  have hr : ∀ x, RareArms.sitePair v L h m x (waitLeg j ()) = 0 := fun x => by
    simp [RareArms.sitePair, waitLeg]
  have hmap : ∀ n, part ((cellLegs L j).map inlLeg) M' (RareArms.sitePair v L h m) n =
      part (cellLegs L j) (fun w w' => M (inlLeg w) (inlLeg w')) (legEnergy v L h m) n := by
    intro n
    rw [part_map (measurable_inlLeg j) hM'm (measurable_sitePair hv L h m j)]
    simp_rw [sitePair_inlLeg]
    have h1 : ∀ w : Fin (j + 1) → Plane, (inlLeg w : Fin (j + 1) → Site Unit) ∈ R := fun w =>
      Or.inl fun k _ => ⟨w k, rfl⟩
    congr 1
    funext w w'
    rw [hM'def]
    simp only [indicator_of_mem (h1 w'), Pi.one_apply, mul_one]
  have hadd : addPoints ((cellLegs L j).map inlLeg) (waitLeg (σ := Unit) j) Finset.univ =
      (cellLegs L j).map inlLeg + Measure.dirac (waitLeg j ()) := by
    unfold addPoints
    rw [Finset.univ_unique, Finset.sum_singleton]
  rw [part_indicator _ hzero, part_restrict (R := R) _ hRm fun x hx y => by rw [hzero x hx, zero_mul],
    siteLegs_restrict, hadd]
  refine (part_add_dirac_sum hM'm (measurable_sitePair hv L h m j) (measurableSet_singleton _) hν
    hMl hl hr n).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [hval, hmap]

/-! ### The gas on the torus -/

/-- The positions of the field and the double steps with the tilt. -/
theorem legProd_inlLeg {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (f : Plane → ℝ) (ω : Plane → ℝ≥0∞)
    (b : ℝ≥0∞) {j : ℕ} (w w' : Fin (j + 1) → Plane) :
    legProd (fun _ => freeStep₂ L h f ω b) (inlLeg w : Fin (j + 1) → Site Unit) (inlLeg w') =
      (∏ k, ω (w k)) * ((∏ k : Fin j, ω (w k.succ)) * ω (w' 0)) *
        stepLeg (tiltStep L h f) w w' := by
  have h1 : stepLeg (tiltStep L h f) w w' =
      (∏ k : Fin j, tiltStep L h f (w k.castSucc) (w k.succ)) *
        tiltStep L h f (w (Fin.last j)) (w' 0) := by
    unfold stepLeg
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hk : ((k.castSucc : Fin (j + 1)) : ℕ) < j := k.isLt
      rw [nextPoint, dite_eq_left hk]
      rfl
    · have hj : ¬((Fin.last j : Fin (j + 1)) : ℕ) < j := by simp
      rw [nextPoint, dite_eq_right hj]
  rw [h1, Fin.prod_univ_castSucc]
  simp only [legProd, inlLeg, freeStep₂_inl_inl, Finset.prod_mul_distrib, lintegral_tiltHeat hL hh]
  ring

/-- **The gas on the torus** as the partition function with a tilt. -/
theorem part_torus_eq {v : ℝ → ℝ≥0∞} {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (m j n : ℕ) (f : Plane → ℝ)
    {ω : Plane → ℝ≥0∞} (b : ℝ≥0∞) {W : Plane → ℝ}
    (hW : ∀ x, ω x ^ 2 = ENNReal.ofReal (Real.exp (2 * h * W x))) :
    part (cellLegs L j) (fun w w' => legProd (fun _ => freeStep₂ L h f ω b)
      (inlLeg w : Fin (j + 1) → Site Unit) (inlLeg w')) (legEnergy v L (2 * h) m) n =
      tiltTrace L h n j (fun X => energy v L m X - ∑ i, W (X i)) f := by
  unfold part tiltTrace
  congr 1
  refine lintegral_congr fun w => ?_
  have hlink : ∀ π : Equiv.Perm (Fin n), links (fun w w' => legProd (fun _ => freeStep₂ L h f ω b)
      (inlLeg w : Fin (j + 1) → Site Unit) (inlLeg w')) π w =
        (∏ i, ∏ k, ω (w i k) ^ 2) * links (stepLeg (tiltStep L h f)) π w := by
    intro π
    unfold links
    simp_rw [legProd_inlLeg hL hh]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Equiv.prod_comp π fun i => ω (w i 0), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm _ (ω (w i 0)), ← Fin.prod_univ_succ fun k => ω (w i k), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (sq _).symm
  simp_rw [hlink]
  rw [← Finset.mul_sum]
  have h1 : ∏ i, ∏ k, ω (w i k) ^ 2 = ENNReal.ofReal (Real.exp (2 * h * ∑ k, ∑ i, W (w i k))) := by
    simp_rw [hW, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [h1, mul_right_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_comm,
    Unfold.pairSum_legEnergy]
  congr 3
  rw [Finset.sum_sub_distrib]
  ring

end BoseGas2D.Gas.WaitUpper
