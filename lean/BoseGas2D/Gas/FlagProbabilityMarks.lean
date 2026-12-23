-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Environment
public import BoseGas2D.Gas.FlagProbabilityBoxes

/-!
# Marks in a fixed environment

For fixed paths the marks are independent. In each box with enough strongly good legs a lack of strongly
good marked legs is unlikely, independently for all these boxes. The sum over the sets of vertices
without enough strongly good marked legs then leaves the event that some boxes fail.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.FlagProbability

open Planar (Vertex)

/-- The conclusion of `exists_mark_bound` for fixed constants. -/
def MarkBound (c₁ C₂ q : ℝ) (D M₁ : ℕ) (J : ℝ) (K : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ℝ), J ≤ μ →
    ∀ (κ : Type) [DecidableEq κ] (V : Finset κ) (S A B : κ → Finset ι),
      (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → Disjoint (S v) (S v')) → (∀ v ∈ V, c₁ * μ ≤ (S v).card) →
      (∀ v ∈ V, ((A v).card : ℝ) ≤ C₂ * μ) → (∀ v ∈ V, ((B v).card : ℝ) ≤ C₂ * μ) →
      (∀ i, (V.filter fun v => i ∈ A v).card ≤ D) → (∀ i, (V.filter fun v => i ∈ B v).card ≤ D) →
        ∑ σ : Finset ι with ∀ v ∈ V,
            (σ ∩ S v).card < M₁ ∨ K < (σ ∩ A v).card ∨ K < (σ ∩ B v).card,
          markWeight (J / μ) σ ≤ q ^ V.card

variable {v : ℝ → ℝ≥0∞} {ρ L h r₀ ν ν' c₁ C₂ : ℝ} {m K M₁ k n j : ℕ} [NeZero k]
  (P Q : Fin n → Fin (j + 1) → Plane) (b : Fin n → Plane)

open Classical in
/-- The strongly good legs of a box. -/
noncomputable def strongLegs (v : ℝ → ℝ≥0∞) (L h r₀ ν : ℝ) (m : ℕ) (x : Vertex k) : Finset (Fin n) :=
  Finset.univ.filter fun i => boxOf L k (P i 0) = vertexBox x ∧ IsStrong v L h m (L / k) r₀ ν P Q b i

open Classical in
/-- The points in the neighbourhood of a box. -/
noncomputable def nearLegs (L : ℝ) (a : Fin n → Plane) (x : Vertex k) : Finset (Fin n) :=
  Finset.univ.filter fun i => boxOf L k (a i) ∈ boxNear 60 {vertexBox x}

omit [NeZero k] in
theorem disjoint_strongLegs {x x' : Vertex k} (hx : x ≠ x') :
    Disjoint (strongLegs P Q b v L h r₀ ν m x) (strongLegs P Q b v L h r₀ ν m x') := by
  refine Finset.disjoint_left.2 fun i hi hi' => hx (vertexBox_injective k ?_)
  simp only [strongLegs, Finset.mem_filter] at hi hi'
  exact hi.2.1.symm.trans hi'.2.1

theorem card_filter_nearLegs_le (V : Finset (Vertex k)) (a : Fin n → Plane) (i : Fin n) :
    (V.filter fun x => i ∈ nearLegs L a x).card ≤ 121 ^ 2 := by
  classical
  refine le_trans (Finset.card_le_card fun x hx => ?_) (card_filter_boxNear_le V (boxOf L k (a i)))
  simp only [nearLegs, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx

/-- A strongly good marked leg is capped if there are not too many marks near its box. -/
theorem mem_strongMarked (hL : 0 < L) (hν : ν' ≤ ν) (hν' : ν' < 1) {σ : Finset (Fin n)} {x : Vertex k}
    {i : Fin n} (hi : i ∈ σ ∩ strongLegs P Q b v L h r₀ ν' m x)
    (hA : (σ ∩ nearLegs L (fun i => P i 0) x).card ≤ K) (hB : (σ ∩ nearLegs L b x).card ≤ K) :
    i ∈ strongMarked v k (L / k) h r₀ ν m K P Q b σ x := by
  classical
  have hkL : (k : ℝ) * (L / k) = L := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k))
  simp only [strongLegs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨hσ, hx, hst⟩ := hi
  unfold strongMarked
  rw [hkL]
  refine Finset.mem_filter.2 ⟨hσ, hx, isStrong_mono hν hst,
    (Finset.card_le_card fun i' hi' => ?_).trans hA, (Finset.card_le_card fun i' hi' => ?_).trans hB⟩
  · rw [Finset.mem_filter] at hi'
    simp only [nearLegs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi'.1, hx ▸ first_mem_boxNear hL hi'.2⟩
  · rw [Finset.mem_filter] at hi'
    simp only [nearLegs, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hi'.1, hx ▸ second_mem_boxNear hL hν' hst hi'.2⟩

theorem fail_of_few (hL : 0 < L) (hν : ν' ≤ ν) (hν' : ν' < 1) {σ : Finset (Fin n)} {x : Vertex k}
    (hx : (strongMarked v k (L / k) h r₀ ν m K P Q b σ x).card < M₁) :
    (σ ∩ strongLegs P Q b v L h r₀ ν' m x).card < M₁ ∨
      K < (σ ∩ nearLegs L (fun i => P i 0) x).card ∨ K < (σ ∩ nearLegs L b x).card := by
  by_contra! hc
  exact absurd (hc.1.trans (Finset.card_le_card fun i hi =>
    mem_strongMarked P Q b hL hν hν' hi hc.2.1 hc.2.2)) (not_le.2 hx)

open Classical in
/-- **Marks for fixed paths.** Only the boxes that fail do not contribute a small factor. -/
theorem sum_marks_le {J q : ℝ} (hM : MarkBound c₁ C₂ q (121 ^ 2) M₁ J K) (hL : 0 < L) (hν : ν' ≤ ν)
    (hν' : ν' < 1) (hJ : 0 < J) (hμ : J ≤ ρ * (L / k) ^ 2) (V : Finset (Vertex k)) :
    ∑ σ : Finset (Fin n), ENNReal.ofReal (markWeight (J / (ρ * (L / k) ^ 2)) σ) *
        (if ∀ x ∈ V, (strongMarked v k (L / k) h (guardRadius ρ) ν m K P Q b σ x).card < M₁ then 1
          else 0) ≤
      ENNReal.ofReal (q ^ (V.filter fun x =>
        IsReserved v ρ L h ν' c₁ C₂ m P Q b (vertexBox x)).card) := by
  set W := V.filter fun x => IsReserved v ρ L h ν' c₁ C₂ m P Q b (vertexBox x) with hW
  have hres : ∀ x ∈ W, IsReserved v ρ L h ν' c₁ C₂ m P Q b (vertexBox x) := fun x hx =>
    (Finset.mem_filter.1 hx).2
  have hμ0 : 0 < ρ * (L / k) ^ 2 := hJ.trans_le hμ
  have hw : ∀ σ : Finset (Fin n), 0 ≤ markWeight (J / (ρ * (L / k) ^ 2)) σ := fun σ =>
    Marks.markWeight_nonneg (div_pos hJ hμ0).le ((div_le_one hμ0).2 hμ) σ
  have hmain := hM (Fin n) (ρ * (L / k) ^ 2) hμ (Vertex k) W
    (strongLegs P Q b v L h (guardRadius ρ) ν' m) (nearLegs L fun i => P i 0) (nearLegs L b)
    (fun x _ x' _ hne => disjoint_strongLegs P Q b hne) (fun x hx => (hres x hx).1)
    (fun x hx => (hres x hx).2.1) (fun x hx => (hres x hx).2.2)
    (fun i => card_filter_nearLegs_le W _ i) (fun i => card_filter_nearLegs_le W _ i)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hmain)
  rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => hw σ, Finset.sum_filter]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases hσ : ∀ x ∈ V, (strongMarked v k (L / k) h (guardRadius ρ) ν m K P Q b σ x).card < M₁
  · have h1 : ∀ x ∈ W, (σ ∩ strongLegs P Q b v L h (guardRadius ρ) ν' m x).card < M₁ ∨
        K < (σ ∩ nearLegs L (fun i => P i 0) x).card ∨ K < (σ ∩ nearLegs L b x).card :=
      fun x hx => fail_of_few P Q b hL hν hν' (hσ x (Finset.mem_filter.1 hx).1)
    simp only [ite_eq_left hσ, ite_eq_left h1, mul_one, le_refl]
  · simp only [ite_eq_right hσ, mul_zero, zero_le]

end BoseGas2D.Gas.FlagProbability
