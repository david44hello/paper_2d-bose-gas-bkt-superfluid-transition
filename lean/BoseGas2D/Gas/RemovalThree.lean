-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.RemovalColour
import BoseGas2D.Gas.RemovalBlock
import BoseGas2D.Gas.TrialBasic
import BoseGas2D.Gas.Colouring

/-!
# Three colours

Two nested cutoffs give three colours. The inside and the outside have a positive distance, and the middle
lives in a frame around the inside.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold

/-- The gradient of a product of two bounded functions. -/
theorem norm_fderiv_mul_sq_le {f g : Plane → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {x : Plane}
    (hf1 : f x ^ 2 ≤ 1) (hg1 : g x ^ 2 ≤ 1) :
    ‖fderiv ℝ (fun x => f x * g x) x‖ ^ 2 ≤ 2 * ‖fderiv ℝ f x‖ ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
  have h1 := fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)
  have hf2 : ‖f x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hg2 : ‖g x‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have h2 : ‖fderiv ℝ (fun x => f x * g x) x‖ ≤ ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hf2
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hg2
  calc _ ≤ (‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (‖fderiv ℝ g x‖ - ‖fderiv ℝ f x‖)]

/-- The three colours of two nested cutoffs, and the field that they cost. -/
theorem exists_three_colours : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (L : ℝ) (k : ℕ) [NeZero k]
    (B : Finset (Fin 2 → ZMod k)), 0 < L → ∃ p : Fin 3 → Plane → ℝ, (∀ c, ContDiff ℝ 1 (p c)) ∧
      (∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) ∧ (∀ x, ∑ c, p c x ^ 2 = 1) ∧
      (∀ x, ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 ≤ C₀ / (L / k) ^ 2) ∧
      (∀ x, boxOf L k x ∉ boxNear 2 (boxNear 5 B) → ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 ≤ 0) ∧
      (∀ x, p 0 x ≠ 0 → boxOf L k x ∈ boxNear 2 B) ∧
      (∀ x, p 1 x ≠ 0 → boxOf L k x ∈ boxNear 2 (boxNear 5 B) \ B) ∧
      ∀ x, p 2 x ≠ 0 → boxOf L k x ∉ boxNear 5 B := by
  obtain ⟨C, hC, h⟩ := exists_two_colours
  refine ⟨6 * C, by positivity, fun L k _ B hL => ?_⟩
  obtain ⟨P, hPd, hPp, hP1, hPg, hPg0, hP0, hPB, hP2⟩ := h L k B hL
  obtain ⟨Q, hQd, hQp, hQ1, hQg, hQg0, hQ0, hQB, hQ2⟩ := h L k (boxNear 5 B) hL
  have hP1' : ∀ x, P 0 x ^ 2 + P 1 x ^ 2 = 1 := fun x => by
    have := hP1 x
    rw [Fin.sum_univ_three, hP2] at this
    linarith
  have hQ1' : ∀ x, Q 0 x ^ 2 + Q 1 x ^ 2 = 1 := fun x => by
    have := hQ1 x
    rw [Fin.sum_univ_three, hQ2] at this
    linarith
  have hg : ∀ x, ∑ c, ‖fderiv ℝ ((![P 0, fun x => P 1 x * Q 0 x, fun x => P 1 x * Q 1 x] :
      Fin 3 → Plane → ℝ) c) x‖ ^ 2 ≤
        4 * ∑ c, ‖fderiv ℝ (P c) x‖ ^ 2 + 2 * ∑ c, ‖fderiv ℝ (Q c) x‖ ^ 2 := fun x => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    change ‖fderiv ℝ (P 0) x‖ ^ 2 + ‖fderiv ℝ (fun x => P 1 x * Q 0 x) x‖ ^ 2 +
      ‖fderiv ℝ (fun x => P 1 x * Q 1 x) x‖ ^ 2 ≤ _
    have e0 := sq_nonneg (P 0 x)
    have e1 := sq_nonneg (P 1 x)
    have e2 := sq_nonneg (Q 0 x)
    have e3 := sq_nonneg (Q 1 x)
    have h1 := norm_fderiv_mul_sq_le (hPd 1) (hQd 0) (x := x) (by linarith [hP1' x])
      (by linarith [hQ1' x])
    have h2 := norm_fderiv_mul_sq_le (hPd 1) (hQd 1) (x := x) (by linarith [hP1' x])
      (by linarith [hQ1' x])
    have h3 := sq_nonneg ‖fderiv ℝ (P 0) x‖
    have h4 := sq_nonneg ‖fderiv ℝ (P 2) x‖
    have h5 := sq_nonneg ‖fderiv ℝ (Q 2) x‖
    linarith
  refine ⟨![P 0, fun x => P 1 x * Q 0 x, fun x => P 1 x * Q 1 x], fun c => ?_, fun c x u => ?_,
    fun x => ?_, fun x => (hg x).trans ?_, fun x hx => (hg x).trans ?_, hP0, fun x hx => ?_,
    fun x hx => ?_⟩
  · fin_cases c
    · exact hPd 0
    · exact (hPd 1).mul (hQd 0)
    · exact (hPd 1).mul (hQd 1)
  · fin_cases c
    · exact hPp 0 x u
    · change P 1 _ * Q 0 _ = P 1 _ * Q 0 _
      rw [hPp, hQp]
    · change P 1 _ * Q 1 _ = P 1 _ * Q 1 _
      rw [hPp, hQp]
  · rw [Fin.sum_univ_three]
    change P 0 x ^ 2 + (P 1 x * Q 0 x) ^ 2 + (P 1 x * Q 1 x) ^ 2 = 1
    linear_combination hP1' x + P 1 x ^ 2 * hQ1' x
  · calc _ ≤ 4 * (C / (L / k) ^ 2) + 2 * (C / (L / k) ^ 2) := by
          gcongr
          · exact hPg x
          · exact hQg x
      _ = _ := by ring
  · have h1 : boxOf L k x ∉ boxNear 2 B := fun h2 => hx
      (subset_boxNear 2 _ (boxNear_mono (by norm_num) B h2))
    rw [hPg0 x h1, hQg0 x hx]
    norm_num
  · change P 1 x * Q 0 x ≠ 0 at hx
    exact Finset.mem_sdiff.2 ⟨hQ0 x (right_ne_zero_of_mul hx), hPB x (left_ne_zero_of_mul hx)⟩
  · change P 1 x * Q 1 x ≠ 0 at hx
    exact hQB x (right_ne_zero_of_mul hx)

/-- The interactions within three groups of particles. -/
theorem energy_split3_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n₀ n₁ n₂ n : ℕ}
    (σ : Fin n₀ ⊕ Fin n₁ ⊕ Fin n₂ ≃ Fin n) (X : Fin n → Plane) :
    energy v L m (fun a => X (σ (Sum.inl a))) + energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) +
      energy v L m (fun a => X (σ (Sum.inr (Sum.inr a)))) ≤ energy v L m X := by
  have h1 := energy_add_le v L m (X ∘ σ)
  have h2 := energy_add_le v L m ((X ∘ σ) ∘ Sum.inr)
  rw [energy_comp_equiv] at h1
  have h4 : energy v L m (fun a => X (σ (Sum.inl a))) = energy v L m ((X ∘ σ) ∘ Sum.inl) := rfl
  have h5 : energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) =
    energy v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inl) := rfl
  have h6 : energy v L m (fun a => X (σ (Sum.inr (Sum.inr a)))) =
    energy v L m (((X ∘ σ) ∘ Sum.inr) ∘ Sum.inr) := rfl
  rw [h4, h5, h6]
  linarith

theorem boxCount_eq_sum (L : ℝ) (k : ℕ) (N : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) :
    (boxCount L k N X : ℝ) = ∑ i, if boxOf L k (X i) ∈ N then (1 : ℝ) else 0 := by
  unfold boxCount
  rw [Finset.sum_boole]

/-- **Three colours.** The field `g` of the number of particles in `B` acts on the particles inside only,
the inside and the outside see the error field `q` on the neighbours. -/
theorem exists_three_colour_bound {v : ℝ → ℝ≥0∞} (hv : Measurable v) : ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (L q t : ℝ) (m n k : ℕ) [NeZero k] (B : Finset (Fin 2 → ZMod k)) (g : ℕ → ℝ), Monotone g →
      0 < L → 0 < t → C₀ / (L / k) ^ 2 ≤ q → ∃ D₀ D₁ D₂ : Set Plane, MeasurableSet D₀ ∧
        MeasurableSet D₁ ∧ MeasurableSet D₂ ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₀ ↔ x ∈ D₀) ∧
        (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D₁ ↔ x ∈ D₁) ∧
        (∀ x ∈ D₀, boxOf L k x ∈ boxNear 2 B) ∧
        (∀ x ∈ D₁, boxOf L k x ∈ boxNear 2 (boxNear 5 B) \ B) ∧
        (∀ x ∈ D₂, boxOf L k x ∉ boxNear 5 B) ∧
        ENNReal.ofReal (boseTrace L n (fun X => energy v L m X - g (boxCount L k B X)) t) ≤
          ∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun j => j.1 + j.2 ≤ n,
            boseRegion L j.1 D₀ (fun X => energy v L m X -
              q * boxCount L k (boxNear 2 (boxNear 5 B)) X - g j.1) t *
            boseRegion L j.2 D₁ (fun X => energy v L m X - 0 - q * j.2) t *
            boseRegion L (n - j.1 - j.2) D₂ (fun X => energy v L m X -
              q * boxCount L k (boxNear 2 (boxNear 5 B)) X) t := by
  classical
  obtain ⟨C₀, hC₀, h⟩ := exists_three_colours
  refine ⟨C₀, hC₀, fun L q t m n k _ B g hg hL ht hq => ?_⟩
  obtain ⟨p, hd, hp, hp1, he, he0, h0, h1, h2⟩ := h L k B hL
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  have hE := isPotential_energy hv L m
  set N := boxNear 2 (boxNear 5 B) with hN
  have hU1 : ∀ i, IsPotential L fun X : Fin i → Plane => energy v L m X - q * boxCount L k N X :=
    fun i => isPotential_sub (hE i) (isPotential_const_mul (isPotential_boxCount hL k _ i) q)
  have hG : ∀ i, IsPotential L fun X : Fin i → Plane => g (boxCount L k B X) := fun i =>
    ⟨by
      have h3 : Measurable fun X : Fin i → Plane => boxCount L k B X := by
        have := Nat.measurable_floor.comp (isPotential_boxCount hL k B i).measurable
        simpa [Function.comp_def] using this
      exact (measurable_of_countable g).comp h3, by
      refine ⟨|g 0| + |g i|, fun X => ?_⟩
      have h3 : boxCount L k B X ≤ i := by
        unfold boxCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      have h4 := hg (Nat.zero_le (boxCount L k B X))
      have h5 := hg h3
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (g 0), abs_nonneg (g i)]
      · linarith [le_abs_self (g i), abs_nonneg (g 0)], fun X u => by
      have := (isPotential_boxCount hL k B i).periodic X u
      simp only [Nat.cast_inj] at this
      simp only [this], fun π X => by
      have := (isPotential_boxCount hL k B i).symm π X
      simp only [Nat.cast_inj] at this
      simp only [this]⟩
  refine ⟨{x | p 0 x ≠ 0}, {x | p 1 x ≠ 0}, {x | p 2 x ≠ 0},
    (isOpen_ne_fun (hd 0).continuous continuous_const).measurableSet,
    (isOpen_ne_fun (hd 1).continuous continuous_const).measurableSet,
    (isOpen_ne_fun (hd 2).continuous continuous_const).measurableSet,
    fun x u => by simp only [mem_ofPred_eq, hp], fun x u => by simp only [mem_ofPred_eq, hp],
    h0, h1, h2, ?_⟩
  exact boseTrace_le_sum_colour hL (isPotential_sub (hE n) (hG n)) ht p hd hp hp1
    (e := fun x => q * if boxOf L k x ∈ N then 1 else 0)
    (fun x => by
      by_cases hx : boxOf L k x ∈ N
      · simp only [hx, ite_true, mul_one]; exact (he x).trans hq
      · simp only [hx, ite_false, mul_zero]; exact he0 x hx)
    ![fun i X => energy v L m X - q * boxCount L k N X - g i, fun i X => energy v L m X - 0 - q * i,
      fun i X => energy v L m X - q * boxCount L k N X]
    (fun c i => by
      fin_cases c
      · exact isPotential_sub (hU1 i) (isPotential_const L i _)
      · exact isPotential_sub (isPotential_sub (hE i) (isPotential_const L i 0))
          (isPotential_const L i _)
      · exact hU1 i)
    (fun n₀ n₁ n₂ σ X e0 e1 e2 => by
      change (energy v L m (fun a => X (σ (Sum.inl a))) -
          q * boxCount L k N (fun a => X (σ (Sum.inl a))) - g n₀) +
        (energy v L m (fun a => X (σ (Sum.inr (Sum.inl a)))) - 0 - q * n₁) +
        (energy v L m (fun a => X (σ (Sum.inr (Sum.inr a)))) -
          q * boxCount L k N (fun a => X (σ (Sum.inr (Sum.inr a))))) ≤ _
      have f1 := energy_split3_le v L m σ X
      have f2 : g (boxCount L k B X) ≤ g n₀ := by
        refine hg ?_
        unfold boxCount
        have f3 : (Finset.univ.filter fun i => boxOf L k (X i) ∈ B) ⊆
            Finset.univ.image fun a : Fin n₀ => σ (Sum.inl a) := fun i hi => by
          obtain ⟨b, rfl⟩ := σ.surjective i
          have hb := (Finset.mem_filter.1 hi).2
          rcases b with b | b | b
          · exact Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩
          · exact absurd hb (Finset.mem_sdiff.1 (h1 _ (e1 b))).2
          · exact absurd (subset_boxNear 5 B hb) (h2 _ (e2 b))
        exact (Finset.card_le_card f3).trans (Finset.card_image_le.trans (by simp))
      have f4 : ∑ i, q * (if boxOf L k (X i) ∈ N then (1 : ℝ) else 0) ≤
          q * boxCount L k N (fun a => X (σ (Sum.inl a))) + q * n₁ +
            q * boxCount L k N (fun a => X (σ (Sum.inr (Sum.inr a)))) := by
        rw [← Finset.mul_sum, ← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hq0
        rw [boxCount_eq_sum, boxCount_eq_sum, ← σ.sum_comp, Fintype.sum_sum_type,
          Fintype.sum_sum_type, ← add_assoc]
        gcongr
        refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
        split_ifs <;> norm_num
      linarith)

end BoseGas2D.Gas.Removal
