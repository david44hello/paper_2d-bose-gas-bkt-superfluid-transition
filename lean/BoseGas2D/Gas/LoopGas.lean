-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs
import BoseGas2D.Gas.LoopGasSplit

/-!
# Insertion of a loop, and the free gas
-/

public section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞}
  {E : S → S → ℝ}

/-! ### The energy of the pairs -/

section Pairs

variable {S : Type*} {E : S → S → ℝ}

theorem pairSum_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (hE0 : ∀ w w', 0 ≤ E w w')
    (w : ι → S) : 0 ≤ pairSum E w := by
  unfold pairSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  exacts [le_rfl, hE0 _ _]

theorem pairSum_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (w : κ → S) : pairSum E (w ∘ e) = pairSum E w := by
  unfold pairSum
  congr 1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp e fun i => ∑ j, if i = j then 0 else E (w i) (w j))
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp e fun j => if e i = j then 0 else E (w (e i)) (w j))
  simp

/-- The pairs of two groups are the pairs in each group and the mixed pairs. -/
theorem pairSum_sum_elim {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hEs : ∀ w w', E w w' = E w' w) (u : ι → S) (v : κ → S) :
    pairSum E (Sum.elim u v) = pairSum E v + pairSum E u + ∑ a, ∑ i, E (u a) (v i) := by
  have h1 : ∑ i, ∑ a, E (v i) (u a) = ∑ a, ∑ i, E (u a) (v i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => hEs _ _
  simp only [pairSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, if_false, Finset.sum_add_distrib, h1]
  ring

/-- For a symmetric energy each pair is counted once. -/
theorem pairSum_eq_sum_lt {k : ℕ} (hEs : ∀ w w', E w w' = E w' w) (u : Fin k → S) :
    pairSum E u = ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), E (u a) (u b) := by
  have h1 : ∑ a, ∑ b, (if b < a then E (u a) (u b) else 0) =
      ∑ a, ∑ b, (if a < b then E (u a) (u b) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hEs]
  have h2 : ∑ a, ∑ b, (if a = b then 0 else E (u a) (u b)) =
      ∑ a, ∑ b, (if a < b then E (u a) (u b) else 0) +
        ∑ a, ∑ b, (if b < a then E (u a) (u b) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  unfold pairSum
  rw [h2, h1]
  simp only [Finset.sum_filter]
  ring

theorem measurable_pairSum {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    (hE : Measurable (Function.uncurry E)) : Measurable fun w : ι → S => pairSum E w := by
  unfold pairSum
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_) _
  split_ifs
  · exact measurable_const
  · exact hE.comp (f := fun w : ι → S => (w i, w j))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

end Pairs

/-! ### The loss by the new interactions -/

/-- If each factor `q x ≤ 1` loses at most `d x`, the product loses at most the sum. -/
theorem one_le_prod_add_sum {α : Type*} (t : Finset α) {q d : α → ℝ≥0∞} (hq : ∀ x, q x ≤ 1)
    (h : ∀ x, 1 ≤ q x + d x) : 1 ≤ ∏ x ∈ t, q x + ∑ x ∈ t, d x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    calc 1 ≤ q x * 1 + d x := by simpa using h x
      _ ≤ q x * (∏ y ∈ t, q y + ∑ y ∈ t, d y) + d x := by gcongr
      _ = q x * ∏ y ∈ t, q y + q x * ∑ y ∈ t, d y + d x := by rw [mul_add]
      _ ≤ q x * ∏ y ∈ t, q y + 1 * ∑ y ∈ t, d y + d x := by gcongr; exact hq x
      _ = q x * ∏ y ∈ t, q y + (d x + ∑ y ∈ t, d y) := by ring

theorem ofReal_exp_neg_sum {α : Type*} (t : Finset α) (g : α → ℝ) :
    ENNReal.ofReal (Real.exp (-∑ x ∈ t, g x)) = ∏ x ∈ t, ENNReal.ofReal (Real.exp (-g x)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

theorem ofReal_exp_neg_le_one {x : ℝ} (hx : 0 ≤ x) : ENNReal.ofReal (Real.exp (-x)) ≤ 1 :=
  ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hx))

/-- The Boltzmann factor of the old particles is at most that of all particles plus the loss. -/
theorem boltzmann_le {S : Type*} {E : S → S → ℝ} (hE0 : ∀ w w', 0 ≤ E w w')
    (hEs : ∀ w w', E w w' = E w' w) {d : S → S → ℝ≥0∞}
    (hd1 : ∀ w w', 1 ≤ ENNReal.ofReal (Real.exp (-E w w')) + d w w') {k r : ℕ}
    (u : Fin k → S) (v : Fin r → S) :
    ENNReal.ofReal (Real.exp (-pairSum E v)) ≤
      ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v))) +
        ((∑ a, ∑ i, d (u a) (v i)) +
          ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), d (u a) (u b)) *
          ENNReal.ofReal (Real.exp (-pairSum E v)) := by
  have hq : ∀ w w', ENNReal.ofReal (Real.exp (-E w w')) ≤ 1 := fun w w' =>
    ofReal_exp_neg_le_one (hE0 w w')
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (-∑ a, ∑ i, E (u a) (v i))) +
      ∑ a, ∑ i, d (u a) (v i) := by
    simp only [ofReal_exp_neg_sum]
    exact one_le_prod_add_sum _ (fun a => Finset.prod_le_one' fun i _ => hq _ _)
      fun a => one_le_prod_add_sum _ (fun i => hq _ _) fun i => hd1 _ _
  have h2 : 1 ≤ ENNReal.ofReal (Real.exp (-pairSum E u)) +
      ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), d (u a) (u b) := by
    simp only [pairSum_eq_sum_lt hEs, ofReal_exp_neg_sum]
    exact one_le_prod_add_sum _ (fun a => Finset.prod_le_one' fun i _ => hq _ _)
      fun a => one_le_prod_add_sum _ (fun i => hq _ _) fun i => hd1 _ _
  have hP : ENNReal.ofReal (Real.exp (-∑ a, ∑ i, E (u a) (v i))) ≤ 1 :=
    ofReal_exp_neg_le_one (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => hE0 _ _)
  have hsplit : ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v))) =
      ENNReal.ofReal (Real.exp (-pairSum E v)) * (ENNReal.ofReal (Real.exp (-pairSum E u)) *
        ENNReal.ofReal (Real.exp (-∑ a, ∑ i, E (u a) (v i)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add, pairSum_sum_elim hEs]
    congr 2
    ring
  rw [hsplit]
  generalize ENNReal.ofReal (Real.exp (-∑ a, ∑ i, E (u a) (v i))) = P1 at *
  generalize ENNReal.ofReal (Real.exp (-pairSum E u)) = P2 at *
  generalize ENNReal.ofReal (Real.exp (-pairSum E v)) = Q at *
  generalize ∑ a, ∑ i, d (u a) (v i) = D1 at *
  generalize ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), d (u a) (u b) = D2 at *
  have h3 : 1 ≤ P2 * P1 + (D1 + D2) := by
    calc 1 ≤ P1 * 1 + D1 := by simpa using h1
      _ ≤ P1 * (P2 + D2) + D1 := by gcongr
      _ = P2 * P1 + P1 * D2 + D1 := by ring
      _ ≤ P2 * P1 + 1 * D2 + D1 := by gcongr
      _ = P2 * P1 + (D1 + D2) := by ring
  calc Q = Q * 1 := (mul_one _).symm
    _ ≤ Q * (P2 * P1 + (D1 + D2)) := by gcongr
    _ = Q * (P2 * P1) + (D1 + D2) * Q := by ring

/-! ### Sorting the two partition functions -/

theorem loopTrace_one (k : ℕ) : loopTrace ν M (fun _ => 1) k =
    ∫⁻ u : Fin k → S, links M (finRotate k) u ∂(Measure.pi fun _ => ν) := by
  simp [loopTrace]

/-- The partition function sorted by the loop through one particle. -/
theorem part_sorted (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E))
    (n : ℕ) : (n : ℝ≥0∞) * part ν M E n =
      ∑ k ∈ Finset.Icc 1 n, ((n - k)! : ℝ≥0∞)⁻¹ * ∫⁻ v : Fin (n - k) → S,
        (∑ σ : Equiv.Perm (Fin (n - k)), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u *
            ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v)))
              ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) :=
  sorted_by_loop hM (fun _ _ _ w => ENNReal.ofReal (Real.exp (-pairSum E w)))
    (fun _ _ _ => ((measurable_pairSum hE).neg.exp).ennreal_ofReal)
    (fun _ _ _ _ _ _ e w => by rw [pairSum_comp]) n

/-- The new loop is integrated for fixed old particles. -/
theorem loop_insertion (hM : Measurable (Function.uncurry M))
    (hE0 : ∀ w w', 0 ≤ E w w') (hEs : ∀ w w', E w w' = E w' w)
    (hE : Measurable (Function.uncurry E))
    {d : S → S → ℝ≥0∞} (hd : Measurable (Function.uncurry d))
    (hd1 : ∀ w w', 1 ≤ ENNReal.ofReal (Real.exp (-E w w')) + d w w')
    {A : S → ℝ} (hA0 : ∀ w, 0 ≤ A w) {sk : ℝ≥0∞} {k r : ℕ}
    (hold : ∀ (a : Fin k) (w' : S),
      ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) w' ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (A w'))
    (hself : ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) (w b) ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * sk) (v : Fin r → S) :
    loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (Real.exp (-pairSum E v)) ≤
      ∫⁻ u : Fin k → S, links M (finRotate k) u *
        ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v))) ∂(Measure.pi fun _ => ν) +
      loopTrace ν M (fun _ => 1) k * (k * ENNReal.ofReal (∑ i, A (v i)) + sk) *
        ENNReal.ofReal (Real.exp (-pairSum E v)) := by
  set Q := ENNReal.ofReal (Real.exp (-pairSum E v)) with hQ
  have hl := measurable_links hM (finRotate k)
  have hm1 : ∀ (a : Fin k) (i : Fin r), Measurable fun u : Fin k → S =>
      links M (finRotate k) u * d (u a) (v i) := fun a i =>
    hl.mul (hd.comp (f := fun u : Fin k → S => (u a, v i))
      ((measurable_pi_apply a).prodMk measurable_const))
  have hm2 : ∀ a b : Fin k, Measurable fun u : Fin k → S =>
      links M (finRotate k) u * d (u a) (u b) := fun a b =>
    hl.mul (hd.comp (f := fun u : Fin k → S => (u a, u b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
  have hm1' : Measurable fun u : Fin k → S =>
      ∑ a, ∑ i, links M (finRotate k) u * d (u a) (v i) :=
    Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun i _ => hm1 a i
  have hm2' : Measurable fun u : Fin k → S =>
      ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), links M (finRotate k) u * d (u a) (u b) :=
    Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => hm2 a b
  have hm3 : Measurable fun u : Fin k → S =>
      (∑ a, ∑ i, links M (finRotate k) u * d (u a) (v i)) +
        ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b), links M (finRotate k) u * d (u a) (u b) :=
    hm1'.add hm2'
  have hI1 : ∫⁻ u : Fin k → S, ∑ a, ∑ i, links M (finRotate k) u * d (u a) (v i)
      ∂(Measure.pi fun _ => ν) ≤
      loopTrace ν M (fun _ => 1) k * (k * ENNReal.ofReal (∑ i, A (v i))) := by
    rw [lintegral_finset_sum _ fun a _ => Finset.measurable_fun_sum _ fun i _ => hm1 a i]
    calc _ ≤ ∑ _a : Fin k, loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (∑ i, A (v i)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [lintegral_finset_sum _ fun i _ => hm1 a i,
            ENNReal.ofReal_sum_of_nonneg fun i _ => hA0 _, Finset.mul_sum]
          exact Finset.sum_le_sum fun i _ => hold a (v i)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hI2 : ∫⁻ u : Fin k → S, ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
      links M (finRotate k) u * d (u a) (u b) ∂(Measure.pi fun _ => ν) ≤
      loopTrace ν M (fun _ => 1) k * sk := by
    rw [lintegral_finset_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => hm2 a b]
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) hself
    rw [lintegral_finset_sum _ fun b _ => hm2 a b]
  calc loopTrace ν M (fun _ => 1) k * Q
      = ∫⁻ u : Fin k → S, links M (finRotate k) u * Q ∂(Measure.pi fun _ => ν) := by
        rw [lintegral_mul_const _ hl, loopTrace_one]
    _ ≤ ∫⁻ u : Fin k → S, (links M (finRotate k) u *
          ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v))) +
        ((∑ a, ∑ i, links M (finRotate k) u * d (u a) (v i)) +
          ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
            links M (finRotate k) u * d (u a) (u b)) * Q) ∂(Measure.pi fun _ => ν) := by
        refine lintegral_mono fun u => ?_
        refine (mul_le_mul_right (boltzmann_le hE0 hEs hd1 u v) _).trans (le_of_eq ?_)
        simp only [← Finset.mul_sum]
        ring
    _ = ∫⁻ u : Fin k → S, links M (finRotate k) u *
          ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v))) ∂(Measure.pi fun _ => ν) +
        (∫⁻ u : Fin k → S, ∑ a, ∑ i, links M (finRotate k) u * d (u a) (v i)
            ∂(Measure.pi fun _ => ν) +
          ∫⁻ u : Fin k → S, ∑ a, ∑ b ∈ Finset.univ.filter (fun b => a < b),
            links M (finRotate k) u * d (u a) (u b) ∂(Measure.pi fun _ => ν)) * Q := by
        rw [lintegral_add_right _ (hm3.mul_const Q), lintegral_mul_const _ hm3,
          lintegral_add_right _ hm2']
    _ ≤ _ := by
        rw [mul_add (loopTrace ν M (fun _ => 1) k)]
        gcongr

/-- One term of the renewal inequality. -/
theorem renewal_term (hM : Measurable (Function.uncurry M))
    (hE0 : ∀ w w', 0 ≤ E w w') (hEs : ∀ w w', E w w' = E w' w)
    (hE : Measurable (Function.uncurry E))
    {d : S → S → ℝ≥0∞} (hd : Measurable (Function.uncurry d))
    (hd1 : ∀ w w', 1 ≤ ENNReal.ofReal (Real.exp (-E w w')) + d w w')
    {A : S → ℝ} (hA : Measurable A) (hA0 : ∀ w, 0 ≤ A w) {sk : ℝ≥0∞} {k : ℕ} (r : ℕ)
    (hold : ∀ (a : Fin k) (w' : S),
      ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) w' ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (A w'))
    (hself : ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) (w b) ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * sk) :
    loopTrace ν M (fun _ => 1) k * part ν M E r ≤
      (r ! : ℝ≥0∞)⁻¹ * ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u *
            ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v)))
              ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) +
        loopTrace ν M (fun _ => 1) k * (k * partMean ν M E A r + sk * part ν M E r) := by
  set T := loopTrace ν M (fun _ => 1) k with hT
  have hL : Measurable fun v : Fin r → S => ∑ σ : Equiv.Perm (Fin r), links M σ v :=
    Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ
  have hQ : Measurable fun v : Fin r → S => ENNReal.ofReal (Real.exp (-pairSum E v)) :=
    ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  have hB : Measurable fun v : Fin r → S => ENNReal.ofReal (∑ i, A (v i)) :=
    (Finset.measurable_fun_sum _ fun i _ => hA.comp (measurable_pi_apply i)).ennreal_ofReal
  have h1 : Measurable fun v : Fin r → S => (∑ σ : Equiv.Perm (Fin r), links M σ v) *
      ENNReal.ofReal (Real.exp (-pairSum E v)) := hL.mul hQ
  have h2 : Measurable fun v : Fin r → S => (∑ σ : Equiv.Perm (Fin r), links M σ v) *
      ENNReal.ofReal (Real.exp (-pairSum E v)) * ENNReal.ofReal (∑ i, A (v i)) := h1.mul hB
  have h3 : Measurable fun v : Fin r → S =>
      T * k * ((∑ σ : Equiv.Perm (Fin r), links M σ v) *
        ENNReal.ofReal (Real.exp (-pairSum E v)) * ENNReal.ofReal (∑ i, A (v i))) +
      T * sk * ((∑ σ : Equiv.Perm (Fin r), links M σ v) *
        ENNReal.ofReal (Real.exp (-pairSum E v))) := (h2.const_mul _).add (h1.const_mul _)
  have key : T * ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
        ENNReal.ofReal (Real.exp (-pairSum E v)) ∂(Measure.pi fun _ => ν) ≤
      ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ∫⁻ u : Fin k → S, links M (finRotate k) u *
            ENNReal.ofReal (Real.exp (-pairSum E (Sum.elim u v)))
              ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => ν) +
      (T * k * ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ENNReal.ofReal (Real.exp (-pairSum E v)) * ENNReal.ofReal (∑ i, A (v i))
            ∂(Measure.pi fun _ => ν) +
        T * sk * ∫⁻ v : Fin r → S, (∑ σ : Equiv.Perm (Fin r), links M σ v) *
          ENNReal.ofReal (Real.exp (-pairSum E v)) ∂(Measure.pi fun _ => ν)) := by
    rw [← lintegral_const_mul _ h1, ← lintegral_const_mul _ h1, ← lintegral_const_mul _ h2,
      ← lintegral_add_right _ (h1.const_mul _), ← lintegral_add_right _ h3]
    refine lintegral_mono fun v => ?_
    have := mul_le_mul_right (loop_insertion hM hE0 hEs hE hd hd1 hA0 hold hself v)
      (∑ σ : Equiv.Perm (Fin r), links M σ v)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rw [← hT]; ring
    · rw [← hT]; ring
  unfold part partMean
  refine le_trans (le_of_eq ?_) ((mul_le_mul_right key (r ! : ℝ≥0∞)⁻¹).trans (le_of_eq ?_))
  · ring
  · ring

/-- **Insertion of a loop.** Let `d(w,w')` bound the loss `1 - exp(-E(w,w'))`. If a path of a free
loop meets a given path `w'` with probability at most `A(w')`, and the paths of a free loop of length
`k` meet each other with total probability at most `s k`, then sorting the partition function of `n`
particles by the loop through one particle gives a renewal inequality. -/
theorem renewal_inequality (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w') (hEs : ∀ w w', E w w' = E w' w)
    {d : S → S → ℝ≥0∞} (hd : Measurable (Function.uncurry d))
    (hd1 : ∀ w w', 1 ≤ ENNReal.ofReal (Real.exp (-E w w')) + d w w')
    {A : S → ℝ} (hA : Measurable A) (hA0 : ∀ w, 0 ≤ A w) {s : ℕ → ℝ≥0∞} {K : ℕ}
    (hold : ∀ k, 1 ≤ k → k ≤ K → ∀ (a : Fin k) (w' : S),
      ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) w' ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * ENNReal.ofReal (A w'))
    (hself : ∀ k, 1 ≤ k → k ≤ K →
      ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b => a < b),
        ∫⁻ w : Fin k → S, links M (finRotate k) w * d (w a) (w b) ∂(Measure.pi fun _ => ν) ≤
        loopTrace ν M (fun _ => 1) k * s k) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (min n K), loopTrace ν M (fun _ => 1) k * part ν M E (n - k) ≤
      n * part ν M E n + ∑ k ∈ Finset.Icc 1 (min n K), loopTrace ν M (fun _ => 1) k *
        (k * partMean ν M E A (n - k) + s k * part ν M E (n - k)) := by
  rw [part_sorted hM hE]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_add_distrib.le.trans
    (add_le_add_left (Finset.sum_le_sum_of_subset
      (Finset.Icc_subset_Icc_right (min_le_left n K))) _))
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hkK : k ≤ K := hk2.trans (min_le_right n K)
  exact renewal_term hM hE0 hEs hE hd hd1 hA hA0 (n - k) (hold k hk1 hkK) (hself k hk1 hkK)

/-- The tangent of the exponential function at `m`, written without subtraction. -/
theorem exp_tangent {r m x : ℝ} (hr : 0 ≤ r) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (r * m)) + ENNReal.ofReal (Real.exp (r * m) * r) *
        ENNReal.ofReal x ≤
      ENNReal.ofReal (Real.exp (r * x)) + ENNReal.ofReal (Real.exp (r * m) * r) *
        ENNReal.ofReal m := by
  have h0 : 0 ≤ Real.exp (r * m) := (Real.exp_pos _).le
  have h1 : 0 ≤ Real.exp (r * m) * r := mul_nonneg h0 hr
  rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_add h0 (mul_nonneg h1 hx),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg h1 hm)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * x - r * m)) h0
  rw [← Real.exp_add, add_sub_cancel] at h2
  linarith

theorem prod_ofReal_exp {n : ℕ} (A : S → ℝ) (r : ℝ) (w : Fin n → S) :
    ∏ i, ENNReal.ofReal (Real.exp (r * A (w i))) =
      ENNReal.ofReal (Real.exp (r * ∑ i, A (w i))) := by
  rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]

/-- **Jensen's inequality** between the interacting and the free gas. -/
theorem exp_mean_mul_part_le (hM : Measurable (Function.uncurry M))
    (hE : Measurable (Function.uncurry E)) (hE0 : ∀ w w', 0 ≤ E w w')
    {A : S → ℝ} (hA : Measurable A) (hA0 : ∀ w, 0 ≤ A w) {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (h0 : part ν M E n ≠ 0) (h1 : part ν M E n ≠ ∞)
    (h2 : freePart ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) n ≠ ∞) :
    ENNReal.ofReal (Real.exp (r * (partMean ν M E A n / part ν M E n).toReal)) * part ν M E n ≤
      freePart ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) n := by
  set m := (partMean ν M E A n / part ν M E n).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hw : ∀ w : Fin n → S, 0 ≤ ∑ i, A (w i) := fun w => Finset.sum_nonneg fun i _ => hA0 _
  by_cases htop : partMean ν M E A n = ∞
  · have hm' : m = 0 := by rw [hm, htop, ENNReal.top_div_of_ne_top h1, ENNReal.toReal_top]
    rw [hm', mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    unfold part freePart
    gcongr with w
    rw [prod_ofReal_exp]
    exact (ofReal_exp_neg_le_one (pairSum_nonneg hE0 w)).trans
      (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hr (hw w))))
  have hmean : partMean ν M E A n = ENNReal.ofReal m * part ν M E n := by
    rw [hm, ENNReal.ofReal_toReal (ENNReal.div_ne_top htop h0), ENNReal.div_mul_cancel h0 h1]
  set c := ENNReal.ofReal (Real.exp (r * m) * r) with hc
  have hL : Measurable fun w : Fin n → S => (∑ π : Equiv.Perm (Fin n), links M π w) *
      ENNReal.ofReal (Real.exp (-pairSum E w)) :=
    (Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ).mul
      ((measurable_pairSum hE).neg.exp).ennreal_ofReal
  have hB : Measurable fun w : Fin n → S => ENNReal.ofReal (∑ i, A (w i)) :=
    (Finset.measurable_fun_sum _ fun i _ => hA.comp (measurable_pi_apply i)).ennreal_ofReal
  have hLB : Measurable fun w : Fin n → S => (∑ π : Equiv.Perm (Fin n), links M π w) *
      ENNReal.ofReal (Real.exp (-pairSum E w)) * ENNReal.ofReal (∑ i, A (w i)) := hL.mul hB
  have key : ENNReal.ofReal (Real.exp (r * m)) * part ν M E n + c * partMean ν M E A n ≤
      freePart ν M (fun w => ENNReal.ofReal (Real.exp (r * A w))) n +
        c * ENNReal.ofReal m * part ν M E n := by
    unfold part partMean freePart
    rw [mul_left_comm _ (n ! : ℝ≥0∞)⁻¹, mul_left_comm c (n ! : ℝ≥0∞)⁻¹,
      mul_left_comm _ (n ! : ℝ≥0∞)⁻¹, ← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul _ hL, ← lintegral_const_mul _ hLB, ← lintegral_const_mul _ hL,
      ← lintegral_add_right _ (hLB.const_mul _), ← lintegral_add_right _ (hL.const_mul _)]
    refine lintegral_mono fun w => ?_
    have ht := exp_tangent hr hm0 (hw w)
    have h1' := ofReal_exp_neg_le_one (pairSum_nonneg hE0 w)
    simp only [prod_ofReal_exp]
    rw [← hc] at ht
    generalize ENNReal.ofReal (Real.exp (-pairSum E w)) = Q at *
    generalize ∑ π : Equiv.Perm (Fin n), links M π w = L at *
    generalize ENNReal.ofReal (∑ i, A (w i)) = B at *
    generalize ENNReal.ofReal (Real.exp (r * ∑ i, A (w i))) = X at *
    generalize ENNReal.ofReal (Real.exp (r * m)) = Y at *
    calc Y * (L * Q) + c * (L * Q * B) = L * Q * (Y + c * B) := by ring
      _ ≤ L * Q * (X + c * ENNReal.ofReal m) := by gcongr
      _ = L * (Q * X) + c * ENNReal.ofReal m * (L * Q) := by ring
      _ ≤ L * (1 * X) + c * ENNReal.ofReal m * (L * Q) := by gcongr
      _ = L * X + c * ENNReal.ofReal m * (L * Q) := by rw [one_mul]
  rw [hmean, ← mul_assoc] at key
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h1)).1 key

/-- The interaction is repulsive. -/
theorem part_le_freePart (hE0 : ∀ w w', 0 ≤ E w w') (n : ℕ) :
    part ν M E n ≤ freePart ν M (fun _ => 1) n := by
  unfold part freePart
  gcongr with w
  rw [Finset.prod_const_one]
  exact ofReal_exp_neg_le_one (pairSum_nonneg hE0 w)

/-- The recursion of the free partition functions. -/
theorem freePart_recursion (hM : Measurable (Function.uncurry M)) {f : S → ℝ≥0∞}
    (hf : Measurable f) (n : ℕ) :
    n * freePart ν M f n = ∑ k ∈ Finset.Icc 1 n, loopTrace ν M f k * freePart ν M f (n - k) := by
  have hprod : ∀ (ι : Type) [Fintype ι], Measurable fun w : ι → S => ∏ i, f (w i) := fun ι _ =>
    Finset.measurable_fun_prod _ fun i _ => hf.comp (measurable_pi_apply i)
  refine (sorted_by_loop hM (fun _ _ _ w => ∏ i, f (w i)) (fun ι _ _ => hprod ι)
    (fun _ _ _ _ _ _ e w => Equiv.prod_comp e fun i => f (w i)) n).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hloop : ∀ v : Fin (n - k) → S, ∫⁻ u : Fin k → S, links M (finRotate k) u *
      ∏ i, f ((Sum.elim u v : Fin k ⊕ Fin (n - k) → S) i) ∂(Measure.pi fun _ => ν) =
        loopTrace ν M f k * ∏ i, f (v i) := by
    intro v
    unfold loopTrace
    have hm : Measurable fun u : Fin k → S => links M (finRotate k) u * ∏ i, f (u i) :=
      (measurable_links hM _).mul (hprod _)
    rw [← lintegral_mul_const _ hm]
    refine lintegral_congr fun u => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring
  have hL : Measurable fun v : Fin (n - k) → S =>
      (∑ σ : Equiv.Perm (Fin (n - k)), links M σ v) * ∏ i, f (v i) :=
    (Finset.measurable_fun_sum _ fun σ _ => measurable_links hM σ).mul (hprod _)
  simp only [hloop]
  unfold freePart
  rw [mul_left_comm, ← lintegral_const_mul _ hL]
  congr 1
  refine lintegral_congr fun v => ?_
  ring

/-- A bound for all loops with factors gives a bound for the free gas with factors. -/
theorem freePart_le_pow_mul (hM : Measurable (Function.uncurry M)) {f : S → ℝ≥0∞}
    (hf : Measurable f) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ k, 1 ≤ k → loopTrace ν M f k ≤ C ^ k * loopTrace ν M (fun _ => 1) k) (n : ℕ) :
    freePart ν M f n ≤ C ^ n * freePart ν M (fun _ => 1) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [freePart]
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    refine (ENNReal.mul_le_mul_iff_right hn0 (ENNReal.natCast_ne_top n)).1 ?_
    rw [mul_left_comm, freePart_recursion hM hf, freePart_recursion hM measurable_const,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
    calc loopTrace ν M f k * freePart ν M f (n - k)
        ≤ (C ^ k * loopTrace ν M (fun _ => 1) k) *
            (C ^ (n - k) * freePart ν M (fun _ => 1) (n - k)) :=
          mul_le_mul' (h k hk1) (ih (n - k) (by omega))
      _ = C ^ (k + (n - k)) * (loopTrace ν M (fun _ => 1) k *
            freePart ν M (fun _ => 1) (n - k)) := by ring
      _ = _ := by rw [Nat.add_sub_cancel' hk2]

end BoseGas2D.Gas
