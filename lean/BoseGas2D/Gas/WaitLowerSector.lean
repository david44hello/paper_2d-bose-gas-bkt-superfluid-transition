-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitLowerSite

/-!
# One particle that waits once

The part of the gas with a waiting state in which one particle waits during one interval of the time is a
multiple of the open system. The interval can begin at many times, and the waiting particle can have any
label.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitLower

open Chessboard
open LoopBounds (pheat measurable_pheat)

variable {v : ℝ → ℝ≥0∞} {L h θ : ℝ} {m n : ℕ} {G₁ G₂ : Plane → ℝ≥0∞}

/-! ### The two parts of a step -/

/-- Whether some particle waits. -/
def someOut (Y : Fin n → WaitSite) : Bool := decide (∃ i, (Y i).isRight = true)

theorem measurable_isRight : Measurable (Sum.isRight : WaitSite → Bool) :=
  measurable_fun_sum measurable_const measurable_const

theorem measurable_someOut : Measurable (someOut : (Fin n → WaitSite) → Bool) := by
  have h1 : MeasurableSet {Y : Fin n → WaitSite | ∃ i, (Y i).isRight = true} := by
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    exact (measurable_isRight.comp (measurable_pi_apply i)) (measurableSet_singleton true)
  refine measurable_to_bool ?_
  convert! h1 using 1
  ext Y
  simp [someOut]

theorem someOut_perm (π : Equiv.Perm (Fin n)) (Y : Fin n → WaitSite) :
    someOut (Y ∘ π) = someOut Y := by
  unfold someOut
  congr 1
  exact propext ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨i, hi⟩ => ⟨π.symm i, by simpa using hi⟩⟩

theorem someOut_allIn (Q : Fin n → Plane) : someOut (allIn Q) = false := by
  simp [someOut, allIn]

theorem someOut_oneOut (R : Fin n → Plane) : someOut (oneOut R) = true := by
  simp only [someOut, decide_eq_true_eq]
  exact ⟨0, rfl⟩

/-- The part of the step that begins with a waiting particle, or without one. -/
def part2 (D : StepData v L h G₁ G₂) (θ : ℝ) (m n : ℕ) (c : Bool) : Ker (siteM L n) :=
  ⟨fun Y Z => if someOut Y = c then (wk D θ m n).1 Y Z else 0, by
    refine Measurable.ite ?_ (wk D θ m n).2 measurable_const
    exact (measurable_someOut.comp measurable_fst) (measurableSet_singleton c)⟩

theorem part2_apply (D : StepData v L h G₁ G₂) (c : Bool) (Y Z : Fin n → WaitSite) :
    (part2 D θ m n c).1 Y Z = if someOut Y = c then (wk D θ m n).1 Y Z else 0 := rfl

theorem equi_part2 (D : StepData v L h G₁ G₂) (c : Bool) : Equi (part2 D θ m n c) := by
  intro π Y Z
  rw [part2_apply, part2_apply, someOut_perm, equi_wk D π Y Z]

theorem part2_allIn (D : StepData v L h G₁ G₂) (Q : Fin n → Plane) (Z : Fin n → WaitSite) :
    (part2 D θ m n false).1 (allIn Q) Z = (wk D θ m n).1 (allIn Q) Z := by
  rw [part2_apply, someOut_allIn, ite_eq_left rfl]

theorem part2_oneOut (D : StepData v L h G₁ G₂) (R : Fin n → Plane) (Z : Fin (n + 1) → WaitSite) :
    (part2 D θ m (n + 1) true).1 (oneOut R) Z = (wk D θ m (n + 1)).1 (oneOut R) Z := by
  rw [part2_apply, someOut_oneOut, ite_eq_left rfl]

/-! ### Lower bounds -/

theorem measurable_mulKer {S : Type*} [MeasurableSpace S] {ν : Measure S} (A B : Ker ν) (x z : S) :
    Measurable fun y => A.1 x y * B.1 y z :=
  (A.measurable_comp measurable_const measurable_id).mul
    (B.measurable_comp measurable_id measurable_const)

/-- All particles are on the torus at all times. -/
theorem le_kp_allIn (D : StepData v L h G₁ G₂) (Q' : Fin n → Plane) : ∀ (M : ℕ) (Q : Fin n → Plane),
    (kp (gk D.hv L h m n) M).1 Q Q' ≤ (kp (part2 D θ m n false) M).1 (allIn Q) (allIn Q')
  | 0, Q => by
    rw [kp_zero, kp_zero, part2_allIn, wk_allIn]
  | M + 1, Q => by
    rw [kp_succ, kp_succ, mul_apply, mul_apply]
    refine le_trans (lintegral_mono fun W => ?_) (lintegral_allIn_le L n (measurable_mulKer _ _ _ _))
    refine mul_le_mul' ?_ (le_kp_allIn D Q' M W)
    rw [part2_allIn, wk_allIn]

/-- The particle `0` waits and leaves the state in the last step. -/
theorem le_kp_oneOut (D : StepData v L h G₁ G₂) (Q : Fin (n + 1) → Plane) :
    ∀ (b : ℕ) (R : Fin n → Plane), ENNReal.ofReal θ ^ b *
      (startAmp L h G₂ (Q 0) * (kp (gk D.hv L h m n) b).1 R (tailC Q)) ≤
        (kp (part2 D θ m (n + 1) true) b).1 (oneOut R) (allIn Q)
  | 0, R => by
    rw [kp_zero, kp_zero, part2_oneOut, wk_leave, pow_zero, one_mul]
  | b + 1, R => by
    rw [kp_succ, kp_succ, mul_apply, mul_apply]
    refine le_trans ?_ (lintegral_oneOut_le L n (measurable_mulKer _ _ _ _))
    rw [← mul_assoc, ← lintegral_const_mul _ (measurable_mulKer _ _ _ _)]
    refine lintegral_mono fun R' => ?_
    rw [part2_oneOut, wk_oneOut]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (le_kp_oneOut D Q b R') _)
    ring

/-- All particles are on the torus, and one of them goes to the state in the last step. -/
theorem le_kp_enter (D : StepData v L h G₁ G₂) (π : Equiv.Perm (Fin (n + 1))) (M : ℕ)
    (Q : Fin (n + 1) → Plane) (R : Fin n → Plane) :
    ∫⁻ Q', (kp (gk D.hv L h m (n + 1)) M).1 Q Q' * (wt v L h m Q' *
        (G₁ ((Q' ∘ ⇑π⁻¹) 0) * ENNReal.ofReal θ * (freeT L h n).1 (tailC (Q' ∘ ⇑π⁻¹)) R))
          ∂confM L (n + 1) ≤
      (kp (part2 D θ m (n + 1) false) (M + 1)).1 (allIn Q) (oneOut R ∘ π) := by
  rw [kp_succ', mul_apply]
  refine le_trans (lintegral_mono fun Q' => ?_) (lintegral_allIn_le L (n + 1) (measurable_mulKer _ _ _ _))
  refine mul_le_mul' (le_kp_allIn D Q' M Q) (le_of_eq ?_)
  rw [part2_allIn, (equi_wk D).apply_perm π (allIn Q') (oneOut R)]
  rw [show allIn Q' ∘ ⇑π⁻¹ = allIn (Q' ∘ ⇑π⁻¹) from rfl, wk_enter, wt_perm D.hv]

/-- **One waiting interval gives the open system.** -/
theorem le_lintegral_oneOut (D : StepData v L h G₁ G₂) (π : Equiv.Perm (Fin (n + 1))) (M α : ℕ) :
    ENNReal.ofReal θ ^ (α + 1) * phi D.hv L h m π M α G₁ (startAmp L h G₂) ≤
      ∫⁻ R, (kp (part2 D θ m (n + 1) true) α * kp (part2 D θ m (n + 1) false) (M + 1)).1
        (oneOut R) (oneOut R ∘ π) ∂confM L n := by
  set g := gk D.hv L h m n with hg
  set G := gk D.hv L h m (n + 1) with hG
  have hs : Measurable (startAmp L h G₂) := measurable_startAmp L h D.hG₂
  have hperm : Measurable fun Q : Fin (n + 1) → Plane => Q ∘ ⇑π⁻¹ := measurable_comp_perm π⁻¹
  have hperm0 : Measurable fun Q : Fin (n + 1) → Plane => (Q ∘ ⇑π⁻¹) 0 :=
    (measurable_pi_apply 0).comp hperm
  have h1 : ∀ R : Fin n → Plane,
      ∫⁻ Q, (ENNReal.ofReal θ ^ α * (startAmp L h G₂ (Q 0) * (kp g α).1 R (tailC Q))) *
        ∫⁻ Q', (kp G M).1 Q Q' * (wt v L h m Q' * (G₁ ((Q' ∘ ⇑π⁻¹) 0) * ENNReal.ofReal θ *
          (freeT L h n).1 (tailC (Q' ∘ ⇑π⁻¹)) R)) ∂confM L (n + 1) ∂confM L (n + 1) ≤
      (kp (part2 D θ m (n + 1) true) α * kp (part2 D θ m (n + 1) false) (M + 1)).1
        (oneOut R) (oneOut R ∘ π) := by
    intro R
    rw [mul_apply]
    refine le_trans (lintegral_mono fun Q => ?_)
      (lintegral_allIn_le L (n + 1) (measurable_mulKer _ _ _ _))
    exact mul_le_mul' (le_kp_oneOut D Q α R) (le_kp_enter D π M Q R)
  refine le_trans (le_of_eq ?_) (lintegral_mono h1)
  rw [lintegral_triple (f := fun (R : Fin n → Plane) (Q : Fin (n + 1) → Plane) =>
      ENNReal.ofReal θ ^ α * (startAmp L h G₂ (Q 0) * (kp g α).1 R (tailC Q)))
    (k := fun (Q' : Fin (n + 1) → Plane) (R : Fin n → Plane) =>
      wt v L h m Q' * (G₁ ((Q' ∘ ⇑π⁻¹) 0) * ENNReal.ofReal θ *
        (freeT L h n).1 (tailC (Q' ∘ ⇑π⁻¹)) R)) ?_ (kp G M).2 ?_]
  · have hm : Measurable fun z : (Fin (n + 1) → Plane) × (Fin (n + 1) → Plane) =>
        startAmp L h G₂ (z.1 0) * G₁ ((z.2 ∘ ⇑π⁻¹) 0) * midW D.hv L h m π M α z :=
      ((hs.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
        (D.hG₁.comp (hperm0.comp measurable_snd))).mul (measurable_midW D.hv L h m π M α)
    rw [phi, ← lintegral_const_mul _ hm]
    refine lintegral_congr fun z => ?_
    have h3 : ∀ R : Fin n → Plane, wt v L h m z.2 * (G₁ ((z.2 ∘ ⇑π⁻¹) 0) * ENNReal.ofReal θ *
        (freeT L h n).1 (tailC (z.2 ∘ ⇑π⁻¹)) R) *
          (ENNReal.ofReal θ ^ α * (startAmp L h G₂ (z.1 0) * (kp g α).1 R (tailC z.1))) =
        (wt v L h m z.2 * G₁ ((z.2 ∘ ⇑π⁻¹) 0) * ENNReal.ofReal θ ^ (α + 1) *
          startAmp L h G₂ (z.1 0)) *
        ((freeT L h n).1 (tailC (z.2 ∘ ⇑π⁻¹)) R * (kp g α).1 R (tailC z.1)) := fun R => by ring
    simp_rw [h3]
    rw [lintegral_const_mul _ (measurable_mulKer _ _ _ _), ← mul_apply, midW]
    ring
  · refine measurable_const.mul ((hs.comp ((measurable_pi_apply 0).comp measurable_snd)).mul ?_)
    exact (kp g α).measurable_comp measurable_fst (measurable_tailC.comp measurable_snd)
  · refine ((measurable_wt D.hv L h m (n + 1)).comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact (D.hG₁.comp (hperm0.comp measurable_fst)).mul_const _
    · exact (freeT L h n).measurable_comp
        (measurable_tailC.comp (hperm.comp measurable_fst)) measurable_snd

/-! ### The label of the waiting particle -/

/-- The particle `i` waits and no other one. -/
def OnlyOut (i : Fin n) (Y : Fin n → WaitSite) : Prop := ∀ k, (Y k).isRight = true ↔ k = i

theorem measurableSet_onlyOut (i : Fin n) : MeasurableSet {Y : Fin n → WaitSite | OnlyOut i Y} := by
  unfold OnlyOut
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun k => ?_
  have h1 : MeasurableSet {Y : Fin n → WaitSite | (Y k).isRight = true} :=
    (measurable_isRight.comp (measurable_pi_apply k)) (measurableSet_singleton true)
  by_cases hk : k = i
  · have h2 : {Y : Fin n → WaitSite | (Y k).isRight = true ↔ k = i} =
        {Y | (Y k).isRight = true} := by
      ext Y
      simp only [mem_ofPred_eq, hk, iff_true]
    rw [h2]
    exact h1
  · have h2 : {Y : Fin n → WaitSite | (Y k).isRight = true ↔ k = i} =
        {Y | (Y k).isRight = true}ᶜ := by
      ext Y
      simp only [mem_ofPred_eq, mem_compl_iff, hk, iff_false]
    rw [h2]
    exact h1.compl

theorem onlyOut_oneOut (R : Fin n → Plane) : OnlyOut 0 (oneOut R) := by
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [oneOut]
  · simp [oneOut, allIn]

theorem onlyOut_comp (i : Fin (n + 1)) (Y : Fin (n + 1) → WaitSite) :
    OnlyOut 0 (Y ∘ ⇑(Equiv.swap 0 i)) ↔ OnlyOut i Y := by
  constructor
  · intro H k
    have h1 := H (Equiv.swap 0 i k)
    rw [Function.comp_apply, Equiv.swap_apply_self] at h1
    rw [h1, ← Equiv.eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  · intro H k
    rw [Function.comp_apply, H, ← Equiv.eq_symm_apply, Equiv.symm_swap,
      Equiv.swap_apply_right]

open Classical in
theorem sum_onlyOut_le (F : (Fin n → WaitSite) → ℝ≥0∞) (Y : Fin n → WaitSite) :
    ∑ i, (if OnlyOut i Y then F Y else 0) ≤ F Y := by
  by_cases h : ∃ i, OnlyOut i Y
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro i' _ hne
      refine ite_eq_right fun hi' => hne ?_
      exact (hi i').1 ((hi' i').2 rfl)
    · exact fun hn => absurd (Finset.mem_univ i) hn
  · push Not at h
    refine (Finset.sum_eq_zero fun i _ => ite_eq_right (h i)).trans_le zero_le

/-- **The choice of the label.** -/
theorem label_le (C : Ker (siteM L (n + 1))) (hC : Equi C) :
    ((n + 1 : ℕ) : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin (n + 1)),
        ∫⁻ R, C.1 (oneOut R) (oneOut R ∘ π) ∂confM L n ≤
      ∑ π : Equiv.Perm (Fin (n + 1)), permTrace π C := by
  classical
  have hπ : ∀ π : Equiv.Perm (Fin (n + 1)),
      Measurable fun Y : Fin (n + 1) → WaitSite => C.1 Y (Y ∘ π) := fun π =>
    C.measurable_comp measurable_id (measurable_comp_perm π)
  set F : (Fin (n + 1) → WaitSite) → ℝ≥0∞ := fun Y =>
    ∑ π : Equiv.Perm (Fin (n + 1)), C.1 Y (Y ∘ π) with hF
  have hFm : Measurable F := Finset.measurable_fun_sum _ fun π _ => hπ π
  have hFσ : ∀ (σ : Equiv.Perm (Fin (n + 1))) Y, F (Y ∘ σ) = F Y := by
    intro σ Y
    refine Eq.trans ?_ (Equiv.sum_comp (MulAut.conj σ).toEquiv fun π => C.1 Y (Y ∘ π))
    refine Finset.sum_congr rfl fun π _ => ?_
    have h : (Y ∘ ⇑σ) ∘ ⇑π = (Y ∘ ⇑((MulAut.conj σ).toEquiv π)) ∘ ⇑σ := by
      funext i
      simp [MulAut.conj_apply]
    rw [h, hC σ Y]
  have hW : ∀ i, Measurable fun Y : Fin (n + 1) → WaitSite => if OnlyOut i Y then F Y else 0 :=
    fun i => Measurable.ite (measurableSet_onlyOut i) hFm measurable_const
  have h1 : ∀ i, ∫⁻ R, F (oneOut R) ∂confM L n ≤
      ∫⁻ Y, (if OnlyOut i Y then F Y else 0) ∂siteM L (n + 1) := by
    intro i
    have h2 : ∀ Y : Fin (n + 1) → WaitSite, (if OnlyOut i Y then F Y else 0) =
        (fun Y => if OnlyOut 0 Y then F Y else 0) (Y ∘ ⇑(Equiv.swap 0 i)) := by
      intro Y
      simp only [onlyOut_comp, hFσ]
    simp_rw [h2]
    rw [lintegral_perm (Equiv.swap 0 i) (hW 0)]
    refine le_trans (le_of_eq ?_) (lintegral_oneOut_le L n (hW 0))
    refine lintegral_congr fun R => ?_
    rw [ite_eq_left (onlyOut_oneOut R)]
  have hO : ∫⁻ R, F (oneOut R) ∂confM L n = ∑ π : Equiv.Perm (Fin (n + 1)),
      ∫⁻ R, C.1 (oneOut R) (oneOut R ∘ π) ∂confM L n :=
    lintegral_finsetSum _ fun π _ => (hπ π).comp measurable_oneOut
  calc ((n + 1 : ℕ) : ℝ≥0∞) * ∑ π : Equiv.Perm (Fin (n + 1)),
        ∫⁻ R, C.1 (oneOut R) (oneOut R ∘ π) ∂confM L n
      = ∑ _i : Fin (n + 1), ∫⁻ R, F (oneOut R) ∂confM L n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hO]
    _ ≤ ∑ i : Fin (n + 1), ∫⁻ Y, (if OnlyOut i Y then F Y else 0) ∂siteM L (n + 1) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = ∫⁻ Y, ∑ i : Fin (n + 1), (if OnlyOut i Y then F Y else 0) ∂siteM L (n + 1) :=
        (lintegral_finsetSum _ fun i _ => hW i).symm
    _ ≤ ∫⁻ Y, F Y ∂siteM L (n + 1) := lintegral_mono fun Y => sum_onlyOut_le F Y
    _ = _ := lintegral_finsetSum _ fun π _ => hπ π

/-! ### The time of the waiting interval -/

/-- The word with one waiting interval of `α + 1` slices after `i + 1` other ones. -/
def word (α i k : ℕ) : Bool := decide (i + 1 ≤ k ∧ k < i + α + 2)

theorem rightProd_word {K : Type*} [Semigroup K] (T : Bool → K) (α i c : ℕ) :
    rightProd (i + (α + c + 1) + 1) (fun k => T (word α i k)) =
      kp (T false) i * (kp (T true) α * kp (T false) c) := by
  rw [rightProd_add, rightProd_add]
  congr 1
  · refine rightProd_congr fun k hk => ?_
    rw [word, decide_eq_false (by omega)]
  · congr 1
    · refine rightProd_congr fun k hk => ?_
      rw [word, decide_eq_true (by omega)]
    · refine rightProd_congr fun k hk => ?_
      rw [word, decide_eq_false (by omega)]

theorem word_injective {α i α' i' j : ℕ} (h1 : i + α + 2 ≤ j) (h2 : i' + α' + 2 ≤ j)
    (H : ∀ k ≤ j, word α i k = word α' i' k) : α = α' ∧ i = i' := by
  simp only [word, decide_eq_decide] at H
  have a1 := H (i + 1) (by omega)
  have a2 := H (i' + 1) (by omega)
  have a3 := H (i + α + 1) (by omega)
  have a4 := H (i' + α' + 1) (by omega)
  have a5 := H (i + α + 2) (by omega)
  have a6 := H (i' + α' + 2) (by omega)
  omega

/-- **The choice of the time.** For every length `α + 1` in the set `s` the waiting interval can begin at
`M + 1` times, and all these parts are disjoint. -/
theorem words_le (D : StepData v L h G₁ G₂) (π : Equiv.Perm (Fin n)) (j : ℕ) (s : Finset ℕ)
    (M : ℕ → ℕ) (hM : ∀ α ∈ s, M α + α + 2 = j) :
    ∑ α ∈ s, ((M α + 1 : ℕ) : ℝ≥0∞) * permTrace π
        (kp (part2 D θ m n true) α * kp (part2 D θ m n false) (M α + 1)) ≤
      permTrace π (kp (wk D θ m n) j) := by
  set T := part2 D θ m n with hT
  have hπ : ∀ A : Ker (siteM L n), Measurable fun Y : Fin n → WaitSite => A.1 Y (Y ∘ π) := fun A =>
    A.measurable_comp measurable_id (measurable_comp_perm π)
  set S : Finset ((_ : ℕ) × ℕ) := s.sigma fun α => Finset.range (M α + 1) with hS
  have h1 : ∀ Y Z, ∑ x ∈ S, (rightProd j fun k => T (word x.1 x.2 k)).1 Y Z ≤
      (kp (wk D θ m n) j).1 Y Z := by
    refine fun Y Z => sum_words_le S (fun x k => word x.1 x.2 k) ?_ someOut (wk D θ m n) T
      (fun c Y Z => rfl) Y Z
    rintro ⟨α, i⟩ hx ⟨α', i'⟩ hx' H
    rw [hS, Finset.mem_sigma, Finset.mem_range] at hx hx'
    have h2 := hM α hx.1
    have h3 := hM α' hx'.1
    have h4 : i < M α + 1 := hx.2
    have h5 : i' < M α' + 1 := hx'.2
    obtain ⟨rfl, rfl⟩ := word_injective (α := α) (i := i) (α' := α') (i' := i') (j := j)
      (by omega) (by omega) H
    rfl
  have h6 : ∀ α ∈ s, ∀ i ∈ Finset.range (M α + 1),
      permTrace π (rightProd j fun k => T (word α i k)) =
        permTrace π (kp (T true) α * kp (T false) (M α + 1)) := by
    intro α hα i hi
    have h2 := hM α hα
    rw [Finset.mem_range] at hi
    obtain ⟨c, hc⟩ : ∃ c, M α = c + i := ⟨M α - i, by omega⟩
    rw [show j = i + (α + c + 1) + 1 by omega, rightProd_word, permTrace_mul_comm π
      ((equi_part2 D false).kp i), mul_assoc, ← kp_add, hc]
  calc ∑ α ∈ s, ((M α + 1 : ℕ) : ℝ≥0∞) * permTrace π (kp (T true) α * kp (T false) (M α + 1))
      = ∑ x ∈ S, permTrace π (rightProd j fun k => T (word x.1 x.2 k)) := by
        rw [hS, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [Finset.sum_congr rfl (h6 α hα), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∫⁻ Y, ∑ x ∈ S, (rightProd j fun k => T (word x.1 x.2 k)).1 Y (Y ∘ π) ∂siteM L n :=
        (lintegral_finsetSum _ fun x _ => hπ _).symm
    _ ≤ _ := lintegral_mono fun Y => h1 Y _

/-- **Lower bound for the gas with a waiting state** by the open systems. -/
theorem le_waitTrace (D : StepData v L h G₁ G₂) (θ : ℝ) (m n j : ℕ) (s : Finset ℕ) (M : ℕ → ℕ)
    (hM : ∀ α ∈ s, M α + α + 2 = j) :
    ∑ α ∈ s, ((M α + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal θ ^ (α + 1) * ((n ! : ℝ≥0∞)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), phi D.hv L h m π (M α) α G₁ (startAmp L h G₂))) ≤
      waitTrace v L h θ G₁ G₂ m (n + 1) j := by
  set T := part2 D θ m (n + 1) with hT
  have hfac : ((n + 1)! : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) = (n ! : ℝ≥0∞)⁻¹ := by
    have h0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inl h0)
      (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top _), one_mul]
  have h1 : ∀ α, ENNReal.ofReal θ ^ (α + 1) *
      ∑ π : Equiv.Perm (Fin (n + 1)), phi D.hv L h m π (M α) α G₁ (startAmp L h G₂) ≤
      ∑ π : Equiv.Perm (Fin (n + 1)), ∫⁻ R, (kp (T true) α * kp (T false) (M α + 1)).1
        (oneOut R) (oneOut R ∘ π) ∂confM L n := by
    intro α
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun π _ => le_lintegral_oneOut D π (M α) α
  have h2 : ∀ α, ((n + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal θ ^ (α + 1) *
      ∑ π : Equiv.Perm (Fin (n + 1)), phi D.hv L h m π (M α) α G₁ (startAmp L h G₂)) ≤
      ∑ π : Equiv.Perm (Fin (n + 1)), permTrace π (kp (T true) α * kp (T false) (M α + 1)) :=
    fun α => (mul_le_mul_right (h1 α) _).trans
      (label_le _ (((equi_part2 D true).kp α).mul ((equi_part2 D false).kp _)))
  rw [waitTrace_eq D]
  calc _ = ((n + 1)! : ℝ≥0∞)⁻¹ * ∑ α ∈ s, ((M α + 1 : ℕ) : ℝ≥0∞) * (((n + 1 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal θ ^ (α + 1) *
          ∑ π : Equiv.Perm (Fin (n + 1)), phi D.hv L h m π (M α) α G₁ (startAmp L h G₂))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← hfac]
        ring
    _ ≤ ((n + 1)! : ℝ≥0∞)⁻¹ * ∑ α ∈ s, ((M α + 1 : ℕ) : ℝ≥0∞) *
        ∑ π : Equiv.Perm (Fin (n + 1)), permTrace π (kp (T true) α * kp (T false) (M α + 1)) :=
        mul_le_mul_right (Finset.sum_le_sum fun α _ => mul_le_mul_right (h2 α) _) _
    _ = ((n + 1)! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)), ∑ α ∈ s,
        ((M α + 1 : ℕ) : ℝ≥0∞) * permTrace π (kp (T true) α * kp (T false) (M α + 1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum fun π _ => words_le D π j s M hM) _

end BoseGas2D.Gas.WaitLower
