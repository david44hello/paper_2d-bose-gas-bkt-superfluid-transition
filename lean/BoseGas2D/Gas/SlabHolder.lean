-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SlabTrace

/-!
# Hölder's inequality for a slab

The factor of the potential at the beginning of every step is split into two halves, one at each end.
This makes the kernels symmetric and changes the weight by a bounded factor at the two ends of the
slab only. Then the chessboard estimate applies.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

open Chessboard

variable {n : ℕ} {L h : ℝ}

/-- The differences along a cycle, summed over the first `M` places. -/
theorem sum_slab_le {J : ℕ} (hJ : 0 < J) {M : ℕ} (hM : M ≤ J) (D : Fin J → ℝ) {B : ℝ}
    (hB : ∀ i, |D i| ≤ B) :
    ∑ i : Fin J, (if (i : ℕ) < M then D i - D (finRotate J i) else 0) ≤ 2 * B := by
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
  set y : ℕ → ℝ := fun k => D (Fin.ofNat (m + 1) k) with hy
  have h1 : ∀ i : Fin (m + 1), (if (i : ℕ) < M then D i - D (finRotate (m + 1) i) else 0) =
      (fun k : ℕ => if k < M then y k - y (k + 1) else 0) i := by
    intro i
    have h2 : Fin.ofNat (m + 1) (i : ℕ) = i := Fin.ofNat_val_eq_self i
    have h3 : Fin.ofNat (m + 1) ((i : ℕ) + 1) = finRotate (m + 1) i := by
      ext
      rw [finRotate_apply]
      simp [Fin.val_add]
    simp only [hy, h2, h3]
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < M then y k - y (k + 1) else 0) (m + 1),
    ← Finset.sum_filter]
  have h4 : (Finset.range (m + 1)).filter (fun k => k < M) = Finset.range M := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h4, Finset.sum_range_sub']
  have h5 := abs_le.1 (hB (Fin.ofNat (m + 1) 0))
  have h6 := abs_le.1 (hB (Fin.ofNat (m + 1) M))
  simp only [hy]
  linarith [h5.2, h6.1]

/-- The kernel with one half of the potential at each end. -/
def halfK (L h : ℝ) (V : (Fin n → Plane) → ℝ) (X Y : Fin n → Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-h / 2 * V X)) * ((n ! : ℝ≥0∞)⁻¹ * closeK L h X Y) *
    ENNReal.ofReal (Real.exp (-h / 2 * V Y))

theorem halfK_comm (L h : ℝ) (V : (Fin n → Plane) → ℝ) (X Y : Fin n → Plane) :
    halfK L h V X Y = halfK L h V Y X := by
  unfold halfK
  rw [closeK_comm L h X Y]
  ring

theorem measurable_halfK (hL : 0 < L) (hh : 0 < h) {V : (Fin n → Plane) → ℝ} (hV : Measurable V) :
    Measurable (Function.uncurry (halfK L h V)) := by
  have hm : Measurable fun X => ENNReal.ofReal (Real.exp (-h / 2 * V X)) :=
    (Real.measurable_exp.comp (hV.const_mul _)).ennreal_ofReal
  unfold halfK Function.uncurry
  exact ((hm.comp measurable_fst).mul
    ((measurable_closeK hL hh measurable_fst measurable_snd).const_mul _)).mul (hm.comp measurable_snd)

/-- The product of the kernels along a cycle. -/
theorem prod_halfK {J : ℕ} (V : Fin J → (Fin n → Plane) → ℝ) (x : Fin J → Fin n → Plane) :
    ∏ i, halfK L h (V i) (x i) (x (finRotate J i)) =
      (∏ i, (n ! : ℝ≥0∞)⁻¹ * closeK L h (x i) (x (finRotate J i))) *
        ENNReal.ofReal (Real.exp (∑ i, (-h / 2 * V i (x i) + -h / 2 * V i (x (finRotate J i))))) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, halfK]
  ring

theorem prod_symKer (hL : 0 < L) (hh : 0 < h) {J : ℕ} {V : Fin J → (Fin n → Plane) → ℝ}
    (hE : ∀ i, Measurable fun X => ENNReal.ofReal (Real.exp (-h * V i X)))
    (x : Fin J → Fin n → Plane) :
    ∏ i, (symKer hL hh (hE i)).1 (x i) (x (finRotate J i)) =
      (∏ i, (n ! : ℝ≥0∞)⁻¹ * closeK L h (x i) (x (finRotate J i))) *
        ENNReal.ofReal (Real.exp (∑ i, -h * V i (x i))) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [symKer_apply]
  ring

/-- With one potential the two kernels have the same trace. -/
theorem cyclicTrace_halfK (hL : 0 < L) (hh : 0 < h) (J : ℕ) {V : (Fin n → Plane) → ℝ}
    (hE : Measurable fun X => ENNReal.ofReal (Real.exp (-h * V X))) :
    cyclicTrace (cellConf L n) (fun _ : Fin J => halfK L h V) =
      cyclicTrace (cellConf L n) fun _ : Fin J => (symKer hL hh hE).1 := by
  unfold cyclicTrace
  refine lintegral_congr fun x => ?_
  rw [prod_halfK fun _ => V, prod_symKer hL hh fun _ => hE]
  congr 3
  rw [Finset.sum_add_distrib, Equiv.sum_comp (finRotate J) fun i => -h / 2 * V (x i),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The potential of the slab. -/
def slabV (M : ℕ) (V₀ V₁ : (Fin n → Plane) → ℝ) (k : ℕ) : (Fin n → Plane) → ℝ :=
  if k < M then V₁ else V₀

theorem slab_exponent_le {J : ℕ} (hJ : 0 < J) (hh : 0 < h) {M : ℕ} (hM : M ≤ J)
    {V₀ V₁ : (Fin n → Plane) → ℝ} {B : ℝ} (hB : ∀ X, |V₀ X - V₁ X| ≤ B)
    (x : Fin J → Fin n → Plane) :
    ∑ i : Fin J, -h * slabV M V₀ V₁ i (x i) ≤ h * B +
      ∑ i : Fin J, (-h / 2 * slabV M V₀ V₁ i (x i) +
        -h / 2 * slabV M V₀ V₁ i (x (finRotate J i))) := by
  have h1 := sum_slab_le hJ hM (fun i => V₀ (x i) - V₁ (x i)) fun i => hB (x i)
  have h2 : ∑ i : Fin J, (V₀ (x (finRotate J i)) - V₀ (x i)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp (finRotate J) fun i => V₀ (x i), sub_self]
  have h3 : ∑ i : Fin J, -h * slabV M V₀ V₁ i (x i) -
      ∑ i : Fin J, (-h / 2 * slabV M V₀ V₁ i (x i) +
        -h / 2 * slabV M V₀ V₁ i (x (finRotate J i))) =
      h / 2 * (∑ i : Fin J, (V₀ (x (finRotate J i)) - V₀ (x i)) +
        ∑ i : Fin J, (if (i : ℕ) < M then (fun i => V₀ (x i) - V₁ (x i)) i -
          (fun i => V₀ (x i) - V₁ (x i)) (finRotate J i) else 0)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold slabV
    split_ifs <;> ring
  rw [h2, zero_add] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h / 2)
  linarith

/-- **Hölder's inequality for the slab.** -/
theorem cyclicTrace_slab_pow_le (hL : 0 < L) (hh : 0 < h) {p q : ℕ} (hq : q ≤ p) {J : ℕ}
    (hJ : J = 2 ^ p) {V₀ V₁ : (Fin n → Plane) → ℝ} (hV₀ : Measurable V₀) (hV₁ : Measurable V₁)
    {B : ℝ} (hB : ∀ X, |V₀ X - V₁ X| ≤ B)
    (hE₀ : Measurable fun X => ENNReal.ofReal (Real.exp (-h * V₀ X)))
    (hE₁ : Measurable fun X => ENNReal.ofReal (Real.exp (-h * V₁ X)))
    (hE : ∀ k, Measurable fun X => ENNReal.ofReal (Real.exp (-h * slabV (2 ^ (p - q)) V₀ V₁ k X)))
    (h₀ : cyclicTrace (cellConf L n) (fun _ : Fin J => (symKer hL hh hE₀).1) ≠ ∞)
    (h₁ : cyclicTrace (cellConf L n) (fun _ : Fin J => (symKer hL hh hE₁).1) ≠ ∞) :
    cyclicTrace (cellConf L n) (fun i : Fin J => (symKer hL hh (hE i)).1) ^ 2 ^ q ≤
      ENNReal.ofReal (Real.exp (h * B)) ^ 2 ^ q *
        (cyclicTrace (cellConf L n) (fun _ : Fin J => (symKer hL hh hE₁).1) *
          cyclicTrace (cellConf L n) (fun _ : Fin J => (symKer hL hh hE₀).1) ^ (2 ^ q - 1)) := by
  subst hJ
  set M := 2 ^ (p - q) with hM
  have hM0 : M ≠ 0 := by positivity
  have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hMq : 2 ^ p = 2 ^ q * M := by rw [hM, ← pow_add, Nat.add_sub_cancel' hq]
  have hMle : M ≤ 2 ^ p := by rw [hMq]; exact Nat.le_mul_of_pos_left _ hq1
  set T : Fin (2 ^ p) → (Fin n → Plane) → (Fin n → Plane) → ℝ≥0∞ := fun i =>
    halfK L h (slabV M V₀ V₁ i) with hT
  set c₀ := cyclicTrace (cellConf L n) fun _ : Fin (2 ^ p) => (symKer hL hh hE₀).1 with hc₀
  set c₁ := cyclicTrace (cellConf L n) fun _ : Fin (2 ^ p) => (symKer hL hh hE₁).1 with hc₁
  have hVm : ∀ i : Fin (2 ^ p), Measurable (slabV M V₀ V₁ i) := fun i => by
    unfold slabV; split_ifs <;> assumption
  have hTc : ∀ i : Fin (2 ^ p), cyclicTrace (cellConf L n) (fun _ : Fin (2 ^ p) => T i) =
      if (i : ℕ) < M then c₁ else c₀ := by
    intro i
    simp only [hT]
    unfold slabV
    split_ifs
    · exact cyclicTrace_halfK hL hh _ hE₁
    · exact cyclicTrace_halfK hL hh _ hE₀
  -- the chessboard estimate
  have hchess := cyclicTrace_pow_le (cellConf L n) p T (fun i => measurable_halfK hL hh (hVm i))
    (fun i => halfK_comm L h _) fun i => by
      rw [hTc]; split_ifs <;> assumption
  have hprod : ∏ i : Fin (2 ^ p), cyclicTrace (cellConf L n) (fun _ : Fin (2 ^ p) => T i) =
      (c₁ * c₀ ^ (2 ^ q - 1)) ^ M := by
    simp_rw [hTc]
    rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => if k < M then c₁ else c₀) (2 ^ p),
      ← Finset.prod_range_mul_prod_Ico _ hMle,
      Finset.prod_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk),
      Finset.prod_congr rfl fun k hk => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hk).1),
      Finset.prod_const, Finset.prod_const, Finset.card_range, Nat.card_Ico, mul_pow, ← pow_mul]
    congr 2
    rw [hMq, Nat.sub_mul, one_mul]
  have hsplit : ∀ a : ℝ≥0∞, a ^ 2 ^ p = (a ^ 2 ^ q) ^ M := fun a => by rw [← pow_mul, ← hMq]
  rw [hprod, hsplit] at hchess
  have hchess' := le_of_pow_le_pow hM0 hchess
  -- the comparison of the weights
  have hcomp : cyclicTrace (cellConf L n) (fun i : Fin (2 ^ p) => (symKer hL hh (hE i)).1) ≤
      ENNReal.ofReal (Real.exp (h * B)) * cyclicTrace (cellConf L n) T := by
    unfold cyclicTrace
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [prod_symKer hL hh (V := fun i : Fin (2 ^ p) => slabV M V₀ V₁ i) fun i => hE i]
    simp only [hT]
    rw [prod_halfK fun i : Fin (2 ^ p) => slabV M V₀ V₁ i, mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    gcongr
    exact slab_exponent_le (by positivity) hh hMle hB x
  calc _ ≤ (ENNReal.ofReal (Real.exp (h * B)) * cyclicTrace (cellConf L n) T) ^ 2 ^ q :=
        pow_le_pow_left' hcomp _
    _ = ENNReal.ofReal (Real.exp (h * B)) ^ 2 ^ q * cyclicTrace (cellConf L n) T ^ 2 ^ q :=
        mul_pow _ _ _
    _ ≤ _ := by gcongr

end BoseGas2D.Gas.Slab
