-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsAlgebra
public import BoseGas2D.Gas.LoopGasSplit

/-!
# Kernels on configurations and the trace over the symmetric states

The kernels on configurations of `n` points that do not change when both configurations are relabelled
form a semigroup. The trace `(n!)⁻¹ ∑_π ∫ A(Z, Z ∘ π)` is cyclic and satisfies the Cauchy-Schwarz
inequality.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

open Chessboard

variable {Y : Type*} [MeasurableSpace Y]

/-- The measure on the configurations of `n` points. -/
abbrev confM (ν : Measure Y) (n : ℕ) : Measure (Fin n → Y) := Measure.pi fun _ => ν

/-- Kernels on configurations that do not change when both configurations are relabelled. -/
def ConfKer (ν : Measure Y) (n : ℕ) : Type _ :=
  {A : Ker (confM ν n) // ∀ (π : Equiv.Perm (Fin n)) Z Z', A.1 (Z ∘ π) (Z' ∘ π) = A.1 Z Z'}

variable {ν : Measure Y} [SigmaFinite ν] {n : ℕ}

/-- The value of a kernel. -/
def ConfKer.val (A : ConfKer ν n) (Z Z' : Fin n → Y) : ℝ≥0∞ := A.1.1 Z Z'

theorem ConfKer.ext {A B : ConfKer ν n} (h : ∀ Z Z', A.val Z Z' = B.val Z Z') : A = B :=
  Subtype.ext (Ker.ext h)

theorem ConfKer.measurable_comp (A : ConfKer ν n) {X : Type*} [MeasurableSpace X]
    {f g : X → Fin n → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => A.val (f x) (g x) := A.1.measurable_comp hf hg

theorem ConfKer.relabel (A : ConfKer ν n) (π : Equiv.Perm (Fin n)) (Z Z' : Fin n → Y) :
    A.val (Z ∘ π) (Z' ∘ π) = A.val Z Z' := A.2 π Z Z'

theorem lintegral_relabel (π : Equiv.Perm (Fin n)) (f : (Fin n → Y) → ℝ≥0∞) :
    ∫⁻ Z, f (Z ∘ π) ∂confM ν n = ∫⁻ Z, f Z ∂confM ν n :=
  lintegral_comp_relabel (ι := Fin n) (κ := Fin n) π f

theorem measurable_relabel (π : Equiv.Perm (Fin n)) {X : Type*} [MeasurableSpace X]
    {f : X → Fin n → Y} (hf : Measurable f) : Measurable fun x => f x ∘ π :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (π i)).comp hf

instance : Mul (ConfKer ν n) where
  mul A B := ⟨A.1 * B.1, fun π Z Z' => by
    simp only [mul_apply]
    rw [← lintegral_relabel π]
    refine lintegral_congr fun X => ?_
    rw [A.2, B.2]⟩

theorem mul_val (A B : ConfKer ν n) (Z Z' : Fin n → Y) :
    (A * B).val Z Z' = ∫⁻ X, A.val Z X * B.val X Z' ∂confM ν n := rfl

instance : Semigroup (ConfKer ν n) where
  mul_assoc A B C := Subtype.ext (mul_assoc A.1 B.1 C.1)

instance : StarMul (ConfKer ν n) where
  star A := ⟨star A.1, fun π Z Z' => A.2 π Z' Z⟩
  star_involutive _ := rfl
  star_mul A B := Subtype.ext (star_mul A.1 B.1)

theorem star_val (A : ConfKer ν n) (Z Z' : Fin n → Y) : (star A).val Z Z' = A.val Z' Z := rfl

/-- The trace over the symmetric states. -/
def symTr (A : ConfKer ν n) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∫⁻ Z, A.val Z (Z ∘ π) ∂confM ν n

/-- The average of a kernel over the relabellings of the second configuration. -/
def avg (A : ConfKer ν n) (Z X : Fin n → Y) : ℝ≥0∞ :=
  (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), A.val Z (X ∘ π)

theorem measurable_avg (A : ConfKer ν n) {X : Type*} [MeasurableSpace X] {f g : X → Fin n → Y}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => avg A (f x) (g x) := by
  unfold avg
  exact (Finset.measurable_fun_sum _ fun π _ =>
    A.measurable_comp hf (measurable_relabel π hg)).const_mul _

theorem factorial_inv_mul (n : ℕ) (x : ℝ≥0∞) : (n ! : ℝ≥0∞)⁻¹ * ((n ! : ℝ≥0∞) * x) = x := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast n.factorial_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

theorem sum_perm_const (n : ℕ) (x : ℝ≥0∞) :
    (n ! : ℝ≥0∞)⁻¹ * ∑ _π : Equiv.Perm (Fin n), x = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    factorial_inv_mul]

theorem avg_relabel (A : ConfKer ν n) (σ : Equiv.Perm (Fin n)) (Z X : Fin n → Y) :
    avg A Z (X ∘ σ) = avg A Z X := by
  unfold avg
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft σ) fun π : Equiv.Perm (Fin n) => A.val Z (X ∘ π))

theorem avg_star (A : ConfKer ν n) (Z X : Fin n → Y) : avg (star A) Z X = avg A X Z := by
  unfold avg
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [star_val, ← A.relabel π]
  congr 1
  funext i
  simp

theorem symTr_mul (A B : ConfKer ν n) : symTr (A * B) =
    ∫⁻ Z, ∫⁻ X, avg A Z X * avg (star B) Z X ∂confM ν n ∂confM ν n := by
  have h1 : ∀ (π : Equiv.Perm (Fin n)) (Z : Fin n → Y), (A * B).val Z (Z ∘ π) =
      ∫⁻ X, A.val Z (X ∘ π) * B.val X Z ∂confM ν n := by
    intro π Z
    rw [mul_val, ← lintegral_relabel π]
    exact lintegral_congr fun X => by rw [B.relabel]
  have hm : ∀ π : Equiv.Perm (Fin n), Measurable fun q : (Fin n → Y) × (Fin n → Y) =>
      A.val q.1 (q.2 ∘ π) * B.val q.2 q.1 := fun π =>
    (A.measurable_comp measurable_fst (measurable_relabel π measurable_snd)).mul
      (B.measurable_comp measurable_snd measurable_fst)
  have h2 : symTr (A * B) =
      ∫⁻ Z, ∫⁻ X, avg A Z X * B.val X Z ∂confM ν n ∂confM ν n := by
    unfold symTr
    simp_rw [h1]
    rw [← lintegral_finsetSum _ fun π _ => (hm π).lintegral_prod_right', ← lintegral_const_mul _
      (Finset.measurable_fun_sum _ fun π _ => (hm π).lintegral_prod_right')]
    refine lintegral_congr fun Z => ?_
    have hmZ : ∀ π : Equiv.Perm (Fin n), Measurable fun X : Fin n → Y =>
        A.val Z (X ∘ π) * B.val X Z := fun π => (hm π).comp measurable_prodMk_left
    rw [← lintegral_finsetSum _ fun π _ => hmZ π,
      ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hmZ π)]
    refine lintegral_congr fun X => ?_
    rw [avg, ← Finset.sum_mul, mul_assoc]
  rw [h2]
  refine lintegral_congr fun Z => ?_
  have h3 : ∀ π : Equiv.Perm (Fin n), ∫⁻ X, avg A Z X * B.val X Z ∂confM ν n =
      ∫⁻ X, avg A Z X * B.val (X ∘ π) Z ∂confM ν n := by
    intro π
    rw [← lintegral_relabel π]
    exact lintegral_congr fun X => by rw [avg_relabel]
  have hmB : ∀ π : Equiv.Perm (Fin n), Measurable fun X : Fin n → Y =>
      avg A Z X * B.val (X ∘ π) Z := fun π =>
    (measurable_avg A measurable_const measurable_id).mul
      (B.measurable_comp (measurable_relabel π measurable_id) measurable_const)
  rw [← sum_perm_const n (∫⁻ X, avg A Z X * B.val X Z ∂confM ν n),
    Finset.sum_congr rfl fun π _ => h3 π, ← lintegral_finsetSum _ fun π _ => hmB π,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hmB π)]
  refine lintegral_congr fun X => ?_
  rw [← Finset.mul_sum, avg, avg]
  simp only [star_val]
  ring

theorem symTr_comm (A B : ConfKer ν n) : symTr (A * B) = symTr (B * A) := by
  rw [symTr_mul, symTr_mul, lintegral_lintegral_swap]
  · refine lintegral_congr fun Z => lintegral_congr fun X => ?_
    rw [avg_star, avg_star, mul_comm]
  · exact ((measurable_avg A measurable_fst measurable_snd).mul
      (measurable_avg (star B) measurable_fst measurable_snd)).aemeasurable

theorem symTr_sq_le (A B : ConfKer ν n) :
    symTr (A * B) ^ 2 ≤ symTr (star A * A) * symTr (star B * B) := by
  have hA : Measurable fun q : (Fin n → Y) × (Fin n → Y) => avg A q.1 q.2 :=
    measurable_avg A measurable_fst measurable_snd
  have hB : Measurable fun q : (Fin n → Y) × (Fin n → Y) => avg (star B) q.1 q.2 :=
    measurable_avg (star B) measurable_fst measurable_snd
  have h := sq_lintegral_mul_le ((confM ν n).prod (confM ν n)) hA hB
  have h₁ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (hA.mul hB).aemeasurable
  have h₂ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (hA.mul hA).aemeasurable
  have h₃ := lintegral_prod (μ := confM ν n) (ν := confM ν n) _ (hB.mul hB).aemeasurable
  simp only [Pi.mul_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃] at h
  rw [symTr_comm (star A) A, symTr_mul, symTr_mul A (star A), symTr_mul (star B) B, star_star]
  exact h

theorem avg_mul (V W : ConfKer ν n) (Z X : Fin n → Y) :
    avg (V * W) Z X = ∫⁻ Q, V.val Z Q * avg W Q X ∂confM ν n := by
  have hm : ∀ π : Equiv.Perm (Fin n), Measurable fun Q : Fin n → Y =>
      V.val Z Q * W.val Q (X ∘ π) := fun π =>
    (V.measurable_comp measurable_const measurable_id).mul
      (W.measurable_comp measurable_id measurable_const)
  unfold avg
  simp_rw [mul_val]
  rw [← lintegral_finsetSum _ fun π _ => hm π,
    ← lintegral_const_mul _ (Finset.measurable_fun_sum _ fun π _ => hm π)]
  refine lintegral_congr fun Q => ?_
  rw [← Finset.mul_sum]
  ring

theorem symTr_star_mul_self (V W : ConfKer ν n) : symTr (star (V * W) * (V * W)) =
    ∫⁻ X, ∫⁻ Z, (∫⁻ Q, V.val Z Q * avg W Q X ∂confM ν n) ^ 2 ∂confM ν n ∂confM ν n := by
  rw [symTr_mul]
  refine lintegral_congr fun X => lintegral_congr fun Z => ?_
  rw [avg_star, avg_mul, sq]

/-- **Monotonicity of the traces of powers.** -/
theorem symTr_dyadicPow_mono {V₁ V₂ : ConfKer ν n}
    (h : ∀ F : (Fin n → Y) → ℝ≥0∞, Measurable F →
      ∫⁻ Z, (∫⁻ Q, V₁.val Z Q * F Q ∂confM ν n) ^ 2 ∂confM ν n ≤
        ∫⁻ Z, (∫⁻ Q, V₂.val Z Q * F Q ∂confM ν n) ^ 2 ∂confM ν n) (p : ℕ)
    (hfin : symTr (dyadicPow (p + 2) (V₁ * star V₁)) ≠ ∞) :
    symTr (dyadicPow (p + 2) (V₁ * star V₁)) ≤ symTr (dyadicPow (p + 2) (V₂ * star V₂)) := by
  have e₁ : symTr (dyadicPow (p + 2) (V₁ * star V₁)) = symTr (dyadicPow (p + 2) (star V₁ * V₁)) :=
    trace_dyadicPow_mul_comm (K := ConfKer ν n) (symTr (ν := ν) (n := n))
      (symTr_comm (ν := ν) (n := n)) (p + 2) V₁ (star V₁)
  have e₂ : symTr (dyadicPow (p + 2) (V₂ * star V₂)) = symTr (dyadicPow (p + 2) (star V₂ * V₂)) :=
    trace_dyadicPow_mul_comm (K := ConfKer ν n) (symTr (ν := ν) (n := n))
      (symTr_comm (ν := ν) (n := n)) (p + 2) V₂ (star V₂)
  rw [e₁] at hfin ⊢
  rw [e₂]
  refine trace_pow_mono (K := ConfKer ν n) (V₁ := V₁) (V₂ := V₂) (symTr (ν := ν) (n := n))
    (symTr_comm (ν := ν) (n := n)) (symTr_sq_le (ν := ν) (n := n)) (fun W => ?_) p hfin
  rw [symTr_star_mul_self, symTr_star_mul_self]
  exact lintegral_mono fun X => h _ (measurable_avg W measurable_id measurable_const)

/-! ### Traces as integrals over paths of configurations -/

theorem rightProd_coe (A : ℕ → ConfKer ν n) (j : ℕ) :
    (rightProd j A).1 = rightProd j fun i => (A i).1 := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih =>
    change (A 0).1 * (rightProd j fun i => A (i + 1)).1 = _
    rw [ih]
    rfl

theorem symTr_rightProd (A : ℕ → ConfKer ν n) (j : ℕ) : symTr (rightProd j A) =
    (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Fin (j + 1) → Fin n → Y,
      (∏ k : Fin j, (A k).val (X k.castSucc) (X k.succ)) *
        (A j).val (X (Fin.last j)) (X 0 ∘ π) ∂(Measure.pi fun _ => confM ν n) := by
  unfold symTr
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hm1 : ∀ k : Fin j, Measurable fun X : Fin (j + 1) → Fin n → Y =>
      (A k).val (X k.castSucc) (X k.succ) := fun k =>
    (A k).measurable_comp (measurable_pi_apply k.castSucc) (measurable_pi_apply k.succ)
  have hm2 : Measurable fun X : Fin (j + 1) → Fin n → Y => (A j).val (X (Fin.last j)) (X 0 ∘ π) :=
    (A j).measurable_comp (measurable_pi_apply (Fin.last j))
      (measurable_relabel π (measurable_pi_apply 0))
  have hm : Measurable fun X : Fin (j + 1) → Fin n → Y =>
      (∏ k : Fin j, (A k).val (X k.castSucc) (X k.succ)) *
        (A j).val (X (Fin.last j)) (X 0 ∘ π) :=
    (Finset.measurable_fun_prod _ fun k _ => hm1 k).mul hm2
  rw [lintegral_pi_succ hm]
  refine lintegral_congr fun Z => ?_
  unfold ConfKer.val
  rw [rightProd_coe, rightProd_apply]
  refine lintegral_congr fun w => ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fin.snoc_castSucc, Fin.cons_succ]
    rfl
  · rw [Fin.snoc_last]
    rfl

/-- Bounded kernels have finite traces when the measure is finite. -/
theorem symTr_pw_ne_top [IsFiniteMeasure ν] {A : ConfKer ν n} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hA : ∀ Z Z', A.val Z Z' ≤ C) (j : ℕ) : symTr (pw A j) ≠ ∞ := by
  have hb : ∀ j, ∃ C' : ℝ≥0∞, C' ≠ ∞ ∧ ∀ Z Z', (pw A j).val Z Z' ≤ C' := by
    intro j
    induction j with
    | zero => exact ⟨C, hC, hA⟩
    | succ j ih =>
      obtain ⟨C', hC', h⟩ := ih
      refine ⟨C * C' * confM ν n Set.univ,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hC') (measure_ne_top _ _), fun Z Z' => ?_⟩
      rw [pw, mul_val]
      refine (lintegral_mono fun X => mul_le_mul' (hA Z X) (h X Z')).trans ?_
      rw [lintegral_const]
  obtain ⟨C', hC', h⟩ := hb j
  unfold symTr
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast n.factorial_ne_zero)) ?_
  refine ENNReal.sum_ne_top.2 fun π _ => ?_
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC' (measure_ne_top (confM ν n) Set.univ)) ?_
  exact (lintegral_mono fun Z => h Z _).trans (by rw [lintegral_const])

end BoseGas2D.Gas.RareArms
