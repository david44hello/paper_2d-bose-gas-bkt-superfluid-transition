-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The chessboard estimate for symmetric nonnegative kernels

A form of Hölder's inequality for the trace of a product of kernels, proved with the Cauchy-Schwarz
inequality only.

The kernels form a semigroup under composition, with the transpose as star operation. For a
functional `tr` with `tr (a b) = tr (b a)` and `tr (a b)² ≤ tr (a⋆ a) tr (b⋆ b)` one shows by
induction on `p` that `tr (a₁ ⋯ a_n) ^ n ≤ ∏ tr ((aᵢ⋆ aᵢ) ^ (n / 2))` for `n = 2 ^ p`: apply the
statement for `n / 2` to the products `a₁ a₂, a₃ a₄, …`, and once more to the alternating product
of `a⋆ a` and `b b⋆`.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace BoseGas2D.Gas

/-- The trace `∫ T₀(x₀,x₁) T₁(x₁,x₂) ⋯ T_{n-1}(x_{n-1},x₀)` of a product of kernels. -/
def cyclicTrace {S : Type*} [MeasurableSpace S] (ν : Measure S) {n : ℕ}
    (T : Fin n → S → S → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → S, ∏ i, T i (x i) (x (finRotate n i)) ∂Measure.pi fun _ => ν

namespace Chessboard

/-! ### Products of `2 ^ p` factors in a semigroup -/

section Algebra

variable {K : Type*}

/-- The product of the first `2 ^ p` terms of a sequence, neighbours multiplied first. -/
def dyadicProd [Mul K] : ℕ → (ℕ → K) → K
  | 0, A => A 0
  | p + 1, A => dyadicProd p fun i => A (2 * i) * A (2 * i + 1)

/-- The power `a ^ (2 ^ p)`, by repeated squaring. -/
def dyadicPow [Mul K] : ℕ → K → K
  | 0, a => a
  | p + 1, a => dyadicPow p (a * a)

/-- The product `A 0 * (A 1 * (⋯ * A n))`. -/
def rightProd [Mul K] : ℕ → (ℕ → K) → K
  | 0, A => A 0
  | n + 1, A => A 0 * rightProd n fun i => A (i + 1)

lemma dyadicProd_const [Mul K] (p : ℕ) (a : K) : dyadicProd p (fun _ => a) = dyadicPow p a := by
  induction p generalizing a with
  | zero => rfl
  | succ p ih => exact ih (a * a)

lemma rightProd_pair [Semigroup K] (n : ℕ) (A : ℕ → K) :
    rightProd n (fun i => A (2 * i) * A (2 * i + 1)) = rightProd (2 * n + 1) A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    have h := ih fun i => A (i + 2)
    calc rightProd (n + 1) (fun i => A (2 * i) * A (2 * i + 1))
        = A 0 * A 1 * rightProd n (fun i => A (2 * i + 2) * A (2 * i + 1 + 2)) := rfl
      _ = A 0 * A 1 * rightProd (2 * n + 1) (fun i => A (i + 2)) := by rw [← h]
      _ = A 0 * (A 1 * rightProd (2 * n + 1) (fun i => A (i + 2))) := mul_assoc _ _ _
      _ = rightProd (2 * (n + 1) + 1) A := rfl

lemma dyadicProd_eq_rightProd [Semigroup K] (p : ℕ) (A : ℕ → K) :
    dyadicProd p A = rightProd (2 ^ p - 1) A := by
  induction p generalizing A with
  | zero => rfl
  | succ p ih =>
    have h : 2 ^ (p + 1) - 1 = 2 * (2 ^ p - 1) + 1 := by
      have := Nat.one_le_two_pow (n := p)
      rw [pow_succ]
      omega
    rw [h, ← rightProd_pair, ← ih]
    rfl

lemma trace_dyadicPow_mul_comm [Semigroup K] (tr : K → ℝ≥0∞)
    (hcomm : ∀ a b, tr (a * b) = tr (b * a)) (p : ℕ) (a b : K) :
    tr (dyadicPow p (a * b)) = tr (dyadicPow p (b * a)) := by
  induction p generalizing a b with
  | zero => exact hcomm a b
  | succ p ih =>
    have h := ih a (b * (a * b))
    simpa only [dyadicPow, mul_assoc] using h

lemma le_of_pow_le_pow {a b : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast] at h
  exact (ENNReal.rpow_le_rpow_iff (by positivity)).1 h

lemma prod_range_two_mul (n : ℕ) (f : ℕ → ℝ≥0∞) :
    ∏ i ∈ Finset.range (2 * n), f i = ∏ i ∈ Finset.range n, f (2 * i) * f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

/-- Hölder's inequality for `2 ^ (p + 1)` factors, from cyclicity and Cauchy-Schwarz. -/
theorem trace_dyadicProd_pow_le [Semigroup K] [StarMul K] (tr : K → ℝ≥0∞)
    (hcomm : ∀ a b, tr (a * b) = tr (b * a))
    (hcs : ∀ a b, tr (a * b) ^ 2 ≤ tr (star a * a) * tr (star b * b)) (p : ℕ) (A : ℕ → K) :
    tr (dyadicProd (p + 1) A) ^ 2 ^ (p + 1) ≤
      ∏ i ∈ Finset.range (2 ^ (p + 1)), tr (dyadicPow p (star (A i) * A i)) := by
  induction p generalizing A with
  | zero =>
    simpa [dyadicProd, dyadicPow, Finset.prod_range_succ] using hcs (A 0) (A 1)
  | succ p ih =>
    -- the estimate for a product of two factors
    have key (a b : K) : tr (dyadicPow p (star (a * b) * (a * b))) ^ 2 ≤
        tr (dyadicPow (p + 1) (star a * a)) * tr (dyadicPow (p + 1) (star b * b)) := by
      have hcyc : tr (dyadicPow p (star (a * b) * (a * b))) =
          tr (dyadicPow p ((star a * a) * (b * star b))) := by
        have h := trace_dyadicPow_mul_comm tr hcomm p (star b) (star a * a * b)
        simpa only [star_mul, mul_assoc] using h
      have hb : tr (dyadicPow (p + 1) (b * star b)) = tr (dyadicPow (p + 1) (star b * b)) :=
        trace_dyadicPow_mul_comm tr hcomm (p + 1) b (star b)
      have h := ih fun i => if Even i then star a * a else b * star b
      have hprod : dyadicProd (p + 1) (fun i => if Even i then star a * a else b * star b) =
          dyadicPow p ((star a * a) * (b * star b)) := by
        rw [← dyadicProd_const]
        simp [dyadicProd]
      rw [hprod, pow_succ' 2 p, prod_range_two_mul] at h
      simp only [even_two, Even.mul_right, ite_true, Nat.not_even_bit1, ite_false, star_mul,
        star_star, Finset.prod_const, Finset.card_range] at h
      rw [pow_mul] at h
      rw [hcyc, ← hb]
      exact le_of_pow_le_pow (by positivity) h
    have h := ih fun i => A (2 * i) * A (2 * i + 1)
    calc tr (dyadicProd (p + 1 + 1) A) ^ 2 ^ (p + 1 + 1)
        = (tr (dyadicProd (p + 1) fun i => A (2 * i) * A (2 * i + 1)) ^ 2 ^ (p + 1)) ^ 2 := by
          rw [← pow_mul, ← pow_succ]
          rfl
      _ ≤ (∏ i ∈ Finset.range (2 ^ (p + 1)),
            tr (dyadicPow p (star (A (2 * i) * A (2 * i + 1)) * (A (2 * i) * A (2 * i + 1))))) ^ 2 :=
          pow_le_pow_left' h 2
      _ ≤ ∏ i ∈ Finset.range (2 ^ (p + 1)),
            tr (dyadicPow (p + 1) (star (A (2 * i)) * A (2 * i))) *
              tr (dyadicPow (p + 1) (star (A (2 * i + 1)) * A (2 * i + 1))) := by
          rw [← Finset.prod_pow]
          exact Finset.prod_le_prod fun i _ => key _ _
      _ = ∏ i ∈ Finset.range (2 ^ (p + 1 + 1)), tr (dyadicPow (p + 1) (star (A i) * A i)) := by
          rw [pow_succ' 2 (p + 1), prod_range_two_mul]

end Algebra

/-! ### The semigroup of measurable kernels -/

section Kernels

variable {S : Type*} [MeasurableSpace S]

/-- Measurable nonnegative kernels, composed with respect to the measure `ν`. -/
def Ker (_ν : Measure S) : Type _ :=
  {A : S → S → ℝ≥0∞ // Measurable (Function.uncurry A)}

variable {ν : Measure S}

lemma Ker.measurable_comp (A : Ker ν) {X : Type*} [MeasurableSpace X] {f g : X → S}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => A.1 (f x) (g x) :=
  A.2.comp (hf.prodMk hg)

lemma Ker.ext {A B : Ker ν} (h : ∀ x y, A.1 x y = B.1 x y) : A = B :=
  Subtype.ext (funext fun x => funext fun y => h x y)

instance [SFinite ν] : Mul (Ker ν) where
  mul A B := ⟨fun x z => ∫⁻ y, A.1 x y * B.1 y z ∂ν, by
    refine Measurable.lintegral_prod_right' (f := fun q : (S × S) × S =>
      A.1 q.1.1 q.2 * B.1 q.2 q.1.2) ?_
    exact (A.measurable_comp (by fun_prop) (by fun_prop)).mul
      (B.measurable_comp (by fun_prop) (by fun_prop))⟩

lemma mul_apply [SFinite ν] (A B : Ker ν) (x z : S) :
    (A * B).1 x z = ∫⁻ y, A.1 x y * B.1 y z ∂ν := rfl

instance [SFinite ν] : Semigroup (Ker ν) where
  mul_assoc A B C := by
    refine Ker.ext fun x z => ?_
    simp only [mul_apply]
    calc ∫⁻ y, (∫⁻ w, A.1 x w * B.1 w y ∂ν) * C.1 y z ∂ν
        = ∫⁻ y, ∫⁻ w, A.1 x w * B.1 w y * C.1 y z ∂ν ∂ν := by
          refine lintegral_congr fun y => (lintegral_mul_const _ ?_).symm
          exact (A.measurable_comp measurable_const measurable_id).mul
            (B.measurable_comp measurable_id measurable_const)
      _ = ∫⁻ w, ∫⁻ y, A.1 x w * B.1 w y * C.1 y z ∂ν ∂ν := by
          refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
          exact ((A.measurable_comp measurable_const measurable_snd).mul
            (B.measurable_comp measurable_snd measurable_fst)).mul
            (C.measurable_comp measurable_fst measurable_const)
      _ = ∫⁻ w, A.1 x w * ∫⁻ y, B.1 w y * C.1 y z ∂ν ∂ν := by
          refine lintegral_congr fun w => ?_
          simp only [mul_assoc]
          refine lintegral_const_mul _ ?_
          exact (B.measurable_comp measurable_const measurable_id).mul
            (C.measurable_comp measurable_id measurable_const)

instance [SFinite ν] : StarMul (Ker ν) where
  star A := ⟨fun x y => A.1 y x, A.measurable_comp measurable_snd measurable_fst⟩
  star_involutive _ := rfl
  star_mul _ _ := Ker.ext fun _ _ => lintegral_congr fun _ => mul_comm _ _

lemma star_apply [SFinite ν] (A : Ker ν) (x y : S) : (star A).1 x y = A.1 y x := rfl

/-- The trace `∫ A(x,x)` of a kernel. -/
def trace (A : Ker ν) : ℝ≥0∞ := ∫⁻ x, A.1 x x ∂ν

lemma trace_mul_comm [SFinite ν] (A B : Ker ν) : trace (A * B) = trace (B * A) := by
  simp only [trace, mul_apply]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun y => lintegral_congr fun x => mul_comm _ _
  · exact ((A.measurable_comp measurable_fst measurable_snd).mul
      (B.measurable_comp measurable_snd measurable_fst)).aemeasurable

/-- The Cauchy-Schwarz inequality in `ℝ≥0∞`, with squares. -/
lemma sq_lintegral_mul_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x * f x ∂μ) * ∫⁻ x, g x * g x ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable
  have hsq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = (∫⁻ x, f x * f x ∂μ) * ∫⁻ x, g x * g x ∂μ := by
        rw [mul_pow, hsq, hsq]
        simp only [ENNReal.rpow_two, sq]

lemma trace_mul_sq_le [SFinite ν] (A B : Ker ν) :
    trace (A * B) ^ 2 ≤ trace (star A * A) * trace (star B * B) := by
  have hA : Measurable fun q : S × S => A.1 q.1 q.2 :=
    A.measurable_comp measurable_fst measurable_snd
  have hB : Measurable fun q : S × S => B.1 q.2 q.1 :=
    B.measurable_comp measurable_snd measurable_fst
  have h := sq_lintegral_mul_le (ν.prod ν) hA hB
  have h₁ := lintegral_prod (μ := ν) (ν := ν) _ (hA.mul hB).aemeasurable
  have h₂ := lintegral_prod_symm (μ := ν) (ν := ν) _ (hA.mul hA).aemeasurable
  have h₃ := lintegral_prod (μ := ν) (ν := ν) _ (hB.mul hB).aemeasurable
  simp only [Pi.mul_apply] at h₁ h₂ h₃
  rw [h₁, h₂, h₃] at h
  exact h

end Kernels

/-! ### The integral over a cycle as a trace -/

section Cycle

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

lemma lintegral_pi_succ [SigmaFinite ν] {n : ℕ} {f : (Fin (n + 1) → S) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ v, f v ∂(Measure.pi fun _ => ν) =
      ∫⁻ x, ∫⁻ v : Fin n → S, f (Fin.cons x v) ∂(Measure.pi fun _ => ν) ∂ν := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
  have h₁ := lintegral_prod (μ := ν) (ν := Measure.pi fun _ : Fin n => ν) _
    (hf.comp h.measurable).aemeasurable
  simp only [Function.comp_apply] at h₁
  rw [← h.lintegral_comp hf, h₁]
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

lemma measurable_cons {n : ℕ} {X : Type*} [MeasurableSpace X] {f : X → S} {g : X → Fin n → S}
    (hf : Measurable f) (hg : Measurable g) (i : Fin (n + 1)) :
    Measurable fun x => (Fin.cons (f x) (g x) : Fin (n + 1) → S) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using measurable_pi_iff.1 hg j

lemma measurable_snoc {n : ℕ} {X : Type*} [MeasurableSpace X] {f : X → S} {g : X → Fin n → S}
    (hf : Measurable f) (hg : Measurable g) (i : Fin (n + 1)) :
    Measurable fun x => (Fin.snoc (g x) (f x) : Fin (n + 1) → S) i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hf
  · simpa using measurable_pi_iff.1 hg j

/-- The kernel of a product as an integral over the points in between. -/
lemma rightProd_apply [SigmaFinite ν] (n : ℕ) (A : ℕ → Ker ν) (x y : S) :
    (rightProd n A).1 x y = ∫⁻ v : Fin n → S, ∏ i : Fin (n + 1),
      (A i).1 ((Fin.cons x v : Fin (n + 1) → S) i) ((Fin.snoc v y : Fin (n + 1) → S) i)
        ∂(Measure.pi fun _ => ν) := by
  induction n generalizing A x with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => ν) Fin.elim0, lintegral_dirac]
    simp [rightProd, Fin.snoc]
  | succ n ih =>
    rw [lintegral_pi_succ]
    · change ∫⁻ w, (A 0).1 x w * (rightProd n fun i => A (i + 1)).1 w y ∂ν = _
      refine lintegral_congr fun w => ?_
      rw [ih, ← lintegral_const_mul]
      · refine lintegral_congr fun v => ?_
        rw [Fin.prod_univ_succ (n := n + 1), ← Fin.cons_snoc_eq_snoc_cons]
        simp only [Fin.val_zero, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
      · exact Finset.measurable_prod _ fun i _ => (A (i + 1)).measurable_comp
          (measurable_cons measurable_const measurable_id i)
          (measurable_snoc measurable_const measurable_id i)
    · exact Finset.measurable_prod _ fun i _ => (A i).measurable_comp
        (measurable_cons measurable_const measurable_id i)
        (measurable_snoc measurable_const measurable_id i)

lemma cyclicTrace_eq_trace [SigmaFinite ν] {n m : ℕ} (h : n = m + 1) (A : ℕ → Ker ν) :
    cyclicTrace ν (fun i : Fin n => (A i).1) = trace (rightProd m A) := by
  subst h
  rw [cyclicTrace, lintegral_pi_succ]
  · refine lintegral_congr fun x => ?_
    rw [rightProd_apply]
    refine lintegral_congr fun v => ?_
    rw [Fin.snoc_eq_cons_rotate]
  · exact Finset.measurable_prod _ fun i _ => (A i).measurable_comp
      (measurable_pi_apply _) (measurable_pi_apply _)

lemma cyclicTrace_eq_trace_dyadicProd [SigmaFinite ν] (p : ℕ) (A : ℕ → Ker ν) :
    cyclicTrace ν (fun i : Fin (2 ^ p) => (A i).1) = trace (dyadicProd p A) := by
  rw [dyadicProd_eq_rightProd]
  exact cyclicTrace_eq_trace (Nat.sub_add_cancel Nat.one_le_two_pow).symm A

/-- The chessboard estimate for a sequence of symmetric kernels. -/
lemma cyclicTrace_pow_le_of_seq [SigmaFinite ν] (p : ℕ) (A : ℕ → Ker ν)
    (hA : ∀ i, star (A i) = A i) :
    cyclicTrace ν (fun i : Fin (2 ^ p) => (A i).1) ^ 2 ^ p ≤
      ∏ i : Fin (2 ^ p), cyclicTrace ν fun _ : Fin (2 ^ p) => (A i).1 := by
  have hconst (i : ℕ) : cyclicTrace ν (fun _ : Fin (2 ^ p) => (A i).1) =
      trace (dyadicPow p (A i)) := by
    rw [← dyadicProd_const]
    exact cyclicTrace_eq_trace_dyadicProd p fun _ => A i
  simp only [hconst, cyclicTrace_eq_trace_dyadicProd]
  rw [Fin.prod_univ_eq_prod_range fun i => trace (dyadicPow p (A i))]
  cases p with
  | zero => simp [dyadicProd, dyadicPow]
  | succ p =>
    refine (trace_dyadicProd_pow_le trace trace_mul_comm trace_mul_sq_le p A).trans_eq ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hA]
    rfl

end Cycle

end Chessboard

open Chessboard in
set_option linter.unusedVariables false in
/-- **The chessboard estimate.** -/
theorem cyclicTrace_pow_le {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν] (p : ℕ)
    (T : Fin (2 ^ p) → S → S → ℝ≥0∞) (hT : ∀ i, Measurable (Function.uncurry (T i)))
    (hs : ∀ i x y, T i x y = T i y x)
    (hfin : ∀ i, cyclicTrace ν (fun _ : Fin (2 ^ p) => T i) ≠ ∞) :
    cyclicTrace ν T ^ (2 ^ p) ≤ ∏ i, cyclicTrace ν fun _ : Fin (2 ^ p) => T i := by
  let e : ℕ → Fin (2 ^ p) := Fin.ofNat (2 ^ p)
  have he (i : Fin (2 ^ p)) : e i = i := Fin.ofNat_val_eq_self i
  let A : ℕ → Ker ν := fun k => ⟨T (e k), hT _⟩
  have h := cyclicTrace_pow_le_of_seq p A fun k => Ker.ext fun x y => hs _ y x
  simpa only [A, he] using h

end BoseGas2D.Gas
