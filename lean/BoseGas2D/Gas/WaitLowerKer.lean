-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.Chessboard

/-!
# Powers of kernels, words in two kernels, and traces with a permutation

For kernels on configurations of `N` points the trace `∫ A(Y, Y ∘ π)` is cyclic if one of the factors
commutes with the permutations. A kernel is split by a colour of its first argument into two kernels,
and distinct words in the two kernels give disjoint parts of a power.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.WaitLower

open Chessboard

/-! ### Powers -/

section Algebra

variable {K : Type*} [Semigroup K]

/-- The power `a ^ (n + 1)`. -/
def kp (a : K) (n : ℕ) : K := rightProd n fun _ => a

theorem kp_zero (a : K) : kp a 0 = a := rfl

theorem kp_succ (a : K) (n : ℕ) : kp a (n + 1) = a * kp a n := rfl

theorem rightProd_congr : ∀ {n : ℕ} {A B : ℕ → K} (_ : ∀ k ≤ n, A k = B k),
    rightProd n A = rightProd n B
  | 0, _, _, h => h 0 le_rfl
  | n + 1, A, B, h => by
    change A 0 * _ = B 0 * _
    rw [h 0 (Nat.zero_le _), rightProd_congr fun k hk => h (k + 1) (by omega)]

theorem rightProd_add : ∀ (m n : ℕ) (A : ℕ → K),
    rightProd (m + n + 1) A = rightProd m A * rightProd n fun k => A (k + m + 1)
  | 0, n, A => by
    rw [Nat.zero_add]
    rfl
  | m + 1, n, A => by
    rw [show m + 1 + n + 1 = (m + n + 1) + 1 by omega]
    change A 0 * rightProd (m + n + 1) (fun i => A (i + 1)) = (A 0 * _) * _
    rw [rightProd_add m n, mul_assoc]
    congr 2

theorem kp_add (a : K) (m n : ℕ) : kp a (m + n + 1) = kp a m * kp a n := rightProd_add m n _

theorem kp_succ' (a : K) (n : ℕ) : kp a (n + 1) = kp a n * a := kp_add a n 0

end Algebra

/-! ### Words in two kernels -/

section Words

variable {S : Type*} [MeasurableSpace S] {ν : Measure S}

theorem sum_prod_colour_le {I : Type*} {n : ℕ} (s : Finset I) (χ : I → ℕ → Bool)
    (hχ : ∀ i ∈ s, ∀ i' ∈ s, (∀ k ≤ n, χ i k = χ i' k) → i = i') (col : Fin (n + 1) → Bool)
    (f : Fin (n + 1) → ℝ≥0∞) :
    ∑ i ∈ s, ∏ k : Fin (n + 1), (if col k = χ i k then f k else 0) ≤ ∏ k, f k := by
  classical
  simp_rw [Finset.prod_ite_zero]
  by_cases h : ∃ i₀ ∈ s, ∀ k : Fin (n + 1), col k = χ i₀ k
  · obtain ⟨i₀, hi₀, hk₀⟩ := h
    rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i hi hne => ?_]
    · split_ifs
      · exact le_rfl
      · exact zero_le
    · rw [ite_eq_right]
      intro hk
      refine hne (hχ i hi i₀ hi₀ fun k hkn => ?_)
      have h1 := hk ⟨k, by omega⟩ (Finset.mem_univ _)
      have h2 := hk₀ ⟨k, by omega⟩
      exact h1.symm.trans h2
  · push Not at h
    refine (Finset.sum_eq_zero fun i hi => ?_).trans_le zero_le
    obtain ⟨k, hk⟩ := h i hi
    exact ite_eq_right fun hall => hk (hall k (Finset.mem_univ _))

/-- Distinct words in the two parts of a kernel are disjoint parts of its power. -/
theorem sum_words_le [SigmaFinite ν] {I : Type*} (s : Finset I) (χ : I → ℕ → Bool) {n : ℕ}
    (hχ : ∀ i ∈ s, ∀ i' ∈ s, (∀ k ≤ n, χ i k = χ i' k) → i = i') (col : S → Bool) (A : Ker ν)
    (T : Bool → Ker ν) (hT : ∀ c x y, (T c).1 x y = if col x = c then A.1 x y else 0) (x y : S) :
    ∑ i ∈ s, (rightProd n fun k => T (χ i k)).1 x y ≤ (kp A n).1 x y := by
  unfold kp
  simp_rw [rightProd_apply]
  rw [← lintegral_finsetSum _ fun i _ => ?_]
  · refine lintegral_mono fun v => ?_
    simp_rw [hT]
    exact sum_prod_colour_le s χ hχ (fun k => col ((Fin.cons x v : Fin (n + 1) → S) k)) _
  · exact Finset.measurable_prod _ fun k _ => (T (χ i k)).measurable_comp
      (measurable_cons measurable_const measurable_id k)
      (measurable_snoc measurable_const measurable_id k)

end Words

/-! ### Permutations of the points -/

section Perm

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν] {N : ℕ}

theorem measurable_comp_perm (π : Equiv.Perm (Fin N)) :
    Measurable fun Y : Fin N → S => Y ∘ π :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (π i)

theorem lintegral_perm (π : Equiv.Perm (Fin N)) {f : (Fin N → S) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y, f (Y ∘ π) ∂(Measure.pi fun _ : Fin N => ν) =
      ∫⁻ Y, f Y ∂(Measure.pi fun _ : Fin N => ν) := by
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin N => S) (fun _ => ν) π.symm
  rw [← h1.lintegral_comp hf]
  refine lintegral_congr fun X => ?_
  congr 1
  funext i
  have h4 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => S) π.symm X (π i)
  rw [Equiv.symm_apply_apply] at h4
  exact h4.symm

/-- Kernels that commute with the permutations of the points. -/
def Equi (A : Ker (Measure.pi fun _ : Fin N => ν)) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) Y Z, A.1 (Y ∘ π) (Z ∘ π) = A.1 Y Z

omit [SigmaFinite ν] in
theorem Equi.apply_perm {A : Ker (Measure.pi fun _ : Fin N => ν)} (hA : Equi A)
    (π : Equiv.Perm (Fin N)) (Y Z : Fin N → S) : A.1 Y (Z ∘ π) = A.1 (Y ∘ ⇑π⁻¹) Z := by
  have h : (Y ∘ ⇑π⁻¹) ∘ ⇑π = Y := by
    funext i
    simp
  rw [← hA π (Y ∘ ⇑π⁻¹) Z, h]

theorem Equi.mul {A B : Ker (Measure.pi fun _ : Fin N => ν)} (hA : Equi A) (hB : Equi B) :
    Equi (A * B) := by
  intro π Y Z
  rw [mul_apply, mul_apply, ← lintegral_perm π]
  · refine lintegral_congr fun W => ?_
    rw [hA, hB]
  · exact (A.measurable_comp measurable_const measurable_id).mul
      (B.measurable_comp measurable_id measurable_const)

theorem Equi.kp {A : Ker (Measure.pi fun _ : Fin N => ν)} (hA : Equi A) : ∀ n, Equi (kp A n)
  | 0 => hA
  | n + 1 => hA.mul (Equi.kp hA n)

/-- The trace of a kernel with the permutation `π`. -/
def permTrace (π : Equiv.Perm (Fin N)) (A : Ker (Measure.pi fun _ : Fin N => ν)) : ℝ≥0∞ :=
  ∫⁻ Y, A.1 Y (Y ∘ π) ∂(Measure.pi fun _ : Fin N => ν)

theorem permTrace_mul_comm (π : Equiv.Perm (Fin N)) {A : Ker (Measure.pi fun _ : Fin N => ν)}
    (hA : Equi A) (B : Ker (Measure.pi fun _ : Fin N => ν)) :
    permTrace π (A * B) = permTrace π (B * A) := by
  have hπ : Measurable fun Y : Fin N → S => Y ∘ π := measurable_comp_perm π
  simp only [permTrace, mul_apply]
  have h1 : ∀ Z, ∫⁻ Y, B.1 Z Y * A.1 Y (Z ∘ π) ∂(Measure.pi fun _ : Fin N => ν) =
      ∫⁻ Y, B.1 Z (Y ∘ π) * A.1 Y Z ∂(Measure.pi fun _ : Fin N => ν) := by
    intro Z
    rw [← lintegral_perm π]
    · refine lintegral_congr fun Y => ?_
      rw [hA]
    · exact (B.measurable_comp measurable_const measurable_id).mul
        (A.measurable_comp measurable_id measurable_const)
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun y => lintegral_congr fun x => mul_comm _ _
  · exact ((A.measurable_comp measurable_fst measurable_snd).mul
      (B.measurable_comp measurable_snd (hπ.comp measurable_fst))).aemeasurable

end Perm

/-! ### Exchange of integrals -/

section Fubini

variable {R Q P : Type} [MeasurableSpace R] [MeasurableSpace Q] [MeasurableSpace P]
  {ρ : Measure R} {ν : Measure Q} {ν' : Measure P} [SFinite ρ] [SFinite ν] [SFinite ν']

theorem lintegral_triple {f : R → Q → ℝ≥0∞} {g : Q → P → ℝ≥0∞} {k : P → R → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (hk : Measurable (Function.uncurry k)) :
    ∫⁻ r, ∫⁻ q, f r q * ∫⁻ p, g q p * k p r ∂ν' ∂ν ∂ρ =
      ∫⁻ z : Q × P, g z.1 z.2 * ∫⁻ r, k z.2 r * f r z.1 ∂ρ ∂(ν.prod ν') := by
  have hf' : ∀ {X : Type} [MeasurableSpace X] {a : X → R} {b : X → Q}, Measurable a →
      Measurable b → Measurable fun x => f (a x) (b x) := fun ha hb => hf.comp (ha.prodMk hb)
  have hg' : ∀ {X : Type} [MeasurableSpace X] {a : X → Q} {b : X → P}, Measurable a →
      Measurable b → Measurable fun x => g (a x) (b x) := fun ha hb => hg.comp (ha.prodMk hb)
  have hk' : ∀ {X : Type} [MeasurableSpace X] {a : X → P} {b : X → R}, Measurable a →
      Measurable b → Measurable fun x => k (a x) (b x) := fun ha hb => hk.comp (ha.prodMk hb)
  have hin : Measurable fun q : R × Q => ∫⁻ p, g q.2 p * k p q.1 ∂ν' :=
    Measurable.lintegral_prod_right' (f := fun z : (R × Q) × P => g z.1.2 z.2 * k z.2 z.1.1)
      ((hg' (by fun_prop) (by fun_prop)).mul (hk' (by fun_prop) (by fun_prop)))
  have hout : Measurable fun z : Q × P => ∫⁻ r, k z.2 r * f r z.1 ∂ρ :=
    Measurable.lintegral_prod_right' (f := fun z : (Q × P) × R => k z.1.2 z.2 * f z.2 z.1.1)
      ((hk' (by fun_prop) (by fun_prop)).mul (hf' (by fun_prop) (by fun_prop)))
  rw [lintegral_lintegral_swap ((hf' measurable_fst measurable_snd).mul hin).aemeasurable,
    lintegral_prod (fun z : Q × P => g z.1 z.2 * ∫⁻ r, k z.2 r * f r z.1 ∂ρ)
      ((hg' measurable_fst measurable_snd).mul hout).aemeasurable]
  refine lintegral_congr fun q => ?_
  calc ∫⁻ r, f r q * ∫⁻ p, g q p * k p r ∂ν' ∂ρ
      = ∫⁻ r, ∫⁻ p, f r q * (g q p * k p r) ∂ν' ∂ρ := by
        refine lintegral_congr fun r => (lintegral_const_mul _ ?_).symm
        exact (hg' measurable_const measurable_id).mul (hk' measurable_id measurable_const)
    _ = ∫⁻ p, ∫⁻ r, f r q * (g q p * k p r) ∂ρ ∂ν' := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hf' measurable_fst measurable_const).mul
          ((hg' measurable_const measurable_snd).mul (hk' measurable_snd measurable_fst))
    _ = _ := by
        refine lintegral_congr fun p => ?_
        have hm : Measurable fun r => k p r * f r q :=
          (hk' measurable_const measurable_id).mul (hf' measurable_id measurable_const)
        change _ = g q p * ∫⁻ r, k p r * f r q ∂ρ
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun r => by ring

end Fubini

end BoseGas2D.Gas.WaitLower
