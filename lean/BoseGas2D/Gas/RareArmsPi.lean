-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsKernel
public import BoseGas2D.Gas.UnfoldLegs

/-!
# Inequalities for one particle at a time

An inequality for the integral over one variable, valid for a class of functions of this variable,
gives the inequality for the product measure. The same for quadratic expressions in product kernels.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

open Chessboard

variable {Y : Type*} [MeasurableSpace Y]

/-- A change of the measures of all variables, allowed for a class of functions of one variable. -/
theorem lintegral_pi_mono_class {𝓔 : (Y → ℝ≥0∞) → Prop} : ∀ {n : ℕ} {α β : Fin n → Measure Y}
    [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)]
    (_ : ∀ i e, Measurable e → 𝓔 e → ∫⁻ z, e z ∂α i ≤ ∫⁻ z, e z ∂β i)
    {H : (Fin n → Y) → ℝ≥0∞} (_ : Measurable H)
    (_ : ∀ i Z, 𝓔 fun z => H (Function.update Z i z)),
    ∫⁻ Z, H Z ∂Measure.pi α ≤ ∫⁻ Z, H Z ∂Measure.pi β
  | 0, α, β, _, _, _, H, _, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0, Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
  | n + 1, α, β, _, _, h, H, hH, hc => by
    have hHc : Measurable fun q : Y × (Fin n → Y) => H (Fin.cons q.1 q.2) :=
      hH.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    rw [Unfold.lintegral_pi_cons _ hH, Unfold.lintegral_pi_cons _ hH]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [lintegral_of_isEmpty]
    calc ∫⁻ x, ∫⁻ w : Fin n → Y, H (Fin.cons x w) ∂(Measure.pi fun i => α i.succ) ∂α 0
        ≤ ∫⁻ x, ∫⁻ w : Fin n → Y, H (Fin.cons x w) ∂(Measure.pi fun i => β i.succ) ∂α 0 := by
          refine lintegral_mono fun x => lintegral_pi_mono_class (fun i => h i.succ)
            (hHc.comp measurable_prodMk_left) fun i Z => ?_
          have h1 := hc i.succ (Fin.cons x Z : Fin (n + 1) → Y)
          simpa only [Fin.cons_update] using h1
      _ = ∫⁻ w : Fin n → Y, ∫⁻ x, H (Fin.cons x w) ∂α 0 ∂(Measure.pi fun i => β i.succ) :=
          lintegral_lintegral_swap hHc.aemeasurable
      _ ≤ ∫⁻ w : Fin n → Y, ∫⁻ x, H (Fin.cons x w) ∂β 0 ∂(Measure.pi fun i => β i.succ) := by
          refine lintegral_mono fun w => h 0 _ (hHc.comp measurable_prodMk_right) ?_
          have h1 := hc 0 (Fin.cons (Classical.arbitrary Y) w : Fin (n + 1) → Y)
          simpa only [Fin.update_cons_zero] using h1
      _ = _ := (lintegral_lintegral_swap hHc.aemeasurable).symm

variable {ν : Measure Y} [SigmaFinite ν]

/-- The integral of a product of functions of the single variables. -/
theorem lintegral_prod_confM : ∀ {n : ℕ} {f : Fin n → Y → ℝ≥0∞}, (∀ i, Measurable (f i)) →
    ∫⁻ X, ∏ i, f i (X i) ∂confM ν n = ∏ i, ∫⁻ x, f i x ∂ν
  | 0, f, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]; simp
  | n + 1, f, hf => by
    have hm : ∀ i : Fin n, Measurable fun X : Fin n → Y => f i.succ (X i) := fun i =>
      (hf i.succ).comp (measurable_pi_apply i)
    have hm0 : Measurable fun X : Fin (n + 1) → Y => ∏ i, f i (X i) :=
      Finset.measurable_fun_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    rw [lintegral_pi_succ hm0]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have h1 : ∀ x, ∫⁻ X : Fin n → Y, f 0 x * ∏ i, f i.succ (X i) ∂confM ν n =
        f 0 x * ∏ i : Fin n, ∫⁻ x, f i.succ x ∂ν := fun x => by
      rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ fun i _ => hm i),
        lintegral_prod_confM fun i => hf i.succ]
    simp_rw [h1]
    rw [lintegral_mul_const _ (hf 0)]

theorem measurable_prodStep {v : Y → Y → ℝ≥0∞} (hv : Measurable (Function.uncurry v)) {n : ℕ}
    {X : Type*} [MeasurableSpace X] {f g : X → Fin n → Y} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ∏ i, v (f x i) (g x i) :=
  Finset.measurable_fun_prod _ fun i _ => hv.comp
    (((measurable_pi_apply i).comp hf).prodMk ((measurable_pi_apply i).comp hg))

/-- An inequality between quadratic forms of one variable passes to products of kernels, with weights
that depend on each variable in an admitted way. -/
theorem form_mono {v₁ v₂ : Y → Y → ℝ≥0∞} (hv₁ : Measurable (Function.uncurry v₁))
    (hv₂ : Measurable (Function.uncurry v₂)) {𝓔 : (Y → ℝ≥0∞) → Prop}
    (h : ∀ e, Measurable e → 𝓔 e → ∀ Φ : Y → ℝ≥0∞, Measurable Φ →
      ∫⁻ z, e z * (∫⁻ x, v₁ z x * Φ x ∂ν) ^ 2 ∂ν ≤ ∫⁻ z, e z * (∫⁻ x, v₂ z x * Φ x ∂ν) ^ 2 ∂ν) :
    ∀ {n : ℕ} {E : (Fin n → Y) → ℝ≥0∞}, Measurable E →
      (∀ i Z, 𝓔 fun z => E (Function.update Z i z)) → ∀ {F : (Fin n → Y) → ℝ≥0∞}, Measurable F →
      ∫⁻ Z, E Z * (∫⁻ X, (∏ i, v₁ (Z i) (X i)) * F X ∂confM ν n) ^ 2 ∂confM ν n ≤
        ∫⁻ Z, E Z * (∫⁻ X, (∏ i, v₂ (Z i) (X i)) * F X ∂confM ν n) ^ 2 ∂confM ν n
  | 0, E, _, _, F, _ => by simp
  | n + 1, E, hE, hc, F, hF => by
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [lintegral_of_isEmpty]
    have hEc : Measurable fun q : Y × (Fin n → Y) => E (Fin.cons q.1 q.2) :=
      hE.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    have hFc : Measurable fun q : Y × (Fin n → Y) => F (Fin.cons q.1 q.2) :=
      hF.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    -- the inner integral, with the kernel `v` for the first variable and `w` for the others
    let G : (Y → Y → ℝ≥0∞) → (Y → Y → ℝ≥0∞) → Y × (Fin n → Y) → ℝ≥0∞ := fun v w z =>
      ∫⁻ q : Y × (Fin n → Y), v z.1 q.1 * (∏ i, w (z.2 i) (q.2 i)) * F (Fin.cons q.1 q.2)
        ∂(ν.prod (confM ν n))
    have hint : ∀ {v w : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) →
        Measurable (Function.uncurry w) →
        Measurable fun p : (Y × (Fin n → Y)) × (Y × (Fin n → Y)) =>
          v p.1.1 p.2.1 * (∏ i, w (p.1.2 i) (p.2.2 i)) * F (Fin.cons p.2.1 p.2.2) := by
      intro v w hv hw
      refine Measurable.mul (Measurable.mul ?_ ?_) (hFc.comp measurable_snd)
      · exact hv.comp (f := fun p : (Y × (Fin n → Y)) × (Y × (Fin n → Y)) => (p.1.1, p.2.1))
          (by fun_prop)
      · exact measurable_prodStep hw (by fun_prop) (by fun_prop)
    have hGm : ∀ {v w : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) →
        Measurable (Function.uncurry w) → Measurable (G v w) := fun hv hw =>
      (hint hv hw).lintegral_prod_right'
    have hinner : ∀ {v : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) →
        ∀ (z : Y) (Z : Fin n → Y), ∫⁻ X : Fin (n + 1) → Y,
          (∏ i, v ((Fin.cons z Z : Fin (n + 1) → Y) i) (X i)) * F X ∂confM ν (n + 1) =
            G v v (z, Z) := by
      intro v hv z Z
      have hm : Measurable fun X : Fin (n + 1) → Y =>
          (∏ i, v ((Fin.cons z Z : Fin (n + 1) → Y) i) (X i)) * F X :=
        (measurable_prodStep hv measurable_const measurable_id).mul hF
      rw [lintegral_pi_succ hm, ← lintegral_prod (μ := ν) (ν := confM ν n)
        (fun q : Y × (Fin n → Y) => (∏ i, v ((Fin.cons z Z : Fin (n + 1) → Y) i)
          ((Fin.cons q.1 q.2 : Fin (n + 1) → Y) i)) * F (Fin.cons q.1 q.2))
        (hm.comp (Unfold.measurable_cons measurable_fst measurable_snd)).aemeasurable]
      refine lintegral_congr fun q => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have houter : ∀ {v : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) →
        ∫⁻ Z : Fin (n + 1) → Y, E Z * (∫⁻ X, (∏ i, v (Z i) (X i)) * F X ∂confM ν (n + 1)) ^ 2
          ∂confM ν (n + 1) =
        ∫⁻ z, ∫⁻ Z : Fin n → Y, E (Fin.cons z Z) * G v v (z, Z) ^ 2 ∂confM ν n ∂ν := by
      intro v hv
      have hm : Measurable fun Z : Fin (n + 1) → Y =>
          E Z * (∫⁻ X, (∏ i, v (Z i) (X i)) * F X ∂confM ν (n + 1)) ^ 2 := by
        refine hE.mul (Measurable.pow_const (Measurable.lintegral_prod_right'
          (f := fun p : (Fin (n + 1) → Y) × (Fin (n + 1) → Y) =>
            (∏ i, v (p.1 i) (p.2 i)) * F p.2) ?_) 2)
        exact (measurable_prodStep hv measurable_fst measurable_snd).mul (hF.comp measurable_snd)
      rw [lintegral_pi_succ hm]
      refine lintegral_congr fun z => lintegral_congr fun Z => ?_
      rw [hinner hv]
    have hEG : ∀ {v w : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) →
        Measurable (Function.uncurry w) → Measurable fun q : Y × (Fin n → Y) =>
          E (Fin.cons q.1 q.2) * G v w q ^ 2 := fun hv hw => hEc.mul ((hGm hv hw).pow_const 2)
    rw [houter hv₁, houter hv₂]
    calc ∫⁻ z, ∫⁻ Z : Fin n → Y, E (Fin.cons z Z) * G v₁ v₁ (z, Z) ^ 2 ∂confM ν n ∂ν
        = ∫⁻ Z : Fin n → Y, ∫⁻ z, E (Fin.cons z Z) * G v₁ v₁ (z, Z) ^ 2 ∂ν ∂confM ν n :=
          lintegral_lintegral_swap (hEG hv₁ hv₁).aemeasurable
      _ ≤ ∫⁻ Z : Fin n → Y, ∫⁻ z, E (Fin.cons z Z) * G v₂ v₁ (z, Z) ^ 2 ∂ν ∂confM ν n := by
          refine lintegral_mono fun Z => ?_
          let Φ : Y → ℝ≥0∞ := fun x =>
            ∫⁻ X : Fin n → Y, (∏ i, v₁ (Z i) (X i)) * F (Fin.cons x X) ∂confM ν n
          have hΦi : Measurable fun q : Y × (Fin n → Y) =>
              (∏ i, v₁ (Z i) (q.2 i)) * F (Fin.cons q.1 q.2) :=
            (measurable_prodStep hv₁ measurable_const measurable_snd).mul hFc
          have hΦ : Measurable Φ := hΦi.lintegral_prod_right'
          have hG : ∀ {v : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry v) → ∀ z,
              G v v₁ (z, Z) = ∫⁻ x, v z x * Φ x ∂ν := by
            intro v hv z
            have h1 := lintegral_prod (μ := ν) (ν := confM ν n) _
              ((hint hv hv₁).comp (measurable_prodMk_left (x := (z, Z)))).aemeasurable
            refine h1.trans (lintegral_congr fun x => ?_)
            have h2 : Measurable fun X : Fin n → Y =>
                (∏ i, v₁ (Z i) (X i)) * F (Fin.cons x X) := hΦi.comp measurable_prodMk_left
            rw [← lintegral_const_mul _ h2]
            exact lintegral_congr fun X => mul_assoc _ _ _
          simp_rw [hG hv₁, hG hv₂]
          have hEz : Measurable fun z => E (Fin.cons z Z) := hEc.comp measurable_prodMk_right
          refine h _ hEz ?_ Φ hΦ
          have h1 := hc 0 (Fin.cons (Classical.arbitrary Y) Z : Fin (n + 1) → Y)
          simpa only [Fin.update_cons_zero] using h1
      _ = ∫⁻ z, ∫⁻ Z : Fin n → Y, E (Fin.cons z Z) * G v₂ v₁ (z, Z) ^ 2 ∂confM ν n ∂ν :=
          (lintegral_lintegral_swap (hEG hv₂ hv₁).aemeasurable).symm
      _ ≤ ∫⁻ z, ∫⁻ Z : Fin n → Y, E (Fin.cons z Z) * G v₂ v₂ (z, Z) ^ 2 ∂confM ν n ∂ν := by
          refine lintegral_mono fun z => ?_
          let F' : (Fin n → Y) → ℝ≥0∞ := fun X => ∫⁻ x, v₂ z x * F (Fin.cons x X) ∂ν
          have hvz : Measurable fun x => v₂ z x := hv₂.comp measurable_prodMk_left
          have hF'i : Measurable fun q : (Fin n → Y) × Y => v₂ z q.2 * F (Fin.cons q.2 q.1) :=
            (hvz.comp measurable_snd).mul (hFc.comp measurable_swap)
          have hF' : Measurable F' := hF'i.lintegral_prod_right'
          have hG : ∀ {w : Y → Y → ℝ≥0∞}, Measurable (Function.uncurry w) → ∀ Z : Fin n → Y,
              G v₂ w (z, Z) = ∫⁻ X, (∏ i, w (Z i) (X i)) * F' X ∂confM ν n := by
            intro w hw Z
            have h1 := lintegral_prod_symm (μ := ν) (ν := confM ν n) _
              ((hint hv₂ hw).comp (measurable_prodMk_left (x := (z, Z)))).aemeasurable
            refine h1.trans (lintegral_congr fun X => ?_)
            have h2 : Measurable fun x => v₂ z x * F (Fin.cons x X) :=
              hF'i.comp measurable_prodMk_left
            rw [← lintegral_const_mul _ h2]
            refine lintegral_congr fun x => ?_
            simp only [Function.comp_apply]
            ring
          simp_rw [hG hv₁, hG hv₂]
          have hEz : Measurable fun Z : Fin n → Y => E (Fin.cons z Z) :=
            hEc.comp measurable_prodMk_left
          refine form_mono hv₁ hv₂ h hEz (fun i Z => ?_) hF'
          have h1 := hc i.succ (Fin.cons z Z : Fin (n + 1) → Y)
          simpa only [Fin.cons_update] using h1

end BoseGas2D.Gas.RareArms
