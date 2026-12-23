-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Products of kernels with factors that are one on average

A kernel `A = a · e` is compared with `a`. When the factor `e` has the mean one and the mean square one
up to small errors with respect to a kernel `P ≥ a`, then the products of many kernels `A` are at most
the products of the kernels `a` plus a small error.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltLimit

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

/-- The kernel of `j + 1` steps. -/
def iterK (μ : Measure S) (A : S → S → ℝ≥0∞) : ℕ → S → S → ℝ≥0∞
  | 0, x, y => A x y
  | j + 1, x, y => ∫⁻ z, A x z * iterK μ A j z y ∂μ

/-- The function `φ` after `m` steps. -/
def iterF (μ : Measure S) (A : S → S → ℝ≥0∞) (φ : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0, x => φ x
  | m + 1, x => ∫⁻ z, A x z * iterF μ A φ m z ∂μ

/-- Two measurable maps inserted in a kernel. -/
theorem measurable_ins {A : S → S → ℝ≥0∞} (hA : Measurable (Function.uncurry A)) {γ : Type*}
    [MeasurableSpace γ] {f g : γ → S} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => A (f c) (g c) :=
  hA.comp (hf.prodMk hg)

section Basic

variable [SFinite μ] {A : S → S → ℝ≥0∞} {φ : S → ℝ≥0∞}

theorem measurable_iterK (hA : Measurable (Function.uncurry A)) :
    ∀ j, Measurable (Function.uncurry (iterK μ A j))
  | 0 => hA
  | j + 1 => by
    have h1 : Measurable fun p : (S × S) × S => A p.1.1 p.2 * iterK μ A j p.2 p.1.2 :=
      (hA.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((measurable_iterK hA j).comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    exact h1.lintegral_prod_right'

theorem measurable_iterF (hA : Measurable (Function.uncurry A)) (hφ : Measurable φ) :
    ∀ m, Measurable (iterF μ A φ m)
  | 0 => hφ
  | m + 1 => by
    have h1 : Measurable fun p : S × S => A p.1 p.2 * iterF μ A φ m p.2 :=
      hA.mul ((measurable_iterF hA hφ m).comp measurable_snd)
    exact h1.lintegral_prod_right'

omit [SFinite μ] in
theorem iterK_add (i : ℕ) (y : S) :
    ∀ (m : ℕ) (x : S), iterK μ A (i + m) x y = iterF μ A (fun z => iterK μ A i z y) m x
  | 0, x => rfl
  | m + 1, x => by
    change ∫⁻ z, A x z * iterK μ A (i + m) z y ∂μ = ∫⁻ z, A x z * iterF μ A _ m z ∂μ
    simp_rw [iterK_add i y m]

theorem iterF_succ_eq (hA : Measurable (Function.uncurry A)) (hφ : Measurable φ) :
    ∀ (m : ℕ) (x : S), iterF μ A φ (m + 1) x = ∫⁻ z, iterK μ A m x z * φ z ∂μ
  | 0, x => rfl
  | m + 1, x => by
    change ∫⁻ z, A x z * iterF μ A φ (m + 1) z ∂μ = ∫⁻ z, (∫⁻ q, A x q * iterK μ A m q z ∂μ) * φ z ∂μ
    have hm := measurable_iterK (μ := μ) hA m
    have hx : Measurable fun q => A x q := hA.comp (measurable_const.prodMk measurable_id)
    simp_rw [iterF_succ_eq hA hφ m]
    have h1 : ∀ z, A x z * ∫⁻ q, iterK μ A m z q * φ q ∂μ =
        ∫⁻ q, A x z * (iterK μ A m z q * φ q) ∂μ := fun z =>
      (lintegral_const_mul _ ((hm.comp (measurable_const.prodMk measurable_id)).mul hφ)).symm
    have h2 : ∀ z, (∫⁻ q, A x q * iterK μ A m q z ∂μ) * φ z =
        ∫⁻ q, A x q * (iterK μ A m q z * φ z) ∂μ := fun z => by
      have h3 : Measurable fun q => A x q * iterK μ A m q z :=
        hx.mul (hm.comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_mul_const _ h3]
      simp_rw [mul_assoc]
    simp_rw [h1, h2]
    exact lintegral_lintegral_swap
      ((hx.comp measurable_fst).mul (hm.mul (hφ.comp measurable_snd))).aemeasurable

theorem iterK_transpose (hA : Measurable (Function.uncurry A)) :
    ∀ (i : ℕ) (x y : S), iterK μ (fun x y => A y x) i y x = iterK μ A i x y
  | 0, x, y => rfl
  | i + 1, x, y => by
    change ∫⁻ z, A z y * iterK μ (fun x y => A y x) i z x ∂μ = _
    have hy : Measurable fun q => A q y := hA.comp (measurable_id.prodMk measurable_const)
    have h1 := iterK_add (μ := μ) (A := A) 0 y (i + 1) x
    rw [zero_add] at h1
    rw [h1, iterF_succ_eq hA (φ := fun z => iterK μ A 0 z y) hy]
    refine lintegral_congr fun z => ?_
    rw [iterK_transpose hA i x z, mul_comm]
    rfl

end Basic

/-- The factor `e` has the mean at least `g₁` and the mean square at most `g₂` with respect to `P`. The
property is stated for all quadratic polynomials that are nonnegative on the half line. -/
structure IsMeanOne (μ : Measure S) (P : S → S → ℝ≥0∞) (e : S → S → ℝ) (g₁ g₂ : ℝ) : Prop where
  nonneg : ∀ x z, 0 ≤ e x z
  low : 0 ≤ g₁
  low_le : g₁ ≤ 1
  high : 1 ≤ g₂
  quad : ∀ x α β κ, 0 ≤ α → 0 ≤ β → (∀ s, 0 ≤ s → 0 ≤ α * s ^ 2 - 2 * β * s + κ) →
    ∫⁻ z, P x z * ENNReal.ofReal (α * e x z ^ 2 - 2 * β * e x z + κ) ∂μ ≤
      ENNReal.ofReal (α * g₂ - 2 * β * g₁ + κ)

/-- The error after `m` steps, starting with the factor `r`. -/
def stepErr (g₁ g₂ l r : ℝ) (m : ℕ) : ℝ := (r ^ 2 * g₂ ^ m - 2 * r * g₁ ^ m + 1) / (2 * l) + l / 2

theorem le_one_add_stepErr {g₁ g₂ l r : ℝ} (hl : 0 < l) : r ≤ 1 + stepErr g₁ g₂ l r 0 := by
  unfold stepErr
  have h1 : 0 ≤ (r - 1 - l) ^ 2 / (2 * l) := by positivity
  have h2 : 1 + ((r ^ 2 * g₂ ^ 0 - 2 * r * g₁ ^ 0 + 1) / (2 * l) + l / 2) - r =
      (r - 1 - l) ^ 2 / (2 * l) := by
    field_simp
    ring
  linarith

theorem stepErr_nonneg_aux {g₁ g₂ l r : ℝ} (hl : 0 < l) (h1 : 0 ≤ g₁) (h1' : g₁ ≤ 1) (h2 : 1 ≤ g₂)
    (hr : 0 ≤ r) (m : ℕ) : 0 ≤ stepErr g₁ g₂ l r m := by
  unfold stepErr
  have h3 : g₁ ^ m ≤ 1 := pow_le_one₀ h1 h1'
  have h4 : 1 ≤ g₂ ^ m := one_le_pow₀ h2
  have h5 : 0 ≤ r ^ 2 * g₂ ^ m - 2 * r * g₁ ^ m + 1 := by
    nlinarith [sq_nonneg (r - 1), mul_le_mul_of_nonneg_left h4 (sq_nonneg r),
      mul_le_mul_of_nonneg_left h3 hr]
  positivity

/-- **Comparison.** The products of the kernels `a · e` applied to a bounded function. -/
theorem iterF_le [SFinite μ] {P a A : S → S → ℝ≥0∞} {e : S → S → ℝ} {g₁ g₂ l : ℝ}
    (ha : Measurable (Function.uncurry a)) (hP : Measurable (Function.uncurry P))
    (hem : Measurable (Function.uncurry e))
    (haP : ∀ x z, a x z ≤ P x z) (hA : ∀ x z, A x z = a x z * ENNReal.ofReal (e x z))
    (he : IsMeanOne μ P e g₁ g₂) (hl : 0 < l) {φ : S → ℝ≥0∞} (hφ : Measurable φ) {M : ℝ≥0∞}
    (hM : ∀ x, φ x ≤ M) :
    ∀ (m : ℕ) (r : ℝ), 0 ≤ r → ∀ x, ENNReal.ofReal r * iterF μ A φ m x ≤
      iterF μ a φ m x + M * ENNReal.ofReal (stepErr g₁ g₂ l r m)
  | 0, r, hr, x => by
    change ENNReal.ofReal r * φ x ≤ φ x + _
    have h0 := stepErr_nonneg_aux hl he.low he.low_le he.high hr 0
    calc ENNReal.ofReal r * φ x ≤ ENNReal.ofReal (1 + stepErr g₁ g₂ l r 0) * φ x := by
          gcongr
          exact le_one_add_stepErr hl
      _ = φ x + φ x * ENNReal.ofReal (stepErr g₁ g₂ l r 0) := by
          rw [ENNReal.ofReal_add zero_le_one h0, ENNReal.ofReal_one, add_mul, one_mul, mul_comm (φ x)]
      _ ≤ _ := by gcongr; exact hM x
  | m + 1, r, hr, x => by
    have hax : Measurable fun z => a x z := ha.comp (measurable_const.prodMk measurable_id)
    have hPx : Measurable fun z => P x z := hP.comp (measurable_const.prodMk measurable_id)
    have hex : Measurable fun z => e x z := hem.comp (measurable_const.prodMk measurable_id)
    have hAm : Measurable (Function.uncurry A) := by
      have : Function.uncurry A = fun p : S × S => a p.1 p.2 * ENNReal.ofReal (e p.1 p.2) :=
        funext fun p => hA p.1 p.2
      rw [this]
      exact ha.mul hem.ennreal_ofReal
    have hFa := measurable_iterF (μ := μ) ha hφ m
    have hFA := measurable_iterF (μ := μ) hAm hφ m
    have hg₁ : (0 : ℝ) ≤ g₁ ^ m := pow_nonneg he.low m
    have hg₁' : g₁ ^ m ≤ 1 := pow_le_one₀ he.low he.low_le
    have hg₂ : 1 ≤ g₂ ^ m := one_le_pow₀ he.high
    have herr : Measurable fun z => ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m) := by
      unfold stepErr
      fun_prop
    change ENNReal.ofReal r * ∫⁻ z, A x z * iterF μ A φ m z ∂μ ≤ ∫⁻ z, a x z * iterF μ a φ m z ∂μ + _
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ z, ENNReal.ofReal r * (A x z * iterF μ A φ m z) ∂μ
        ≤ ∫⁻ z, a x z * iterF μ a φ m z +
            M * (P x z * ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m)) ∂μ := by
          refine lintegral_mono fun z => ?_
          have h1 := iterF_le ha hP hem haP hA he hl hφ hM m (r * e x z)
            (mul_nonneg hr (he.nonneg x z)) z
          calc ENNReal.ofReal r * (A x z * iterF μ A φ m z)
              = a x z * (ENNReal.ofReal (r * e x z) * iterF μ A φ m z) := by
                rw [hA, ENNReal.ofReal_mul hr]; ring
            _ ≤ a x z * (iterF μ a φ m z +
                  M * ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m)) := by gcongr
            _ = a x z * iterF μ a φ m z +
                  M * (a x z * ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m)) := by ring
            _ ≤ _ := by gcongr; exact haP x z
      _ = ∫⁻ z, a x z * iterF μ a φ m z ∂μ +
            M * ∫⁻ z, P x z * ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m) ∂μ := by
          have h5 : Measurable fun z => a x z * iterF μ a φ m z := hax.mul hFa
          have h6 : Measurable fun z =>
              P x z * ENNReal.ofReal (stepErr g₁ g₂ l (r * e x z) m) := hPx.mul herr
          rw [lintegral_add_left h5, lintegral_const_mul _ h6]
      _ ≤ _ := by
          gcongr
          have h2 := he.quad x (r ^ 2 * g₂ ^ m / (2 * l)) (r * g₁ ^ m / (2 * l))
            (1 / (2 * l) + l / 2) (by positivity) (by positivity) fun s hs => by
              have h3 := stepErr_nonneg_aux hl he.low he.low_le he.high (mul_nonneg hr hs) m
              unfold stepErr at h3
              refine h3.trans_eq ?_
              ring
          have h4 : stepErr g₁ g₂ l r (m + 1) = r ^ 2 * g₂ ^ m / (2 * l) * g₂ -
              2 * (r * g₁ ^ m / (2 * l)) * g₁ + (1 / (2 * l) + l / 2) := by
            unfold stepErr
            ring
          rw [h4]
          refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) h2
          congr 2
          unfold stepErr
          ring

/-- **Comparison of the kernels** of an even number of steps. -/
theorem iterK_le [SFinite μ] {P a A : S → S → ℝ≥0∞} {e : S → S → ℝ} {g₁ g₂ l : ℝ}
    (ha : Measurable (Function.uncurry a)) (hP : Measurable (Function.uncurry P))
    (hem : Measurable (Function.uncurry e))
    (haP : ∀ x z, a x z ≤ P x z) (hA : ∀ x z, A x z = a x z * ENNReal.ofReal (e x z))
    (he : IsMeanOne μ P e g₁ g₂)
    (he' : IsMeanOne μ (fun x z => P z x) (fun x z => e z x) g₁ g₂) (hl : 0 < l) {i : ℕ}
    {M : ℝ≥0∞} (hMA : ∀ x y, iterK μ A i x y ≤ M) (hMa : ∀ x y, iterK μ a i x y ≤ M) (x y : S) :
    iterK μ A (i + (i + 1)) x y ≤ iterK μ a (i + (i + 1)) x y +
      2 * (M * ENNReal.ofReal (stepErr g₁ g₂ l 1 (i + 1))) := by
  have hAm : Measurable (Function.uncurry A) := by
    have : Function.uncurry A = fun p : S × S => a p.1 p.2 * ENNReal.ofReal (e p.1 p.2) :=
      funext fun p => hA p.1 p.2
    rw [this]
    exact ha.mul hem.ennreal_ofReal
  have hKA := measurable_iterK (μ := μ) hAm i
  have hKa := measurable_iterK (μ := μ) ha i
  have hKAy : Measurable fun z => iterK μ A i z y := hKA.comp (measurable_id.prodMk measurable_const)
  have hKay : Measurable fun z => iterK μ a i z y := hKa.comp (measurable_id.prodMk measurable_const)
  have hKax : Measurable fun z => iterK μ a i x z := hKa.comp (measurable_const.prodMk measurable_id)
  have hsw : ∀ {B : S → S → ℝ≥0∞}, Measurable (Function.uncurry B) →
      Measurable (Function.uncurry fun x z => B z x) := fun hB => hB.comp measurable_swap
  -- the first half
  have h1 := iterF_le ha hP hem haP hA he hl hKAy (fun z => hMA z y) (i + 1) 1 zero_le_one x
  -- the second half, read backwards
  have h2 := iterF_le (hsw ha) (hsw hP) (hem.comp measurable_swap) (fun x z => haP z x)
    (A := fun x z => A z x)
    (e := fun x z => e z x) (fun x z => hA z x) he' hl hKax (fun z => hMa x z) (i + 1) 1
    zero_le_one y
  rw [ENNReal.ofReal_one, one_mul] at h1 h2
  rw [iterF_succ_eq (hsw hAm) hKax, iterF_succ_eq (hsw ha) hKax] at h2
  simp_rw [iterK_transpose hAm, iterK_transpose ha] at h2
  rw [iterF_succ_eq ha hKAy] at h1
  rw [iterK_add i y (i + 1) x, iterK_add i y (i + 1) x, iterF_succ_eq ha hKay]
  refine h1.trans ?_
  have h3 : ∀ B : S → S → ℝ≥0∞, ∫⁻ z, iterK μ a i x z * iterK μ B i z y ∂μ =
      ∫⁻ z, iterK μ B i z y * iterK μ a i x z ∂μ := fun B =>
    lintegral_congr fun z => mul_comm _ _
  rw [h3 A, h3 a, two_mul, ← add_assoc]
  gcongr

end BoseGas2D.Gas.TiltLimit
