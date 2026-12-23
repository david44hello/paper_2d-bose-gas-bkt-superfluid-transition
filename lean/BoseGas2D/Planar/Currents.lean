-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs
public import BoseGas2D.Planar.CurrentsModel
import BoseGas2D.Planar.Synchronization

/-!
# From phase observations to integer currents

Proposition 6.1. Every edge that is not erased carries `M` independent fair coins, and the current
through it is the number of heads. One statement compares the laws of the divergence of the current
after moving a unit between two sites. The other bounds from below the fluctuations of the horizontal
currentTransport that remain when all divergences are fixed.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace BoseGas2D.Planar

/-- The outcomes of `M` coins on every edge. All outcomes have the same probability. -/
abbrev Coins (n M : ℕ) : Type := Edge n → Fin M → Bool

variable {n M : ℕ} [NeZero n]

/-- The number `X_e` of heads on an edge that is not erased, and zero on an erased edge. -/
def current (m : Mask n) (l : Coins n M) (e : Edge n) : ℤ :=
  if m e then 0 else ∑ j, if l e j then 1 else 0

/-- The divergence of a current, outgoing minus incoming. -/
def divergence (X : Edge n → ℤ) (x : Vertex n) : ℤ :=
  ∑ e, ((if e.1 = x then X e else 0) - if target e = x then X e else 0)

/-- The horizontal currentTransport `H = ∑_e h_e X_e`. -/
def currentTransport (X : Edge n → ℤ) : ℝ := ∑ e, twist n e * X e

/-- The mean over the coins. -/
def coinMean (f : Coins n M → ℝ) : ℝ := (∑ l, f l) / Fintype.card (Coins n M)

open Classical in
/-- The probability `p_d` that the divergence of the current is `d`. -/
def divLaw (M : ℕ) (m : Mask n) (d : Vertex n → ℤ) : ℝ :=
  coinMean fun l : Coins n M => if divergence (current m l) = d then 1 else 0

open Classical in
/-- The overlap `∑_d √(p_d p_{d+s})` with `s = δ_a - δ_b`. -/
def currentAffinity (M : ℕ) (m : Mask n) (a b : Vertex n) : ℝ :=
  ∑ d ∈ Finset.univ.image fun l : Coins n M => divergence (current m l),
    √(divLaw M m d * divLaw M m (d + Pi.single a 1 - Pi.single b 1))

open Classical in
/-- The mean conditional variance `E Var(H | D)` at a given mask. -/
def condVariance (M : ℕ) (m : Mask n) : ℝ :=
  coinMean fun l : Coins n M => (currentTransport (current m l) -
    (∑ l' : Coins n M with divergence (current m l') = divergence (current m l),
      currentTransport (current m l')) /
        (Finset.univ.filter fun l' : Coins n M =>
          divergence (current m l') = divergence (current m l)).card) ^ 2

namespace Currents

open TurnExp
open scoped ComplexConjugate

/-! ### The phase of a current -/

lemma sum_smul_seen (m : Mask n) (l : Coins n M) (g : Edge n → UnitAddCircle) :
    ∑ e, (∑ j, if l e j then (1 : ℤ) else 0) • seen (m e) (g e) = ∑ e, current m l e • g e := by
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : m e <;> simp [seen, current, h]

/-- Summation by parts. -/
lemma sum_smul_grad (X : Edge n → ℤ) (θ : Vertex n → UnitAddCircle) :
    ∑ e, X e • grad θ e = -∑ x, divergence X x • θ x := by
  have h : ∑ x, divergence X x • θ x = ∑ e, (X e • θ e.1 - X e • θ (target e)) := by
    simp only [divergence, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [grad, smul_sub, neg_sub]

lemma sum_smul_twist (X : Edge n → ℤ) (t : ℝ) :
    ∑ e, X e • ((t * twist n e : ℝ) : UnitAddCircle) =
      ((t * currentTransport X : ℝ) : UnitAddCircle) := by
  rw [currentTransport, Finset.mul_sum]
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun e : Edge n => t * (twist n e * X e)) Finset.univ
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) h.symm
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  change _ = ((t * (twist n e * X e) : ℝ) : UnitAddCircle)
  congr 1
  ring

/-- The signal on an edge. -/
def gain (θ : Vertex n → UnitAddCircle) (t : ℝ) (e : Edge n) : UnitAddCircle :=
  grad θ e + ((t * twist n e : ℝ) : UnitAddCircle)

/-- The coefficient of an outcome at the twist `t`. -/
def coef (m : Mask n) (t : ℝ) (l : Coins n M) : ℂ :=
  eTurn ((-(t * currentTransport (current m l)) : ℝ) : UnitAddCircle)

lemma eTurn_phase (m : Mask n) (l : Coins n M) (θ : Vertex n → UnitAddCircle) (t : ℝ) :
    eTurn (-∑ e, (∑ j, if l e j then (1 : ℤ) else 0) • seen (m e) (gain θ t e)) =
      coef m t l * char (divergence (current m l)) θ := by
  rw [sum_smul_seen, coef, char, ← eTurn_add]
  congr 1
  simp only [gain, smul_add, Finset.sum_add_distrib]
  rw [sum_smul_grad, sum_smul_twist, AddCircle.coe_neg]
  abel

/-- The number of outcomes. -/
def total (n M : ℕ) [NeZero n] : ℝ := Fintype.card (Coins n M)

lemma total_pos : 0 < total n M := Nat.cast_pos.2 Fintype.card_pos

/-- The density of the observations at a fixed mask. -/
lemma density_mask (m : Mask n) (θ : Vertex n → UnitAddCircle) (t : ℝ)
    (y : Edge n → Fin M → UnitAddCircle) :
    ∏ e, ∏ j, (1 + (eTurn (y e j - seen (m e) (gain θ t e))).re) =
      (total n M)⁻¹ * ‖∑ l : Coins n M,
        coef m t l * bitChar l y * char (divergence (current m l)) θ‖ ^ 2 := by
  rw [density_eq (fun e => seen (m e) (gain θ t e)) y, total]
  congr 3
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [eTurn_phase]; ring

/-! ### The mean of a test at a fixed mask -/

section Mask

variable [NeZero M]

/-- The Fourier coefficient in the phases of the mean of a test at a fixed mask. -/
def maskMean (M : ℕ) [NeZero M] (m : Mask n) (W : (Edge n → UnitAddCircle) → ℂ)
    (s : Vertex n → ℤ) (t : ℝ) : ℂ :=
  ∫ θ : Vertex n → UnitAddCircle,
    char s θ * ∫ ξ, W (observation θ t ξ) ∂(errorMeasure (reportError M) m)

/-- The mean of a test in terms of the sectors of the divergence. -/
lemma exists_maskMean (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) :
    ∃ T : (Edge n → Fin M → UnitAddCircle) → ℂ, Measurable T ∧ (∀ y, ‖T y‖ ≤ 1) ∧
      ∀ (s : Vertex n → ℤ) (t : ℝ), maskMean M m W s t = ((total n M)⁻¹ : ℝ) *
        ∫ y, T y * ∑ d ∈ Finset.univ.image fun l : Coins n M => divergence (current m l),
          part bitChar (fun l : Coins n M => divergence (current m l)) (coef m t) d y *
            conj (part bitChar (fun l : Coins n M => divergence (current m l)) (coef m t)
              (d + s) y) := by
  obtain ⟨T, hT, hT1, hmean⟩ := exists_test (M := M) m hW hW1
  refine ⟨T, hT, hT1, fun s t => ?_⟩
  rw [← integral_char_mul_test continuous_bitChar hT hT1, ← integral_const_mul, maskMean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have h : ∫ ξ, W (observation θ t ξ) ∂(errorMeasure (reportError M) m) =
      ∫ y, T y * ((∏ e, ∏ j, (1 + (eTurn (y e j - seen (m e) (gain θ t e))).re) : ℝ) : ℂ) :=
    hmean (gain θ t)
  simp only
  rw [h, mul_left_comm, ← integral_const_mul (((total n M)⁻¹ : ℝ) : ℂ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [density_mask]
  push_cast
  ring

omit [NeZero M] in
lemma norm_coef (m : Mask n) (t : ℝ) (l : Coins n M) : ‖coef m t l‖ = 1 := norm_eTurn _

omit [NeZero M] in
lemma divLaw_eq (m : Mask n) (d : Vertex n → ℤ) :
    divLaw M m d = (total n M)⁻¹ *
      ∑ l : Coins n M, if divergence (current m l) = d then (1 : ℝ) else 0 := by
  rw [divLaw, coinMean, total, div_eq_inv_mul]

/-- The correlation of a test with the open phase is at most the currentAffinity. -/
lemma norm_maskMean_le (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) (a b : Vertex n) :
    ‖maskMean M m W (Pi.single a 1 - Pi.single b 1) 0‖ ≤ currentAffinity M m a b := by
  obtain ⟨T, hT, hT1, h⟩ := exists_maskMean (M := M) m hW hW1
  have hA : 0 ≤ (total n M)⁻¹ := inv_nonneg.2 total_pos.le
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
  refine (mul_le_mul_of_nonneg_left (norm_integral_overlap_le continuous_bitChar
    integral_bitChar_mul_conj hT hT1 _ _) hA).trans (le_of_eq ?_)
  rw [Finset.mul_sum, currentAffinity]
  refine Finset.sum_congr (by congr!) fun d _ => ?_
  simp only [norm_coef, one_pow]
  rw [divLaw_eq, divLaw_eq, ← add_sub_assoc, mul_mul_mul_comm,
    Real.sqrt_mul (mul_self_nonneg (total n M)⁻¹), Real.sqrt_mul_self hA]

open Classical in
/-- The mean currentTransport in a sector. -/
def sectorMean (M : ℕ) (m : Mask n) (d : Vertex n → ℤ) : ℝ :=
  (∑ l' : Coins n M with divergence (current m l') = d, currentTransport (current m l')) /
    (Finset.univ.filter fun l' : Coins n M => divergence (current m l') = d).card

omit [NeZero M] in
lemma condVariance_eq (m : Mask n) : condVariance M m = (total n M)⁻¹ * ∑ l : Coins n M,
    (currentTransport (current m l) - sectorMean M m (divergence (current m l))) ^ 2 := by
  rw [condVariance, coinMean, total, div_eq_inv_mul]
  rfl

/-- A half twist changes the mean of a test by little when the conditional variance is small. -/
lemma norm_maskMean_sub_le (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) :
    ‖maskMean M m W 0 0 - maskMean M m W 0 (1 / 2)‖ ≤
      2 * Real.pi ^ 2 * condVariance M m + 1 / 2 := by
  obtain ⟨T, hT, hT1, h⟩ := exists_maskMean (M := M) m hW hW1
  have hA : 0 ≤ (total n M)⁻¹ := inv_nonneg.2 total_pos.le
  have h0 : coef (M := M) m 0 = fun _ => 1 := by
    funext l; simp [coef, eTurn_zero]
  rw [h, h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, h0]
  simp only [add_zero]
  refine (mul_le_mul_of_nonneg_left (norm_integral_twist_le continuous_bitChar
    integral_bitChar_mul_conj hT hT1 (fun l : Coins n M => currentTransport (current m l))
      (sectorMean M m)) hA).trans (le_of_eq ?_)
  have hne : (Fintype.card (Coins n M) : ℝ) ≠ 0 := (total_pos (n := n) (M := M)).ne'
  rw [condVariance_eq, total]
  field_simp

lemma integrable_maskMean (m : Mask n) {W : (Edge n → UnitAddCircle) → ℂ} (hW : Measurable W)
    (hW1 : ∀ Y, ‖W Y‖ ≤ 1) (s : Vertex n → ℤ) (t : ℝ) :
    Integrable fun θ : Vertex n → UnitAddCircle =>
      char s θ * ∫ ξ, W (observation θ t ξ) ∂(errorMeasure (reportError M) m) := by
  have : ∀ e : Edge n, IsProbabilityMeasure (reportError M e (m e)) := fun e =>
    (turnLaw_lift M (m e)).1
  have hP : IsProbabilityMeasure (errorMeasure (reportError M) m) := by
    unfold errorMeasure; infer_instance
  have hS : SFinite (errorMeasure (reportError M) m) := by
    unfold errorMeasure; infer_instance
  have hobs : Measurable fun q : (Vertex n → UnitAddCircle) × (Edge n → ℝ) =>
      observation q.1 t q.2 := by
    refine measurable_pi_iff.2 fun e => ?_
    have h₁ : ∀ x : Vertex n, Measurable fun q : (Vertex n → UnitAddCircle) × (Edge n → ℝ) =>
        q.1 x := fun x => (measurable_pi_apply x).comp measurable_fst
    have h₂ : Measurable fun q : (Vertex n → UnitAddCircle) × (Edge n → ℝ) =>
        (q.2 e : UnitAddCircle) :=
      AddCircle.measurable_mk'.comp ((measurable_pi_apply e).comp measurable_snd)
    exact (((h₁ _).sub (h₁ _)).add_const _).add h₂
  have hj : Measurable fun q : (Vertex n → UnitAddCircle) × (Edge n → ℝ) =>
      W (observation q.1 t q.2) := hW.comp hobs
  have hm : Measurable fun θ : Vertex n → UnitAddCircle =>
      ∫ ξ, W (observation θ t ξ) ∂(errorMeasure (reportError M) m) :=
    hj.stronglyMeasurable.integral_prod_right'.measurable
  refine Integrable.of_bound ((continuous_char s).measurable.mul hm).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun θ => ?_)
  rw [norm_mul, norm_char, one_mul]
  exact (norm_integral_le_of_norm_le_const (C := 1)
    (Filter.Eventually.of_forall fun ξ => hW1 _)).trans (by simp)

/-- The Fourier coefficients of the expectation are averages over the mask. -/
lemma integral_expectation (μ : Measure (Mask n)) [IsProbabilityMeasure μ]
    {W : (Edge n → UnitAddCircle) → Mask n → ℂ} (hW : ∀ m, Measurable fun Y => W Y m)
    (hW1 : ∀ Y m, ‖W Y m‖ ≤ 1) (s : Vertex n → ℤ) (t : ℝ) :
    ∫ θ, char s θ * expectation μ (reportError M) θ t W =
      ∫ m, maskMean M m (fun Y => W Y m) s t ∂μ := by
  have e : ∀ θ, char s θ * expectation μ (reportError M) θ t W =
      ∑ m, μ.real {m} • (char s θ *
        ∫ ξ, W (observation θ t ξ) m ∂(errorMeasure (reportError M) m)) := fun θ => by
    rw [expectation, integral_fintype Integrable.of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_smul_comm]
  have hi : ∀ m, Integrable fun θ : Vertex n → UnitAddCircle => μ.real {m} • (char s θ *
      ∫ ξ, W (observation θ t ξ) m ∂(errorMeasure (reportError M) m)) := fun m =>
    (integrable_maskMean m (hW m) (fun Y => hW1 Y m) s t).smul (μ.real {m})
  simp only [e]
  rw [integral_finsetSum _ fun m _ => hi m, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_smul]
  rfl

/-! ### The two bounds -/

lemma char_single (a b : Vertex n) (θ : Vertex n → UnitAddCircle) :
    char (Pi.single a 1 - Pi.single b 1) θ = eTurn (θ a - θ b) := by
  rw [char]
  congr 1
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The open test bounds the mean currentAffinity from below. -/
lemma le_integral_affinity (μ : Measure (Mask n)) [IsProbabilityMeasure μ] {α c C : ℝ}
    {a b : Vertex n} (h : HasOpenTest μ (reportError M) α c C a b) :
    c * (1 + (supDist a b : ℝ)) ^ (-α) ≤ ∫ m, currentAffinity M m a b ∂μ := by
  obtain ⟨U, hU, hU1, -, -, u, hu, hmean⟩ := h
  have h₁ := integral_expectation (M := M) μ hU hU1 (Pi.single a 1 - Pi.single b 1) 0
  have h₂ : ∀ θ : Vertex n → UnitAddCircle, char (Pi.single a 1 - Pi.single b 1) θ *
      expectation μ (reportError M) θ 0 U = (u : ℂ) := fun θ => by
    rw [hmean, char_single, mul_left_comm, ← eTurn_add, sub_add_sub_cancel, sub_self, eTurn_zero,
      mul_one]
  simp only [h₂, integral_const, probReal_univ, one_smul] at h₁
  calc _ ≤ u := hu
    _ ≤ ‖(u : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self u
    _ ≤ ∫ m, ‖maskMean M m (fun Y => U Y m) (Pi.single a 1 - Pi.single b 1) 0‖ ∂μ := by
        rw [h₁]; exact norm_integral_le_integral_norm _
    _ ≤ _ := integral_mono Integrable.of_finite Integrable.of_finite fun m =>
        norm_maskMean_le m (hU m) (fun Y => hU1 Y m) a b

/-- The winding test bounds the mean conditional variance from below. -/
lemma le_integral_condVariance (μ : Measure (Mask n)) [IsProbabilityMeasure μ]
    (h : HasWindingTest μ (reportError M)) :
    1 / (4 * Real.pi ^ 2) ≤ ∫ m, condVariance M m ∂μ := by
  obtain ⟨W, hW, hW1, -, -, w, hw, hmean⟩ := h
  have hpi := Real.pi_pos
  have h₁ : ∀ t : ℝ, (w : ℂ) * eTurn (t : UnitAddCircle) =
      ∫ m, maskMean M m (fun Y => W Y m) 0 t ∂μ := fun t => by
    rw [← integral_expectation (M := M) μ hW hW1 0 t]
    have : ∀ θ : Vertex n → UnitAddCircle, char 0 θ = 1 := fun θ => by simp [char, eTurn_zero]
    simp [hmean, this]
  have e₀ : eTurn ((0 : ℝ) : UnitAddCircle) = 1 := by simp [eTurn_zero]
  have e₁ : eTurn ((1 / 2 : ℝ) : UnitAddCircle) = -1 := by
    rw [TurnExp.eTurn_coe, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
  have h₂ : ((2 * w : ℝ) : ℂ) = ∫ m, (maskMean M m (fun Y => W Y m) 0 0 -
      maskMean M m (fun Y => W Y m) 0 (1 / 2)) ∂μ := by
    rw [integral_sub Integrable.of_finite Integrable.of_finite, ← h₁, ← h₁, e₀, e₁]
    push_cast; ring
  have h₃ : 2 * w ≤ 2 * Real.pi ^ 2 * ∫ m, condVariance M m ∂μ + 1 / 2 := by
    calc 2 * w ≤ ‖((2 * w : ℝ) : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self _
      _ ≤ ∫ m, ‖maskMean M m (fun Y => W Y m) 0 0 -
          maskMean M m (fun Y => W Y m) 0 (1 / 2)‖ ∂μ := by
          rw [h₂]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ m, (2 * Real.pi ^ 2 * condVariance M m + 1 / 2) ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite fun m =>
            norm_maskMean_sub_le m (hW m) fun Y => hW1 Y m
      _ = _ := by
          rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul]
          simp
  rw [div_le_iff₀ (by positivity)]
  linarith

end Mask

end Currents

/-- **Proposition 6.1.** -/
theorem exists_current_bounds (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (p c : ℝ) (n₀ : ℕ), 1 ≤ M ∧ 0 < p ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n], n₀ ≤ n →
      ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
        (∀ a b : Vertex n, c * (1 + (supDist a b : ℝ)) ^ (-ε) ≤ ∫ m, currentAffinity M m a b ∂μ) ∧
          c ≤ ∫ m, condVariance M m ∂μ := by
  obtain ⟨p₀, σ₀, c, C, hp₀, hσ₀, hc, -, n₀, H⟩ := planar_synchronization ε hε
  -- so many observations that the reports are precise
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / σ₀ ^ 2)
  have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 1 / σ₀ ^ 2).trans hM
  have hM1 : 1 ≤ M := Nat.cast_pos.1 hM0
  have : NeZero M := ⟨by omega⟩
  have hσ : 3 / (4 * (M : ℝ)) ≤ σ₀ ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hM
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpi : 0 < 1 / (4 * Real.pi ^ 2) := by positivity
  refine ⟨M, p₀, min c (1 / (4 * Real.pi ^ 2)), n₀, hM1, hp₀, lt_min hc hpi,
    fun n _ hn μ _ hμ => ?_⟩
  obtain ⟨hwind, hopen⟩ := H n hn p₀ σ₀ le_rfl hσ₀.le le_rfl μ hμ _
    (Currents.errorLaw_report (n := n) M hσ)
  refine ⟨fun a b => ?_, (min_le_right _ _).trans (Currents.le_integral_condVariance μ hwind)⟩
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    (Currents.le_integral_affinity μ (hopen a b))

end BoseGas2D.Planar
