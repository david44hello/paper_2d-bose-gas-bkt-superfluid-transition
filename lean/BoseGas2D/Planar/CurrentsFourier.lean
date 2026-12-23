-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.TurnExp

/-!
# Sums of characters over sectors

Characters on products of circles, the expansion of the density of the observations over the
outcomes of fair coins, and two bounds for bounded tests against squared sums of orthonormal
functions: the overlap of neighbouring sectors, and the change under a twist.
-/

@[expose] public section
noncomputable section

open MeasureTheory BoseGas2D.Planar.TurnExp
open scoped ComplexConjugate

namespace BoseGas2D.Planar

namespace Currents

/-! ### Characters -/

lemma integral_eTurn_zsmul (k : ℤ) :
    ∫ u : UnitAddCircle, eTurn (k • u) = if k = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h, eTurn_zero]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := (volume : Measure UnitAddCircle))
      (fourier_add_half_inv_index (T := 1) h one_pos)

lemma eTurn_sum {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    eTurn (∑ i ∈ s, f i) = ∏ i ∈ s, eTurn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eTurn_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, eTurn_add, ih, Finset.prod_insert ha]

lemma prod_ite_one_zero {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    [Decidable (∀ i, p i)] :
    ∏ i, (if p i then (1 : ℂ) else 0) = if ∀ i, p i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => by simp [h i]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The character `e(⟨k,θ⟩)`. -/
def char {V : Type*} [Fintype V] (k : V → ℤ) (θ : V → UnitAddCircle) : ℂ :=
  eTurn (∑ x, k x • θ x)

section Char

variable {V : Type*} [Fintype V]

lemma continuous_char (k : V → ℤ) : Continuous (char k) :=
  continuous_eTurn.comp (continuous_finsetSum _ fun x _ => (continuous_apply x).zsmul (k x))

lemma norm_char (k : V → ℤ) (θ : V → UnitAddCircle) : ‖char k θ‖ = 1 := norm_eTurn _

lemma char_add (k k' : V → ℤ) (θ : V → UnitAddCircle) :
    char (k + k') θ = char k θ * char k' θ := by
  simp only [char, Pi.add_apply, add_zsmul, Finset.sum_add_distrib, eTurn_add]

lemma char_neg (k : V → ℤ) (θ : V → UnitAddCircle) : char (-k) θ = conj (char k θ) := by
  simp only [char, Pi.neg_apply, neg_zsmul, Finset.sum_neg_distrib, eTurn_neg]

lemma integral_char (k : V → ℤ) [Decidable (k = 0)] :
    ∫ θ : V → UnitAddCircle, char k θ = if k = 0 then 1 else 0 := by
  classical
  simp only [char, eTurn_sum]
  rw [integral_fintype_prod_volume_eq_prod (fun x (u : UnitAddCircle) => eTurn (k x • u))]
  simp only [integral_eTurn_zsmul]
  rw [prod_ite_one_zero]
  simp only [funext_iff, Pi.zero_apply]

end Char

/-! ### Characters of the observations -/

section Bits

variable {E : Type*} [Fintype E] {M : ℕ}

/-- The character `e(⟨l,y⟩)` of the outcomes `l` of the coins. -/
def bitChar (l : E → Fin M → Bool) (y : E → Fin M → UnitAddCircle) : ℂ :=
  eTurn (∑ e, ∑ j, if l e j then y e j else 0)

lemma continuous_bitChar (l : E → Fin M → Bool) : Continuous (bitChar l) := by
  refine continuous_eTurn.comp
    (continuous_finsetSum _ fun e _ => continuous_finsetSum _ fun j _ => ?_)
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply e)
  · exact continuous_const

lemma integral_double (k : E → Fin M → ℤ) [Decidable (k = 0)] :
    ∫ y : E → Fin M → UnitAddCircle, eTurn (∑ e, ∑ j, k e j • y e j) =
      if k = 0 then 1 else 0 := by
  classical
  simp only [eTurn_sum Finset.univ fun e => ∑ j, k e j • _]
  rw [integral_fintype_prod_volume_eq_prod
    (fun e (u : Fin M → UnitAddCircle) => eTurn (∑ j, k e j • u j))]
  have h : ∀ e, ∫ u : Fin M → UnitAddCircle, eTurn (∑ j, k e j • u j) =
      if k e = 0 then 1 else 0 := fun e => integral_char (k e)
  simp only [h]
  rw [prod_ite_one_zero]
  congr 1
  exact propext funext_iff.symm

lemma integral_bitChar_mul_conj [DecidableEq E] (l l' : E → Fin M → Bool) :
    ∫ y : E → Fin M → UnitAddCircle, bitChar l y * conj (bitChar l' y) =
      if l = l' then 1 else 0 := by
  classical
  set k : E → Fin M → ℤ := fun e j => (if l e j then 1 else 0) - if l' e j then 1 else 0 with hk
  have h : ∀ y : E → Fin M → UnitAddCircle, bitChar l y * conj (bitChar l' y) =
      eTurn (∑ e, ∑ j, k e j • y e j) := fun y => by
    rw [bitChar, bitChar, ← eTurn_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hk, sub_zsmul]
    split_ifs <;> simp
  simp only [h]
  rw [integral_double]
  have : k = 0 ↔ l = l' := by
    constructor
    · intro h0
      funext e j
      have := congrFun (congrFun h0 e) j
      simp only [hk, Pi.zero_apply] at this
      cases h₁ : l e j <;> cases h₂ : l' e j <;> simp [h₁, h₂] at this ⊢
    · rintro rfl
      funext e j
      simp [hk]
  simp only [this]

lemma one_add_re_eTurn (u : UnitAddCircle) : 1 + (eTurn u).re = ‖1 + eTurn u‖ ^ 2 / 2 := by
  have h : (eTurn u).re ^ 2 + (eTurn u).im ^ 2 = 1 := by
    have := Complex.sq_norm_sub_sq_re (eTurn u)
    rw [norm_eTurn] at this
    linarith
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  linarith

lemma prod_one_add (z : E → Fin M → ℂ) [DecidableEq E] :
    ∏ e, ∏ j, (1 + z e j) = ∑ l : E → Fin M → Bool, ∏ e, ∏ j, if l e j then z e j else 1 := by
  have h : ∀ e, ∏ j, (1 + z e j) = ∑ b : Fin M → Bool, ∏ j, if b j then z e j else 1 := fun e => by
    have := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Bool))
      (fun j b => if b then z e j else 1)
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [add_comm]
  simp only [h]
  have := Finset.prod_univ_sum (fun _ : E => (Finset.univ : Finset (Fin M → Bool)))
    (fun e b => ∏ j, if b j then z e j else 1)
  rwa [Fintype.piFinset_univ] at this

/-- The density of the observations with the signals `a`, over the outcomes of the coins. -/
lemma density_eq [DecidableEq E] (a : E → UnitAddCircle) (y : E → Fin M → UnitAddCircle) :
    ∏ e, ∏ j, (1 + (eTurn (y e j - a e)).re) =
      (Fintype.card (E → Fin M → Bool) : ℝ)⁻¹ *
        ‖∑ l : E → Fin M → Bool, bitChar l y *
          eTurn (-∑ e, (∑ j, if l e j then (1 : ℤ) else 0) • a e)‖ ^ 2 := by
  have h₁ : ∑ l : E → Fin M → Bool, bitChar l y *
      eTurn (-∑ e, (∑ j, if l e j then (1 : ℤ) else 0) • a e) =
        ∏ e, ∏ j, (1 + eTurn (y e j - a e)) := by
    rw [prod_one_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bitChar, ← eTurn_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, eTurn_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib, eTurn_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [eTurn_zero]
  rw [h₁, norm_prod, ← Finset.prod_pow]
  simp only [norm_prod, ← Finset.prod_pow, one_add_re_eTurn, Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool]
  push_cast
  rw [div_eq_inv_mul]

end Bits

/-! ### Orthonormal functions -/

section Sector

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
  {L : Type*} [Fintype L] {χ : L → Y → ℂ}

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
lemma continuous_comb (hχ : ∀ l, Continuous (χ l)) (c : L → ℂ) :
    Continuous fun y => ∑ l, c l * χ l y :=
  continuous_finsetSum _ fun l _ => continuous_const.mul (hχ l)

lemma parseval [DecidableEq L] (hχ : ∀ l, Continuous (χ l))
    (orth : ∀ l l', ∫ y, χ l y * conj (χ l' y) ∂ν = if l = l' then 1 else 0) (c : L → ℂ) :
    ∫ y, ‖∑ l, c l * χ l y‖ ^ 2 ∂ν = ∑ l, ‖c l‖ ^ 2 := by
  have hc : ∀ l l', Integrable (fun y => c l * conj (c l') * (χ l y * conj (χ l' y))) ν :=
    fun l l' => integrable_of_continuous (continuous_const.mul
      ((hχ l).mul (Complex.continuous_conj.comp (hχ l'))))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e : ∀ y, ((‖∑ l, c l * χ l y‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ l', c l * conj (c l') * (χ l y * conj (χ l' y)) := fun y => by
    rw [ofReal_norm_sq, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hc l l']
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun l' _ => hc l l']
  simp only [integral_const_mul, orth]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← ofReal_norm_sq]; push_cast; rfl

/-- The part of a combination in the sector `d`. -/
def part {Δ : Type*} [DecidableEq Δ] (χ : L → Y → ℂ) (D : L → Δ) (c : L → ℂ) (d : Δ) (y : Y) : ℂ :=
  ∑ l, (if D l = d then c l else 0) * χ l y

variable {Δ : Type*} [DecidableEq Δ] {D : L → Δ}

omit [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] in
lemma continuous_part (hχ : ∀ l, Continuous (χ l)) (c : L → ℂ) (d : Δ) :
    Continuous (part χ D c d) := continuous_comb hχ _

lemma integral_part_sq [DecidableEq L] (hχ : ∀ l, Continuous (χ l))
    (orth : ∀ l l', ∫ y, χ l y * conj (χ l' y) ∂ν = if l = l' then 1 else 0) (c : L → ℂ) (d : Δ) :
    ∫ y, ‖part χ D c d y‖ ^ 2 ∂ν = ∑ l, if D l = d then ‖c l‖ ^ 2 else 0 := by
  unfold part
  rw [parseval hχ orth]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma sum_sectors {A : Type*} [AddCommMonoid A] (f : L → A) :
    ∑ d ∈ Finset.univ.image D, ∑ l, (if D l = d then f l else 0) = ∑ l, f l := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ l))]

/-! ### The average over the phases -/

section Average

variable {V : Type*} [Fintype V] {D : L → V → ℤ}

/-- The Fourier coefficients in `θ` of a squared sum are overlaps of sectors. -/
lemma integral_char_mul_sq [DecidableEq (V → ℤ)] (z : L → ℂ) (s : V → ℤ) :
    ∫ θ : V → UnitAddCircle, char s θ * ((‖∑ l, z l * char (D l) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ Finset.univ.image D, (∑ l, if D l = d then z l else 0) *
        conj (∑ l, if D l = d + s then z l else 0) := by
  have e : ∀ θ : V → UnitAddCircle, char s θ * ((‖∑ l, z l * char (D l) θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ l, ∑ l', z l * conj (z l') * char (s + D l + -D l') θ := fun θ => by
    rw [ofReal_norm_sq, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul, char_add, char_add, char_neg]; ring
  have hc : ∀ l l', Integrable fun θ : V → UnitAddCircle =>
      z l * conj (z l') * char (s + D l + -D l') θ :=
    fun l l' => integrable_of_continuous (continuous_const.mul (continuous_char _))
  simp only [e]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ => hc l l']
  have h₁ : ∀ l, ∫ θ : V → UnitAddCircle, ∑ l', z l * conj (z l') * char (s + D l + -D l') θ =
      z l * conj (∑ l', if D l' = D l + s then z l' else 0) := fun l => by
    rw [integral_finsetSum _ fun l' _ => hc l l', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [integral_const_mul, integral_char]
    have : s + D l + -D l' = 0 ↔ D l' = D l + s := by
      rw [← sub_eq_add_neg, sub_eq_zero, eq_comm, add_comm s]
    simp only [this]
    split_ifs <;> simp
  simp only [h₁]
  rw [← sum_sectors (D := D)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [h]
  · rw [zero_mul]

lemma integrable_test {T F : Y → ℂ} (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1)
    (hF : Continuous F) : Integrable (fun y => T y * F y) ν :=
  (integrable_of_continuous hF).bdd_mul hT.aestronglyMeasurable (Filter.Eventually.of_forall hT1)

lemma integral_char_mul_test [SecondCountableTopology Y] [DecidableEq (V → ℤ)]
    (hχ : ∀ l, Continuous (χ l)) {T : Y → ℂ} (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1)
    (c : L → ℂ) (s : V → ℤ) :
    ∫ θ : V → UnitAddCircle, char s θ *
        ∫ y, T y * ((‖∑ l, c l * χ l y * char (D l) θ‖ ^ 2 : ℝ) : ℂ) ∂ν =
      ∫ y, T y * ∑ d ∈ Finset.univ.image D, part χ D c d y * conj (part χ D c (d + s) y) ∂ν := by
  have hcont : Continuous fun q : (V → UnitAddCircle) × Y =>
      char s q.1 * ((‖∑ l, c l * χ l q.2 * char (D l) q.1‖ ^ 2 : ℝ) : ℂ) := by
    refine ((continuous_char s).comp continuous_fst).mul (Complex.continuous_ofReal.comp ?_)
    refine (continuous_norm.comp (continuous_finsetSum _ fun l _ => ?_)).pow 2
    exact (continuous_const.mul ((hχ l).comp continuous_snd)).mul
      ((continuous_char _).comp continuous_fst)
  have hT' : Measurable fun q : (V → UnitAddCircle) × Y => T q.2 := hT.comp measurable_snd
  have hint : Integrable (fun q : (V → UnitAddCircle) × Y => T q.2 *
      (char s q.1 * ((‖∑ l, c l * χ l q.2 * char (D l) q.1‖ ^ 2 : ℝ) : ℂ)))
      ((volume : Measure (V → UnitAddCircle)).prod ν) :=
    integrable_test hT' (fun q => hT1 q.2) hcont
  simp only [← integral_const_mul]
  have e : ∀ (θ : V → UnitAddCircle) (y : Y),
      char s θ * (T y * ((‖∑ l, c l * χ l y * char (D l) θ‖ ^ 2 : ℝ) : ℂ)) =
        T y * (char s θ * ((‖∑ l, c l * χ l y * char (D l) θ‖ ^ 2 : ℝ) : ℂ)) :=
    fun θ y => by ring
  simp only [e]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul, integral_char_mul_sq]
  simp only [part, ite_mul, zero_mul]

end Average

/-! ### Two bounds -/

/-- The Cauchy-Schwarz inequality for continuous functions. -/
lemma integral_norm_mul_le {F G : Y → ℂ} (hF : Continuous F) (hG : Continuous G) :
    ∫ y, ‖F y‖ * ‖G y‖ ∂ν ≤ √((∫ y, ‖F y‖ ^ 2 ∂ν) * ∫ y, ‖G y‖ ^ 2 ∂ν) := by
  have h2 : ∀ {K : Y → ℂ}, Continuous K → MemLp K (ENNReal.ofReal 2) ν := fun {K} hK => by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable]
    exact integrable_of_continuous (hK.norm.pow 2)
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (h2 hF) (h2 hG)
  simp only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow] at h
  rwa [← Real.sqrt_mul (integral_nonneg fun _ => by positivity)] at h

/-- A bounded test against the product of neighbouring sectors is bounded by their overlap. -/
lemma norm_integral_overlap_le [DecidableEq L] [AddCommGroup Δ] (hχ : ∀ l, Continuous (χ l))
    (orth : ∀ l l', ∫ y, χ l y * conj (χ l' y) ∂ν = if l = l' then 1 else 0)
    {T : Y → ℂ} (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1) (c : L → ℂ) (s : Δ) :
    ‖∫ y, T y * ∑ d ∈ Finset.univ.image D, part χ D c d y * conj (part χ D c (d + s) y) ∂ν‖ ≤
      ∑ d ∈ Finset.univ.image D, √((∑ l, if D l = d then ‖c l‖ ^ 2 else 0) *
        ∑ l, if D l = d + s then ‖c l‖ ^ 2 else 0) := by
  have hc := continuous_part (D := D) hχ c
  have hi : ∀ d, Integrable (fun y => ‖part χ D c d y‖ * ‖part χ D c (d + s) y‖) ν := fun d =>
    integrable_of_continuous ((hc d).norm.mul (hc (d + s)).norm)
  calc _ ≤ ∫ y, ∑ d ∈ Finset.univ.image D, ‖part χ D c d y‖ * ‖part χ D c (d + s) y‖ ∂ν := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          (integrable_test hT hT1 (continuous_finsetSum _ fun d _ =>
            (hc d).mul (Complex.continuous_conj.comp (hc (d + s))))).norm
          (integrable_finsetSum _ fun d _ => hi d) fun y => ?_)
        simp only [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hT1 y)).trans
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
        rw [norm_mul, RCLike.norm_conj]
    _ = ∑ d ∈ Finset.univ.image D, ∫ y, ‖part χ D c d y‖ * ‖part χ D c (d + s) y‖ ∂ν :=
        integral_finsetSum _ fun d _ => hi d
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        have h := integral_norm_mul_le (ν := ν) (hc d) (hc (d + s))
        rwa [integral_part_sq hχ orth, integral_part_sq hχ orth] at h

lemma abs_sq_sub_sq_le (a b : ℂ) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * ‖a - b‖ ^ 2 + 1 / 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := abs_norm_sub_norm_le a b
  have h₁ : |‖a‖ ^ 2 - ‖b‖ ^ 2| = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by
    rw [show ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ‖a‖ + ‖b‖)]
  rw [h₁]
  have h₂ := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖a‖ + ‖b‖)
  nlinarith [sq_nonneg (4 * ‖a - b‖ - (‖a‖ + ‖b‖)), sq_nonneg (‖a‖ - ‖b‖)]

/-- The sums of the squared sectors for two families of coefficients. -/
lemma norm_integral_sub_le [DecidableEq L] (hχ : ∀ l, Continuous (χ l))
    (orth : ∀ l l', ∫ y, χ l y * conj (χ l' y) ∂ν = if l = l' then 1 else 0)
    {T : Y → ℂ} (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1) (c c' : L → ℂ) :
    ‖∫ y, T y * ∑ d ∈ Finset.univ.image D, part χ D c d y * conj (part χ D c d y) ∂ν -
        ∫ y, T y * ∑ d ∈ Finset.univ.image D, part χ D c' d y * conj (part χ D c' d y) ∂ν‖ ≤
      2 * ∑ l, ‖c l - c' l‖ ^ 2 + 1 / 4 * (∑ l, ‖c l‖ ^ 2 + ∑ l, ‖c' l‖ ^ 2) := by
  have hc := fun c => continuous_part (D := D) hχ c
  have hs : ∀ c, Continuous fun y => ∑ d ∈ Finset.univ.image D,
      part χ D c d y * conj (part χ D c d y) := fun c => continuous_finsetSum _ fun d _ =>
    (hc c d).mul (Complex.continuous_conj.comp (hc c d))
  have hq : ∀ c d, Integrable (fun y => ‖part χ D c d y‖ ^ 2) ν := fun c d =>
    integrable_of_continuous ((hc c d).norm.pow 2)
  have hq2 : ∀ d, Integrable (fun y => ‖part χ D c d y‖ ^ 2 + ‖part χ D c' d y‖ ^ 2) ν := fun d =>
    (hq c d).add (hq c' d)
  have hdiff : ∀ d y, part χ D c d y - part χ D c' d y = part χ D (c - c') d y := fun d y => by
    simp only [part, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [sub_mul]
  have hb : ∀ d, Integrable (fun y => 2 * ‖part χ D (c - c') d y‖ ^ 2 +
      1 / 4 * (‖part χ D c d y‖ ^ 2 + ‖part χ D c' d y‖ ^ 2)) ν := fun d =>
    ((hq _ d).const_mul _).add ((hq2 d).const_mul _)
  rw [← integral_sub (integrable_test hT hT1 (hs c)) (integrable_test hT hT1 (hs c'))]
  calc _ ≤ ∫ y, ∑ d ∈ Finset.univ.image D, (2 * ‖part χ D (c - c') d y‖ ^ 2 +
        1 / 4 * (‖part χ D c d y‖ ^ 2 + ‖part χ D c' d y‖ ^ 2)) ∂ν := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          ((integrable_test hT hT1 (hs c)).sub (integrable_test hT hT1 (hs c'))).norm
          (integrable_finsetSum _ fun d _ => hb d) fun y => ?_)
        simp only
        rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hT1 y)).trans
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_))
        rw [← ofReal_norm_sq, ← ofReal_norm_sq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← hdiff]
        exact abs_sq_sub_sq_le _ _
    _ = ∑ d ∈ Finset.univ.image D, (2 * (∑ l, if D l = d then ‖(c - c') l‖ ^ 2 else 0) +
        1 / 4 * ((∑ l, if D l = d then ‖c l‖ ^ 2 else 0) +
          ∑ l, if D l = d then ‖c' l‖ ^ 2 else 0)) := by
        rw [integral_finsetSum _ fun d _ => hb d]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [integral_add ((hq _ d).const_mul _) ((hq2 d).const_mul _),
          integral_const_mul, integral_const_mul, integral_add (hq _ d) (hq _ d),
          integral_part_sq hχ orth, integral_part_sq hχ orth, integral_part_sq hχ orth]
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          sum_sectors, sum_sectors, sum_sectors]
        rfl

lemma norm_eTurn_coe_sub_one_le (s : ℝ) :
    ‖eTurn (s : UnitAddCircle) - 1‖ ≤ 2 * Real.pi * |s| := by
  rw [eTurn_coe, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- A half twist changes the sum of the squared sectors by little when `H` is nearly constant in
every sector. -/
lemma norm_integral_twist_le [DecidableEq L] (hχ : ∀ l, Continuous (χ l))
    (orth : ∀ l l', ∫ y, χ l y * conj (χ l' y) ∂ν = if l = l' then 1 else 0)
    {T : Y → ℂ} (hT : Measurable T) (hT1 : ∀ y, ‖T y‖ ≤ 1) (H : L → ℝ) (μ : Δ → ℝ) :
    ‖∫ y, T y * ∑ d ∈ Finset.univ.image D,
          part χ D (fun _ => 1) d y * conj (part χ D (fun _ => 1) d y) ∂ν -
        ∫ y, T y * ∑ d ∈ Finset.univ.image D,
          part χ D (fun l => eTurn ((-(1 / 2 * H l) : ℝ) : UnitAddCircle)) d y *
            conj (part χ D (fun l => eTurn ((-(1 / 2 * H l) : ℝ) : UnitAddCircle)) d y) ∂ν‖ ≤
      2 * Real.pi ^ 2 * ∑ l, (H l - μ (D l)) ^ 2 + Fintype.card L / 2 := by
  set c : L → ℂ := fun l => eTurn ((-(1 / 2 * H l) : ℝ) : UnitAddCircle)
  set c' : L → ℂ := fun l => eTurn ((-(1 / 2 * (H l - μ (D l))) : ℝ) : UnitAddCircle)
  -- centering `H` in every sector only changes phases
  have hpart : ∀ d y, part χ D c' d y =
      eTurn ((1 / 2 * μ d : ℝ) : UnitAddCircle) * part χ D c d y := fun d y => by
    simp only [part, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · rw [← mul_assoc, ← eTurn_add, ← AddCircle.coe_add]
      simp only [c', h]
      congr 4
      ring
    · simp
  have hsq : ∀ d y, part χ D c d y * conj (part χ D c d y) =
      part χ D c' d y * conj (part χ D c' d y) := fun d y => by
    rw [hpart, ← ofReal_norm_sq, ← ofReal_norm_sq, norm_mul, norm_eTurn, one_mul]
  simp only [hsq]
  refine (norm_integral_sub_le hχ orth hT hT1 _ _).trans ?_
  have h₁ : ∑ l, ‖(1 : ℂ) - c' l‖ ^ 2 ≤ Real.pi ^ 2 * ∑ l, (H l - μ (D l)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have h := norm_eTurn_coe_sub_one_le (-(1 / 2 * (H l - μ (D l))))
    rw [norm_sub_rev]
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_of_eq ?_)
    rw [mul_pow, sq_abs]; ring
  have h₂ : ∑ l, ‖c' l‖ ^ 2 = Fintype.card L := by simp [c', norm_eTurn]
  rw [h₂]
  simp only [norm_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

end Sector

end Currents

end BoseGas2D.Planar
