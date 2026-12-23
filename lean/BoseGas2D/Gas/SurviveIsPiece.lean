-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurvivePiece

/-!
# The pieces satisfy the conditions of `IsPiece`

Also the density of a piece in terms of the kernels of all legs in `G`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Survive

open Planar (Vertex Dir)

theorem torusNorm_add_le (L : ℝ) (x y : Plane) : torusNorm L (x + y) ≤ torusNorm L x + torusNorm L y := by
  have hb : ∀ z : Plane, BddBelow (range fun u : Fin 2 → ℤ => ‖z + period L u‖) := fun z =>
    ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  refine le_ciInf_add_ciInf fun u u' => (ciInf_le (hb _) (u + u')).trans ?_
  have h1 : x + y + period L (u + u') = (x + period L u) + (y + period L u') := by
    have h2 : period L (u + u') = period L u + period L u' := by
      ext i; simp [period, mul_add]
    rw [h2]; abel
  rw [h1]
  exact norm_add_le _ _

theorem torusNorm_le_norm (L : ℝ) (x : Plane) : torusNorm L x ≤ ‖x‖ := by
  refine (ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩ 0).trans_eq ?_
  have h1 : period L 0 = 0 := by ext i; simp [period]
  rw [h1, add_zero]

/-- The lower bound `lam`. -/
def lowerConst (B : ℝ) : ℝ := B / (32 * Real.pi) * Real.exp (-(18 * B))

theorem lowerConst_pos {B : ℝ} (hB : 1 ≤ B) : 0 < lowerConst B := by
  unfold lowerConst
  have := Real.pi_pos
  positivity

/-- The heat kernel within the distance `6 s`. -/
theorem heat_lower {B s δ : ℝ} (hB : 1 ≤ B) (hs : 0 < s) (hδ : s ^ 2 / B ≤ δ) {x : Plane}
    (hx : ‖x‖ ≤ 6 * s) : (4 * Real.pi * δ)⁻¹ * Real.exp (-(9 * B)) ≤ heat δ x := by
  have hB0 : 0 < B := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have := Real.pi_pos
  unfold heat
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
  have h1 : ‖x‖ ^ 2 ≤ (6 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 : s ^ 2 ≤ δ * B := (div_le_iff₀ hB0).1 hδ
  nlinarith

theorem lintegral_heat_sub {t : ℝ} (ht : 0 < t) (a : Plane) :
    ∫⁻ z, ENNReal.ofReal (heat t (z - a)) = 1 := by
  rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (heat t z)) a,
    ← ofReal_integral_eq_lintegral_ofReal (Sausage.integrable_heat ht)
      (Filter.Eventually.of_forall fun z => (Sausage.heat_pos ht z).le), Sausage.integral_heat ht,
    ENNReal.ofReal_one]

/-- The scales, without the condition on the defects. -/
structure Scales (X : Par) (B : ℝ) (j : ℕ) : Prop where
  bound : 1 ≤ B
  side : 0 < X.s
  step : 0 < X.h
  time_lower : X.s ^ 2 / B ≤ (j + 1) * X.h
  time_upper : (j + 1) * X.h ≤ 2 * X.s ^ 2 / B
  lam_eq : X.lam = lowerConst B

variable {X : Par} {n j : ℕ} {B : ℝ} {G T σ S₁ S₂ : Finset (Fin n)} {A b y : Fin n → Plane}
  {ω : Inner (Fin n) j}

theorem Scales.time_pos (hX : Scales X B j) : 0 < (j + 1) * X.h := by
  have := hX.step
  positivity

theorem unit_ne_zero (hX : Scales X B j) : unit X j ≠ 0 := by
  have h1 := hX.time_pos
  have := Real.pi_pos
  unfold unit
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'

theorem unit_ne_top : unit X j ≠ ∞ := ENNReal.ofReal_ne_top

theorem armPair_le (hX : Scales X B j) (i : Fin n) (z : Plane) : armPair X G A b y ω i z ≤
    ENNReal.ofReal (heat ((j + 1) * X.h) (z - A i)) * ENNReal.ofReal (heat ((j + 1) * X.h) (b i - z)) :=
  mul_le_mul' (armKernel_le_heat hX.step _ _ _ _) (armKernel_le_heat hX.step _ _ _ _)

/-- The densities have at most the mass one. -/
theorem lintegral_law_le (hX : Scales X B j) (i : Fin n) : ∫⁻ z, law X G T A b y ω i z ≤ 1 := by
  classical
  have h0 := hX.time_pos
  have hpi := Real.pi_pos
  rw [← lintegral_heat_sub h0 (A i)]
  refine lintegral_mono fun z => ?_
  unfold law
  split_ifs
  · refine (mul_le_mul_right (armPair_le hX i z) _).trans ?_
    rw [mul_left_comm]
    refine mul_le_of_le_one_right' ?_
    unfold unit
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
    calc _ ≤ 4 * Real.pi * ((j + 1) * X.h) * (4 * Real.pi * ((j + 1) * X.h))⁻¹ :=
          mul_le_mul_of_nonneg_left (Unfold.heat_le h0 _) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · exact zero_le

/-- The lower bound of the densities. -/
theorem lam_le_law (hX : Scales X B j) {i : Fin n} {z : Plane} (h : Tested X G A b y ω i z)
    (hT : ∀ i' ∈ T, X.r₀ < torusNorm X.L (z - y i')) :
    ENNReal.ofReal (X.lam / X.s ^ 2) ≤ law X G T A b y ω i z := by
  classical
  have h0 := hX.time_pos
  have hpi := Real.pi_pos
  have hs := hX.side
  have hB0 : 0 < B := by linarith [hX.bound]
  set δ := (j + 1) * X.h with hδ
  have h1 := heat_lower hX.bound hs hX.time_lower h.near_start
  have h2 := heat_lower hX.bound hs hX.time_lower h.near_end
  have h3 : ENNReal.ofReal ((4 * Real.pi * δ)⁻¹ * Real.exp (-(9 * B)) / 2) ≤
      armKernel X.v X.L X.h X.m X.s Gᶜ (fstArm A ω) (A i) z :=
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h1 two_pos.le)).trans h.first
  have h4 : ENNReal.ofReal ((4 * Real.pi * δ)⁻¹ * Real.exp (-(9 * B)) / 2) ≤
      armKernel X.v X.L X.h X.m X.s Gᶜ (sndArm y ω) z (b i) :=
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h2 two_pos.le)).trans h.second
  unfold law
  rw [if_pos ⟨h, hT⟩]
  unfold armPair unit
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul' h3 h4) _)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : Real.exp (-(18 * B)) = Real.exp (-(9 * B)) * Real.exp (-(9 * B)) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : 4 * Real.pi * δ * ((4 * Real.pi * δ)⁻¹ * Real.exp (-(9 * B)) / 2 *
      ((4 * Real.pi * δ)⁻¹ * Real.exp (-(9 * B)) / 2)) =
      (16 * Real.pi * δ)⁻¹ * (Real.exp (-(9 * B)) * Real.exp (-(9 * B))) := by
    field_simp; ring
  rw [hX.lam_eq, lowerConst, h6, h5, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 : δ * B ≤ 2 * X.s ^ 2 := (le_div_iff₀ hB0).1 hX.time_upper
  nlinarith

/-- **The conditions of `IsPiece`.** -/
theorem isPiece [NeZero X.N] (hX : Scales X B j) (hv : Measurable X.v) {U : Weights n j} {q : ℝ}
    (hU : IsExpansion X.v X.L X.h X.m X.s X.r₀ X.K q G U) :
    IsPiece X.K X.M₁ X.s X.r₀ X.ν X.lam (fun i => squareOf X.s (A i))
      (piece X U σ G S₁ S₂ A b ω) := by
  classical
  have hs := hX.side
  refine ⟨?_, fun i => ?_, fun F => ?_, fun y y' hy => ?_, fun y _ i _ => lintegral_law_le hX i,
    fun y _ x hx => ?_, fun y hy x => ?_⟩
  · exact measurable_weight hv (A := fun _ => A) (b := fun _ => b) (ω := fun _ => ω) measurable_const
      measurable_const measurable_id measurable_const hU σ S₁ S₂
  · exact measurable_law hv (A := fun _ => A) (b := fun _ => b) (ω := fun _ => ω) measurable_const
      measurable_const measurable_fst measurable_const measurable_snd G _ i
  · exact measurableSet_flag hv (A := fun _ => A) (b := fun _ => b) (ω := fun _ => ω) measurable_const
      measurable_const measurable_id measurable_const G _ F
  · have h1 : ∀ i ∉ G, y i = y' i := fun i hi => hy i fun h => hi (Finset.mem_sdiff.1 h).1
    have h2 : ∀ i ∈ S₁ ∪ S₂, y i = y' i := fun i hi => hy i fun h => (Finset.mem_sdiff.1 h).2 hi
    exact ⟨weight_congr h1 hU h2, law_congr h1 h2, flag_congr h1 h2⟩
  · have h1 : ¬(suppliers X G (S₁ ∪ S₂) A b y ω x).card < 2 * X.M₁ := fun h =>
      hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq (not_lt.1 h1)
    refine ⟨I, fun i hi => (Finset.mem_filter.1 (hI hi)).1, hc, fun i hi => ?_⟩
    exact (Finset.mem_filter.1 (hI hi)).2
  · have h1 : OutsideOK X σ G A b y ω := by
      by_contra h
      refine hy ?_
      change weight X U σ G S₁ S₂ A b y ω = 0
      unfold weight
      rw [if_neg fun h' => h h'.1]
    have h2 : ∀ i ∈ {i | i ∈ G \ (S₁ ∪ S₂) ∧ ∃ x', law X G (S₁ ∪ S₂) A b y ω i x' ≠ 0 ∧
        torusNorm X.L (x' - x) ≤ 4 * X.s}, i ∈ G ∧ torusNorm X.L (A i - x) ≤ 10 * X.s := by
      rintro i ⟨hi, x', hx', hd⟩
      refine ⟨(Finset.mem_sdiff.1 hi).1, ?_⟩
      have h3 : Tested X G A b y ω i x' := by
        by_contra h
        refine hx' ?_
        unfold law
        rw [if_neg fun h' => h h'.1]
      have h4 : ‖A i - x'‖ ≤ 6 * X.s := by rw [norm_sub_rev]; exact h3.near_start
      have h5 : A i - x = (A i - x') + (x' - x) := by abel
      have h6 := torusNorm_add_le X.L (A i - x') (x' - x)
      have h7 := torusNorm_le_norm X.L (A i - x')
      rw [h5]; linarith
    change {i | i ∈ G \ (S₁ ∪ S₂) ∧ ∃ x', law X G (S₁ ∪ S₂) A b y ω i x' ≠ 0 ∧
        torusNorm X.L (x' - x) ≤ 4 * X.s}.ncard ≤ X.K
    set I := {i | i ∈ G \ (S₁ ∪ S₂) ∧ ∃ x', law X G (S₁ ∪ S₂) A b y ω i x' ≠ 0 ∧
        torusNorm X.L (x' - x) ≤ 4 * X.s} with hI
    rcases I.eq_empty_or_nonempty with h3 | ⟨i₀, hi₀⟩
    · rw [h3, ncard_empty]; exact Nat.zero_le _
    · obtain ⟨h4, h5⟩ := h2 i₀ hi₀
      refine le_trans ?_ (h1.2.1 i₀ h4).1.1
      rw [← ncard_coe_finset]
      refine ncard_le_ncard (fun i hi => ?_) (Finset.finite_toSet _)
      obtain ⟨h6, h7⟩ := h2 i hi
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h1.1 h6, ?_⟩)
      have h8 : A i₀ - A i = (A i₀ - x) + (x - A i) := by abel
      have h9 := torusNorm_add_le X.L (A i₀ - x) (x - A i)
      have h10 : torusNorm X.L (x - A i) = torusNorm X.L (A i - x) := by
        rw [← torusNorm_neg, neg_sub]
      rw [h8]; linarith

/-! ### The density of a piece -/

open Classical in
/-- The part of the density that does not depend on the subsets `S₁` and `S₂`. -/
def common (X : Par) (σ G : Finset (Fin n)) (A b y : Fin n → Plane) (ω : Inner (Fin n) j) : ℝ≥0∞ :=
  if OutsideOK X σ G A b y ω ∧ (∀ i ∈ G, Tested X G A b y ω i (y i)) ∧ Sep X.L X.r₀ y G then
    base X σ G A b y ω * ∏ i ∈ G, armPair X G A b y ω i (y i) else 0

theorem ite_eq_ite_of_iff {p q : Prop} {hp : Decidable p} {hq : Decidable q} {a b c : ℝ≥0∞} (h : p ↔ q)
    (hab : a = b) : @ite _ p hp a c = @ite _ q hq b c := by
  by_cases h1 : p
  · rw [if_pos h1, if_pos (h.1 h1), hab]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.2 h2)]

theorem density_piece [NeZero X.N] (hX : Scales X B j) {U : Weights n j} (h₁ : S₁ ⊆ G) (h₂ : S₂ ⊆ G) :
    (piece X U σ G S₁ S₂ A b ω).density X.L X.r₀ y =
      common X σ G A b y ω * (U S₁ (fstArm A ω) A y * U S₂ (sndArm y ω) y b) := by
  classical
  have hT : S₁ ∪ S₂ ⊆ G := Finset.union_subset h₁ h₂
  refine (show Piece.density _ _ _ _ = (if ∀ i ∈ G \ (S₁ ∪ S₂), ∀ i' ∈ G \ (S₁ ∪ S₂), i ≠ i' → X.r₀ < torusNorm X.L (y i - y i') then
    weight X U σ G S₁ S₂ A b y ω * ∏ i ∈ G \ (S₁ ∪ S₂), law X G (S₁ ∪ S₂) A b y ω i (y i) else 0) from
    ite_eq_ite_of_iff Iff.rfl rfl).trans ?_
  unfold common
  by_cases H : OutsideOK X σ G A b y ω ∧ (∀ i ∈ G, Tested X G A b y ω i (y i)) ∧ Sep X.L X.r₀ y G
  · obtain ⟨H1, H2, H3⟩ := H
    have h3 : ∀ i ∈ G \ (S₁ ∪ S₂), law X G (S₁ ∪ S₂) A b y ω i (y i) =
        unit X j * armPair X G A b y ω i (y i) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
      unfold law
      rw [if_pos ⟨H2 i hi1, fun i' hi' => H3 i hi1 i' (hT hi') (ne_of_mem_of_not_mem hi' hi2).symm⟩]
    have h4 : (unit X j)⁻¹ ^ (G \ (S₁ ∪ S₂)).card * unit X j ^ (G \ (S₁ ∪ S₂)).card = 1 := by
      rw [← mul_pow, ENNReal.inv_mul_cancel (unit_ne_zero hX) unit_ne_top, one_pow]
    rw [if_pos fun i hi i' hi' => H3 i (Finset.mem_sdiff.1 hi).1 i' (Finset.mem_sdiff.1 hi').1,
      if_pos ⟨H1, H2, H3⟩, Finset.prod_congr rfl h3, Finset.prod_mul_distrib, Finset.prod_const]
    unfold weight
    rw [if_pos ⟨H1, fun i hi => H2 i (hT hi), fun i hi i' hi' => H3 i (hT hi) i' (hT hi')⟩,
      ← Finset.prod_sdiff hT]
    calc _ = base X σ G A b y ω * (∏ i ∈ G \ (S₁ ∪ S₂), armPair X G A b y ω i (y i)) *
          (∏ i ∈ S₁ ∪ S₂, armPair X G A b y ω i (y i)) * (U S₁ (fstArm A ω) A y * U S₂ (sndArm y ω) y b) *
          ((unit X j)⁻¹ ^ (G \ (S₁ ∪ S₂)).card * unit X j ^ (G \ (S₁ ∪ S₂)).card) := by ring
      _ = _ := by rw [h4]; ring
  · rw [if_neg H, zero_mul]
    split_ifs with h3
    · by_contra h4
      refine H ?_
      have h5 : OutsideOK X σ G A b y ω ∧ (∀ i ∈ S₁ ∪ S₂, Tested X G A b y ω i (y i)) ∧
          Sep X.L X.r₀ y (S₁ ∪ S₂) := by
        by_contra h
        refine h4 ?_
        unfold weight
        rw [if_neg h, zero_mul]
      have h6 : ∀ i ∈ G \ (S₁ ∪ S₂), Tested X G A b y ω i (y i) ∧
          ∀ i' ∈ S₁ ∪ S₂, X.r₀ < torusNorm X.L (y i - y i') := by
        intro i hi
        by_contra h
        refine h4 (mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_))
        unfold law
        rw [if_neg h]
      refine ⟨h5.1, fun i hi => ?_, fun i hi i' hi' hne => ?_⟩
      · by_cases h : i ∈ S₁ ∪ S₂
        · exact h5.2.1 i h
        · exact (h6 i (Finset.mem_sdiff.2 ⟨hi, h⟩)).1
      · by_cases h : i ∈ S₁ ∪ S₂ <;> by_cases h' : i' ∈ S₁ ∪ S₂
        · exact h5.2.2 i h i' h' hne
        · exact sep_symm _ _ _ _ ((h6 i' (Finset.mem_sdiff.2 ⟨hi', h'⟩)).2 i h)
        · exact (h6 i (Finset.mem_sdiff.2 ⟨hi, h⟩)).2 i' h'
        · exact h3 i (Finset.mem_sdiff.2 ⟨hi, h⟩) i' (Finset.mem_sdiff.2 ⟨hi', h'⟩) hne
    · rfl

end BoseGas2D.Gas.Survive
