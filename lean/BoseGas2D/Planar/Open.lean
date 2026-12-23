-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.OpenMask
public import BoseGas2D.Planar.Shells
public import BoseGas2D.Planar.Flow
public import BoseGas2D.Planar.Defs

/-!
# The open test

The second part of Theorem 2.1. On good masks the product estimate across shells bounds the mean of
the phase of the spread flow from below, and the remaining charges are rare.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

variable {n : ℕ} [NeZero n] {σ : ℝ} {ν : Edge n → Bool → Measure ℝ} {η : ℝ}

lemma integrable_shortPart_sq (hν : ErrorLaw σ ν) (hn : 2 ≤ n) (l : ℕ) (a b : Vertex n)
    (g : Edge n → ℝ) (k : ℕ) (m : Mask n) :
    Integrable (fun ξ => shortPart ν η l a b g k m ξ ^ 2) (errorMeasure ν m) := by
  have hP := hν.isProbability m
  choose C hC using fun i => transportAt_bdd (η := η) hν hn i m
  have hall : ∀ᵐ ξ ∂(errorMeasure ν m), ∀ i, ∀ e, |(transportAt ν η i m ξ e : ℝ)| ≤ C i :=
    ae_all_iff.2 hC
  refine Integrable.of_bound ((measurable_shortPart ν η l a b g k m).pow_const 2).aestronglyMeasurable
    ((∑ e, |shellField a b g k e| * (1 / 2) +
      ∑ i ∈ shortScales l k, ∑ e, |shellField a b g k e| * C i) ^ 2) ?_
  filter_upwards [hall, hν.ae_generic hn m] with ξ hξ hgen
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ ?_)) 2
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hgen.2 e) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hξ i e) (abs_nonneg _)

/-- The product estimate on a good mask. -/
lemma cos_mean_ge_of_good (hν : ErrorLaw σ ν) (hn : 2 ≤ n) {t δ : ℝ}
    (hshell : ∀ (ι : Type) [Fintype ι] (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, (ν i).map (fun s => -s) = ν i) →
      ∀ (Y H : ℕ → (ι → ℝ) → ℝ) (S T : ℕ → Set ι),
      (∀ j, Measurable (Y j)) → (∀ j, Measurable (H j)) →
      (∀ j ω, Y j (-ω) = -Y j ω) → (∀ j ω, H j (-ω) = -H j ω) →
      (∀ j, DependsOn (Y j) (S j)) → (∀ j, DependsOn (H j) (T j)) →
      (∀ i j, i + 2 ≤ j → Disjoint (S j) (S i ∪ T i)) →
      (∀ j, Integrable (fun ω => Y j ω ^ 2) (Measure.pi ν)) →
      (∀ j, ∫ ω, Y j ω ^ 2 ∂(Measure.pi ν) ≤ δ ^ 2) →
      (∀ j, (Measure.pi ν).real {ω | H j ω ≠ 0} ≤ δ ^ 2 * (1 / 16) ^ j) →
      ∀ M : ℕ, ∃ z : ℝ, t ^ M ≤ z ∧
        ∫ ω, Complex.exp (2 * Real.pi * Complex.I *
          ((∑ j ∈ Finset.range M, (Y j ω + H j ω) : ℝ) : ℂ)) ∂(Measure.pi ν) = z)
    {l M : ℕ} {a b : Vertex n} {g : Edge n → ℝ} (hg : ∀ e, g e ≠ 0 → shellOf a b e < M)
    (hl : ∀ i < l, (i + 1) / 2 < M) {m : Mask n} (hm : Good ν η l a b g M δ m) :
    t ^ M ≤ ∫ ξ, Real.cos (2 * Real.pi * ∑ e, g e * (states ν η l).E m ξ e) ∂(errorMeasure ν m) := by
  classical
  have hP := hν.isProbability m
  have hpi := hν.isProb m
  set Y : ℕ → (Edge n → ℝ) → ℝ := fun k => if k < M then shortPart ν η l a b g k m else fun _ => 0
    with hY
  set H : ℕ → (Edge n → ℝ) → ℝ := fun k => if k < M then longPart ν η l a b g k m else fun _ => 0
    with hH
  obtain ⟨z, hz, hint⟩ := hshell (Edge n) (fun e => ν e (m e)) (fun e => hν.symm e (m e)) Y H
    (shortInputs a b) (longInputs a b)
    (fun k => by
      by_cases h : k < M
      · simp only [hY, h, if_true]; exact measurable_shortPart ν η l a b g k m
      · simp only [hY, h, if_false]; exact measurable_const)
    (fun k => by
      by_cases h : k < M
      · simp only [hH, h, if_true]; exact measurable_longPart ν η l a b g k m
      · simp only [hH, h, if_false]; exact measurable_const)
    (fun k ω => by
      by_cases h : k < M
      · simp only [hY, h, if_true]; exact shortPart_neg ν η l a b g k m ω
      · simp only [hY, h, if_false, neg_zero])
    (fun k ω => by
      by_cases h : k < M
      · simp only [hH, h, if_true]; exact longPart_neg ν η l a b g k m ω
      · simp only [hH, h, if_false, neg_zero])
    (fun k => by
      by_cases h : k < M
      · simp only [hY, h, if_true]; exact dependsOn_shortPart ν η l a b g k m
      · simp only [hY, h, if_false]; exact fun _ _ _ => rfl)
    (fun k => by
      by_cases h : k < M
      · simp only [hH, h, if_true]; exact dependsOn_longPart ν η l a b g k m
      · simp only [hH, h, if_false]; exact fun _ _ _ => rfl)
    (fun i k hik => disjoint_inputs a b hik)
    (fun k => by
      by_cases h : k < M
      · simp only [hY, h, if_true]; exact integrable_shortPart_sq hν hn l a b g k m
      · simp only [hY, h, if_false]; simp)
    (fun k => by
      by_cases h : k < M
      · simp only [hY, h, if_true]; exact (hm k h).1
      · simp only [hY, h, if_false]; simp [sq_nonneg])
    (fun k => by
      by_cases h : k < M
      · simp only [hH, h, if_true]; exact (hm k h).2
      · simp only [hH, h, if_false]
        simp only [ne_eq, not_true_eq_false, setOf_false, measureReal_empty]
        positivity)
    M
  have hsum : ∀ ξ, ∑ k ∈ Finset.range M, (Y k ξ + H k ξ) = ∑ e, g e * (states ν η l).E m ξ e := by
    intro ξ
    rw [← sum_parts ν η l a b g hg hl m ξ]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.1 hk
    simp only [hY, hH, h, if_true]
  simp only [hsum] at hint
  have hE : Measurable fun ξ => ∑ e, g e * (states ν η l).E m ξ e := Finset.measurable_sum _ fun e _ =>
    (measurable_pi_iff.1 ((states ν η l).measurable_E m) e).const_mul _
  have hodd : ∀ ξ, ∑ e, g e * (states ν η l).E m (-ξ) e = -∑ e, g e * (states ν η l).E m ξ e := by
    intro ξ
    rw [(states ν η l).odd_E]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have h₁ := integral_eTurn_eq hν m hE hodd
  simp only [eTurn_coe] at h₁
  have h₂ : (z : ℂ) = ((∫ ξ, Real.cos (2 * Real.pi * ∑ e, g e * (states ν η l).E m ξ e)
      ∂(errorMeasure ν m) : ℝ) : ℂ) := hint.symm.trans h₁
  rw [← Complex.ofReal_injective h₂]
  exact hz

/-- The phase test only uses observations and mask near the supports of `j` and `f`. -/
lemma phaseTest_congr (l : ℕ) {j : Edge n → ℤ} {f : Vertex n → ℝ} {x₀ : Vertex n} {s : ℕ}
    (hj : ∀ e, j e ≠ 0 → supDist e.1 x₀ ≤ s) (hf : ∀ x, f x ≠ 0 → supDist x x₀ ≤ s)
    {Y Y' : Edge n → UnitAddCircle} {m m' : Mask n}
    (h : ∀ e : Edge n, supDist e.1 x₀ ≤ s + scale l + 1 → Y e = Y' e ∧ m e = m' e) :
    phaseTest ν η l j f Y m = phaseTest ν η l j f Y' m' := by
  unfold phaseTest
  congr 2
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : j e = 0
    · simp [he]
    · rw [(h e (by have := hj e he; omega)).1]
  · congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : f x = 0
    · simp [hx]
    · have hx' := hf x hx
      rw [(states ν η l).local_v m m' (curl Y) (curl Y') x
        (fun e he => (h e (by have := supDist_triangle e.1 x x₀; omega)).2)
        fun y hy => curl_congr fun e he => (h e (by
          have := supDist_triangle e.1 y x₀; have := supDist_triangle y x x₀; omega)).1]

/-- **Theorem 2.1, second test.** -/
theorem open_test (α : ℝ) (hα : 0 < α) : ∃ τ c C : ℝ, 0 < τ ∧ 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (σ p : ℝ), 0 ≤ p → σ ^ 2 + p ≤ τ →
    ∀ (μ : Measure (Mask n)) [IsProbabilityMeasure μ], ErasureBound p μ →
    ∀ (ν : Edge n → Bool → Measure ℝ), ErrorLaw σ ν → ∀ a b : Vertex n, HasOpenTest μ ν α c C a b := by
  classical
  have hLr1 : (1 : ℝ) < Lr := by rw [Lr_eq]; norm_num
  have hLr0 : (0 : ℝ) < Lr := by linarith
  set α' : ℝ := min α 1 with hα'
  have hα'0 : 0 < α' := by positivity
  have hα'α : α' ≤ α := min_le_left _ _
  have hα'1 : α' ≤ 1 := min_le_right _ _
  set t : ℝ := max (7 / 8) (Lr ^ (-α')) with ht
  have ht0 : 3 / 4 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht1 : t < 1 := max_lt (by norm_num) (Real.rpow_lt_one_of_one_lt_of_neg hLr1 (by linarith))
  have htpos : 0 < t := by linarith
  obtain ⟨δ, hδ, hshell⟩ := shell_product ht0 ht1
  obtain ⟨Cf, hCf, hflow⟩ := exists_spread_flow
  have hCf1 : (1 : ℝ) ≤ Cf := by exact_mod_cast hCf
  have hCf0 : (0 : ℝ) < Cf := by linarith
  obtain ⟨ε₁, τ₁, hε₁, hτ₁, hbad⟩ := measure_not_good_le hδ hCf0
  obtain ⟨η, hη, hη2, ε₀, hε₀, hit⟩ := iteration 50 (by norm_num)
  set c₀ : ℝ := t * (2 * Cf) ^ (-α') with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set Q : ℝ := (4 * (512 * Cf) + 6) ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set ε : ℝ := min ε₀ (min ε₁ (c₀ / (4096 * Q))) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ₀, hτ₀, -, hA⟩ := hit ε hε0 (min_le_left _ _)
  set Cl : ℕ := 4 * shellRatio * Cf + Cf + 6 with hCl
  refine ⟨min τ₀ τ₁, c₀ / 2, Cl, by positivity, by positivity, by rw [hCl]; positivity, ?_⟩
  intro n _ hn σ p hp hsp μ _ hμ ν hν a b
  have hAj := hA n hn σ ν hν p hp (hsp.trans (min_le_left _ _))
  obtain ⟨j, g, f, hjφ, hjg, hgb, hjsupp, hfsupp⟩ := hflow n a b
  set D := supDist a b with hD
  obtain ⟨l, hl, hl'⟩ := exists_last_scale (N := 4 * (1 + D)) (by omega)
  set M : ℕ := Nat.log shellRatio (2 * Cf * (1 + D)) + 1 with hM
  have hsR : 1 < shellRatio := by unfold shellRatio; norm_num
  have hCfD : 1 + D ≤ Cf * (1 + D) := Nat.le_mul_of_pos_left _ hCf
  have hpos : 2 * Cf * (1 + D) ≠ 0 := by positivity
  have hassoc : 2 * Cf * (1 + D) = 2 * (Cf * (1 + D)) := by ring
  -- the shells that occur
  have hgM : ∀ e, g e ≠ 0 → shellOf a b e < M := by
    intro e he
    have h₁ := hjsupp e (Or.inr he)
    refine Nat.lt_succ_of_le (Nat.log_mono_right ?_)
    unfold nearDist
    have := min_le_left (supDist e.1 a) (supDist e.1 b)
    omega
  have hlM : ∀ i < l, (i + 1) / 2 < M := by
    intro i hi
    refine Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le hsR hpos).2 ?_)
    have h₁ : 4 * 2048 ^ l ≤ 4 * (1 + D) := by rw [← scale_eq]; exact hl
    calc shellRatio ^ ((i + 1) / 2) = 2048 ^ (2 * ((i + 1) / 2)) := by rw [shellRatio, ← pow_mul]
      _ ≤ 2048 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 2 * Cf * (1 + D) := by omega
  have hgn : ∀ e, |g e| ≤ Cf / nearDist a b e := hgb
  -- most masks are good
  have hgood := hbad n hn σ p η ε μ ν hp (hsp.trans (min_le_right _ _)) hη2 hε0
    ((min_le_right _ _).trans (min_le_left _ _)) hμ hν a b g l M (fun i _ x => hAj i x) hgn
  set good : Mask n → ℝ := fun m => if Good ν η l a b g M δ m then 1 else 0 with hgooddef
  set A : Mask n → ℝ := fun m =>
    ∫ ξ, Real.cos (2 * Real.pi * restPhase ν η l g f m ξ) ∂(errorMeasure ν m) with hAdef
  set P : Mask n → ℝ := fun m => (errorMeasure ν m).real
    {ξ | ∃ y, supDist y a ≤ Cf * (1 + D) ∧ (states ν η l).k m ξ y ≠ 0} with hPdef
  refine ⟨fun Y m => (good m : ℂ) * phaseTest ν η l j f Y m,
    fun m => (measurable_phaseTest l j f m).const_mul _, ?_, ?_, ?_,
    ∫ m, good m * A m ∂μ, ?_, ?_⟩
  · intro Y m
    rw [norm_mul, norm_phaseTest, mul_one, Complex.norm_real]
    simp only [hgooddef]; split_ifs <;> simp
  · intro φ Y m
    beta_reduce
    rw [phaseTest_add _ _ _ _ _ (curl_grad φ), hjφ]; ring
  · -- locality
    intro Y Y' m m' h
    have h' : ∀ e : Edge n, supDist e.1 a ≤ Cl * (1 + D) → Y e = Y' e ∧ m e = m' e := fun e he =>
      h e (by exact_mod_cast he)
    have hClD : Cl * (1 + D) = 4 * shellRatio * Cf * (1 + D) + Cf * (1 + D) + 6 * (1 + D) := by
      rw [hCl]; ring
    have h₁ : phaseTest ν η l j f Y m = phaseTest ν η l j f Y' m' :=
      phaseTest_congr l (x₀ := a) (s := Cf * (1 + D)) (fun e he => hjsupp e (Or.inl he)) hfsupp
        fun e he => h' e (by omega)
    have h₂ : Good ν η l a b g M δ m ↔ Good ν η l a b g M δ m' := by
      refine good_congr η l a b g hν fun e he => (h' e ?_).2
      have h₃ : shellRatio ^ M ≤ 2 * Cf * (1 + D) * shellRatio := by
        rw [hM, pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hpos)
      have h₄ : 2 * (2 * Cf * (1 + D) * shellRatio) = 4 * shellRatio * Cf * (1 + D) := by ring
      have h₅ := supDist_triangle e.1 b a
      rw [supDist_comm b a] at h₅
      unfold nearDist at he
      rcases min_choice (supDist e.1 a) (supDist e.1 b) with h₆ | h₆ <;> rw [h₆] at he <;> omega
    beta_reduce
    rw [h₁]
    simp only [hgooddef, h₂]
  · -- the lower bound
    have hD1 : (1 : ℝ) ≤ 1 + (D : ℝ) := by have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith
    have hD0 : (0 : ℝ) < 1 + (D : ℝ) := by linarith
    set w : ℝ := (1 + (D : ℝ)) ^ (-α') with hw
    have hw0 : 0 < w := by positivity
    have htM : c₀ * w ≤ t ^ M := by
      have h₁ : (Lr ^ (-α')) ^ (M - 1) ≤ t ^ (M - 1) :=
        pow_le_pow_left₀ (by positivity) (le_max_right _ _) _
      have h₂ : (Lr ^ (-α')) ^ (M - 1) = (Lr ^ (M - 1)) ^ (-α') := by
        rw [← Real.rpow_natCast (Lr ^ (-α')), ← Real.rpow_mul hLr0.le, mul_comm,
          Real.rpow_mul hLr0.le, Real.rpow_natCast]
      have h₃ : Lr ^ (M - 1) ≤ 2 * Cf * (1 + D) := by
        have : shellRatio ^ (M - 1) ≤ 2 * Cf * (1 + D) := Nat.pow_log_le_self _ hpos
        unfold Lr; exact_mod_cast this
      have h₄ : (2 * (Cf : ℝ) * (1 + D)) ^ (-α') ≤ (Lr ^ (M - 1)) ^ (-α') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h₃ (by linarith)
      have h₅ : (2 * (Cf : ℝ) * (1 + D)) ^ (-α') = (2 * Cf) ^ (-α') * w :=
        Real.mul_rpow (by positivity) hD0.le
      calc c₀ * w = t * ((2 * Cf) ^ (-α') * w) := by rw [hc₀]; ring
        _ ≤ t * t ^ (M - 1) := by
            rw [← h₅]; exact mul_le_mul_of_nonneg_left (h₄.trans (h₂ ▸ h₁)) htpos.le
        _ = t ^ M := by rw [← pow_succ']; congr 1
    -- remaining charges
    have hchg : ∫ m, P m ∂μ ≤ 512 * Q * ε * w := by
      have hr := scale_pos_real l
      have hr1 : (1 : ℝ) ≤ scale l := by exact_mod_cast one_le_scale l
      have hlr : 1 + (D : ℝ) ≤ 512 * scale l := by
        have : 1 + D ≤ 512 * scale l := by omega
        exact_mod_cast this
      have h₁ := (charge_hasCost (η := η) hν (a := ε / (scale l : ℝ) ^ 50) (by positivity) l (hAj l) a
        (Cf * (1 + D))).integral_le (μ := μ) hμ
      refine h₁.trans ?_
      have h₂ : ((Cf * (1 + D) : ℕ) : ℝ) / scale l ≤ 512 * Cf := by
        rw [div_le_iff₀ hr]; push_cast; nlinarith
      have h₃ : ε / (scale l : ℝ) ^ 50 ≤ ε * (512 * w) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hε0.le
        have h₄ : 1 / (scale l : ℝ) ^ 50 ≤ 1 / scale l :=
          one_div_le_one_div_of_le hr (le_self_pow₀ hr1 (by norm_num))
        have h₅ : 1 / (scale l : ℝ) ≤ 512 * (1 / (1 + (D : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ hr hD0]; linarith
        have h₆ : 1 / (1 + (D : ℝ)) ≤ w := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
        linarith
      calc (4 * (((Cf * (1 + D) : ℕ) : ℝ) / scale l) + 6) ^ 2 * (ε / (scale l : ℝ) ^ 50)
          ≤ (4 * (512 * Cf) + 6) ^ 2 * (ε * (512 * w)) := by gcongr
        _ = 512 * Q * ε * w := by rw [hQ]; ring
    -- the mean at a fixed mask
    have hpt : ∀ m, good m * t ^ M - 2 * P m ≤ good m * A m := by
      intro m
      have hPm := hν.isProbability m
      have hP0 : 0 ≤ P m := measureReal_nonneg
      by_cases hm : Good ν η l a b g M δ m
      · simp only [hgooddef, hm, if_true, one_mul]
        have h₁ := cos_mean_ge_of_good hν hn hshell hgM hlM hm
        set B : Set (Edge n → ℝ) :=
          {ξ | ∃ y, supDist y a ≤ Cf * (1 + D) ∧ (states ν η l).k m ξ y ≠ 0} with hB
        have hBm : MeasurableSet B := (states ν η l).measurableSet_k m fun κ =>
          ∃ y, supDist y a ≤ Cf * (1 + D) ∧ κ y ≠ 0
        have hEm : Measurable fun ξ => ∑ e, g e * (states ν η l).E m ξ e :=
          Finset.measurable_sum _ fun e _ =>
            (measurable_pi_iff.1 ((states ν η l).measurable_E m) e).const_mul _
        have hcosi : ∀ F : (Edge n → ℝ) → ℝ, Measurable F →
            Integrable (fun ξ => Real.cos (2 * Real.pi * F ξ)) (errorMeasure ν m) := fun F hF =>
          Integrable.of_bound (Real.measurable_cos.comp (hF.const_mul _)).aestronglyMeasurable 1
            (Filter.Eventually.of_forall fun ξ => Real.abs_cos_le_one _)
        have i₁ := hcosi _ hEm
        have i₂ : Integrable (fun ξ => 2 * B.indicator (fun _ => (1 : ℝ)) ξ) (errorMeasure ν m) :=
          ((integrable_const _).indicator hBm).const_mul _
        have h₂ : ∫ ξ, (Real.cos (2 * Real.pi * ∑ e, g e * (states ν η l).E m ξ e) -
            2 * B.indicator (fun _ => (1 : ℝ)) ξ) ∂(errorMeasure ν m) ≤ A m := by
          refine integral_mono (i₁.sub i₂) (hcosi _ (measurable_restPhase l g f m)) fun ξ => ?_
          by_cases hξ : ξ ∈ B
          · simp only [hξ, indicator_of_mem]
            have := Real.cos_le_one (2 * Real.pi * ∑ e, g e * (states ν η l).E m ξ e)
            have := Real.neg_one_le_cos (2 * Real.pi * restPhase ν η l g f m ξ)
            linarith
          · have hK : ∑ x, f x * ((states ν η l).k m ξ x : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hx : f x = 0
              · simp [hx]
              · have : (states ν η l).k m ξ x = 0 := by
                  by_contra hk; exact hξ ⟨x, hfsupp x hx, hk⟩
                simp [this]
            simp only [hξ, not_false_eq_true, indicator_of_notMem, restPhase, hK, add_zero, mul_zero,
              sub_zero, le_refl]
        rw [integral_sub i₁ i₂, integral_const_mul, integral_indicator_const _ hBm] at h₂
        simp only [smul_eq_mul, mul_one] at h₂
        have h₃ : P m = (errorMeasure ν m).real B := rfl
        linarith
      · simp only [hgooddef, hm, if_false, zero_mul]
        linarith
    have hint := integral_mono (μ := μ) .of_finite .of_finite hpt
    rw [integral_sub .of_finite .of_finite, integral_mul_const, integral_const_mul] at hint
    have hgoodm : 3 / 4 ≤ ∫ m, good m ∂μ := by
      have h₁ : ∀ m, good m = 1 - {m | ¬Good ν η l a b g M δ m}.indicator (fun _ => (1 : ℝ)) m := by
        intro m
        by_cases hm : Good ν η l a b g M δ m <;> simp [hgooddef, hm]
      simp only [h₁]
      rw [integral_sub (integrable_const _) .of_finite,
        integral_indicator_const _ (Set.toFinite _).measurableSet]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      linarith
    have hεQ : 1024 * Q * ε ≤ c₀ / 4 := by
      have h₁ : ε ≤ c₀ / (4096 * Q) := (min_le_right _ _).trans (min_le_right _ _)
      calc 1024 * Q * ε ≤ 1024 * Q * (c₀ / (4096 * Q)) := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = c₀ / 4 := by field_simp; norm_num
    have htM0 : 0 ≤ t ^ M := by positivity
    have hlow : c₀ / 2 * w ≤ ∫ m, good m * A m ∂μ := by
      have h₁ : 3 / 4 * t ^ M ≤ (∫ m, good m ∂μ) * t ^ M := mul_le_mul_of_nonneg_right hgoodm htM0
      have h₂ : 1024 * Q * ε * w ≤ c₀ / 4 * w := mul_le_mul_of_nonneg_right hεQ hw0.le
      nlinarith
    refine le_trans ?_ hlow
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)) (by positivity)
  · -- the mean
    intro θ
    have h := expectation_phaseTest (η := η) hν hn μ l hjg (fun m => (good m : ℂ)) θ 0
    have h0 : ∑ e, j e • twistField n 0 e = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [twistField]
    rw [h, hjφ, h0, eTurn_zero, mul_one, mul_comm]
    congr 1
    have h₁ : ((∫ m, good m * A m ∂μ : ℝ) : ℂ) = ∫ m, ((good m * A m : ℝ) : ℂ) ∂μ :=
      integral_ofReal.symm
    rw [h₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    simp only [hAdef, Complex.ofReal_mul]

end BoseGas2D.Planar
