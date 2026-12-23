-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Winding

/-!
# The phase of the open test, split over shells

Section 5.3: the edges are sorted into shells by their distance to the two sites. The part of the
phase from the original errors and the short transports of a shell only uses inputs near that shell.
The longer transports are assigned to a later shell, and they are rarely nonzero.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

open ScaleState

variable {n : ℕ} [NeZero n]

/-- The ratio of consecutive shells. -/
def shellRatio : ℕ := 2048 ^ 2

/-- One plus the distance of an edge to the two sites. -/
def nearDist (a b : Vertex n) (e : Edge n) : ℕ := 1 + min (supDist e.1 a) (supDist e.1 b)

/-- The shell of an edge. -/
def shellOf (a b : Vertex n) (e : Edge n) : ℕ := Nat.log shellRatio (nearDist a b e)

/-- The part of a field on one shell. -/
def shellField (a b : Vertex n) (g : Edge n → ℝ) (k : ℕ) (e : Edge n) : ℝ :=
  if shellOf a b e = k then g e else 0

/-- The part of a field on all shells up to `k`. -/
def innerField (a b : Vertex n) (g : Edge n → ℝ) (k : ℕ) (e : Edge n) : ℝ :=
  if shellOf a b e ≤ k then g e else 0

/-- The scales whose transports are short compared with the shell `k`. -/
def shortScales (l k : ℕ) : Finset ℕ := (Finset.range l).filter fun i => i + 2 ≤ 2 * k

/-- The scales whose long contributions are assigned to the shell `k`. -/
def longScales (l k : ℕ) : Finset ℕ := (Finset.range l).filter fun i => (i + 1) / 2 = k

variable (ν : Edge n → Bool → Measure ℝ) (η : ℝ) (l : ℕ) (a b : Vertex n) (g : Edge n → ℝ)

/-- The phase `Y'_k` of the shell `k`. -/
def shortPart (k : ℕ) (m : Mask n) (ξ : Edge n → ℝ) : ℝ :=
  ∑ e, shellField a b g k e * ξ e -
    ∑ i ∈ shortScales l k, ∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ)

/-- The rare phase `H'_k`. -/
def longPart (k : ℕ) (m : Mask n) (ξ : Edge n → ℝ) : ℝ :=
  -∑ i ∈ longScales l k, ∑ e, innerField a b g k e * (transportAt ν η i m ξ e : ℝ)

omit [NeZero n] in
lemma one_le_nearDist (e : Edge n) : 1 ≤ nearDist a b e := by unfold nearDist; omega

lemma nearDist_le (e e' : Edge n) : nearDist a b e ≤ nearDist a b e' + supDist e.1 e'.1 := by
  have h₁ := supDist_triangle e.1 e'.1 a
  have h₂ := supDist_triangle e.1 e'.1 b
  unfold nearDist; omega

omit [NeZero n] in
lemma shellRatio_pow_le {e : Edge n} : shellRatio ^ shellOf a b e ≤ nearDist a b e :=
  Nat.pow_log_le_self _ (by have := one_le_nearDist a b e; omega)

omit [NeZero n] in
lemma nearDist_lt {e : Edge n} : nearDist a b e < shellRatio ^ (shellOf a b e + 1) :=
  Nat.lt_pow_succ_log_self (by unfold shellRatio; norm_num) _

/-- The two kinds of parts add up to the phase of the spread field. -/
theorem sum_parts {M : ℕ} (hg : ∀ e, g e ≠ 0 → shellOf a b e < M) (hl : ∀ i < l, (i + 1) / 2 < M)
    (m : Mask n) (ξ : Edge n → ℝ) :
    ∑ k ∈ Finset.range M, (shortPart ν η l a b g k m ξ + longPart ν η l a b g k m ξ) =
      ∑ e, g e * (states ν η l).E m ξ e := by
  classical
  have h₁ : ∑ k ∈ Finset.range M, ∑ e, shellField a b g k e * ξ e = ∑ e, g e * ξ e := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : g e = 0
    · simp [shellField, he]
    · rw [Finset.sum_eq_single (shellOf a b e)]
      · simp [shellField]
      · intro k _ hk; simp [shellField, hk.symm]
      · intro h; exact absurd (Finset.mem_range.2 (hg e he)) h
  have h₂ : ∑ k ∈ Finset.range M,
      (∑ i ∈ shortScales l k, ∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ) +
        ∑ i ∈ longScales l k, ∑ e, innerField a b g k e * (transportAt ν η i m ξ e : ℝ)) =
      ∑ i ∈ Finset.range l, ∑ e, g e * (transportAt ν η i m ξ e : ℝ) := by
    simp only [shortScales, longScales, Finset.sum_filter]
    rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.range M),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hl i (Finset.mem_range.1 hi)
    have e₁ : ∑ k ∈ Finset.range M, (if (i + 1) / 2 = k then
        ∑ e, innerField a b g k e * (transportAt ν η i m ξ e : ℝ) else 0) =
        ∑ e, innerField a b g ((i + 1) / 2) e * (transportAt ν η i m ξ e : ℝ) := by
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hi')]
    have e₂ : ∑ k ∈ Finset.range M, (if i + 2 ≤ 2 * k then
        ∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ) else 0) =
        ∑ e, (if i + 2 ≤ 2 * shellOf a b e then g e else 0) * (transportAt ν η i m ξ e : ℝ) := by
      have : ∀ k, (if i + 2 ≤ 2 * k then
          ∑ e, shellField a b g k e * (transportAt ν η i m ξ e : ℝ) else 0) =
          ∑ e, if shellOf a b e = k then
            (if i + 2 ≤ 2 * shellOf a b e then g e else 0) * (transportAt ν η i m ξ e : ℝ) else 0 := by
        intro k
        split_ifs with h
        · refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hk : shellOf a b e = k
          · simp [shellField, hk, h]
          · simp [shellField, hk]
        · symm
          refine Finset.sum_eq_zero fun e _ => ?_
          by_cases hk : shellOf a b e = k
          · simp [hk, h]
          · simp [hk]
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : g e = 0
      · simp [he]
      · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hg e he))]
    rw [e₁, e₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold innerField
    by_cases h : i + 2 ≤ 2 * shellOf a b e
    · rw [if_pos h, if_neg (by omega)]; ring
    · rw [if_neg h, if_pos (by omega)]; ring
  have h₃ : ∑ e, g e * (states ν η l).E m ξ e = ∑ e, g e * ξ e -
      ∑ i ∈ Finset.range l, ∑ e, g e * (transportAt ν η i m ξ e : ℝ) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [states_E, mul_sub, Finset.mul_sum]
  rw [h₃, ← h₁, ← h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold shortPart longPart
  ring

/-! ### Measurability and signs -/

lemma measurable_shortPart (k : ℕ) (m : Mask n) : Measurable (shortPart ν η l a b g k m) :=
  (measurable_sum_mul _).sub (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun e _ =>
    (measurable_transportAt i m e).const_mul _)

lemma measurable_longPart (k : ℕ) (m : Mask n) : Measurable (longPart ν η l a b g k m) :=
  (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun e _ =>
    (measurable_transportAt i m e).const_mul _).neg

lemma transportAt_neg (i : ℕ) (m : Mask n) (ξ : Edge n → ℝ) (e : Edge n) :
    transportAt ν η i m (-ξ) e = -transportAt ν η i m ξ e :=
  congrFun ((states ν η i).hidden_neg ν _ η m ξ) e

lemma shortPart_neg (k : ℕ) (m : Mask n) (ξ : Edge n → ℝ) :
    shortPart ν η l a b g k m (-ξ) = -shortPart ν η l a b g k m ξ := by
  simp only [shortPart, transportAt_neg, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  ring

lemma longPart_neg (k : ℕ) (m : Mask n) (ξ : Edge n → ℝ) :
    longPart ν η l a b g k m (-ξ) = -longPart ν η l a b g k m ξ := by
  simp only [longPart, transportAt_neg, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

/-! ### Locality -/

/-- The inputs of `Y'_k`. -/
def shortInputs (k : ℕ) : Set (Edge n) :=
  {e | shellRatio ^ k ≤ 2 * nearDist a b e ∧ nearDist a b e ≤ 2 * shellRatio ^ (k + 1)}

/-- The inputs of `H'_k`. -/
def longInputs (k : ℕ) : Set (Edge n) := {e | nearDist a b e ≤ 2 * shellRatio ^ (k + 1)}

omit [NeZero n] in
lemma shortInputs_subset (k : ℕ) : shortInputs a b k ⊆ longInputs a b k := fun _ h => h.2

omit [NeZero n] in
lemma disjoint_inputs {i k : ℕ} (h : i + 2 ≤ k) :
    Disjoint (shortInputs a b k) (shortInputs a b i ∪ longInputs a b i) := by
  rw [union_eq_right.2 (shortInputs_subset a b i), Set.disjoint_left]
  intro e he he'
  have h₁ : shellRatio ^ (i + 2) ≤ shellRatio ^ k :=
    Nat.pow_le_pow_right (by unfold shellRatio; norm_num) h
  have h₂ : 0 < shellRatio ^ (i + 1) := pow_pos (by unfold shellRatio; norm_num) _
  have h₃ : shellRatio ^ (i + 2) = 4194304 * shellRatio ^ (i + 1) := by
    rw [pow_succ shellRatio (i + 1)]; unfold shellRatio; ring
  simp only [shortInputs, longInputs, mem_setOf_eq] at he he'
  omega

lemma transportAt_congr {i : ℕ} {m m' : Mask n} {ξ ξ' : Edge n → ℝ} {e : Edge n}
    (h : AgreeNear e.1 (1042 * scale i) m m' ξ ξ') :
    transportAt ν η i m ξ e = transportAt ν η i m' ξ' e :=
  (states ν η i).hidden_congr ν _ η (one_le_scale i) h

lemma shortPart_congr {k : ℕ} {m m' : Mask n} {ξ ξ' : Edge n → ℝ}
    (h : ∀ e ∈ shortInputs a b k, m e = m' e ∧ ξ e = ξ' e) :
    shortPart ν η l a b g k m ξ = shortPart ν η l a b g k m' ξ' := by
  have hself : ∀ e, shellOf a b e = k → e ∈ shortInputs a b k := by
    intro e he
    have h₁ := shellRatio_pow_le a b (e := e)
    have h₂ := nearDist_lt a b (e := e)
    rw [he] at h₁ h₂
    exact ⟨by omega, by omega⟩
  unfold shortPart
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : shellOf a b e = k
    · rw [(h e (hself e he)).2]
    · simp [shellField, he]
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun e _ => ?_
    by_cases he : shellOf a b e = k
    · have hik := (Finset.mem_filter.1 hi).2
      rw [transportAt_congr ν η fun e' he' => h e' ?_]
      have h₁ := shellRatio_pow_le a b (e := e)
      have h₂ := nearDist_lt a b (e := e)
      rw [he] at h₁ h₂
      have h₃ := nearDist_le a b e e'
      have h₄ := nearDist_le a b e' e
      rw [supDist_comm] at h₃
      -- the range of a short transport is small compared with the shell
      have h₅ : 2 * (1042 * scale i) ≤ shellRatio ^ k := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h₆ : scale i ≤ 4 * shellRatio ^ k' := by
          rw [scale_eq, shellRatio, ← pow_mul]
          exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h₇ : shellRatio ^ (k' + 1) = 4194304 * shellRatio ^ k' := by
          rw [pow_succ]; unfold shellRatio; ring
        omega
      have h₈ : shellRatio ^ k ≤ shellRatio ^ (k + 1) :=
        Nat.pow_le_pow_right (by unfold shellRatio; norm_num) (by omega)
      exact ⟨by omega, by omega⟩
    · simp [shellField, he]

lemma longPart_congr {k : ℕ} {m m' : Mask n} {ξ ξ' : Edge n → ℝ}
    (h : ∀ e ∈ longInputs a b k, m e = m' e ∧ ξ e = ξ' e) :
    longPart ν η l a b g k m ξ = longPart ν η l a b g k m' ξ' := by
  unfold longPart
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun e _ => ?_
  by_cases he : shellOf a b e ≤ k
  · have hik := (Finset.mem_filter.1 hi).2
    rw [transportAt_congr ν η fun e' he' => h e' ?_]
    have h₂ := nearDist_lt a b (e := e)
    have h₄ := nearDist_le a b e' e
    have h₅ : 1042 * scale i ≤ shellRatio ^ (k + 1) := by
      have h₆ : scale i ≤ 4 * shellRatio ^ k := by
        rw [scale_eq, shellRatio, ← pow_mul]
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h₇ : shellRatio ^ (k + 1) = 4194304 * shellRatio ^ k := by
        rw [pow_succ]; unfold shellRatio; ring
      omega
    have h₈ : shellRatio ^ (shellOf a b e + 1) ≤ shellRatio ^ (k + 1) :=
      Nat.pow_le_pow_right (by unfold shellRatio; norm_num) (by omega)
    simp only [longInputs, mem_setOf_eq]
    omega
  · simp [innerField, he]

lemma dependsOn_shortPart (k : ℕ) (m : Mask n) :
    DependsOn (shortPart ν η l a b g k m) (shortInputs a b k) := fun _ _ h =>
  shortPart_congr ν η l a b g fun e he => ⟨rfl, h e he⟩

lemma dependsOn_longPart (k : ℕ) (m : Mask n) :
    DependsOn (longPart ν η l a b g k m) (longInputs a b k) := fun _ _ h =>
  longPart_congr ν η l a b g fun e he => ⟨rfl, h e he⟩

/-! ### Good masks -/

/-- The masks for which all shells satisfy the two conditions of Lemma 5.1. -/
def Good (M : ℕ) (δ : ℝ) (m : Mask n) : Prop :=
  ∀ k < M, ∫ ξ, shortPart ν η l a b g k m ξ ^ 2 ∂(errorMeasure ν m) ≤ δ ^ 2 ∧
    (errorMeasure ν m).real {ξ | longPart ν η l a b g k m ξ ≠ 0} ≤ δ ^ 2 * (1 / 16) ^ k

variable {ν} {σ : ℝ}

/-- Whether a mask is good can be read off near the two sites. -/
lemma good_congr (hν : ErrorLaw σ ν) {M : ℕ} {δ : ℝ} {m m' : Mask n}
    (h : ∀ e, nearDist a b e ≤ 2 * shellRatio ^ M → m e = m' e) :
    Good ν η l a b g M δ m ↔ Good ν η l a b g M δ m' := by
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  have hsub : ∀ e ∈ longInputs a b k, m e = m' e := fun e he => h e (le_trans he
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by unfold shellRatio; norm_num) hk)))
  have h₁ : shortPart ν η l a b g k m = shortPart ν η l a b g k m' := funext fun ξ =>
    shortPart_congr ν η l a b g fun e he => ⟨hsub e he.2, rfl⟩
  have h₂ : longPart ν η l a b g k m = longPart ν η l a b g k m' := funext fun ξ =>
    longPart_congr ν η l a b g fun e he => ⟨hsub e he, rfl⟩
  rw [h₁, h₂]
  have hB : MeasurableSet {ξ | longPart ν η l a b g k m' ξ ≠ 0} :=
    (measurable_longPart ν η l a b g k m' (measurableSet_singleton 0)).compl
  have e₁ := hν.integral_congr_mask hsub
    (F := fun ξ => shortPart ν η l a b g k m' ξ ^ 2)
    ((measurable_shortPart ν η l a b g k m').pow_const 2) fun ξ ξ' hξ => by
      simp only [dependsOn_shortPart ν η l a b g k m' fun e he => hξ e he.2]
  have e₂ : (errorMeasure ν m).real {ξ | longPart ν η l a b g k m' ξ ≠ 0} =
      (errorMeasure ν m').real {ξ | longPart ν η l a b g k m' ξ ≠ 0} := by
    rw [← integral_indicator_one hB, ← integral_indicator_one hB]
    refine hν.integral_congr_mask hsub (measurable_const.indicator hB) fun ξ ξ' hξ => ?_
    have h₃ := dependsOn_longPart ν η l a b g k m' hξ
    simp only [indicator, mem_setOf_eq, h₃, Pi.one_apply]
  rw [e₁, e₂]

end BoseGas2D.Planar
