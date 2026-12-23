-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Defs

/-!
# Functions of a dependent mask

Section 4.1: a function of the mask has cost at most `c` if it is bounded pointwise by a sum of
monomials with nonnegative coefficients whose value with `p^|S|` in place of the monomial of `S` is
at most `c`. The cost bounds the expectation for every mask law with (2.1), and costs of functions
of disjoint sets of bits multiply. This replaces independence of the mask.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoseGas2D.Planar

variable {ι : Type*} [Fintype ι]

/-- The monomial `∏_{e ∈ S} m_e`. -/
def monomial (S : Finset ι) (m : ι → Bool) : ℝ := ∏ e ∈ S, if m e then 1 else 0

/-- `C(f) ≤ c`. -/
def HasCost (p : ℝ) (f : (ι → Bool) → ℝ) (c : ℝ) : Prop :=
  ∃ a : Finset ι → ℝ, (∀ S, 0 ≤ a S) ∧ (∀ m, f m ≤ ∑ S, a S * monomial S m) ∧
    ∑ S, a S * p ^ S.card ≤ c

omit [Fintype ι] in
lemma monomial_nonneg (S : Finset ι) (m : ι → Bool) : 0 ≤ monomial S m :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> norm_num

omit [Fintype ι] in
lemma monomial_eq (S : Finset ι) (m : ι → Bool) [Decidable (∀ e ∈ S, m e = true)] :
    monomial S m = if ∀ e ∈ S, m e = true then 1 else 0 := by
  unfold monomial
  split_ifs with h
  · exact Finset.prod_eq_one fun e he => by simp [h e he]
  · push Not at h
    obtain ⟨e, he, hm⟩ := h
    exact Finset.prod_eq_zero he (by simp [hm])

namespace HasCost

variable {p c d : ℝ} {f g : (ι → Bool) → ℝ}

lemma mono (h : HasCost p f c) (hfg : ∀ m, g m ≤ f m) (hc : c ≤ d) : HasCost p g d := by
  obtain ⟨a, a0, ha, hs⟩ := h
  exact ⟨a, a0, fun m => (hfg m).trans (ha m), hs.trans hc⟩

lemma add (hf : HasCost p f c) (hg : HasCost p g d) : HasCost p (fun m => f m + g m) (c + d) := by
  obtain ⟨a, a0, ha, hs⟩ := hf
  obtain ⟨b, b0, hb, ht⟩ := hg
  refine ⟨fun S => a S + b S, fun S => add_nonneg (a0 S) (b0 S), fun m => ?_, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib]; exact add_le_add (ha m) (hb m)
  · simp only [add_mul, Finset.sum_add_distrib]; exact add_le_add hs ht

lemma const_mul {t : ℝ} (ht : 0 ≤ t) (hf : HasCost p f c) :
    HasCost p (fun m => t * f m) (t * c) := by
  obtain ⟨a, a0, ha, hs⟩ := hf
  refine ⟨fun S => t * a S, fun S => mul_nonneg ht (a0 S), fun m => ?_, ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (ha m) ht
  · simp only [mul_assoc, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hs ht

lemma const {t : ℝ} (ht : 0 ≤ t) : HasCost p (fun _ : ι → Bool => t) t := by
  classical
  refine ⟨fun S => if S = ∅ then t else 0, fun S => by dsimp only; split_ifs <;> simp [ht], fun m => ?_, ?_⟩
  · simp [ite_mul, monomial]
  · simp [ite_mul]

lemma zero : HasCost p (fun _ : ι → Bool => 0) 0 := const le_rfl

/-- A single bit has cost `p`. -/
lemma bit (e : ι) : HasCost p (fun m : ι → Bool => if m e then 1 else 0) p := by
  classical
  refine ⟨fun S => if S = {e} then 1 else 0, fun S => by dsimp only; split_ifs <;> simp, fun m => ?_, ?_⟩
  · simp [ite_mul, monomial]
  · simp [ite_mul]

lemma sum {κ : Type*} (s : Finset κ) {F : κ → (ι → Bool) → ℝ} {C : κ → ℝ}
    (h : ∀ i ∈ s, HasCost p (F i) (C i)) :
    HasCost p (fun m => ∑ i ∈ s, F i m) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A sum of at most `N` functions of cost at most `c`. -/
lemma sum_le_card {κ : Type*} (s : Finset κ) {F : κ → (ι → Bool) → ℝ} {N : ℝ} (hc : 0 ≤ c)
    (hN : (s.card : ℝ) ≤ N) (h : ∀ i ∈ s, HasCost p (F i) c) :
    HasCost p (fun m => ∑ i ∈ s, F i m) (N * c) :=
  (sum s h).mono (fun _ => le_rfl) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hc)

lemma nonneg (hp : 0 ≤ p) (h : HasCost p f c) : 0 ≤ c := by
  obtain ⟨a, a0, -, hs⟩ := h
  exact (Finset.sum_nonneg fun S _ => mul_nonneg (a0 S) (pow_nonneg hp _)).trans hs

/-- The cost of a square root. -/
lemma sqrt (hc : 0 < c) (hf0 : ∀ m, 0 ≤ f m) (hf : HasCost p f (c ^ 2)) :
    HasCost p (fun m => √(f m)) c := by
  have h := (hf.add (const (ι := ι) (p := p) (sq_nonneg c))).const_mul
    (show (0 : ℝ) ≤ (2 * c)⁻¹ by positivity)
  refine h.mono (fun m => ?_) (le_of_eq (by field_simp; ring))
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (hf0 m), sq_nonneg (√(f m) - c)]

/-- Monomials may be restricted to the bits on which the function depends. -/
lemma restrict (hp : 0 ≤ p) {T : Set ι} (hfT : DependsOn f T) (h : HasCost p f c) :
    ∃ a : Finset ι → ℝ, (∀ S, 0 ≤ a S) ∧ (∀ S, a S ≠ 0 → (S : Set ι) ⊆ T) ∧
      (∀ m, f m ≤ ∑ S, a S * monomial S m) ∧ ∑ S, a S * p ^ S.card ≤ c := by
  classical
  obtain ⟨a, a0, ha, hs⟩ := h
  refine ⟨fun S => if (S : Set ι) ⊆ T then a S else 0, fun S => by dsimp only; split_ifs <;> simp [a0 S],
    fun S hS => by by_contra hc; simp [hc] at hS, fun m => ?_, ?_⟩
  · let m' : ι → Bool := fun e => if e ∈ T then m e else false
    have h₁ : f m = f m' := hfT fun e he => by simp [m', he]
    rw [h₁]
    refine (ha m').trans (le_of_eq (Finset.sum_congr rfl fun S _ => ?_))
    dsimp only
    by_cases hS : (S : Set ι) ⊆ T
    · rw [if_pos hS]
      congr 1
      refine Finset.prod_congr rfl fun e he => ?_
      simp [m', hS he]
    · rw [if_neg hS, zero_mul]
      obtain ⟨e, he, heT⟩ := Set.not_subset.1 hS
      have : monomial S m' = 0 := Finset.prod_eq_zero he (by simp [m', heT])
      rw [this, mul_zero]
  · refine le_trans (Finset.sum_le_sum fun S _ => ?_) hs
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [zero_mul]; exact mul_nonneg (a0 S) (pow_nonneg hp _)

/-- Costs of functions of disjoint sets of bits multiply. -/
lemma mul (hp : 0 ≤ p) {T T' : Set ι} (hT : Disjoint T T') (hfT : DependsOn f T)
    (hgT : DependsOn g T') (hg0 : ∀ m, 0 ≤ g m) (hf : HasCost p f c) (hg : HasCost p g d) :
    HasCost p (fun m => f m * g m) (c * d) := by
  classical
  have hc0 := hf.nonneg hp
  obtain ⟨a, a0, aT, ha, hs⟩ := hf.restrict hp hfT
  obtain ⟨b, b0, bT, hb, ht⟩ := hg.restrict hp hgT
  have fib : ∀ F : Finset ι → ℝ, ∑ U, (∑ q : Finset ι × Finset ι,
      if q.1 ∪ q.2 = U then a q.1 * b q.2 else 0) * F U =
      ∑ q : Finset ι × Finset ι, a q.1 * b q.2 * F (q.1 ∪ q.2) := by
    intro F
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [ite_mul]
  refine ⟨fun U => ∑ q : Finset ι × Finset ι, if q.1 ∪ q.2 = U then a q.1 * b q.2 else 0,
    fun U => Finset.sum_nonneg fun q _ => by
      split_ifs
      · exact mul_nonneg (a0 _) (b0 _)
      · exact le_rfl, fun m => ?_, ?_⟩
  · rw [fib fun U => monomial U m]
    have h₁ : ∀ q : Finset ι × Finset ι, a q.1 * b q.2 * monomial (q.1 ∪ q.2) m =
        (a q.1 * monomial q.1 m) * (b q.2 * monomial q.2 m) := by
      intro q
      have : monomial (q.1 ∪ q.2) m = monomial q.1 m * monomial q.2 m := by
        rw [monomial_eq, monomial_eq, monomial_eq]
        by_cases h1 : ∀ e ∈ q.1, m e = true <;> by_cases h2 : ∀ e ∈ q.2, m e = true
        · rw [if_pos h1, if_pos h2, if_pos, one_mul]
          intro e he
          rcases Finset.mem_union.1 he with h | h
          · exact h1 e h
          · exact h2 e h
        · rw [if_neg h2, if_neg, mul_zero]
          exact fun h => h2 fun e he => h e (Finset.mem_union_right _ he)
        · rw [if_neg h1, if_neg, zero_mul]
          exact fun h => h1 fun e he => h e (Finset.mem_union_left _ he)
        · rw [if_neg h1, if_neg, zero_mul]
          exact fun h => h1 fun e he => h e (Finset.mem_union_left _ he)
      rw [this]; ring
    simp only [h₁]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul (ha m) (hb m) (hg0 m)
      (Finset.sum_nonneg fun S _ => mul_nonneg (a0 S) (monomial_nonneg S m))
  · rw [fib fun U => p ^ U.card]
    have h₁ : ∀ q : Finset ι × Finset ι, a q.1 * b q.2 * p ^ (q.1 ∪ q.2).card =
        (a q.1 * p ^ q.1.card) * (b q.2 * p ^ q.2.card) := by
      intro q
      by_cases h1 : a q.1 = 0
      · simp [h1]
      by_cases h2 : b q.2 = 0
      · simp [h2]
      have hd : Disjoint q.1 q.2 := by
        rw [← Finset.disjoint_coe]
        exact hT.mono (aT _ h1) (bT _ h2)
      rw [Finset.card_union_of_disjoint hd, pow_add]; ring
    simp only [h₁]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    exact mul_le_mul hs ht (Finset.sum_nonneg fun S _ => mul_nonneg (b0 S) (pow_nonneg hp _)) hc0

/-- The cost of a product over functions of pairwise disjoint sets of bits. -/
lemma prod (hp : 0 ≤ p) {κ : Type*} (s : Finset κ) {F : κ → (ι → Bool) → ℝ} {T : κ → Set ι}
    (hF0 : ∀ i m, 0 ≤ F i m) (hFT : ∀ i, DependsOn (F i) (T i))
    (hT : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j)) (h : ∀ i ∈ s, HasCost p (F i) c) :
    HasCost p (fun m => ∏ i ∈ s, F i m) (c ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) (p := p) zero_le_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    refine mul hp (T := T i) (T' := ⋃ j ∈ s, T j) ?_ (hFT i) ?_
      (fun m => Finset.prod_nonneg fun j _ => hF0 j m) (h i (Finset.mem_insert_self _ _))
      (ih (fun a ha b hb => hT a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
        fun j hj => h j (Finset.mem_insert_of_mem hj))
    · simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact hT i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        fun hij => hi (hij ▸ hj)
    · intro m m' hm
      refine Finset.prod_congr rfl fun j hj => hFT j fun e he => hm e ?_
      simp only [mem_iUnion]; exact ⟨j, hj, he⟩

end HasCost

/-! ### Expectations and tails -/

variable {p : ℝ}

/-- Condition (2.1) for a general finite set of bits. -/
def DominatedBy (p : ℝ) (μ : Measure (ι → Bool)) : Prop :=
  ∀ S : Finset ι, μ.real {m | ∀ e ∈ S, m e = true} ≤ p ^ S.card

variable {μ : Measure (ι → Bool)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma DominatedBy.nonneg [Nonempty ι] (h : DominatedBy p μ) : 0 ≤ p := by
  have := h {Classical.arbitrary ι}
  rw [Finset.card_singleton, pow_one] at this
  exact measureReal_nonneg.trans this

/-- The cost dominates the expectation. -/
theorem HasCost.integral_le (hμ : DominatedBy p μ) {f : (ι → Bool) → ℝ} {c : ℝ}
    (h : HasCost p f c) : ∫ m, f m ∂μ ≤ c := by
  classical
  obtain ⟨a, a0, ha, hs⟩ := h
  calc ∫ m, f m ∂μ ≤ ∫ m, ∑ S, a S * monomial S m ∂μ :=
        integral_mono .of_finite .of_finite ha
    _ = ∑ S, a S * ∫ m, monomial S m ∂μ := by
        rw [integral_finsetSum _ fun S _ => .of_finite]
        simp only [integral_const_mul]
    _ ≤ ∑ S, a S * p ^ S.card := by
        refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (a0 S)
        have : ∀ m : ι → Bool, monomial S m =
            {m : ι → Bool | ∀ e ∈ S, m e = true}.indicator (fun _ => (1 : ℝ)) m := by
          intro m
          rw [monomial_eq]
          by_cases h : ∀ e ∈ S, m e = true
          · rw [if_pos h, indicator_of_mem (by exact h)]
          · rw [if_neg h, indicator_of_notMem (by exact h)]
        simp only [this]
        rw [integral_indicator_const _ (Set.toFinite _).measurableSet]
        simpa using hμ S
    _ ≤ c := hs

/-- Markov's inequality. -/
lemma HasCost.measure_lt_le (hμ : DominatedBy p μ) {f : (ι → Bool) → ℝ} {c t : ℝ}
    (h : HasCost p f c) (hf0 : ∀ m, 0 ≤ f m) (ht : 0 < t) : μ.real {m | t < f m} ≤ c / t := by
  rw [le_div_iff₀ ht, mul_comm]
  have h₁ := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := f)
    (Filter.Eventually.of_forall hf0) .of_finite t
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) (h₁.trans (h.integral_le hμ))
  exact measureReal_mono fun m (hm : t < f m) => (hm.le : t ≤ f m)

/-- A finite family in which every member is related to at most `K` members can be colored with `K`
colors such that related members have different colors. -/
lemma exists_coloring {κ : Type*} (s : Finset κ) (R : κ → κ → Prop) (hsymm : ∀ i j, R i j → R j i)
    {K : ℕ} (hK : 0 < K) (h : ∀ i ∈ s, ∀ t ⊆ s, (∀ j ∈ t, R i j ∧ j ≠ i) → t.card < K) :
    ∃ col : κ → Fin K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → R i j → col i ≠ col j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hK⟩, by simp⟩
  | insert a s ha ih =>
    obtain ⟨col, hcol⟩ := ih fun i hi t ht => h i (Finset.mem_insert_of_mem hi) t
      (ht.trans (Finset.subset_insert _ _))
    set t := s.filter fun j => R a j with ht
    have hta : t.card < K := h a (Finset.mem_insert_self _ _) t
      ((Finset.filter_subset _ _).trans (Finset.subset_insert _ _)) fun j hj => by
        rw [ht, Finset.mem_filter] at hj
        exact ⟨hj.2, fun e => ha (e ▸ hj.1)⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin K, q ∉ t.image col := by
      by_contra hc
      push Not at hc
      have h₁ : (Finset.univ : Finset (Fin K)) ⊆ t.image col := fun q _ => hc q
      have h₂ := (Finset.card_le_card h₁).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h₂
      omega
    refine ⟨Function.update col a q, ?_⟩
    have hq' : ∀ j ∈ s, R a j → col j ≠ q := fun j hj hR e =>
      hq (Finset.mem_image.2 ⟨j, by rw [ht, Finset.mem_filter]; exact ⟨hj, hR⟩, e⟩)
    intro i hi j hj hij hR
    have hne : ∀ x ∈ s, x ≠ a := fun x hx e => ha (e ▸ hx)
    rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact absurd rfl hij
    · rw [Function.update_self, Function.update_of_ne (hne j hj')]
      exact (hq' j hj' hR).symm
    · rw [Function.update_self, Function.update_of_ne (hne i hi')]
      exact hq' i hi' (hsymm _ _ hR)
    · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
      exact hcol i hi' j hj' hij hR

private lemma exp_le_linear {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (sub_nonneg.2 h1) h0
    (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at h
  have := Real.exp_one_lt_three
  nlinarith

/-- The tail bound (4.2): let `b_i`, `i ∈ s`, take values in `[0,1]`, use sets of bits of which each
meets fewer than `K` others, and have cost at most `a ≤ z/(4K)`. If `|s| ≤ M`, then
`P(∑ b_i > z M) ≤ K exp(-z M / (2K))`. -/
theorem cost_tail (hμ : DominatedBy p μ) (hp : 0 ≤ p) {κ : Type*} (s : Finset κ)
    {b : κ → (ι → Bool) → ℝ} {T : κ → Set ι} {K : ℕ} (hK : 0 < K) {a z M : ℝ}
    (hb0 : ∀ i m, 0 ≤ b i m) (hb1 : ∀ i m, b i m ≤ 1) (hbT : ∀ i, DependsOn (b i) (T i))
    (hdeg : ∀ i ∈ s, ∀ t ⊆ s, (∀ j ∈ t, ¬Disjoint (T i) (T j) ∧ j ≠ i) → t.card < K)
    (ha : 0 ≤ a) (haz : a ≤ z / (4 * K)) (hcost : ∀ i ∈ s, HasCost p (b i) a)
    (hM : (s.card : ℝ) ≤ M) :
    μ.real {m | z * M < ∑ i ∈ s, b i m} ≤ K * Real.exp (-(z * M) / (2 * K)) := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨col, hcol⟩ := exists_coloring s (fun i j => ¬Disjoint (T i) (T j))
    (fun i j h h' => h h'.symm) hK hdeg
  set cls : Fin K → Finset κ := fun q => s.filter fun i => col i = q with hcls
  -- one class has a large sum
  have hsub : {m | z * M < ∑ i ∈ s, b i m} ⊆
      ⋃ q ∈ (Finset.univ : Finset (Fin K)), {m | z * M / K ≤ ∑ i ∈ cls q, b i m} := by
    intro m hm
    simp only [mem_iUnion, mem_setOf_eq, Finset.mem_univ, exists_true_left] at hm ⊢
    by_contra hc
    push Not at hc
    have h₁ : ∑ i ∈ s, b i m = ∑ q : Fin K, ∑ i ∈ cls q, b i m :=
      (Finset.sum_fiberwise s col fun i => b i m).symm
    have h₂ : ∑ q : Fin K, ∑ i ∈ cls q, b i m ≤ ∑ _q : Fin K, z * M / K :=
      Finset.sum_le_sum fun q _ => (hc q).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hK'.ne'] at h₂
    linarith
  -- exponential moment of one class
  have hcl : ∀ q : Fin K, μ.real {m | z * M / K ≤ ∑ i ∈ cls q, b i m} ≤
      Real.exp (-(z * M) / (2 * K)) := by
    intro q
    have hc₁ : HasCost p (fun m => ∏ i ∈ cls q, (1 + 2 * b i m)) ((1 + 2 * a) ^ (cls q).card) := by
      refine HasCost.prod hp (cls q) (T := T) (fun i m => by linarith [hb0 i m])
        (fun i m m' h => by simp only [hbT i h]) ?_ fun i hi =>
        (HasCost.const zero_le_one).add ((hcost i (Finset.mem_filter.1 hi).1).const_mul zero_le_two)
      intro i hi j hj hij
      rw [hcls, Finset.mem_filter] at hi hj
      by_contra hR
      exact hcol i hi.1 j hj.1 hij hR (hi.2.trans hj.2.symm)
    have hc₂ : HasCost p (fun m => Real.exp (∑ i ∈ cls q, b i m)) ((1 + 2 * a) ^ (cls q).card) := by
      refine hc₁.mono (fun m => ?_) le_rfl
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ =>
        exp_le_linear (hb0 i m) (hb1 i m)
    have h₁ : (1 + 2 * a) ^ (cls q).card ≤ Real.exp (z * M / (2 * K)) := by
      have hcard : ((cls q).card : ℝ) ≤ M :=
        le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hM
      calc (1 + 2 * a) ^ (cls q).card ≤ Real.exp (2 * a) ^ (cls q).card :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * a)]) _
        _ = Real.exp ((cls q).card * (2 * a)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (z * M / (2 * K)) := by
            refine Real.exp_le_exp.2 ?_
            calc ((cls q).card : ℝ) * (2 * a) ≤ M * (2 * (z / (4 * K))) :=
                  mul_le_mul hcard (by linarith) (by linarith)
                    ((Nat.cast_nonneg _).trans hcard)
              _ = z * M / (2 * K) := by field_simp; ring
    have h₂ := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (f := fun m => Real.exp (∑ i ∈ cls q, b i m))
      (Filter.Eventually.of_forall fun m => (Real.exp_pos _).le) .of_finite (Real.exp (z * M / K))
    have h₃ : μ.real {m | z * M / K ≤ ∑ i ∈ cls q, b i m} ≤
        μ.real {m | Real.exp (z * M / K) ≤ Real.exp (∑ i ∈ cls q, b i m)} :=
      measureReal_mono fun m hm => Real.exp_le_exp.2 hm
    have h₄ := (h₂.trans (hc₂.integral_le hμ)).trans h₁
    have h₅ : Real.exp (-(z * M) / (2 * K)) =
        Real.exp (z * M / (2 * K)) / Real.exp (z * M / K) := by
      rw [← Real.exp_sub]; congr 1; field_simp; ring
    rw [h₅, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans h₄
  calc μ.real {m | z * M < ∑ i ∈ s, b i m} ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ q : Fin K, μ.real {m | z * M / K ≤ ∑ i ∈ cls q, b i m} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q : Fin K, Real.exp (-(z * M) / (2 * K)) := Finset.sum_le_sum fun q _ => hcl q
    _ = K * Real.exp (-(z * M) / (2 * K)) := by simp

end BoseGas2D.Planar
