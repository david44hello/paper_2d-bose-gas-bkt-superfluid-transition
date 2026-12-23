-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Planar.Product

/-!
# Product estimate across shells

Lemma 5.1, for phases with gap two. If the shells of the paper have a larger gap `K`, neighbouring
shells are put together first.

Each factor is `1 + F_j + G_j` with `F_j = e(Y_j) - 1` and `G_j = e(Y_j) (e(H_j) - 1)`. Factors `F`
are split off from the top until a factor `1` or `G` appears.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BoseGas2D.Planar

namespace Shells

/-! ### Two integral estimates -/

/-- The Cauchy-Schwarz inequality for bounded functions. -/
lemma sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) {A B : ℝ} (hA : ∀ ω, |a ω| ≤ A)
    (hB : ∀ ω, |b ω| ≤ B) :
    (∫ ω, a ω * b ω ∂μ) ^ 2 ≤ (∫ ω, a ω ^ 2 ∂μ) * ∫ ω, b ω ^ 2 ∂μ := by
  have hA0 : ∀ ω, 0 ≤ A := fun ω => (abs_nonneg _).trans (hA ω)
  have ia : Integrable (fun ω => a ω ^ 2) μ :=
    .of_bound (ha.pow_const 2).aestronglyMeasurable (A ^ 2) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA ω) 2)
  have ib : Integrable (fun ω => b ω ^ 2) μ :=
    .of_bound (hb.pow_const 2).aestronglyMeasurable (B ^ 2) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2)
  have iab : Integrable (fun ω => a ω * b ω) μ :=
    .of_bound (ha.mul hb).aestronglyMeasurable (A * B) (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hA ω) (hB ω) (abs_nonneg _) (hA0 ω))
  have h : ∀ x : ℝ, 0 ≤ (∫ ω, a ω ^ 2 ∂μ) * (x * x) + (2 * ∫ ω, a ω * b ω ∂μ) * x
      + ∫ ω, b ω ^ 2 ∂μ := by
    intro x
    have e : ∫ ω, (x * a ω + b ω) ^ 2 ∂μ = (∫ ω, a ω ^ 2 ∂μ) * (x * x)
        + (∫ ω, a ω * b ω ∂μ) * (2 * x) + ∫ ω, b ω ^ 2 ∂μ := by
      have i₂ : Integrable (fun ω => a ω ^ 2 * (x * x) + a ω * b ω * (2 * x)) μ :=
        (ia.mul_const _).add (iab.mul_const _)
      rw [← integral_mul_const, ← integral_mul_const,
        ← integral_add (ia.mul_const _) (iab.mul_const _), ← integral_add i₂ ib]
      exact integral_congr_ae (.of_forall fun ω => by ring)
    have h0 : 0 ≤ ∫ ω, (x * a ω + b ω) ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
    rw [e] at h0
    linarith
  have h2 := discrim_le_zero h
  unfold discrim at h2
  nlinarith

variable {ι : Type*}

/-- A product of functions depends on the coordinates of the factors. -/
lemma dependsOn_prod {R : Type*} [CommMonoid R] {s : Finset ℕ} {b : ℕ → (ι → ℝ) → R}
    {S : ℕ → Set ι} {U : Set ι} (hb : ∀ i ∈ s, DependsOn (b i) (S i)) (hU : ∀ i ∈ s, S i ⊆ U) :
    DependsOn (fun ω => ∏ i ∈ s, b i ω) U := fun _ _ h =>
  Finset.prod_congr rfl fun i hi => hb i hi fun k hk => h k (hU i hi hk)

variable [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- Functions of pairwise disjoint sets of coordinates: the integral of the product. -/
lemma integral_prod_of_disjoint {b : ℕ → (ι → ℝ) → ℝ} {S : ℕ → Set ι}
    (hm : ∀ i, Measurable (b i)) (hd : ∀ i, DependsOn (b i) (S i)) (s : Finset ℕ)
    (hs : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → Disjoint (S i) (S k)) :
    ∫ ω, ∏ i ∈ s, b i ω ∂(Measure.pi ν) = ∏ i ∈ s, ∫ ω, b i ω ∂(Measure.pi ν) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hdis : Disjoint (S j) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hs j (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        fun h => hj (h ▸ hi)
    have hdp : DependsOn (fun ω => ∏ i ∈ s, b i ω) (⋃ i ∈ s, S i) :=
      dependsOn_prod (fun i _ => hd i) fun i hi => Set.subset_biUnion_of_mem (u := S) hi
    have hmp : Measurable fun ω => ∏ i ∈ s, b i ω := Finset.measurable_fun_prod _ fun i _ => hm i
    simp only [Finset.prod_insert hj]
    rw [(indepFun_of_dependsOn hdis (hm j) hmp (hd j) hdp).integral_fun_mul_eq_mul_integral
      (hm j).aestronglyMeasurable hmp.aestronglyMeasurable,
      ih fun i hi k hk => hs i (Finset.mem_insert_of_mem hi) k (Finset.mem_insert_of_mem hk)]

/-- Bounded factors with gap two: the mean of the product is at most the product of the norms
in `L²`. Even and odd indices are separated by the Cauchy-Schwarz inequality. -/
lemma integral_prod_le {a : ℕ → (ι → ℝ) → ℝ} {S : ℕ → Set ι} {C q : ℝ}
    (hm : ∀ i, Measurable (a i)) (h0 : ∀ i ω, 0 ≤ a i ω) (hC : ∀ i ω, a i ω ≤ C)
    (hd : ∀ i, DependsOn (a i) (S i)) (hS : ∀ i k, i + 2 ≤ k → Disjoint (S i) (S k))
    (hq : 0 ≤ q) (h2 : ∀ i, ∫ ω, a i ω ^ 2 ∂(Measure.pi ν) ≤ q ^ 2) (n : ℕ) :
    ∫ ω, ∏ i ∈ Finset.range n, a i ω ∂(Measure.pi ν) ≤ q ^ n := by
  have part : ∀ s : Finset ℕ, (∀ i ∈ s, ∀ k ∈ s, i ≠ k → i + 2 ≤ k ∨ k + 2 ≤ i) →
      ∫ ω, (∏ i ∈ s, a i ω) ^ 2 ∂(Measure.pi ν) ≤ ∏ _i ∈ s, q ^ 2 := by
    intro s hs
    simp only [← Finset.prod_pow]
    rw [integral_prod_of_disjoint (b := fun i ω => a i ω ^ 2) (fun i => (hm i).pow_const 2)
      (fun i x y h => by simp only [hd i h]) s fun i hi k hk hik =>
        (hs i hi k hk hik).elim (hS i k) fun h => (hS k i h).symm]
    exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun ω => sq_nonneg _) fun i _ => h2 i
  have bd : ∀ (s : Finset ℕ) (ω : ι → ℝ), |∏ i ∈ s, a i ω| ≤ ∏ _i ∈ s, C := by
    intro s ω
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => h0 i ω)]
    exact Finset.prod_le_prod₀ (fun i _ => h0 i ω) fun i _ => hC i ω
  have mp : ∀ s : Finset ℕ, Measurable fun ω => ∏ i ∈ s, a i ω := fun s =>
    Finset.measurable_fun_prod _ fun i _ => hm i
  have key := sq_integral_mul_le (μ := Measure.pi ν) (mp ((Finset.range n).filter Even))
    (mp ((Finset.range n).filter fun i => ¬ Even i)) (bd _) (bd _)
  simp only [Finset.prod_filter_mul_prod_filter_not] at key
  have h₁ := part ((Finset.range n).filter Even) fun i hi k hk hik => by
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨v, hv⟩ := (Finset.mem_filter.1 hk).2
    omega
  have h₂ := part ((Finset.range n).filter fun i => ¬ Even i) fun i hi k hk hik => by
    obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hi).2
    obtain ⟨v, hv⟩ := Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hk).2
    omega
  have h₃ := key.trans (mul_le_mul h₁ h₂ (integral_nonneg fun ω => sq_nonneg _)
    (Finset.prod_nonneg fun _ _ => sq_nonneg _))
  rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_const, Finset.card_range, ← pow_mul,
    mul_comm 2 n, pow_mul] at h₃
  exact le_of_sq_le_sq h₃ (pow_nonneg hq n)

/-! ### Phases -/

/-- The function `e(s) = exp(2πis)`. -/
def turn (s : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * s : ℝ) : ℂ))

lemma norm_turn (s : ℝ) : ‖turn s‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma turn_add (s u : ℝ) : turn (s + u) = turn s * turn u := by
  rw [turn, turn, turn, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma turn_zero : turn 0 = 1 := by simp [turn]

lemma turn_neg (s : ℝ) : turn (-s) = (starRingEnd ℂ) (turn s) := by
  rw [turn, turn, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

lemma measurable_turn : Measurable turn := by
  unfold turn
  fun_prop

lemma norm_turn_sub_one_le_two (s : ℝ) : ‖turn s - 1‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_turn, norm_one]
  norm_num

lemma norm_turn_sub_one_le (s : ℝ) : ‖turn s - 1‖ ≤ 2 * Real.pi * |s| := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- The product of the first `m` factors. -/
def lower (Y H : ℕ → (ι → ℝ) → ℝ) (m : ℕ) (ω : ι → ℝ) : ℂ :=
  ∏ j ∈ Finset.range m, turn (Y j ω + H j ω)

/-- The product `F_j ⋯ F_{j+n-1}` with `F_i = e(Y_i) - 1`. -/
def block (Y : ℕ → (ι → ℝ) → ℝ) (j n : ℕ) (ω : ι → ℝ) : ℂ :=
  ∏ i ∈ Finset.range n, (turn (Y (j + i) ω) - 1)

/-- The rare part `G_j = e(Y_j) (e(H_j) - 1)`. -/
def rare (Y H : ℕ → (ι → ℝ) → ℝ) (j : ℕ) (ω : ι → ℝ) : ℂ :=
  turn (Y j ω) * (turn (H j ω) - 1)

omit [Fintype ι] in
lemma lower_succ (Y H : ℕ → (ι → ℝ) → ℝ) (m : ℕ) (ω : ι → ℝ) :
    lower Y H (m + 1) ω = lower Y H m ω * (1 + (turn (Y m ω) - 1) + rare Y H m ω) := by
  rw [lower, Finset.prod_range_succ, ← lower, turn_add, rare]
  ring

omit [Fintype ι] in
lemma block_succ (Y : ℕ → (ι → ℝ) → ℝ) (j n : ℕ) (ω : ι → ℝ) :
    block Y j (n + 1) ω = (turn (Y j ω) - 1) * block Y (j + 1) n ω := by
  rw [block, Finset.prod_range_succ', mul_comm, block]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]

omit [Fintype ι] in
lemma norm_lower (Y H : ℕ → (ι → ℝ) → ℝ) (m : ℕ) (ω : ι → ℝ) : ‖lower Y H m ω‖ = 1 := by
  rw [lower, norm_prod]
  exact Finset.prod_eq_one fun j _ => norm_turn _

omit [Fintype ι] in
lemma norm_block_le (Y : ℕ → (ι → ℝ) → ℝ) (j n : ℕ) (ω : ι → ℝ) : ‖block Y j n ω‖ ≤ 2 ^ n := by
  rw [block, norm_prod]
  calc ∏ i ∈ Finset.range n, ‖turn (Y (j + i) ω) - 1‖ ≤ ∏ _i ∈ Finset.range n, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => norm_turn_sub_one_le_two _
    _ = 2 ^ n := by simp

omit [Fintype ι] in
lemma norm_rare_le (Y H : ℕ → (ι → ℝ) → ℝ) (j : ℕ) (ω : ι → ℝ) : ‖rare Y H j ω‖ ≤ 2 := by
  rw [rare, norm_mul, norm_turn, one_mul]
  exact norm_turn_sub_one_le_two _

/-! ### The assumptions -/

/-- The assumptions of the product estimate. -/
structure Data (ν : ι → Measure ℝ) (Y H : ℕ → (ι → ℝ) → ℝ) (S T : ℕ → Set ι) (δ : ℝ) : Prop where
  symm : ∀ i, (ν i).map (fun s => -s) = ν i
  measY : ∀ j, Measurable (Y j)
  measH : ∀ j, Measurable (H j)
  oddY : ∀ j ω, Y j (-ω) = -Y j ω
  oddH : ∀ j ω, H j (-ω) = -H j ω
  depY : ∀ j, DependsOn (Y j) (S j)
  depH : ∀ j, DependsOn (H j) (T j)
  gap : ∀ i j, i + 2 ≤ j → Disjoint (S j) (S i ∪ T i)
  intY : ∀ j, Integrable (fun ω => Y j ω ^ 2) (Measure.pi ν)
  varY : ∀ j, ∫ ω, Y j ω ^ 2 ∂(Measure.pi ν) ≤ δ ^ 2
  rareH : ∀ j, (Measure.pi ν).real {ω | H j ω ≠ 0} ≤ δ ^ 2 * (1 / 16) ^ j

namespace Data

variable {Y H : ℕ → (ι → ℝ) → ℝ} {S T : ℕ → Set ι} {δ : ℝ}

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma measurable_lower (D : Data ν Y H S T δ) (m : ℕ) : Measurable (lower Y H m) :=
  Finset.measurable_fun_prod _ fun j _ => measurable_turn.comp ((D.measY j).add (D.measH j))

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma measurable_factor (D : Data ν Y H S T δ) (j : ℕ) :
    Measurable fun ω => turn (Y j ω) - 1 :=
  (measurable_turn.comp (D.measY j)).sub_const 1

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma measurable_block (D : Data ν Y H S T δ) (j n : ℕ) : Measurable (block Y j n) :=
  Finset.measurable_fun_prod _ fun i _ => D.measurable_factor (j + i)

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma measurable_rare (D : Data ν Y H S T δ) (j : ℕ) : Measurable (rare Y H j) :=
  (measurable_turn.comp (D.measY j)).mul ((measurable_turn.comp (D.measH j)).sub_const 1)

/-- Reversal of all signs shows that the mean of a product of phases is real. -/
lemma integral_lower (D : Data ν Y H S T δ) (m : ℕ) :
    ∫ ω, lower Y H m ω ∂(Measure.pi ν) = ((∫ ω, lower Y H m ω ∂(Measure.pi ν)).re : ℂ) := by
  have h := (measurePreserving_neg_pi D.symm).integral_comp
    (MeasurableEquiv.neg (ι → ℝ)).measurableEmbedding (lower Y H m)
  have e : ∀ ω, lower Y H m (-ω) = (starRingEnd ℂ) (lower Y H m ω) := fun ω => by
    simp only [lower, map_prod, ← turn_neg, D.oddY, D.oddH, neg_add]
  simp only [e] at h
  rw [integral_conj] at h
  exact (Complex.conj_eq_iff_re.1 h).symm

/-- The lower product is independent of a block with a gap. -/
lemma integral_lower_mul_block (D : Data ν Y H S T δ) (j n : ℕ) :
    ∫ ω, lower Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν) =
      (∫ ω, lower Y H j ω ∂(Measure.pi ν)) * ∫ ω, block Y (j + 1) n ω ∂(Measure.pi ν) := by
  have h₁ : DependsOn (lower Y H j) (⋃ i ∈ Finset.range j, (S i ∪ T i)) :=
    dependsOn_prod (S := fun i => S i ∪ T i) (fun i _ x y h => by
      simp only [D.depY i fun k hk => h k (Or.inl hk), D.depH i fun k hk => h k (Or.inr hk)])
      fun i hi => Set.subset_biUnion_of_mem (u := fun i => S i ∪ T i) hi
  have h₂ : DependsOn (block Y (j + 1) n) (⋃ i ∈ Finset.range n, S (j + 1 + i)) :=
    dependsOn_prod (S := fun i => S (j + 1 + i)) (fun i _ x y h => by
      simp only [D.depY (j + 1 + i) h])
      fun i hi => Set.subset_biUnion_of_mem (u := fun i => S (j + 1 + i)) hi
  have hdis : Disjoint (⋃ i ∈ Finset.range j, (S i ∪ T i))
      (⋃ i ∈ Finset.range n, S (j + 1 + i)) := by
    rw [Set.disjoint_iUnion₂_left]
    intro i hi
    rw [Set.disjoint_iUnion₂_right]
    intro k _
    have := Finset.mem_range.1 hi
    exact (D.gap _ _ (by omega)).symm
  exact (indepFun_of_dependsOn hdis (D.measurable_lower j) (D.measurable_block _ n) h₁
    h₂).integral_fun_mul_eq_mul_integral (D.measurable_lower j).aestronglyMeasurable
    (D.measurable_block _ n).aestronglyMeasurable

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma sq_factor (D : Data ν Y H S T δ) (j : ℕ) :
    ∫ ω, ‖turn (Y j ω) - 1‖ ^ 2 ∂(Measure.pi ν) ≤ (2 * Real.pi * δ) ^ 2 := by
  calc ∫ ω, ‖turn (Y j ω) - 1‖ ^ 2 ∂(Measure.pi ν)
      ≤ ∫ ω, (2 * Real.pi) ^ 2 * Y j ω ^ 2 ∂(Measure.pi ν) := by
        refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
          ((D.intY j).const_mul _) (.of_forall fun ω => ?_)
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_turn_sub_one_le (Y j ω)) 2
        rwa [mul_pow, sq_abs] at h
    _ = (2 * Real.pi) ^ 2 * ∫ ω, Y j ω ^ 2 ∂(Measure.pi ν) := integral_const_mul _ _
    _ ≤ (2 * Real.pi) ^ 2 * δ ^ 2 := by gcongr; exact D.varY j
    _ = (2 * Real.pi * δ) ^ 2 := by ring

lemma fourth_factor (D : Data ν Y H S T δ) (j : ℕ) :
    ∫ ω, (‖turn (Y j ω) - 1‖ ^ 2) ^ 2 ∂(Measure.pi ν) ≤ (4 * Real.pi * δ) ^ 2 := by
  have hi : Integrable (fun ω => ‖turn (Y j ω) - 1‖ ^ 2) (Measure.pi ν) :=
    .of_bound ((D.measurable_factor j).norm.pow_const 2).aestronglyMeasurable (2 ^ 2)
      (.of_forall fun ω => by
        rw [norm_pow, norm_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_turn_sub_one_le_two _) 2)
  calc ∫ ω, (‖turn (Y j ω) - 1‖ ^ 2) ^ 2 ∂(Measure.pi ν)
      ≤ ∫ ω, 4 * ‖turn (Y j ω) - 1‖ ^ 2 ∂(Measure.pi ν) := by
        refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
          (hi.const_mul _) (.of_forall fun ω => ?_)
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_turn_sub_one_le_two (Y j ω)) 2
        have h0 := sq_nonneg ‖turn (Y j ω) - 1‖
        change (‖turn (Y j ω) - 1‖ ^ 2) ^ 2 ≤ 4 * ‖turn (Y j ω) - 1‖ ^ 2
        nlinarith
    _ = 4 * ∫ ω, ‖turn (Y j ω) - 1‖ ^ 2 ∂(Measure.pi ν) := integral_const_mul _ _
    _ ≤ 4 * (2 * Real.pi * δ) ^ 2 := by gcongr; exact D.sq_factor j
    _ = (4 * Real.pi * δ) ^ 2 := by ring

lemma sq_rare (D : Data ν Y H S T δ) (j : ℕ) :
    ∫ ω, ‖rare Y H j ω‖ ^ 2 ∂(Measure.pi ν) ≤ (2 * δ * (1 / 4) ^ j) ^ 2 := by
  have hs : MeasurableSet {ω | H j ω ≠ 0} :=
    (D.measH j (measurableSet_singleton 0)).compl
  calc ∫ ω, ‖rare Y H j ω‖ ^ 2 ∂(Measure.pi ν)
      ≤ ∫ ω, {ω | H j ω ≠ 0}.indicator (fun _ => (4 : ℝ)) ω ∂(Measure.pi ν) := by
        refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
          ((integrable_const _).indicator hs) (.of_forall fun ω => ?_)
        change ‖rare Y H j ω‖ ^ 2 ≤ {ω | H j ω ≠ 0}.indicator (fun _ => (4 : ℝ)) ω
        by_cases h : H j ω = 0
        · simp [h, rare, turn_zero]
        · rw [Set.indicator_of_mem (by exact h)]
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_rare_le Y H j ω) 2
          linarith
    _ = (Measure.pi ν).real {ω | H j ω ≠ 0} * 4 := by
        rw [integral_indicator_const _ hs, smul_eq_mul]
    _ ≤ δ ^ 2 * (1 / 16) ^ j * 4 := by gcongr; exact D.rareH j
    _ = (2 * δ * (1 / 4) ^ j) ^ 2 := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, ← pow_mul, mul_pow, mul_pow, ← pow_mul,
          mul_comm 2 j]
        ring

omit [∀ i, IsProbabilityMeasure (ν i)] in
lemma disjointS (D : Data ν Y H S T δ) {i k : ℕ} (h : i + 2 ≤ k) : Disjoint (S i) (S k) :=
  ((D.gap i k h).mono_right Set.subset_union_left).symm

/-- The mean of a block. -/
lemma norm_integral_block_le (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) (j n : ℕ) :
    ‖∫ ω, block Y j n ω ∂(Measure.pi ν)‖ ≤ (2 * Real.pi * δ) ^ n := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [block, norm_prod]
  exact integral_prod_le (a := fun i ω => ‖turn (Y (j + i) ω) - 1‖) (S := fun i => S (j + i))
    (C := 2) (fun i => (D.measurable_factor _).norm) (fun _ _ => norm_nonneg _)
    (fun _ _ => norm_turn_sub_one_le_two _) (fun i x y h => by simp only [D.depY (j + i) h])
    (fun i k h => D.disjointS (by omega)) (by positivity) (fun i => D.sq_factor _) n

/-- The mean square of a block. -/
lemma sq_block (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) (j n : ℕ) :
    ∫ ω, ‖block Y j n ω‖ ^ 2 ∂(Measure.pi ν) ≤ (4 * Real.pi * δ) ^ n := by
  simp only [block, norm_prod, ← Finset.prod_pow]
  exact integral_prod_le (a := fun i ω => ‖turn (Y (j + i) ω) - 1‖ ^ 2) (S := fun i => S (j + i))
    (C := 2 ^ 2) (fun i => (D.measurable_factor _).norm.pow_const 2) (fun _ _ => sq_nonneg _)
    (fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_turn_sub_one_le_two _) 2)
    (fun i x y h => by simp only [D.depY (j + i) h])
    (fun i k h => D.disjointS (by omega)) (by positivity) (fun i => D.fourth_factor _) n

/-- A term that is stopped by a rare part. -/
lemma norm_integral_rare_le (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r)
    (h : 4 * Real.pi * δ = r ^ 2) (j n : ℕ) :
    ‖∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
      2 * δ * (1 / 4) ^ j * r ^ n := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, norm_lower, one_mul]
  have key := sq_integral_mul_le (μ := Measure.pi ν) (D.measurable_rare j).norm
    (D.measurable_block (j + 1) n).norm (A := 2) (B := 2 ^ n)
    (fun ω => by rw [abs_norm]; exact norm_rare_le Y H j ω)
    (fun ω => by rw [abs_norm]; exact norm_block_le Y (j + 1) n ω)
  have h₂ := D.sq_block hδ (j + 1) n
  rw [h, ← pow_mul, mul_comm 2 n, pow_mul] at h₂
  have h₃ := key.trans (mul_le_mul (D.sq_rare j) h₂ (integral_nonneg fun ω => sq_nonneg _)
    (sq_nonneg _))
  rw [← mul_pow] at h₃
  exact le_of_sq_le_sq h₃ (by positivity)

/-! ### The expansion -/

/-- One step of the expansion from the top. -/
lemma integral_lower_succ (D : Data ν Y H S T δ) (j n : ℕ) :
    ∫ ω, lower Y H (j + 1) ω * block Y (j + 1) n ω ∂(Measure.pi ν) =
      (∫ ω, lower Y H j ω ∂(Measure.pi ν)) * (∫ ω, block Y (j + 1) n ω ∂(Measure.pi ν)) +
      ∫ ω, lower Y H j ω * block Y j (n + 1) ω ∂(Measure.pi ν) +
      ∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν) := by
  have i₁ : ∀ i k l : ℕ, Integrable (fun ω => lower Y H i ω * block Y k l ω) (Measure.pi ν) :=
    fun i k l => .of_bound
      ((D.measurable_lower i).mul (D.measurable_block k l)).aestronglyMeasurable (2 ^ l)
      (.of_forall fun ω => by
        rw [norm_mul, norm_lower, one_mul]; exact norm_block_le Y k l ω)
  have i₂ : Integrable (fun ω => lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω)
      (Measure.pi ν) := .of_bound (((D.measurable_lower j).mul (D.measurable_rare j)).mul
        (D.measurable_block (j + 1) n)).aestronglyMeasurable (2 * 2 ^ n)
      (.of_forall fun ω => by
        rw [norm_mul, norm_mul, norm_lower, one_mul]
        exact mul_le_mul (norm_rare_le Y H j ω) (norm_block_le Y (j + 1) n ω) (norm_nonneg _)
          (by norm_num))
  have i₃ : Integrable (fun ω => lower Y H j ω * block Y (j + 1) n ω +
      lower Y H j ω * block Y j (n + 1) ω) (Measure.pi ν) := (i₁ _ _ _).add (i₁ _ _ _)
  rw [← D.integral_lower_mul_block, ← integral_add (i₁ _ _ _) (i₁ _ _ _), ← integral_add i₃ i₂]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [lower_succ, block_succ]
  ring

/-- The block bound in terms of the parameter `r`. -/
lemma norm_integral_block_le' (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1 / 20) (h : 4 * Real.pi * δ = r ^ 2) (j n : ℕ) :
    ‖∫ ω, block Y j n ω ∂(Measure.pi ν)‖ ≤ r ^ n := by
  refine (D.norm_integral_block_le hδ j n).trans (pow_le_pow_left₀ (by positivity) ?_ n)
  nlinarith

/-- A term that is stopped by a rare part, relative to the mean `x` at level `j + n`. -/
lemma norm_integral_rare_le' (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1 / 20) (h : 4 * Real.pi * δ = r ^ 2) (j n : ℕ) {x : ℝ}
    (hx : 1 ≤ 2 ^ (j + n) * x) :
    ‖∫ ω, lower Y H j ω * rare Y H j ω * block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
      r * (2 * r) ^ n * x := by
  have hδr : 2 * δ ≤ r := by
    have h₁ : 2 * δ ≤ 4 * Real.pi * δ := by nlinarith [Real.pi_gt_three]
    nlinarith
  have hx0 : 0 ≤ x := by
    by_contra hneg
    have : 2 ^ (j + n) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  calc _ ≤ 2 * δ * (1 / 4) ^ j * r ^ n := D.norm_integral_rare_le hδ hr h j n
    _ ≤ r * (1 / 4) ^ j * r ^ n * (2 ^ (j + n) * x) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδr (by positivity))
          (by positivity)).trans (le_mul_of_one_le_right (by positivity) hx)
    _ = (1 / 2) ^ j * (r * (2 * r) ^ n * x) := by
        rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, pow_add, mul_pow]
        have : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
        linear_combination (r * (1 / 2) ^ j * r ^ n * 2 ^ n * x) * this
    _ ≤ 1 * (r * (2 * r) ^ n * x) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    _ = r * (2 * r) ^ n * x := one_mul _

/-- The terms of the expansion below a block that ends at `m`, relative to the mean `z m`. -/
lemma expansion_le (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 20)
    (h : 4 * Real.pi * δ = r ^ 2) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) {m : ℕ}
    (hpos : ∀ k ≤ m, 0 ≤ z k) (hdec : ∀ k ≤ m, z k ≤ 2 ^ (m - k) * z m)
    (hlow : 1 ≤ 2 ^ m * z m) (j : ℕ) : ∀ n, j + n = m + 1 →
    ‖∫ ω, lower Y H j ω * block Y j n ω ∂(Measure.pi ν)‖ ≤ 4 * (2 * r) ^ n * z m := by
  have hzm := hpos m le_rfl
  induction j with
  | zero =>
    intro n hn
    obtain rfl : n = m + 1 := by omega
    simp only [lower, Finset.range_zero, Finset.prod_empty, one_mul]
    calc _ ≤ r ^ (m + 1) := D.norm_integral_block_le' hδ hr hr' h 0 (m + 1)
      _ ≤ r ^ (m + 1) * (2 ^ m * z m) := le_mul_of_one_le_right (by positivity) hlow
      _ ≤ r ^ (m + 1) * (2 ^ m * z m) * 8 := le_mul_of_one_le_right (by positivity) (by norm_num)
      _ = 4 * (2 * r) ^ (m + 1) * z m := by ring
  | succ j ih =>
    intro n hn
    obtain rfl : m = j + n := by omega
    have h₂ := ih (n + 1) (by omega)
    have h₃ := D.norm_integral_rare_le' hδ hr hr' h j n hlow
    have h₁ : ‖(z j : ℂ) * ∫ ω, block Y (j + 1) n ω ∂(Measure.pi ν)‖ ≤
        (2 * r) ^ n * z (j + n) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hpos j (by omega))]
      calc _ ≤ 2 ^ (j + n - j) * z (j + n) * r ^ n :=
            mul_le_mul (hdec j (by omega)) (D.norm_integral_block_le' hδ hr hr' h (j + 1) n)
              (norm_nonneg _) (by positivity)
        _ = (2 * r) ^ n * z (j + n) := by rw [Nat.add_sub_cancel_left, mul_pow]; ring
    rw [D.integral_lower_succ, hz]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add h₁ h₂) h₃).trans ?_)
    have h₄ : 0 ≤ (2 * r) ^ n * z (j + n) := by positivity
    rw [pow_succ]
    nlinarith

/-- One more factor changes the mean by a small multiple of itself. -/
lemma step_le (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 20)
    (h : 4 * Real.pi * δ = r ^ 2) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) {m : ℕ}
    (hpos : ∀ k ≤ m, 0 ≤ z k) (hdec : ∀ k ≤ m, z k ≤ 2 ^ (m - k) * z m)
    (hlow : 1 ≤ 2 ^ m * z m) : (1 - 9 * r) * z m ≤ z (m + 1) := by
  have h₂ := D.expansion_le hδ hr hr' h hz hpos hdec hlow m 1 rfl
  have h₃ := D.norm_integral_rare_le' hδ hr hr' h m 0 hlow
  have e := D.integral_lower_succ m 0
  have b0 : ∀ ω, block Y (m + 1) 0 ω = 1 := fun ω => by simp [block]
  simp only [b0, mul_one, zero_add, integral_const, probReal_univ, one_smul, hz] at e h₃
  have e' : ((z (m + 1) - z m : ℝ) : ℂ) =
      ∫ ω, lower Y H m ω * block Y m 1 ω ∂(Measure.pi ν) +
      ∫ ω, lower Y H m ω * rare Y H m ω ∂(Measure.pi ν) := by
    push_cast
    rw [e]
    ring
  have h₄ : |z (m + 1) - z m| ≤ 4 * (2 * r) ^ 1 * z m + r * (2 * r) ^ 0 * z m := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e']
    exact (norm_add_le _ _).trans (add_le_add h₂ h₃)
  have h₅ := (abs_le.1 h₄).1
  rw [pow_one, pow_zero] at h₅
  linarith

/-- The induction over the number of factors. -/
lemma pow_le_mean (D : Data ν Y H S T δ) (hδ : 0 ≤ δ) {r t : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 20)
    (h : 4 * Real.pi * δ = r ^ 2) (ht : 1 / 2 ≤ t) (htr : t ≤ 1 - 9 * r) {z : ℕ → ℝ}
    (hz : ∀ k, ∫ ω, lower Y H k ω ∂(Measure.pi ν) = (z k : ℂ)) (m : ℕ) :
    t ^ m ≤ z m ∧ ∀ k ≤ m, 0 ≤ z k ∧ z k ≤ 2 ^ (m - k) * z m := by
  have h0 : z 0 = 1 := by
    have := hz 0
    simp only [lower, Finset.range_zero, Finset.prod_empty, integral_const, probReal_univ,
      one_smul] at this
    exact_mod_cast this.symm
  induction m with
  | zero =>
    refine ⟨by rw [h0, pow_zero], fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [h0]
  | succ m ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have hlow : 1 ≤ 2 ^ m * z m := by simpa [h0] using (h₂ 0 (Nat.zero_le _)).2
    have hzm := (h₂ m le_rfl).1
    have h₃ := (mul_le_mul_of_nonneg_right htr hzm).trans
      (D.step_le hδ hr hr' h hz (fun k hk => (h₂ k hk).1) (fun k hk => (h₂ k hk).2) hlow)
    have h₄ : z m ≤ 2 * z (m + 1) := by nlinarith
    refine ⟨?_, fun k hk => ?_⟩
    · rw [pow_succ, mul_comm]
      exact (mul_le_mul_of_nonneg_left h₁ (by linarith)).trans h₃
    · rcases Nat.lt_or_ge m k with hk' | hk'
      · obtain rfl : k = m + 1 := by omega
        rw [Nat.sub_self, pow_zero, one_mul]
        exact ⟨by linarith, le_rfl⟩
      · refine ⟨(h₂ k hk').1, (h₂ k hk').2.trans ?_⟩
        rw [Nat.succ_sub hk', pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h₄ (by positivity)

end Data

omit [Fintype ι] in
/-- The product of the phases is the phase of the sum. -/
lemma exp_sum_eq_lower (Y H : ℕ → (ι → ℝ) → ℝ) (m : ℕ) (ω : ι → ℝ) :
    Complex.exp (2 * Real.pi * Complex.I *
      ((∑ j ∈ Finset.range m, (Y j ω + H j ω) : ℝ) : ℂ)) = lower Y H m ω := by
  simp only [lower, turn]
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  congr 1
  push_cast
  rw [← Finset.mul_sum]
  ring

end Shells

/-- For every `t < 1` there is a `δ > 0` such that the following holds. Let `Y_j`, `H_j` be odd
functions of independent symmetric inputs. Let the inputs of `Y_j` be disjoint from those of `Y_i`
and `H_i` for `i + 2 ≤ j`. If `E Y_j² ≤ δ²` and `P(H_j ≠ 0) ≤ δ² 16^(-j)`, then the expectation of
`e(∑_{j<M} (Y_j + H_j))` is a real number, at least `t^M`. -/
theorem shell_product {t : ℝ} (ht0 : 3 / 4 < t) (ht1 : t < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ι : Type) [Fintype ι] (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)],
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
          ((∑ j ∈ Finset.range M, (Y j ω + H j ω) : ℝ) : ℂ)) ∂(Measure.pi ν) = z := by
  have hr : 0 < (1 - t) / 20 := by linarith
  refine ⟨((1 - t) / 20) ^ 2 / (4 * Real.pi), by positivity, ?_⟩
  intro ι _ ν _ symm Y H S T measY measH oddY oddH depY depH gap intY varY rareH M
  have D : Shells.Data ν Y H S T (((1 - t) / 20) ^ 2 / (4 * Real.pi)) :=
    ⟨symm, measY, measH, oddY, oddH, depY, depH, gap, intY, varY, rareH⟩
  refine ⟨(∫ ω, Shells.lower Y H M ω ∂(Measure.pi ν)).re, ?_, ?_⟩
  · exact (D.pow_le_mean (by positivity) hr.le (by linarith)
      (mul_div_cancel₀ _ (by positivity)) (by linarith) (by linarith)
      (z := fun k => (∫ ω, Shells.lower Y H k ω ∂(Measure.pi ν)).re) D.integral_lower M).1
  · simp only [Shells.exp_sum_eq_lower]
    exact D.integral_lower M

end BoseGas2D.Planar
