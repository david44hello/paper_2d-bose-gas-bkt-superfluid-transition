-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceExcl

/-!
# Integrals over some of the points

Products of functions of different points, and the change of one factor of a density with an exclusion.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Choice

variable {ι : Type} [DecidableEq ι]

/-- The integral over the points with the names in `S`. -/
def marg (S : Finset ι) (f : (ι → Plane) → ℝ≥0∞) : (ι → Plane) → ℝ≥0∞ :=
  lmarginal (fun _ : ι => (volume : Measure Plane)) S f

theorem marg_eq (S : Finset ι) (f : (ι → Plane) → ℝ≥0∞) (y : ι → Plane) :
    marg S f y = ∫⁻ w : ∀ _ : S, Plane, f (Function.updateFinset y S w)
      ∂Measure.pi fun _ : S => (volume : Measure Plane) := rfl

theorem measurable_marg (S : Finset ι) {f : (ι → Plane) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (marg S f) := hf.lmarginal _

theorem marg_empty (f : (ι → Plane) → ℝ≥0∞) : marg ∅ f = f :=
  lmarginal_empty (μ := fun _ : ι => (volume : Measure Plane)) f

theorem marg_union {S T : Finset ι} (hST : Disjoint S T) {f : (ι → Plane) → ℝ≥0∞}
    (hf : Measurable f) : marg (S ∪ T) f = marg S (marg T f) :=
  lmarginal_union (fun _ : ι => (volume : Measure Plane)) f hf hST

theorem marg_insert {S : Finset ι} {i : ι} (hi : i ∉ S) {f : (ι → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    marg (insert i S) f = marg S fun y => ∫⁻ a, f (Function.update y i a) :=
  lmarginal_insert' (μ := fun _ : ι => (volume : Measure Plane)) f hf hi

theorem marg_univ [Fintype ι] (f : (ι → Plane) → ℝ≥0∞) (y : ι → Plane) :
    marg Finset.univ f y = ∫⁻ y, f y :=
  (lintegral_eq_lmarginal_univ y).symm

theorem lintegral_eq_marg [Fintype ι] {f : (ι → Plane) → ℝ≥0∞} (hf : Measurable f) (i : ι) :
    ∫⁻ y, f y = marg (Finset.univ.erase i) (fun y => ∫⁻ a, f (Function.update y i a)) 0 := by
  rw [← marg_insert (Finset.notMem_erase i _) hf, Finset.insert_erase (Finset.mem_univ i), marg_univ]

omit [DecidableEq ι] in
theorem updateFinset_of_notMem [DecidableEq ι] {S : Finset ι} (y : ι → Plane) (w : ∀ _ : S, Plane)
    {i : ι} (hi : i ∉ S) : Function.updateFinset y S w i = y i := by
  simp [Function.updateFinset_def, hi]

theorem marg_mono_at {S : Finset ι} {f g : (ι → Plane) → ℝ≥0∞} {y : ι → Plane}
    (h : ∀ y', (∀ i ∉ S, y' i = y i) → f y' ≤ g y') : marg S f y ≤ marg S g y :=
  lintegral_mono fun w => h _ fun _ hi => updateFinset_of_notMem y w hi

theorem marg_congr_at {S : Finset ι} {f g : (ι → Plane) → ℝ≥0∞} {y : ι → Plane}
    (h : ∀ y', (∀ i ∉ S, y' i = y i) → f y' = g y') : marg S f y = marg S g y :=
  le_antisymm (marg_mono_at fun y' hy' => (h y' hy').le) (marg_mono_at fun y' hy' => (h y' hy').ge)

theorem marg_sum {A : Type*} (B : Finset A) (S : Finset ι) {f : A → (ι → Plane) → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) (y : ι → Plane) :
    marg S (fun y => ∑ a ∈ B, f a y) y = ∑ a ∈ B, marg S (f a) y :=
  lintegral_finsetSum _ fun a _ => (hf a).comp measurable_updateFinset

theorem marg_const_mul (S : Finset ι) (c : ℝ≥0∞) {f : (ι → Plane) → ℝ≥0∞} (hf : Measurable f)
    (y : ι → Plane) : marg S (fun y => c * f y) y = c * marg S f y :=
  lintegral_const_mul _ (hf.comp measurable_updateFinset)

theorem marg_mul {S : Finset ι} {T : Set ι} (hST : ∀ i ∈ S, i ∉ T) {f g : (ι → Plane) → ℝ≥0∞}
    (hf : DependsOn f T) (hg : Measurable g) (y : ι → Plane) :
    marg S (fun y => f y * g y) y = f y * marg S g y := by
  rw [← marg_const_mul S (f y) hg y]
  refine marg_congr_at fun y' hy' => ?_
  rw [hf fun i hi => hy' i fun h => hST i h hi]

theorem dependsOn_marg {f : (ι → Plane) → ℝ≥0∞} {T : Set ι} (hf : DependsOn f T) (S : Finset ι) :
    DependsOn (marg S f) T := fun x y h => by
  rw [marg_eq, marg_eq]
  refine lintegral_congr fun w => hf fun i hi => ?_
  simp only [Function.updateFinset_def]
  split_ifs
  · rfl
  · exact h i hi

omit [DecidableEq ι] in
theorem dependsOn_prod {V : Type*} (A : Finset V) {G : V → (ι → Plane) → ℝ≥0∞} {T : Set ι}
    (h : ∀ v ∈ A, DependsOn (G v) T) : DependsOn (fun y => ∏ v ∈ A, G v y) T := fun _ _ hxy =>
  Finset.prod_congr rfl fun v hv => h v hv hxy

/-- The integral of a product of functions of different points. -/
theorem marg_biUnion_prod {V : Type*} [DecidableEq V] (A : Finset V) (S : V → Finset ι)
    (T : V → Set ι) {G : V → (ι → Plane) → ℝ≥0∞} (hG : ∀ v, Measurable (G v))
    (hdep : ∀ v, DependsOn (G v) (T v)) (hdis : ∀ v v', v ≠ v' → ∀ i ∈ S v, i ∉ T v')
    (hS : ∀ v v', v ≠ v' → Disjoint (S v) (S v')) (y : ι → Plane) :
    marg (A.biUnion S) (fun y => ∏ v ∈ A, G v y) y = ∏ v ∈ A, marg (S v) (G v) y := by
  induction A using Finset.induction generalizing y with
  | empty => simp [marg_empty]
  | insert v A hv ih =>
    have hne : ∀ v' ∈ A, v ≠ v' := fun v' hv' h => hv (h ▸ hv')
    have hP : Measurable fun y => ∏ v ∈ A, G v y := Finset.measurable_prod _ fun v _ => hG v
    have hd : Disjoint (S v) (A.biUnion S) :=
      (Finset.disjoint_biUnion_right _ _ _).2 fun v' hv' => hS v v' (hne v' hv')
    simp only [Finset.prod_insert hv]
    have hGP : Measurable fun y => G v y * ∏ v ∈ A, G v y := (hG v).mul hP
    rw [Finset.biUnion_insert, marg_union hd hGP]
    have h1 : marg (A.biUnion S) (fun y => G v y * ∏ v ∈ A, G v y) =
        fun y => (∏ v' ∈ A, marg (S v') (G v') y) * G v y := by
      funext y
      rw [marg_mul (T := T v) (fun i hi => ?_) (hdep v) hP, ih, mul_comm]
      obtain ⟨v', hv', hi⟩ := Finset.mem_biUnion.1 hi
      exact hdis v' v (hne v' hv').symm i hi
    rw [h1, marg_mul (T := (S v : Set ι)ᶜ) (fun i hi h => h hi) ?_ (hG v), mul_comm]
    exact dependsOn_prod A fun v' hv' => fun x x' h => dependsOn_marg (hdep v') (S v')
      fun i hi => h i fun hi' => hdis v v' (hne v' hv') i hi' hi

/-! ### One point at a time -/

/-- The indicator that `a` is far from the points of `y` with a name in `A`. -/
def away (L r₀ : ℝ) (A : Finset ι) (y : ι → Plane) (a : Plane) : ℝ≥0∞ :=
  ∏ i ∈ A, (Ioi r₀).indicator 1 (torusNorm L (a - y i))

omit [DecidableEq ι] in
theorem measurable_away (L r₀ : ℝ) (A : Finset ι) (y : ι → Plane) : Measurable (away L r₀ A y) := by
  unfold away
  refine Finset.measurable_prod _ fun i _ => ?_
  have h1 : Measurable fun a : Plane => torusNorm L (a - y i) :=
    (measurable_torusNorm L).comp (measurable_id.sub_const _)
  exact (measurable_one.indicator measurableSet_Ioi).comp h1

omit [DecidableEq ι] in
theorem away_eq_one {L r₀ : ℝ} {A : Finset ι} {y : ι → Plane} {a : Plane}
    (h : ∀ i ∈ A, r₀ < torusNorm L (a - y i)) : away L r₀ A y a = 1 :=
  Finset.prod_eq_one fun i hi => indicator_of_mem (h i hi) _

omit [DecidableEq ι] in
theorem away_eq_zero {L r₀ : ℝ} {A : Finset ι} {y : ι → Plane} {a : Plane} {i : ι} (hi : i ∈ A)
    (h : torusNorm L (a - y i) ≤ r₀) : away L r₀ A y a = 0 :=
  Finset.prod_eq_zero hi (indicator_of_notMem (by simpa using h) _)

omit [DecidableEq ι] in
theorem away_le_one (L r₀ : ℝ) (A : Finset ι) (y : ι → Plane) (a : Plane) : away L r₀ A y a ≤ 1 :=
  Finset.prod_le_one' fun _ _ => indicator_le_self' (fun _ _ => zero_le) _

variable [Fintype ι]

/-- The exclusion of the point `i`, taken apart. -/
theorem apart_insert (L r₀ : ℝ) (R : ι → ι → Prop) (i : ι) (A : Finset ι) (hi : i ∉ A)
    (y : ι → Plane) (a : Plane) (hR : ∀ i' i'', R i' i'' → i' ≠ i ∧ i'' ≠ i) :
    apart L r₀ (fun i' i'' => R i' i'' ∨ (i' = i ∧ i'' ∈ A) ∨ (i'' = i ∧ i' ∈ A))
      (Function.update y i a) = apart L r₀ R y * away L r₀ A y a := by
  classical
  have h1 : apart L r₀ R (Function.update y i a) = apart L r₀ R y := by
    refine apart_congr (forall_congr' fun i' => forall_congr' fun i'' => imp_congr_right fun h => ?_)
    rw [Function.update_of_ne (hR _ _ h).1, Function.update_of_ne (hR _ _ h).2]
  have h2 : apart L r₀ (fun i' i'' => (i' = i ∧ i'' ∈ A) ∨ (i'' = i ∧ i' ∈ A))
      (Function.update y i a) = away L r₀ A y a := by
    have hne : ∀ i' ∈ A, i' ≠ i := fun i' h h' => hi (h' ▸ h)
    by_cases h : ∀ i' ∈ A, r₀ < torusNorm L (a - y i')
    · rw [away_eq_one h, apart, if_pos]
      rintro i' i'' (⟨rfl, h''⟩ | ⟨rfl, h'⟩)
      · rw [Function.update_self, Function.update_of_ne (hne _ h'')]; exact h _ h''
      · rw [Function.update_self, Function.update_of_ne (hne _ h'), torusNorm_sub_comm]; exact h _ h'
    · push Not at h
      obtain ⟨i', h', hle⟩ := h
      rw [away_eq_zero h' hle, apart, if_neg]
      intro H
      have := H i i' (.inl ⟨rfl, h'⟩)
      rw [Function.update_self, Function.update_of_ne (hne _ h')] at this
      exact absurd this (not_lt.2 hle)
  rw [← apart_mul, h1, h2]

/-- The integral over one point of a density with an exclusion. -/
theorem lintegral_update_exclusionDensity (L r₀ : ℝ) {h : ι → Plane → ℝ≥0∞} (hh : ∀ i, Measurable (h i))
    (i : ι) (y : ι → Plane) :
    ∫⁻ a, exclusionDensity L r₀ h (Function.update y i a) =
      (apart L r₀ (fun i' i'' => i' ≠ i'' ∧ i' ≠ i ∧ i'' ≠ i) y *
        ∏ i' ∈ Finset.univ.erase i, h i' (y i')) *
        ∫⁻ a, away L r₀ (Finset.univ.erase i) y a * h i a := by
  have h0 : Measurable fun a => away L r₀ (Finset.univ.erase i) y a * h i a :=
    (measurable_away L r₀ _ y).mul (hh i)
  rw [← lintegral_const_mul _ h0]
  refine lintegral_congr fun a => ?_
  have h1 : apart L r₀ (fun i' i'' => i' ≠ i'') (Function.update y i a) =
      apart L r₀ (fun i' i'' => i' ≠ i'' ∧ i' ≠ i ∧ i'' ≠ i) y *
        away L r₀ (Finset.univ.erase i) y a := by
    rw [← apart_insert L r₀ _ i _ (Finset.notMem_erase i _) y a fun _ _ h => h.2]
    refine apart_congr (forall_congr' fun i' => forall_congr' fun i'' => ?_)
    refine imp_congr_left ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      by_cases h' : i' = i
      · exact .inr (.inl ⟨h', fun h'' => h (h'.trans h''.symm)⟩)
      · by_cases h'' : i'' = i
        · exact .inr (.inr ⟨h'', h'⟩)
        · exact .inl ⟨h, h', h''⟩
    · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      exacts [h.1, fun h' => h h'.symm, h]
  rw [exclusionDensity_eq, h1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have h2 : ∏ i' ∈ Finset.univ.erase i, h i' (Function.update y i a i') =
      ∏ i' ∈ Finset.univ.erase i, h i' (y i') :=
    Finset.prod_congr rfl fun i' hi' => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  rw [h2]
  ring

/-- Change of the factors of the points in `A`, one at a time. -/
theorem lintegral_exclusionDensity_le {L r₀ : ℝ} {g f f' : ι → Plane → ℝ≥0∞} {q : ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) (hf' : ∀ i, Measurable (f' i))
    (hg : ∀ i x, f i x ≠ 0 → g i x ≠ 0) (hg' : ∀ i x, f' i x ≠ 0 → g i x ≠ 0) (A : Finset ι)
    (hq : ∀ i ∈ A, ∀ y : ι → Plane, (∀ i', i' ≠ i → g i' (y i') ≠ 0) →
      ∫⁻ a, away L r₀ (Finset.univ.erase i) y a * f' i a ≤
        q * ∫⁻ a, away L r₀ (Finset.univ.erase i) y a * f i a) :
    ∫⁻ y, exclusionDensity L r₀ (fun i => if i ∈ A then f' i else f i) y ≤
      q ^ A.card * ∫⁻ y, exclusionDensity L r₀ f y := by
  induction A using Finset.induction with
  | empty => simp
  | insert i A hi ih =>
    have hm : ∀ (B : Finset ι) (i : ι), Measurable (if i ∈ B then f' i else f i) := fun B i => by
      split_ifs
      exacts [hf' i, hf i]
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right (ih fun i' hi' => hq i' (Finset.mem_insert_of_mem hi')) q)
    have h1 := measurable_exclusionDensity L r₀ (hm (insert i A))
    have h2 := measurable_exclusionDensity L r₀ (hm A)
    have h3 : Measurable fun y : ι → Plane => ∫⁻ a, exclusionDensity L r₀
        (fun i => if i ∈ A then f' i else f i) (Function.update y i a) :=
      Measurable.lintegral_prod_right' (f := fun p : (ι → Plane) × Plane => exclusionDensity L r₀
        (fun i => if i ∈ A then f' i else f i) (Function.update p.1 i p.2)) (h2.comp (by fun_prop))
    rw [lintegral_eq_marg h1 i, lintegral_eq_marg h2 i, ← marg_const_mul _ _ h3]
    refine marg_mono_at fun y _ => ?_
    rw [lintegral_update_exclusionDensity L r₀ (hm _), lintegral_update_exclusionDensity L r₀ (hm _)]
    have h4 : ∏ i' ∈ Finset.univ.erase i, (if i' ∈ insert i A then f' i' else f i') (y i') =
        ∏ i' ∈ Finset.univ.erase i, (if i' ∈ A then f' i' else f i') (y i') :=
      Finset.prod_congr rfl fun i' hi' => by
        simp only [Finset.mem_insert, Finset.ne_of_mem_erase hi', false_or]
    rw [h4]
    by_cases hz : ∀ i', i' ≠ i → g i' (y i') ≠ 0
    · have := hq i (Finset.mem_insert_self i A) y hz
      simp only [Finset.mem_insert_self, hi, if_true, if_false]
      calc _ ≤ _ := mul_le_mul_right this _
        _ = _ := by ring
    · push Not at hz
      obtain ⟨i', hne, h0⟩ := hz
      have h5 : ∏ i' ∈ Finset.univ.erase i, (if i' ∈ A then f' i' else f i') (y i') = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i'⟩) ?_
        by_contra h6
        split_ifs at h6
        exacts [hg' _ _ h6 h0, hg _ _ h6 h0]
      simp [h5]

end BoseGas2D.Gas.Choice
