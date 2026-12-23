-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopGas
public import BoseGas2D.Gas.LoopGasSplit
public import BoseGas2D.Gas.CycleSum
public import BoseGas2D.Gas.LegsBasic

/-!
# A gas of loops with additional isolated points

The space of the paths gets an additional point `s₀` that is linked with itself only and does not
interact. The partition functions satisfy a simple recursion in the number of particles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

variable {S : Type*}

open Classical in
/-- The number of particles at the point `s₀`. -/
def countAt (s₀ : S) {n : ℕ} (w : Fin n → S) : ℝ≥0∞ := ∑ i, if w i = s₀ then 1 else 0

theorem countAt_ne_top (s₀ : S) {n : ℕ} (w : Fin n → S) : countAt s₀ w ≠ ∞ := by
  unfold countAt
  refine ENNReal.sum_ne_top.2 fun i _ => ?_
  split_ifs <;> simp

theorem countAt_cons (s₀ : S) {n : ℕ} (w : Fin n → S) :
    countAt s₀ (Fin.cons s₀ w : Fin (n + 1) → S) = 1 + countAt s₀ w := by
  unfold countAt
  rw [Fin.sum_univ_succ, ite_eq_left (Fin.cons_zero _ _)]
  rfl

theorem countAt_comp (s₀ : S) {n : ℕ} (e : Equiv.Perm (Fin n)) (w : Fin n → S) :
    countAt s₀ (w ∘ e) = countAt s₀ w := by
  classical
  exact Equiv.sum_comp e fun i => if w i = s₀ then (1 : ℝ≥0∞) else 0

/-- The sum over all permutations, when one particle is at the isolated point. -/
theorem sum_links_cons {M : S → S → ℝ≥0∞} {s₀ : S} (hl : ∀ x ≠ s₀, M s₀ x = 0) {n : ℕ}
    (w : Fin n → S) : ∑ π : Equiv.Perm (Fin (n + 1)), links M π (Fin.cons s₀ w : Fin (n + 1) → S) =
      M s₀ s₀ * (1 + countAt s₀ w) * ∑ π : Equiv.Perm (Fin n), links M π w := by
  classical
  set o : Option (Fin n) → S := fun x => x.elim s₀ w with ho
  have hcomp : (Fin.cons s₀ w : Fin (n + 1) → S) ∘ (finSuccEquiv n).symm = o := by
    funext x
    cases x <;> simp [ho]
  rw [← Equiv.sum_comp ((finSuccEquiv n).symm.permCongr)]
  simp_rw [links_permCongr, hcomp]
  rw [sum_perm_option]
  have h1 : ∀ π : Equiv.Perm (Fin n), links M (Equiv.optionCongr π) o = M s₀ s₀ * links M π w := by
    intro π
    simp [links, Fintype.prod_option, ho]
  have h2 : ∀ (a : Fin n) (π : Equiv.Perm (Fin n)), links M (insertBefore a π) o =
      (if w a = s₀ then 1 else 0) * (M s₀ s₀ * links M π w) := by
    intro a π
    unfold links
    rw [Fintype.prod_option, insertBefore_none]
    split_ifs with ha
    · rw [one_mul]
      congr 1
      · simp [ho, ha]
      · refine Finset.prod_congr rfl fun x _ => ?_
        by_cases hx : π x = a
        · rw [insertBefore_some_of_eq hx, hx]; simp [ho, ha]
        · rw [insertBefore_some_of_ne hx]; rfl
    · have h3 : M (o none) (o (some a)) = 0 := hl _ ha
      rw [h3, zero_mul, zero_mul]
  simp_rw [h1, h2, ← Finset.mul_sum]
  rw [← Finset.sum_mul, countAt]
  ring

variable [MeasurableSpace S]

/-- The weight of the paths of all particles. -/
def gasWeight (M : S → S → ℝ≥0∞) (E : S → S → ℝ) {n : ℕ} (w : Fin n → S) : ℝ≥0∞ :=
  (∑ π : Equiv.Perm (Fin n), links M π w) * ENNReal.ofReal (Real.exp (-pairSum E w))

theorem part_eq_gasWeight (ν : Measure S) (M : S → S → ℝ≥0∞) (E : S → S → ℝ) (n : ℕ) :
    part ν M E n = (n ! : ℝ≥0∞)⁻¹ * ∫⁻ w : Fin n → S, gasWeight M E w ∂Measure.pi fun _ => ν := rfl

theorem gasWeight_comp (M : S → S → ℝ≥0∞) (E : S → S → ℝ) {n : ℕ} (e : Equiv.Perm (Fin n))
    (w : Fin n → S) : gasWeight M E (w ∘ e) = gasWeight M E w := by
  unfold gasWeight
  rw [pairSum_comp]
  congr 1
  simp_rw [← links_permCongr M e]
  exact Equiv.sum_comp e.permCongr fun π => links M π w

theorem measurable_gasWeight {M : S → S → ℝ≥0∞} {E : S → S → ℝ}
    (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E)) (n : ℕ) :
    Measurable fun w : Fin n → S => gasWeight M E w := by
  unfold gasWeight
  exact (Finset.measurable_fun_sum _ fun π _ => measurable_links hM π).mul
    (Real.measurable_exp.comp (measurable_pairSum hE).neg).ennreal_ofReal

theorem pairSum_cons {E : S → S → ℝ} {s₀ : S} (hl : ∀ x, E s₀ x = 0) (hr : ∀ x, E x s₀ = 0) {n : ℕ}
    (w : Fin n → S) : pairSum E (Fin.cons s₀ w : Fin (n + 1) → S) = pairSum E w := by
  unfold pairSum
  congr 1
  simp [Fin.sum_univ_succ, hl, hr]

theorem gasWeight_cons {M : S → S → ℝ≥0∞} {E : S → S → ℝ} {s₀ : S} (hMl : ∀ x ≠ s₀, M s₀ x = 0)
    (hl : ∀ x, E s₀ x = 0) (hr : ∀ x, E x s₀ = 0) {n : ℕ} (w : Fin n → S) :
    gasWeight M E (Fin.cons s₀ w : Fin (n + 1) → S) =
      M s₀ s₀ * (1 + countAt s₀ w) * gasWeight M E w := by
  unfold gasWeight
  rw [sum_links_cons hMl, pairSum_cons hl hr, mul_assoc]

/-- A partition function does not see the paths that cannot be linked. -/
theorem part_restrict {ν : Measure S} [SigmaFinite ν] {M : S → S → ℝ≥0∞} (E : S → S → ℝ) {R : Set S}
    (hR : MeasurableSet R) (h : ∀ x ∉ R, ∀ y, M x y = 0) (n : ℕ) :
    part ν M E n = part (ν.restrict R) M E n := by
  rw [part_eq_gasWeight, part_eq_gasWeight, ← Measure.restrict_pi_pi]
  congr 1
  rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ => hR)]
  refine lintegral_congr fun w => ?_
  by_cases hw : w ∈ Set.univ.pi fun _ : Fin n => R
  · rw [Set.indicator_of_mem hw]
  · rw [Set.indicator_of_notMem hw]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hw
    obtain ⟨i, hi⟩ := hw
    unfold gasWeight
    rw [Finset.sum_eq_zero fun π _ => Finset.prod_eq_zero (Finset.mem_univ i) (h _ hi _), zero_mul]

theorem measurable_countAt {s₀ : S} (hs : MeasurableSet {s₀}) (n : ℕ) :
    Measurable fun w : Fin n → S => countAt s₀ w := by
  classical
  unfold countAt
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact hs.preimage (measurable_pi_apply i)

/-- **The recursion** for one additional isolated point. -/
theorem part_add_dirac {ν : Measure S} [IsFiniteMeasure ν] {M : S → S → ℝ≥0∞} {E : S → S → ℝ}
    (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E)) {s₀ : S}
    (hs : MeasurableSet {s₀}) (hν : ν {s₀} = 0) (hMl : ∀ x ≠ s₀, M s₀ x = 0)
    (hl : ∀ x, E s₀ x = 0) (hr : ∀ x, E x s₀ = 0) (n : ℕ) :
    part (ν + Measure.dirac s₀) M E (n + 1) =
      part ν M E (n + 1) + M s₀ s₀ * part (ν + Measure.dirac s₀) M E n := by
  classical
  set ν' := ν + Measure.dirac s₀ with hν'
  have hmG := fun k => measurable_gasWeight (S := S) hM hE k
  have hmN := fun k => measurable_countAt hs k
  -- the part with no particle at `s₀`
  have hres : ν'.restrict {s₀}ᶜ = ν := by
    have h2 : (Measure.dirac s₀ : Measure S).restrict {s₀}ᶜ = 0 :=
      Measure.restrict_eq_zero.2 (by rw [Measure.dirac_apply' _ hs.compl]; simp)
    rw [hν', Measure.restrict_add, h2]
    have h1 : ν.restrict {s₀}ᶜ = ν := Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; simpa using hν)
    simp [h1]
  have hset : MeasurableSet (Set.univ.pi fun _ : Fin (n + 1) => ({s₀}ᶜ : Set S)) :=
    MeasurableSet.univ_pi fun _ => hs.compl
  have h0 : ∫⁻ w in Set.univ.pi fun _ : Fin (n + 1) => ({s₀}ᶜ : Set S), gasWeight M E w
      ∂(Measure.pi fun _ => ν') = ∫⁻ w : Fin (n + 1) → S, gasWeight M E w ∂(Measure.pi fun _ => ν) := by
    rw [Measure.restrict_pi_pi, hres]
  -- the part with a particle at `s₀`
  let f : Fin (n + 1) → (Fin (n + 1) → S) → ℝ≥0∞ := fun i w =>
    (if w i = s₀ then 1 else 0) * ((countAt s₀ w)⁻¹ * gasWeight M E w)
  have hfm : ∀ i, Measurable (f i) := fun i =>
    (Measurable.ite (hs.preimage (measurable_pi_apply i)) measurable_const measurable_const).mul
      ((hmN _).inv.mul (hmG _))
  have h1 : ∫⁻ w in (Set.univ.pi fun _ : Fin (n + 1) => ({s₀}ᶜ : Set S))ᶜ, gasWeight M E w
      ∂(Measure.pi fun _ => ν') = ∑ i, ∫⁻ w, f i w ∂(Measure.pi fun _ => ν') := by
    rw [← lintegral_finsetSum _ fun i _ => hfm i, ← lintegral_indicator hset.compl]
    refine lintegral_congr fun w => ?_
    rw [← Finset.sum_mul]
    change _ = countAt s₀ w * _
    by_cases hw : w ∈ Set.univ.pi fun _ : Fin (n + 1) => ({s₀}ᶜ : Set S)
    · rw [Set.indicator_of_notMem (by simpa using hw)]
      have : countAt s₀ w = 0 := Finset.sum_eq_zero fun i _ => ite_eq_right (hw i (Set.mem_univ i))
      rw [this, zero_mul]
    · rw [Set.indicator_of_mem hw, ← mul_assoc, ENNReal.mul_inv_cancel _ (countAt_ne_top _ _), one_mul]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall, Set.mem_compl_iff,
        Set.mem_singleton_iff, not_not] at hw
      obtain ⟨i, hi⟩ := hw
      intro h2
      have h3 := (Finset.sum_eq_zero_iff.1 h2) i (Finset.mem_univ i)
      simp [hi] at h3
  have h2 : ∀ i, ∫⁻ w, f i w ∂(Measure.pi fun _ => ν') = ∫⁻ w, f 0 w ∂(Measure.pi fun _ => ν') := by
    intro i
    rw [← lintegral_comp_relabel (ι := Fin (n + 1)) (κ := Fin (n + 1)) (Equiv.swap 0 i) (f 0)]
    refine lintegral_congr fun w => ?_
    simp only [f]
    rw [countAt_comp, gasWeight_comp]
    simp
  have h3 : ∫⁻ w, f 0 w ∂(Measure.pi fun _ => ν') =
      M s₀ s₀ * ∫⁻ w : Fin n → S, gasWeight M E w ∂(Measure.pi fun _ => ν') := by
    have hfc : Measurable fun q : S × (Fin n → S) => f 0 (Fin.cons q.1 q.2) :=
      (hfm 0).comp (by
        refine measurable_pi_iff.2 fun i => ?_
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using measurable_fst
        · simp only [Fin.cons_succ]
          exact (measurable_pi_apply i).comp measurable_snd)
    have hcons : ∫⁻ w, f 0 w ∂(Measure.pi fun _ => ν') =
        ∫⁻ x, ∫⁻ w : Fin n → S, f 0 (Fin.cons x w) ∂(Measure.pi fun _ => ν') ∂ν' := by
      have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν') 0).symm
      have hm := (hfm 0).comp h.measurable
      simp only [Function.comp_def] at hm
      rw [← h.lintegral_comp (hfm 0), lintegral_prod _ hm.aemeasurable]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    have hin : Measurable fun x => ∫⁻ w : Fin n → S, f 0 (Fin.cons x w) ∂(Measure.pi fun _ => ν') :=
      hfc.lintegral_prod_right'
    rw [hcons, hν', lintegral_add_measure, ← hν', lintegral_dirac' _ hin]
    have hz : ∫⁻ x, ∫⁻ w : Fin n → S, f 0 (Fin.cons x w) ∂(Measure.pi fun _ => ν') ∂ν = 0 := by
      refine (lintegral_eq_zero_iff hin).2 ?_
      have hae : ∀ᵐ x ∂ν, x ≠ s₀ := by rw [ae_iff]; simpa using hν
      filter_upwards [hae] with x hx
      simp [f, hx]
    rw [hz, zero_add, ← lintegral_const_mul _ (hmG n)]
    refine lintegral_congr fun w => ?_
    simp only [f, Fin.cons_zero, ite_true, one_mul]
    rw [gasWeight_cons hMl hl hr, countAt_cons]
    have hne : 1 + countAt s₀ w ≠ 0 := by simp
    have hnt : 1 + countAt s₀ w ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, countAt_ne_top _ _⟩
    calc (1 + countAt s₀ w)⁻¹ * (M s₀ s₀ * (1 + countAt s₀ w) * gasWeight M E w)
        = ((1 + countAt s₀ w)⁻¹ * (1 + countAt s₀ w)) * (M s₀ s₀ * gasWeight M E w) := by ring
      _ = _ := by rw [ENNReal.inv_mul_cancel hne hnt, one_mul]
  simp_rw [part_eq_gasWeight]
  rw [← lintegral_add_compl _ hset, h0, h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3, mul_add]
  congr 1
  have hf := factorial_mul_descFactorial_cast (Nat.zero_le n)
  rw [Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero] at hf
  rw [← hf]
  ring

/-- The measure `ν` with an additional point mass at every point `P s`, `s ∈ T`. -/
def addPoints (ν : Measure S) {σ : Type*} (P : σ → S) (T : Finset σ) : Measure S :=
  ν + ∑ s ∈ T, Measure.dirac (P s)

instance {ν : Measure S} [IsFiniteMeasure ν] {σ : Type*} (P : σ → S) (T : Finset σ) :
    IsFiniteMeasure (addPoints ν P T) := by
  classical
  unfold addPoints
  have h : IsFiniteMeasure (∑ s ∈ T, Measure.dirac (P s)) := by
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; infer_instance
    | insert s T hs ih => rw [Finset.sum_insert hs]; infer_instance
  infer_instance

/-- **Bound for all isolated points.** `D` is a bound for the gas without these points, which grows at
most by the factor `ζ` when a particle is removed. -/
theorem part_addPoints_le {ν : Measure S} [IsFiniteMeasure ν] {M : S → S → ℝ≥0∞} {E : S → S → ℝ}
    (hM : Measurable (Function.uncurry M)) (hE : Measurable (Function.uncurry E)) {σ : Type*}
    {P : σ → S} (hP : Function.Injective P) (hs : ∀ s, MeasurableSet {P s}) (hν : ∀ s, ν {P s} = 0)
    (hMl : ∀ s, ∀ x ≠ P s, M (P s) x = 0) (hl : ∀ s x, E (P s) x = 0) (hr : ∀ s x, E x (P s) = 0)
    {D : ℕ → ℝ≥0∞} {ζ : ℝ≥0∞} {N : ℕ} (hD : ∀ n ≤ N, part ν M E n ≤ D n)
    (hζ : ∀ n < N, D n ≤ ζ * D (n + 1)) (hc : ∀ s, 2 * (ζ * M (P s) (P s)) ≤ 1) (T : Finset σ) :
    ∀ n ≤ N, part (addPoints ν P T) M E n ≤ (∏ s ∈ T, (1 + 2 * (ζ * M (P s) (P s)))) * D n := by
  classical
  induction T using Finset.induction_on with
  | empty => intro n hn; simpa [addPoints] using hD n hn
  | insert s T hsT ih =>
    have hadd : addPoints ν P (insert s T) = addPoints ν P T + Measure.dirac (P s) := by
      unfold addPoints
      rw [Finset.sum_insert hsT, add_comm (Measure.dirac (P s)), ← add_assoc]
    have hnull : addPoints ν P T {P s} = 0 := by
      unfold addPoints
      rw [Measure.add_apply, hν, zero_add, Measure.finsetSum_apply]
      refine Finset.sum_eq_zero fun s' hs' => ?_
      rw [Measure.dirac_apply' _ (hs s), Set.indicator_of_notMem]
      intro h
      exact hsT (hP h ▸ hs')
    set c := ζ * M (P s) (P s) with hcdef
    set R := ∏ s ∈ T, (1 + 2 * (ζ * M (P s) (P s))) with hR
    rw [hadd, Finset.prod_insert hsT]
    intro n
    induction n with
    | zero =>
      intro h0
      have h1 := ih 0 h0
      rw [part_zero] at h1 ⊢
      calc (1 : ℝ≥0∞) ≤ R * D 0 := h1
        _ = 1 * R * D 0 := by rw [one_mul]
        _ ≤ (1 + 2 * c) * R * D 0 := by gcongr; exact le_self_add
    | succ n ihn =>
      intro hn
      rw [part_add_dirac hM hE (hs s) hnull (hMl s) (hl s) (hr s)]
      calc part (addPoints ν P T) M E (n + 1) + M (P s) (P s) * part
            (addPoints ν P T + Measure.dirac (P s)) M E n
          ≤ R * D (n + 1) + M (P s) (P s) * ((1 + 2 * c) * R * (ζ * D (n + 1))) := by
            gcongr
            · exact ih (n + 1) hn
            · exact (ihn (by omega)).trans (by gcongr; exact hζ n (by omega))
        _ = (1 + c * (1 + 2 * c)) * R * D (n + 1) := by rw [hcdef]; ring
        _ ≤ (1 + 2 * c) * R * D (n + 1) := by
            have h2 : c * (1 + 2 * c) ≤ 2 * c :=
              calc c * (1 + 2 * c) ≤ c * (1 + 1) :=
                    mul_le_mul_right (add_le_add_right (hc s) 1) c
                _ = 2 * c := by ring
            exact mul_le_mul_left (mul_le_mul_left (add_le_add_right h2 1) R) (D (n + 1))

end BoseGas2D.Gas.RareArms
