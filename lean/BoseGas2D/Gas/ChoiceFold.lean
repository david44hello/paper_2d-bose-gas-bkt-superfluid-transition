-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ChoiceExcl
public import BoseGas2D.Gas.ChoiceCoins

/-!
# Densities of points without names on the torus

The overlap of two folded densities that differ in the place of one point.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Choice

section Fold

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The density on the torus of points without names. -/
def fold (L : ℝ) (D : (ι → Plane) → ℝ≥0∞) (Y : ι → Plane) : ℝ≥0∞ :=
  ∑ σ : Equiv.Perm ι, ∑' u : ι → Fin 2 → ℤ, D fun i => Y (σ i) + period L (u i)

theorem foldedDensity_eq (L r₀ : ℝ) (h : ι → Plane → ℝ≥0∞) :
    foldedDensity L r₀ h = fold L (exclusionDensity L r₀ h) := rfl

theorem fold_sum {A : Type*} (S : Finset A) (L : ℝ) (D : A → (ι → Plane) → ℝ≥0∞) (Y : ι → Plane) :
    fold L (fun y => ∑ c ∈ S, D c y) Y = ∑ c ∈ S, fold L (D c) Y := by
  unfold fold
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem fold_const_mul (L : ℝ) (a : ℝ≥0∞) (D : (ι → Plane) → ℝ≥0∞) (Y : ι → Plane) :
    fold L (fun y => a * D y) Y = a * fold L D Y := by
  unfold fold
  simp only [ENNReal.tsum_mul_left, Finset.mul_sum]

theorem measurable_fold (L : ℝ) {D : (ι → Plane) → ℝ≥0∞} (hD : Measurable D) :
    Measurable (fold L D) := by
  unfold fold
  exact Finset.measurable_sum _ fun σ _ => Measurable.ennreal_tsum fun u => hD.comp (by fun_prop)

/-- The folded density does not see the names and the lifts. -/
theorem fold_relabel {L : ℝ} {D D' : (ι → Plane) → ℝ≥0∞} (σ : Equiv.Perm ι) (u : ι → Fin 2 → ℤ)
    (h : ∀ y, D (fun i => y (σ i) + period L (u i)) = D' y) : fold L D = fold L D' := by
  funext Y
  unfold fold
  rw [← Equiv.sum_comp (Equiv.mulRight σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  let e : (ι → Fin 2 → ℤ) ≃ (ι → Fin 2 → ℤ) :=
    (Equiv.arrowCongr σ (Equiv.refl _)).symm.trans (Equiv.addRight u)
  rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  rw [← h]
  congr 1
  funext i
  have : e v i = v (σ i) + u i := rfl
  rw [this, LoopBounds.period_add, ← add_assoc]
  rfl

end Fold

/-! ### Unfolding -/

theorem measurableSet_cells (L : ℝ) (n : ℕ) :
    MeasurableSet {Y : Fin n → Plane | ∀ i, Y i ∈ cell L} := by
  have : {Y : Fin n → Plane | ∀ i, Y i ∈ cell L} = ⋂ i, (fun Y => Y i) ⁻¹' cell L := by ext; simp
  rw [this]
  exact .iInter fun i => (LoopBounds.measurableSet_cell L).preimage (measurable_pi_apply i)

theorem lintegral_eq_tsum_cells {L : ℝ} (hL : 0 < L) {n : ℕ} (F : (Fin n → Plane) → ℝ≥0∞) :
    ∫⁻ y, F y = ∑' v : Fin n → Fin 2 → ℤ, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
      F fun i => Y i + period L (v i) := by
  set Q := {Y : Fin n → Plane | ∀ i, Y i ∈ cell L} with hQ
  have hQm : MeasurableSet Q := measurableSet_cells L n
  let W : (Fin n → Fin 2 → ℤ) → Fin n → Plane := fun v i => period L (v i)
  have hm : ∀ v, MeasurableSet ((fun y : Fin n → Plane => y - W v) ⁻¹' Q) := fun v =>
    hQm.preimage (by fun_prop)
  have hmem : ∀ v (y : Fin n → Plane), y - W v ∈ Q ↔ ∀ i l, ⌊y i l / L⌋ = v i l := fun v y =>
    forall_congr' fun i => LoopBounds.mem_cell_sub_period_iff hL (y i) (v i)
  have hU : ⋃ v, (fun y : Fin n → Plane => y - W v) ⁻¹' Q = univ :=
    eq_univ_of_forall fun y => mem_iUnion.2 ⟨fun i l => ⌊y i l / L⌋, (hmem _ y).2 fun _ _ => rfl⟩
  have hd : Pairwise (Function.onFun Disjoint
      fun v => (fun y : Fin n → Plane => y - W v) ⁻¹' Q) := by
    intro v v' hvv
    refine Set.disjoint_left.2 fun y h1 h2 => hvv ?_
    exact funext fun i => funext fun l =>
      ((hmem v y).1 h1 i l).symm.trans ((hmem v' y).1 h2 i l)
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion hm hd]
  refine tsum_congr fun v => ?_
  rw [← lintegral_indicator (hm v), ← lintegral_indicator hQm,
    ← lintegral_add_right_eq_self _ (W v)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ Q
  · rw [indicator_of_mem (by simpa using hy), indicator_of_mem hy]; rfl
  · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem hy]

theorem lintegral_cells_unfold {L : ℝ} (hL : 0 < L) {n : ℕ} {F : (Fin n → Plane) → ℝ≥0∞}
    (hF : Measurable F) (τ : Equiv.Perm (Fin n)) :
    ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
      ∑' v : Fin n → Fin 2 → ℤ, F (fun i => Y (τ i) + period L (v i)) = ∫⁻ y, F y := by
  have h1 : ∫⁻ y, F y = ∫⁻ y : Fin n → Plane, F fun i => y (τ i) + 0 :=
    ((measurePreserving_relabel τ 0).lintegral_comp hF).symm
  have h2 : ∀ v : Fin n → Fin 2 → ℤ, Measurable fun Y : Fin n → Plane =>
      F fun i => Y (τ i) + period L (v i) := fun v => hF.comp (by fun_prop)
  rw [h1, lintegral_eq_tsum_cells hL, lintegral_tsum fun v => (h2 v).aemeasurable]
  rw [← (Equiv.arrowCongr τ (Equiv.refl (Fin 2 → ℤ))).symm.tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [add_zero]
  rfl

/-! ### One point at a given place -/

section Insert

variable {n : ℕ}

/-- The names that give the first position to the index `i₀`. -/
def namePerm (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquiv' i₀).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' 0).symm)

theorem namePerm_self (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : namePerm i₀ τ i₀ = 0 := by
  simp [namePerm]

theorem namePerm_succAbove (i₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (l : Fin n) :
    namePerm i₀ τ (i₀.succAbove l) = (τ l).succ := by
  simp [namePerm]

theorem namePerm_injective (i₀ : Fin (n + 1)) : Function.Injective (namePerm i₀) := by
  intro τ τ' h
  ext l
  have := congrArg (fun π : Equiv.Perm (Fin (n + 1)) => π (i₀.succAbove l)) h
  simp only [namePerm_succAbove, Fin.succ_inj] at this
  rw [this]

/-- The part of a folded density where the index `i₀` has the first position. -/
theorem tsum_insert_le_fold (L : ℝ) (D : (Fin (n + 1) → Plane) → ℝ≥0∞) (i₀ : Fin (n + 1))
    (x : Plane) (Y : Fin n → Plane) :
    ∑' q : Equiv.Perm (Fin n) × (Fin n → Fin 2 → ℤ),
      D (i₀.insertNth x fun i => Y (q.1 i) + period L (q.2 i)) ≤ fold L D (Fin.cons x Y) := by
  unfold fold
  rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_prod
    (f := fun (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → Fin 2 → ℤ) =>
      D fun i => (Fin.cons x Y : Fin (n + 1) → Plane) (σ i) + period L (u i))]
  let emb : Equiv.Perm (Fin n) × (Fin n → Fin 2 → ℤ) →
      Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Fin 2 → ℤ) := fun q =>
    (namePerm i₀ q.1, i₀.insertNth (0 : Fin 2 → ℤ) q.2)
  have hemb : Function.Injective emb := by
    rintro ⟨τ, v⟩ ⟨τ', v'⟩ h
    simp only [emb, Prod.mk.injEq] at h
    refine Prod.ext (namePerm_injective i₀ h.1) (funext fun l => ?_)
    simpa using congrFun h.2 (i₀.succAbove l)
  refine le_trans (le_of_eq (tsum_congr fun q => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hemb _)
  congr 1
  funext i
  refine i₀.succAboveCases ?_ (fun l => ?_) i
  · simp [emb, namePerm_self, LoopBounds.period_zero]
  · simp [emb, namePerm_succAbove]

/-- The indicator that `x` is far from all points. -/
def clear (L r₀ : ℝ) (x : Plane) (y : Fin n → Plane) : ℝ≥0∞ :=
  ∏ l, (Ioi r₀).indicator 1 (torusNorm L (x - y l))

theorem measurable_clear (L r₀ : ℝ) {A : Type*} [MeasurableSpace A] {f : A → Plane}
    {g : A → Fin n → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => clear L r₀ (f a) (g a) := by
  unfold clear
  refine Finset.measurable_prod _ fun l _ => ?_
  have h1 : Measurable fun a => torusNorm L (f a - g a l) :=
    (measurable_torusNorm L).comp (hf.sub ((measurable_pi_apply l).comp hg))
  exact (measurable_one.indicator measurableSet_Ioi).comp h1

theorem clear_eq (L r₀ : ℝ) (x : Plane) (y : Fin n → Plane) [Decidable (∀ l, r₀ < torusNorm L (x - y l))] :
    clear L r₀ x y = if ∀ l, r₀ < torusNorm L (x - y l) then 1 else 0 := by
  unfold clear
  split_ifs with h
  · exact Finset.prod_eq_one fun l _ => indicator_of_mem (h l) _
  · push Not at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (indicator_of_notMem (by simpa using hl) _)

theorem clear_le_one (L r₀ : ℝ) (x : Plane) (y : Fin n → Plane) : clear L r₀ x y ≤ 1 :=
  Finset.prod_le_one' fun l _ => indicator_le_self' (fun _ _ => zero_le) _ |>.trans le_rfl

/-- One factor of the density taken apart. -/
theorem exclusionDensity_insertNth (L r₀ : ℝ) (h : Fin (n + 1) → Plane → ℝ≥0∞) (i₀ : Fin (n + 1))
    (x : Plane) (y : Fin n → Plane) :
    exclusionDensity L r₀ h (i₀.insertNth x y) =
      h i₀ x * clear L r₀ x y * exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) y := by
  classical
  rw [exclusionDensity_eq, exclusionDensity_eq, Fin.prod_univ_succAbove _ i₀, clear_eq]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have : apart L r₀ (fun i i' => i ≠ i') (i₀.insertNth x y : Fin (n + 1) → Plane) =
      (if ∀ l, r₀ < torusNorm L (x - y l) then 1 else 0) * apart L r₀ (fun i i' => i ≠ i') y := by
    unfold apart
    have e : (∀ i i' : Fin (n + 1), i ≠ i' → r₀ < torusNorm L
        ((i₀.insertNth x y : Fin (n + 1) → Plane) i - (i₀.insertNth x y : Fin (n + 1) → Plane) i')) ↔
        (∀ l, r₀ < torusNorm L (x - y l)) ∧ ∀ l l', l ≠ l' → r₀ < torusNorm L (y l - y l') := by
      constructor
      · refine fun H => ⟨fun l => ?_, fun l l' hl => ?_⟩
        · simpa using H i₀ (i₀.succAbove l) (Fin.succAbove_ne i₀ l).symm
        · simpa using H (i₀.succAbove l) (i₀.succAbove l')
            (fun h => hl (Fin.succAbove_right_injective h))
      · rintro ⟨H1, H2⟩ i i'
        refine i₀.succAboveCases ?_ (fun l => ?_) i <;> refine i₀.succAboveCases ?_ (fun l' => ?_) i'
        · simp
        · intro _; simpa using H1 l'
        · intro _; simpa [torusNorm_sub_comm L (y l) x] using H1 l
        · intro hne; simpa using H2 l l' (fun h => hne (by rw [h]))
    simp only [e]
    split_ifs <;> simp_all
  rw [this]
  ring

/-- The density with two copies of one point, at `x` and at `x + z`. -/
def doubled (L r₀ : ℝ) (z : Plane) (f f' : Plane → ℝ≥0∞) (B : (Fin n → Plane) → ℝ≥0∞) (x : Plane)
    (y : Fin n → Plane) : ℝ≥0∞ :=
  (f x * f' (x + z)) ^ (1 / 2 : ℝ) * (clear L r₀ x y * clear L r₀ (x + z) y) * B y

theorem measurable_sqrt_mul (z : Plane) {f f' : Plane → ℝ≥0∞} (hf : Measurable f)
    (hf' : Measurable f') : Measurable fun x => (f x * f' (x + z)) ^ (1 / 2 : ℝ) :=
  (hf.mul (hf'.comp (measurable_id.add_const z))).pow_const _

theorem measurable_doubled (L r₀ : ℝ) (z : Plane) {f f' : Plane → ℝ≥0∞}
    {B : (Fin n → Plane) → ℝ≥0∞} (hf : Measurable f) (hf' : Measurable f') (hB : Measurable B) :
    Measurable fun q : Plane × (Fin n → Plane) => doubled L r₀ z f f' B q.1 q.2 := by
  unfold doubled
  exact Measurable.mul (Measurable.mul ((measurable_sqrt_mul z hf hf').comp measurable_fst)
    (Measurable.mul (measurable_clear L r₀ measurable_fst measurable_snd)
      (measurable_clear L r₀ (measurable_fst.add_const z) measurable_snd))) (hB.comp measurable_snd)

theorem sqrt_mul_self (a : ℝ≥0∞) : (a * a) ^ (1 / 2 : ℝ) = a := by
  rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem clear_mul_self (L r₀ : ℝ) (x : Plane) (y : Fin n → Plane) :
    clear L r₀ x y * clear L r₀ x y = clear L r₀ x y := by
  classical
  rw [clear_eq]; split_ifs <;> simp

theorem sqrt_exclusionDensity_mul {L r₀ : ℝ} {h h' : Fin (n + 1) → Plane → ℝ≥0∞}
    {i₀ : Fin (n + 1)} (hne : ∀ i, i ≠ i₀ → h' i = h i) (x z : Plane) (y : Fin n → Plane) :
    (exclusionDensity L r₀ h (i₀.insertNth x y) *
      exclusionDensity L r₀ h' (i₀.insertNth (x + z) y)) ^ (1 / 2 : ℝ) =
        doubled L r₀ z (h i₀) (h' i₀) (exclusionDensity L r₀ fun l => h (i₀.succAbove l)) x y := by
  have e : (fun l => h' (i₀.succAbove l)) = fun l => h (i₀.succAbove l) :=
    funext fun l => hne _ (Fin.succAbove_ne i₀ l)
  rw [exclusionDensity_insertNth, exclusionDensity_insertNth, e, doubled]
  generalize exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) y = B
  have e3 : h i₀ x * clear L r₀ x y * B * (h' i₀ (x + z) * clear L r₀ (x + z) y * B) =
      h i₀ x * h' i₀ (x + z) * ((clear L r₀ x y * clear L r₀ (x + z) y * B) *
        (clear L r₀ x y * clear L r₀ (x + z) y * B)) := by
    calc _ = h i₀ x * h' i₀ (x + z) * ((clear L r₀ x y * clear L r₀ x y) *
            (clear L r₀ (x + z) y * clear L r₀ (x + z) y) * (B * B)) := by
          rw [clear_mul_self, clear_mul_self]; ring
      _ = _ := by ring
  rw [e3, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sqrt_mul_self, ← mul_assoc]

/-- **The overlap.** Two densities that differ in the factor of the index `i₀` only. -/
theorem overlap_le {L r₀ : ℝ} (hL : 0 < L) {h h' : Fin (n + 1) → Plane → ℝ≥0∞}
    (hm : ∀ i, Measurable (h i)) (hm' : ∀ i, Measurable (h' i)) {i₀ : Fin (n + 1)}
    (hne : ∀ i, i ≠ i₀ → h' i = h i) {C : Set Plane} (z : Plane) {w : ℝ≥0∞}
    (hw : ∀ y : Fin n → Plane, (∀ l, h (i₀.succAbove l) (y l) ≠ 0) →
      w ≤ ∫⁻ x in C, (h i₀ x * h' i₀ (x + z)) ^ (1 / 2 : ℝ) *
        (clear L r₀ x y * clear L r₀ (x + z) y)) :
    w * (n ! * ∫⁻ y, exclusionDensity L r₀ (fun l => h (i₀.succAbove l)) y) ≤
      ∫⁻ x in C, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
        (fold L (exclusionDensity L r₀ h) (Fin.cons x Y : Fin (n + 1) → Plane) *
          fold L (exclusionDensity L r₀ h') (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
            (1 / 2 : ℝ) := by
  set B : (Fin n → Plane) → ℝ≥0∞ := exclusionDensity L r₀ fun l => h (i₀.succAbove l) with hB
  have hBm : Measurable B := measurable_exclusionDensity L r₀ fun l => hm _
  set Ψ : Plane → (Fin n → Plane) → ℝ≥0∞ := doubled L r₀ z (h i₀) (h' i₀) B with hΨdef
  have hΨ : Measurable (Function.uncurry Ψ) := measurable_doubled L r₀ z (hm i₀) (hm' i₀) hBm
  have h2 : ∀ x (Y : Fin n → Plane), ∑ τ : Equiv.Perm (Fin n), ∑' v : Fin n → Fin 2 → ℤ,
      Ψ x (fun i => Y (τ i) + period L (v i)) ≤
      (fold L (exclusionDensity L r₀ h) (Fin.cons x Y : Fin (n + 1) → Plane) *
          fold L (exclusionDensity L r₀ h') (Fin.cons (x + z) Y : Fin (n + 1) → Plane)) ^
            (1 / 2 : ℝ) := fun x Y => by
    rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_prod
      (f := fun (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin 2 → ℤ) =>
        Ψ x (fun i => Y (τ i) + period L (v i)))]
    simp only [hΨdef, hB, ← sqrt_exclusionDensity_mul hne]
    refine (tsum_sqrt_mul_le _ _).trans ?_
    gcongr <;> exact tsum_insert_le_fold L _ i₀ _ Y
  have h3 : ∀ x, ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell L},
      ∑ τ : Equiv.Perm (Fin n), ∑' v : Fin n → Fin 2 → ℤ, Ψ x (fun i => Y (τ i) + period L (v i)) =
        n ! * ∫⁻ y, Ψ x y := fun x => by
    have hx : Measurable (Ψ x) := hΨ.comp (measurable_const.prodMk measurable_id)
    have hv : ∀ (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin 2 → ℤ), Measurable fun Y : Fin n → Plane =>
        Ψ x fun i => Y (τ i) + period L (v i) := fun τ v => hx.comp (by fun_prop)
    rw [lintegral_finsetSum _ fun τ _ => Measurable.ennreal_tsum (hv τ)]
    simp only [lintegral_cells_unfold hL hx, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  calc w * (n ! * ∫⁻ y, B y) = n ! * ∫⁻ y, w * B y := by
        rw [lintegral_const_mul _ hBm]; ring
    _ ≤ n ! * ∫⁻ y, ∫⁻ x in C, Ψ x y := by
        gcongr with y
        by_cases hy : ∀ l, h (i₀.succAbove l) (y l) ≠ 0
        · refine (mul_le_mul_left (hw y hy) _).trans (lintegral_mul_const_le _ _)
        · push Not at hy
          obtain ⟨l, hl⟩ := hy
          have : B y = 0 := by
            rw [hB, exclusionDensity_eq, Finset.prod_eq_zero (Finset.mem_univ l) hl, mul_zero]
          simp [this]
    _ = n ! * ∫⁻ x in C, ∫⁻ y, Ψ x y := by
        have hs : Measurable (Function.uncurry fun (y : Fin n → Plane) (x : Plane) => Ψ x y) :=
          hΨ.comp measurable_swap
        rw [lintegral_lintegral_swap hs.aemeasurable]
    _ = ∫⁻ x in C, n ! * ∫⁻ y, Ψ x y := by
        have hs : Measurable fun x => ∫⁻ y, Ψ x y := hΨ.lintegral_prod_right'
        rw [lintegral_const_mul _ hs]
    _ ≤ _ := lintegral_mono fun x => by
        rw [← h3 x]
        exact lintegral_mono fun Y => h2 x Y

end Insert

end BoseGas2D.Gas.Choice
