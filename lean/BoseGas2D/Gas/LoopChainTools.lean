-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.LoopDefs

/-!
# Tools for the bounds on an open chain and on the winding

Relabelling and splitting of finite product integrals, the pair energy, and sums over labels.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ENNReal Nat

namespace BoseGas2D.Gas.LoopChain

variable {S : Type*} [MeasurableSpace S]

/-! ### Product integrals -/

/-- Relabelling the coordinates of a product integral. -/
theorem lintegral_relabel {ι κ : Type} [Fintype ι] [Fintype κ] (μ : κ → Measure S)
    [∀ i, SigmaFinite (μ i)] (e : ι ≃ κ) (g : (κ → S) → ℝ≥0∞) :
    ∫⁻ w, g w ∂Measure.pi μ =
      ∫⁻ w : ι → S, g (fun j => w (e.symm j)) ∂Measure.pi fun i => μ (e i) := by
  have h := (measurePreserving_piCongrLeft (α := fun _ : κ => S) μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) g
  rw [← h]
  refine lintegral_congr fun w => congrArg g ?_
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]

/-- A product of a function of the left and a function of the right coordinates. -/
theorem lintegral_sum_mul {ι κ : Type} [Fintype ι] [Fintype κ] (μ : ι ⊕ κ → Measure S)
    [∀ i, SigmaFinite (μ i)] {f : (ι → S) → ℝ≥0∞} {g : (κ → S) → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) :
    ∫⁻ w : ι ⊕ κ → S, f (fun i => w (Sum.inl i)) * g (fun j => w (Sum.inr j)) ∂Measure.pi μ =
      (∫⁻ w, f w ∂Measure.pi fun i => μ (Sum.inl i)) *
        ∫⁻ w, g w ∂Measure.pi fun j => μ (Sum.inr j) := by
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  exact (measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ κ => S) μ).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) fun z => f z.1 * g z.2

/-- The law `μ₁` at the marked point and `ν` at all others. -/
def mark {ι : Type} [DecidableEq ι] (μ₁ ν : Measure S) (a i : ι) : Measure S :=
  if i = a then μ₁ else ν

instance {ι : Type} [DecidableEq ι] (μ₁ ν : Measure S) [SigmaFinite μ₁] [SigmaFinite ν]
    (a i : ι) : SigmaFinite (mark μ₁ ν a i) := by
  unfold mark; split_ifs <;> infer_instance

/-- The marked point `0` is integrated last. -/
theorem lintegral_cons (μ₁ ν : Measure S) [SigmaFinite μ₁] [SigmaFinite ν] (n : ℕ)
    {g : (Fin (n + 1) → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ∫⁻ w : Fin n → S, g (Fin.cons x w) ∂(Measure.pi fun _ => ν) ∂μ₁ =
      ∫⁻ w, g w ∂Measure.pi (mark μ₁ ν 0) := by
  have h := (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => S)
    (mark μ₁ ν 0) 0).symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) g
  have h0 : mark μ₁ ν (0 : Fin (n + 1)) 0 = μ₁ := by simp [mark]
  have h1 : (fun j : Fin n => mark μ₁ ν (0 : Fin (n + 1)) ((0 : Fin (n + 1)).succAbove j)) =
      fun _ => ν := by
    funext j; simp [mark, Fin.succ_ne_zero]
  rw [h0, h1] at h
  rw [← h, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => lintegral_congr fun w => congrArg g ?_
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-! ### The pair energy -/

section Pair

variable {E : S → S → ℝ}

omit [MeasurableSpace S] in
theorem pairSum_relabel{ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (w : ι → S) : pairSum E (fun j => w (e.symm j)) = pairSum E w := by
  unfold pairSum
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

omit [MeasurableSpace S] in
theorem pairSum_nonneg{ι : Type} [Fintype ι] [DecidableEq ι] (hE0 : ∀ w w', 0 ≤ E w w')
    (w : ι → S) : 0 ≤ pairSum E w := by
  unfold pairSum
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  exacts [le_rfl, hE0 _ _]

omit [MeasurableSpace S] in
/-- The energy of a part is at most the whole energy. -/
theorem pairSum_inr_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hE0 : ∀ w w', 0 ≤ E w w') (w : ι ⊕ κ → S) :
    pairSum E (fun j => w (Sum.inr j)) ≤ pairSum E w := by
  have h0 : ∀ i j : ι ⊕ κ, 0 ≤ if i = j then 0 else E (w i) (w j) := by
    intro i j; split_ifs
    exacts [le_rfl, hE0 _ _]
  unfold pairSum
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h0 _ _)
    (Finset.sum_le_sum fun i _ => ?_)
  rw [Fintype.sum_sum_type]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun j _ => h0 _ _)
    (Finset.sum_le_sum fun j _ => ?_)
  simp

/-- The Boltzmann factor. -/
def boltz (E : S → S → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-pairSum E w))

theorem boltz_relabel {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (w : ι → S) : boltz E (fun j => w (e.symm j)) = boltz E w := by
  rw [boltz, boltz, pairSum_relabel]

theorem boltz_le_inr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hE0 : ∀ w w', 0 ≤ E w w') (w : ι ⊕ κ → S) :
    boltz E w ≤ boltz E fun j => w (Sum.inr j) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (pairSum_inr_le hE0 w)))

theorem measurable_boltz {ι : Type} [Fintype ι] [DecidableEq ι]
    (hE : Measurable (Function.uncurry E)) : Measurable (boltz E : (ι → S) → ℝ≥0∞) := by
  unfold boltz pairSum
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _
    fun j _ => ?_) _
  split_ifs
  · exact measurable_const
  · change Measurable (Function.uncurry E ∘ fun w : ι → S => (w i, w j))
    exact hE.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

end Pair

/-! ### Links -/

theorem measurable_link {M : S → S → ℝ≥0∞} (hM : Measurable (Function.uncurry M)) {ι : Type}
    (i j : ι) : Measurable fun w : ι → S => M (w i) (w j) := by
  change Measurable (Function.uncurry M ∘ fun w : ι → S => (w i, w j))
  exact hM.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem measurable_links {M : S → S → ℝ≥0∞} (hM : Measurable (Function.uncurry M)) {ι : Type}
    [Fintype ι] (π : Equiv.Perm ι) : Measurable (links M π) := by
  unfold links
  exact Finset.measurable_prod _ fun i _ => measurable_link hM i (π i)

/-- The partition function without the factor `1/n!`. -/
theorem sum_lintegral_links {ν : Measure S} {M : S → S → ℝ≥0∞}
    (hM : Measurable (Function.uncurry M)) {E : S → S → ℝ} (hE : Measurable (Function.uncurry E))
    (n : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), ∫⁻ w, links M σ w * boltz E w ∂(Measure.pi fun _ => ν) =
      n ! * part ν M E n := by
  have h := lintegral_finsetSum (μ := Measure.pi fun _ : Fin n => ν) Finset.univ
    (f := fun (σ : Equiv.Perm (Fin n)) (w : Fin n → S) => links M σ w * boltz E w)
    fun σ _ => (measurable_links hM σ).mul (measurable_boltz hE)
  rw [part, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast n.factorial_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul, ← h]
  refine lintegral_congr fun w => ?_
  rw [Finset.sum_mul]
  rfl

/-! ### Permutations -/

theorem permCongr_apply_apply {ι κ : Type} (e : ι ≃ κ) (π : Equiv.Perm ι) (i : ι) :
    e.permCongr π (e i) = e (π i) := by simp [Equiv.permCongr_apply]

theorem sameCycle_permCongr {ι κ : Type} (e : ι ≃ κ) (π : Equiv.Perm ι) (a l : ι) :
    (e.permCongr π).SameCycle (e a) (e l) ↔ π.SameCycle a l := by
  unfold Equiv.Perm.SameCycle
  refine exists_congr fun i => ?_
  rw [← Equiv.permCongrHom_coe, ← map_zpow, Equiv.permCongrHom_coe, permCongr_apply_apply,
    e.injective.eq_iff]

theorem sumCongr_zpow_inl {ι κ : Type} (f : Equiv.Perm ι) (g : Equiv.Perm κ) (i : ℤ) (x : ι) :
    ((Equiv.sumCongr f g : Equiv.Perm (ι ⊕ κ)) ^ i) (Sum.inl x) = Sum.inl ((f ^ i) x) := by
  have h : (Equiv.sumCongr f g : Equiv.Perm (ι ⊕ κ)) ^ i = Equiv.sumCongr (f ^ i) (g ^ i) :=
    (map_zpow (Equiv.Perm.sumCongrHom ι κ) (f, g) i).symm
  rw [h]; rfl

theorem sameCycle_inl_inl {ι κ : Type} (f : Equiv.Perm ι) (g : Equiv.Perm κ) (x y : ι) :
    Equiv.Perm.SameCycle (Equiv.sumCongr f g : Equiv.Perm (ι ⊕ κ)) (Sum.inl x) (Sum.inl y) ↔
      f.SameCycle x y := by
  unfold Equiv.Perm.SameCycle
  refine exists_congr fun i => ?_
  rw [sumCongr_zpow_inl, Sum.inl_injective.eq_iff]

theorem not_sameCycle_inl_inr {ι κ : Type} (f : Equiv.Perm ι) (g : Equiv.Perm κ) (x : ι) (y : κ) :
    ¬ Equiv.Perm.SameCycle (Equiv.sumCongr f g : Equiv.Perm (ι ⊕ κ)) (Sum.inl x) (Sum.inr y) := by
  rintro ⟨i, hi⟩
  rw [sumCongr_zpow_inl] at hi
  exact Sum.inl_ne_inr hi

theorem finRotate_castSucc (k : ℕ) (i : Fin k) : finRotate (k + 1) i.castSucc = i.succ := by
  ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
  simp

theorem sameCycle_finRotate (k : ℕ) (j : Fin (k + 1)) : (finRotate (k + 1)).SameCycle 0 j := by
  induction j using Fin.induction with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih => rw [← finRotate_castSucc]; exact Equiv.Perm.sameCycle_apply_right.2 ih

/-! ### Sums over labels -/

/-- The product of sums is the sum of products. -/
theorem prod_tsum_fin {W : Type*} (n : ℕ) (f : Fin n → W → ℝ≥0∞) :
    ∏ j, ∑' u, f j u = ∑' u : Fin n → W, ∏ j, f j (u j) := by
  induction n with
  | zero => simp [tsum_fintype]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih, ← (Fin.consEquiv fun _ : Fin (n + 1) => W).tsum_eq,
      ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- A sum over labels of a disjoint union splits. -/
theorem tsum_sum_mul {W ι κ : Type*} (f : (ι → W) → ℝ≥0∞) (g : (κ → W) → ℝ≥0∞) :
    ∑' u : ι ⊕ κ → W, f (fun i => u (Sum.inl i)) * g (fun j => u (Sum.inr j)) =
      (∑' u, f u) * ∑' u, g u := by
  rw [← (Equiv.sumArrowEquivProdArrow ι κ W).symm.tsum_eq, ENNReal.tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  rfl

/-- The square of a sum, sorted by the classes of an equivalence relation. -/
theorem sq_sum_le_class {ι : Type} [Fintype ι] (r : ι → ι → Prop) [∀ i j, Decidable (r i j)]
    (hr : Equivalence r) (b : ι → ℝ) :
    (∑ i, b i) ^ 2 ≤ Fintype.card ι * ∑ i, (∑ l, if r i l then b l else 0) ^ 2 := by
  classical
  let c : ι → ℝ := fun i => ∑ j, if r i j then 1 else 0
  have hc1 : ∀ i, 1 ≤ c i := fun i => by
    have h := Finset.single_le_sum (f := fun j => if r i j then (1 : ℝ) else 0)
      (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simp only [hr.refl i, ite_true] at h
    exact h
  have hcr : ∀ i l, r i l → c i = c l := fun i l h => by
    refine Finset.sum_congr rfl fun j _ => ?_
    have : r i j ↔ r l j := ⟨fun h' => hr.trans (hr.symm h) h', fun h' => hr.trans h h'⟩
    simp only [this]
  have key : ∑ i, b i = ∑ i, (c i)⁻¹ * ∑ l, if r i l then b l else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∀ i, (c i)⁻¹ * (if r i l then b l else 0) =
        (c l)⁻¹ * b l * if r l i then 1 else 0 := fun i => by
      by_cases h : r i l
      · simp [h, hr.symm h, hcr i l h]
      · have h' : ¬ r l i := fun h' => h (hr.symm h')
        simp [h, h']
    simp only [h1]
    rw [← Finset.mul_sum]
    have : c l ≠ 0 := by linarith [hc1 l] |> fun h : 0 < c l => h.ne'
    change b l = (c l)⁻¹ * b l * c l
    field_simp
  rw [key]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  calc ∑ i, (c i)⁻¹ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h0 : 0 < c i := by linarith [hc1 i]
        exact pow_le_one₀ (inv_nonneg.2 h0.le) (inv_le_one_of_one_le₀ (hc1 i))
    _ = Fintype.card ι := by simp

end BoseGas2D.Gas.LoopChain
