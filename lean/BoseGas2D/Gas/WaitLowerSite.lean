-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitLowerTorus
public import BoseGas2D.Gas.WaitDefs

/-!
# The gas with a waiting state as a sum of traces

The step of all particles is a kernel on the configurations of sites, and the partition function is a sum
over the permutations of traces of its power. The kernel is computed on the configurations without a
waiting particle and on those in which only the particle `0` waits.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitLower

open Chessboard
open LoopBounds (pheat measurable_pheat)

/-! ### The measure on the sites -/

instance isFiniteMeasure_cell (L : ℝ) : IsFiniteMeasure ((volume : Measure Plane).restrict (cell L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  rcases le_or_gt L 0 with hL | hL
  · have h : cell L = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have h1 := hx 0
      exact absurd (h1.1.trans_lt h1.2) (not_lt.2 hL)
    rw [h, measure_empty]
    exact ENNReal.zero_lt_top
  · rw [Unfold.volume_cell hL]
    exact ENNReal.ofReal_lt_top

instance (L : ℝ) : IsFiniteMeasure (waitMeasure L) := by unfold waitMeasure; infer_instance

theorem lintegral_waitMeasure (L : ℝ) {f : WaitSite → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂waitMeasure L = (∫⁻ x in cell L, f (Sum.inl x)) + f (Sum.inr ()) := by
  unfold waitMeasure
  rw [lintegral_add_measure, lintegral_map hf measurable_inl, lintegral_dirac' _ hf]

/-- The configurations of `n` sites. -/
abbrev siteM (L : ℝ) (n : ℕ) : Measure (Fin n → WaitSite) := Measure.pi fun _ => waitMeasure L

/-- All particles are on the torus. -/
def allIn {n : ℕ} (Q : Fin n → Plane) : Fin n → WaitSite := fun i => Sum.inl (Q i)

/-- The particle `0` waits, the others are on the torus. -/
def oneOut {n : ℕ} (R : Fin n → Plane) : Fin (n + 1) → WaitSite := Fin.cons (Sum.inr ()) (allIn R)

@[fun_prop]
theorem measurable_allIn {n : ℕ} : Measurable (allIn : (Fin n → Plane) → Fin n → WaitSite) :=
  measurable_pi_iff.2 fun i => measurable_inl.comp (measurable_pi_apply i)

@[fun_prop]
theorem measurable_oneOut {n : ℕ} : Measurable (oneOut : (Fin n → Plane) → Fin (n + 1) → WaitSite) :=
  Unfold.measurable_cons measurable_const measurable_allIn

theorem lintegral_allIn_le (L : ℝ) : ∀ (n : ℕ) {f : (Fin n → WaitSite) → ℝ≥0∞} (_ : Measurable f),
    ∫⁻ Q, f (allIn Q) ∂confM L n ≤ ∫⁻ Y, f Y ∂siteM L n
  | 0, f, _ => by
    rw [Unfold.lintegral_pi_isEmpty _ _ Fin.elim0, Unfold.lintegral_pi_isEmpty _ _ Fin.elim0]
    exact (congrArg f (Subsingleton.elim _ _)).le
  | n + 1, f, hf => by
    have hc : Measurable fun p : WaitSite × (Fin n → WaitSite) => f (Fin.cons p.1 p.2) :=
      hf.comp (Unfold.measurable_cons measurable_fst measurable_snd)
    have hc' : ∀ a, Measurable fun Y : Fin n → WaitSite => f (Fin.cons a Y) := fun a =>
      hc.comp (measurable_const.prodMk measurable_id)
    have hq : Measurable fun Q : Fin (n + 1) → Plane => f (allIn Q) := hf.comp measurable_allIn
    rw [Unfold.lintegral_pi_cons _ hq, Unfold.lintegral_pi_cons _ hf,
      lintegral_waitMeasure L hc.lintegral_prod_right']
    refine le_trans (lintegral_mono fun x => ?_) le_self_add
    refine le_trans (le_of_eq ?_) (lintegral_allIn_le L n (hc' (Sum.inl x)))
    refine lintegral_congr fun Q => congrArg f ?_
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [allIn]

theorem lintegral_oneOut_le (L : ℝ) (n : ℕ) {f : (Fin (n + 1) → WaitSite) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ R, f (oneOut R) ∂confM L n ≤ ∫⁻ Y, f Y ∂siteM L (n + 1) := by
  have hc : Measurable fun p : WaitSite × (Fin n → WaitSite) => f (Fin.cons p.1 p.2) :=
    hf.comp (Unfold.measurable_cons measurable_fst measurable_snd)
  have hc' : ∀ a, Measurable fun Y : Fin n → WaitSite => f (Fin.cons a Y) := fun a =>
    hc.comp (measurable_const.prodMk measurable_id)
  rw [Unfold.lintegral_pi_cons _ hf, lintegral_waitMeasure L hc.lintegral_prod_right']
  exact (lintegral_allIn_le L n (hc' (Sum.inr ()))).trans le_add_self

/-! ### Measurability -/

theorem measurable_site_pair {β : Type*} [MeasurableSpace β] {f : WaitSite × WaitSite → β}
    (h1 : Measurable fun p : Plane × Plane => f (Sum.inl p.1, Sum.inl p.2))
    (h2 : Measurable fun x : Plane => f (Sum.inl x, Sum.inr ()))
    (h3 : Measurable fun y : Plane => f (Sum.inr (), Sum.inl y)) : Measurable f := by
  have he := (MeasurableEquiv.sumProdSum Plane Unit Plane Unit).measurable
  have h : Measurable (f ∘ (MeasurableEquiv.sumProdSum Plane Unit Plane Unit).symm) := by
    refine measurable_fun_sum (measurable_fun_sum ?_ ?_) (measurable_fun_sum ?_ ?_)
    · exact h1
    · exact h2.comp measurable_fst
    · exact h3.comp measurable_snd
    · exact measurable_const (a := f (Sum.inr (), Sum.inr ()))
  have h4 := h.comp he
  rwa [Function.comp_assoc, MeasurableEquiv.symm_comp_self, Function.comp_id] at h4

theorem measurable_comp₂ {γ β : Type*} [MeasurableSpace γ] [MeasurableSpace β]
    {f : WaitSite → WaitSite → β} (hf : Measurable (Function.uncurry f)) {a b : γ → WaitSite}
    (ha : Measurable a) (hb : Measurable b) : Measurable fun c => f (a c) (b c) :=
  hf.comp (ha.prodMk hb)

variable {v : ℝ → ℝ≥0∞} {L h θ : ℝ} {m n : ℕ} {G₁ G₂ : Plane → ℝ≥0∞}

/-- The amplitude from the waiting state to a point after one free step. -/
def startAmp (L h : ℝ) (G₂ : Plane → ℝ≥0∞) (q : Plane) : ℝ≥0∞ :=
  ∫⁻ y in cell L, G₂ y * pheat L h (q - y)

theorem measurable_startAmp (L h : ℝ) (hG₂ : Measurable G₂) : Measurable (startAmp L h G₂) := by
  unfold startAmp
  exact Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => G₂ p.2 * pheat L h (p.1 - p.2))
    ((hG₂.comp measurable_snd).mul (by fun_prop))

theorem waitStep_inr_inl (hL : 0 < L) (hh : 0 < h) (y : Plane) :
    waitStep L h θ G₁ G₂ (Sum.inr ()) (Sum.inl y) = startAmp L h G₂ y := by
  simp only [waitStep, startAmp, LoopBounds.ofReal_periodicHeat hL hh]

theorem waitStep_inl_inl (hL : 0 < L) (hh : 0 < h) (x y : Plane) :
    waitStep L h θ G₁ G₂ (Sum.inl x) (Sum.inl y) = pheat L h (y - x) := by
  simp only [waitStep, LoopBounds.ofReal_periodicHeat hL hh]

theorem measurable_waitStep (hL : 0 < L) (hh : 0 < h) (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) :
    Measurable (Function.uncurry (waitStep L h θ G₁ G₂)) := by
  refine measurable_site_pair ?_ ?_ ?_
  · simp only [Function.uncurry_apply_pair, waitStep_inl_inl hL hh]
    fun_prop
  · exact hG₁.mul_const _
  · simp only [Function.uncurry_apply_pair, waitStep_inr_inl hL hh]
    exact measurable_startAmp L h hG₂

theorem measurable_sitePair (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (sitePair v L m)) := by
  refine measurable_site_pair ?_ ?_ ?_
  · exact (Unfold.measurable_pair hv L m).comp (measurable_fst.sub measurable_snd)
  · exact measurable_const (a := (0 : ℝ))
  · exact measurable_const (a := (0 : ℝ))

theorem measurable_siteEnergy (hv : Measurable v) (L : ℝ) (m n : ℕ) :
    Measurable (siteEnergy v L m : (Fin n → WaitSite) → ℝ) := by
  unfold siteEnergy pairSum
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun k _ => ?_) _
  split_ifs
  · exact measurable_const
  · exact measurable_comp₂ (measurable_sitePair hv L m) (measurable_pi_apply i)
      (measurable_pi_apply k)

/-! ### The step of all particles -/

/-- The conditions on the data of one step. -/
structure StepData (v : ℝ → ℝ≥0∞) (L h : ℝ) (G₁ G₂ : Plane → ℝ≥0∞) : Prop where
  hv : Measurable v
  hL : 0 < L
  hh : 0 < h
  hG₁ : Measurable G₁
  hG₂ : Measurable G₂

/-- One step of all particles, with the interaction at its beginning. -/
def wk (D : StepData v L h G₁ G₂) (θ : ℝ) (m n : ℕ) : Ker (siteM L n) :=
  ⟨fun Y Z => ENNReal.ofReal (Real.exp (-h * siteEnergy v L m Y)) *
      ∏ i, waitStep L h θ G₁ G₂ (Y i) (Z i), by
    refine Measurable.mul ?_ (Finset.measurable_fun_prod _ fun i _ => ?_)
    · exact (Real.measurable_exp.comp (((measurable_siteEnergy D.hv L m n).comp
        measurable_fst).const_mul (-h))).ennreal_ofReal
    · exact measurable_comp₂ (measurable_waitStep D.hL D.hh D.hG₁ D.hG₂)
        ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)⟩

theorem wk_apply (D : StepData v L h G₁ G₂) (Y Z : Fin n → WaitSite) :
    (wk D θ m n).1 Y Z = ENNReal.ofReal (Real.exp (-h * siteEnergy v L m Y)) *
      ∏ i, waitStep L h θ G₁ G₂ (Y i) (Z i) := rfl

theorem siteEnergy_perm (π : Equiv.Perm (Fin n)) (Y : Fin n → WaitSite) :
    siteEnergy v L m (Y ∘ π) = siteEnergy v L m Y := by
  unfold siteEnergy pairSum
  congr 1
  rw [← Equiv.sum_comp π fun i => ∑ k, if i = k then 0 else sitePair v L m (Y i) (Y k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp π fun k => if π i = k then 0 else sitePair v L m (Y (π i)) (Y k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [EmbeddingLike.apply_eq_iff_eq, Function.comp_apply]

theorem equi_wk (D : StepData v L h G₁ G₂) : Equi (wk D θ m n) := by
  intro π Y Z
  rw [wk_apply, wk_apply, siteEnergy_perm]
  congr 1
  exact Equiv.prod_comp π fun i => waitStep L h θ G₁ G₂ (Y i) (Z i)

/-! ### The partition function -/

theorem nextSite_cons {j : ℕ} (x : Fin n → WaitSite) (V : Fin j → Fin n → WaitSite)
    (π : Equiv.Perm (Fin n)) (i : Fin n) (k : Fin (j + 1)) :
    nextSite (fun k => (Fin.cons x V : Fin (j + 1) → Fin n → WaitSite) k i)
      (fun k => (Fin.cons x V : Fin (j + 1) → Fin n → WaitSite) k (π i)) k =
        (Fin.snoc V (x ∘ π) : Fin (j + 1) → Fin n → WaitSite) k i := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [nextSite]
  · have hk : ((k.castSucc : Fin (j + 1)) : ℕ) < j := k.isLt
    rw [nextSite, dite_eq_left hk, Fin.snoc_castSucc]
    exact congrFun (Fin.cons_succ (α := fun _ => Fin n → WaitSite) x V k) i

theorem pathWeight_eq (D : StepData v L h G₁ G₂) {j : ℕ} (π : Equiv.Perm (Fin n))
    (x : Fin n → WaitSite) (V : Fin j → Fin n → WaitSite) :
    links (fun z z' : Fin (j + 1) → WaitSite =>
        ∏ k, waitStep L h θ G₁ G₂ (z k) (nextSite z z' k)) π
          (fun i k => (Fin.cons x V : Fin (j + 1) → Fin n → WaitSite) k i) *
      ENNReal.ofReal (Real.exp (-h * ∑ k, siteEnergy v L m fun i =>
        (Fin.cons x V : Fin (j + 1) → Fin n → WaitSite) k i)) =
      ∏ k : Fin (j + 1), (wk D θ m n).1 ((Fin.cons x V : Fin (j + 1) → Fin n → WaitSite) k)
        ((Fin.snoc V (x ∘ π) : Fin (j + 1) → Fin n → WaitSite) k) := by
  simp_rw [wk_apply]
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
  · unfold links
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun i _ => ?_
    rw [nextSite_cons]

theorem measurable_nextSite {j : ℕ} (k : Fin (j + 1)) :
    Measurable fun p : (Fin (j + 1) → WaitSite) × (Fin (j + 1) → WaitSite) =>
      nextSite p.1 p.2 k := by
  unfold nextSite
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_weight (D : StepData v L h G₁ G₂) (j : ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable fun Z : Fin n → Fin (j + 1) → WaitSite =>
      links (fun z z' => ∏ k, waitStep L h θ G₁ G₂ (z k) (nextSite z z' k)) π Z *
        ENNReal.ofReal (Real.exp (-h * ∑ k, siteEnergy v L m fun i => Z i k)) := by
  refine Measurable.mul ?_ ?_
  · unfold links
    refine Finset.measurable_fun_prod _ fun i _ => Finset.measurable_fun_prod _ fun k _ => ?_
    have h1 : Measurable fun Z : Fin n → Fin (j + 1) → WaitSite => (Z i, Z (π i)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply (π i))
    have h2 := (measurable_nextSite k).comp h1
    exact measurable_comp₂ (measurable_waitStep D.hL D.hh D.hG₁ D.hG₂)
      ((measurable_pi_apply k).comp (measurable_pi_apply i)) h2
  · refine (Real.measurable_exp.comp (Measurable.const_mul
      (Finset.measurable_fun_sum _ fun k _ => ?_) (-h))).ennreal_ofReal
    exact (measurable_siteEnergy D.hv L m n).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply k).comp (measurable_pi_apply i))

/-- **The partition function as a sum of traces.** -/
theorem waitTrace_eq (D : StepData v L h G₁ G₂) (θ : ℝ) (m n j : ℕ) :
    waitTrace v L h θ G₁ G₂ m n j =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), permTrace π (kp (wk D θ m n) j) := by
  unfold waitTrace
  congr 1
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum _ fun π _ => measurable_weight D j π]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hm := measurable_weight (θ := θ) (m := m) D j π
  have hs : Measurable fun X : Fin (j + 1) → Fin n → WaitSite =>
      links (fun z z' => ∏ k, waitStep L h θ G₁ G₂ (z k) (nextSite z z' k)) π (fun i k => X k i) *
        ENNReal.ofReal (Real.exp (-h * ∑ k, siteEnergy v L m fun i => X k i)) :=
    hm.comp (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
      (measurable_pi_apply i).comp (measurable_pi_apply k))
  rw [Slab.lintegral_swap n (fun _ : Fin (j + 1) => waitMeasure L) hm,
    Unfold.lintegral_pi_cons (fun _ : Fin (j + 1) => siteM L n) hs, permTrace]
  refine lintegral_congr fun x => ?_
  rw [kp, rightProd_apply]
  exact lintegral_congr fun V => pathWeight_eq D π x V

/-! ### The step on special configurations -/

theorem siteEnergy_allIn (Q : Fin n → Plane) : siteEnergy v L m (allIn Q) = energy v L m Q := rfl

theorem siteEnergy_oneOut (R : Fin n → Plane) : siteEnergy v L m (oneOut R) = energy v L m R := by
  unfold siteEnergy pairSum
  have h1 : ∀ a : WaitSite, sitePair v L m (Sum.inr ()) a = 0 := fun a => by cases a <;> rfl
  have h2 : ∀ a : WaitSite, sitePair v L m a (Sum.inr ()) = 0 := fun a => by cases a <;> rfl
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, oneOut, Fin.cons_zero, Fin.cons_succ, h1, h2]
  simp only [ite_self, Finset.sum_const_zero, zero_add, Fin.succ_inj]
  rfl

theorem wk_allIn (D : StepData v L h G₁ G₂) (Q Q' : Fin n → Plane) :
    (wk D θ m n).1 (allIn Q) (allIn Q') = (gk D.hv L h m n).1 Q Q' := by
  rw [wk_apply, siteEnergy_allIn, gk_apply, freeT_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => waitStep_inl_inl D.hL D.hh _ _

theorem wk_oneOut (D : StepData v L h G₁ G₂) (R R' : Fin n → Plane) :
    (wk D θ m (n + 1)).1 (oneOut R) (oneOut R') = ENNReal.ofReal θ * (gk D.hv L h m n).1 R R' := by
  rw [wk_apply, siteEnergy_oneOut, gk_apply, freeT_apply, Fin.prod_univ_succ, mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun i _ => waitStep_inl_inl D.hL D.hh _ _

theorem wk_leave (D : StepData v L h G₁ G₂) (R : Fin n → Plane) (Q : Fin (n + 1) → Plane) :
    (wk D θ m (n + 1)).1 (oneOut R) (allIn Q) =
      startAmp L h G₂ (Q 0) * (gk D.hv L h m n).1 R (tailC Q) := by
  rw [wk_apply, siteEnergy_oneOut, gk_apply, freeT_apply, Fin.prod_univ_succ, mul_left_comm]
  congr 1
  · exact waitStep_inr_inl D.hL D.hh _
  · congr 1
    exact Finset.prod_congr rfl fun i _ => waitStep_inl_inl D.hL D.hh _ _

theorem wk_enter (D : StepData v L h G₁ G₂) (Q : Fin (n + 1) → Plane) (R : Fin n → Plane) :
    (wk D θ m (n + 1)).1 (allIn Q) (oneOut R) =
      wt v L h m Q * (G₁ (Q 0) * ENNReal.ofReal θ * (freeT L h n).1 (tailC Q) R) := by
  rw [wk_apply, siteEnergy_allIn, freeT_apply, Fin.prod_univ_succ]
  congr 2
  exact Finset.prod_congr rfl fun i _ => waitStep_inl_inl D.hL D.hh _ _

end BoseGas2D.Gas.WaitLower
