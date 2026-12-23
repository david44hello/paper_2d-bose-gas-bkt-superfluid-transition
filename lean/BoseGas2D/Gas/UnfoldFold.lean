-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldLegs

/-!
# Folding of legs in the plane to the torus

The positions of a leg are folded one after the other, from the last to the first, and then the legs
one after the other.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Unfold

/-- The inner steps of a leg. -/
theorem prod_steps_snoc (q : Plane → ℝ) {j : ℕ} (w : Fin (j + 1) → Plane) (x : Plane) :
    ∏ k : Fin (j + 1), ENNReal.ofReal (q ((Fin.snoc w x : Fin (j + 1 + 1) → Plane) k.succ -
        (Fin.snoc w x : Fin (j + 1 + 1) → Plane) k.castSucc)) =
      (∏ k : Fin j, ENNReal.ofReal (q (w k.succ - w k.castSucc))) *
        ENNReal.ofReal (q (x - w (Fin.last j))) := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem lintegral_planeLegs_snoc (L : ℝ) (j : ℕ) {f : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ w, f w ∂planeLegs L (j + 1) =
      ∫⁻ w, (∫⁻ x, f (Fin.snoc w x)) ∂planeLegs L j := by
  unfold planeLegs
  rw [lintegral_pi_snoc _ hf]
  simp [Fin.last_pos.ne']

theorem lintegral_cellLegs_snoc (L : ℝ) (j : ℕ) {f : (Fin (j + 1 + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ w, f w ∂cellLegs L (j + 1) =
      ∫⁻ w, (∫⁻ x in cell L, f (Fin.snoc w x)) ∂cellLegs L j := by
  unfold cellLegs
  rw [lintegral_pi_snoc _ hf]

theorem measurable_steps {q : Plane → ℝ} (hq : Measurable fun z => ENNReal.ofReal (q z)) (j : ℕ) :
    Measurable fun w : Fin (j + 1) → Plane =>
      ∏ k : Fin j, ENNReal.ofReal (q (w k.succ - w k.castSucc)) :=
  Finset.measurable_fun_prod _ fun k _ => hq.comp (by fun_prop)

/-- Folding of one leg, against a function that is periodic in every position. -/
theorem fold_leg {L h : ℝ} (hL : 0 < L) (hh : 0 < h) : ∀ (j : ℕ) {G : (Fin (j + 1) → Plane) → ℝ≥0∞}
    (_ : Measurable G)
    (_ : ∀ (c : Fin (j + 1) → Fin 2 → ℤ) w, G (fun k => w k + period L (c k)) = G w),
    ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * G w ∂planeLegs L j =
      ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (periodicHeat L h (w k.succ - w k.castSucc))) * G w
        ∂cellLegs L j
  | 0, G, _, _ => by
    have h0 : planeLegs L 0 = cellLegs L 0 := by
      unfold planeLegs cellLegs
      congr 1
      funext k
      rw [show k = 0 from Fin.fin_one_eq_zero k, ite_eq_left rfl]
    rw [h0]
    simp
  | j + 1, G, hG, hp => by
    have hq := measurable_ofReal_periodicHeat hL hh
    rw [lintegral_planeLegs_snoc _ _ (measurable_mul (measurable_steps (by fun_prop) _) hG),
      lintegral_cellLegs_snoc _ _ (measurable_mul (measurable_steps hq _) hG)]
    have hGs : Measurable fun p : (Fin (j + 1) → Plane) × Plane =>
        G (Fin.snoc p.1 p.2 : Fin (j + 1 + 1) → Plane) :=
      hG.comp (measurable_snoc measurable_snd measurable_fst)
    -- the function of the first positions after the last one is folded
    set G' : (Fin (j + 1) → Plane) → ℝ≥0∞ := fun w => ∫⁻ x in cell L,
      ENNReal.ofReal (periodicHeat L h (x - w (Fin.last j))) *
        G (Fin.snoc w x : Fin (j + 1 + 1) → Plane) with hG'
    have hG'm : Measurable G' := by
      refine Measurable.lintegral_prod_right' (f := fun p : (Fin (j + 1) → Plane) × Plane =>
        ENNReal.ofReal (periodicHeat L h (p.2 - p.1 (Fin.last j))) *
          G (Fin.snoc p.1 p.2 : Fin (j + 1 + 1) → Plane)) ?_
      exact (hq.comp (by fun_prop)).mul hGs
    have hsn : ∀ (w : Fin (j + 1) → Plane) (x : Plane) (c : Fin (j + 1) → Fin 2 → ℤ)
        (c' : Fin 2 → ℤ), G (Fin.snoc (fun k => w k + period L (c k)) (x + period L c') :
          Fin (j + 1 + 1) → Plane) = G (Fin.snoc w x : Fin (j + 1 + 1) → Plane) := by
      intro w x c c'
      rw [← hp (Fin.snoc c c' : Fin (j + 1 + 1) → Fin 2 → ℤ) (Fin.snoc w x)]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
    have hG'p : ∀ (c : Fin (j + 1) → Fin 2 → ℤ) w, G' (fun k => w k + period L (c k)) = G' w := by
      intro c w
      refine lintegral_congr fun x => ?_
      have h1 := hsn w x c 0
      rw [period_zero, add_zero] at h1
      rw [h1, ← periodicHeat_add_period L h (x - w (Fin.last j)) (-c (Fin.last j)), period_neg]
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - w (Fin.last j))]
    have hstep : ∀ w : Fin (j + 1) → Plane,
        ∫⁻ x, ENNReal.ofReal (heat h (x - w (Fin.last j))) *
          G (Fin.snoc w x : Fin (j + 1 + 1) → Plane) = G' w := by
      intro w
      refine lintegral_heat_fold hL hh _ (hGs.comp (measurable_const.prodMk measurable_id)) ?_
      intro x u
      have h1 := hsn w x (fun _ => 0) u
      simpa [period_zero] using h1
    have hGw : ∀ w : Fin (j + 1) → Plane,
        Measurable fun x => G (Fin.snoc w x : Fin (j + 1 + 1) → Plane) := fun w =>
      hGs.comp (measurable_const.prodMk measurable_id)
    calc _ = ∫⁻ w, (∏ k : Fin j, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) * G' w
          ∂planeLegs L j := by
          refine lintegral_congr fun w => ?_
          simp_rw [prod_steps_snoc, mul_assoc]
          rw [lintegral_const_mul _ (measurable_mul (by fun_prop) (hGw w)), hstep]
      _ = _ := fold_leg hL hh j hG'm hG'p
      _ = _ := by
          refine lintegral_congr fun w => ?_
          simp_rw [prod_steps_snoc, mul_assoc]
          have h1 : Measurable fun x =>
              ENNReal.ofReal (periodicHeat L h (x - w (Fin.last j))) := hq.comp (by fun_prop)
          rw [lintegral_const_mul _ (measurable_mul h1 (hGw w))]

/-- If a change of measure and weight is allowed against all functions that are invariant under the
maps `act c`, then it is allowed for several variables at once. -/
theorem fold_family {S A : Type*} [MeasurableSpace S] (act : A → S → S) (e : A)
    (he : ∀ w, act e w = w) {ν ν' : Measure S} [SigmaFinite ν] [SigmaFinite ν'] {D D' : S → ℝ≥0∞}
    (hD : Measurable D) (hD' : Measurable D')
    (hfold : ∀ G : S → ℝ≥0∞, Measurable G → (∀ c w, G (act c w) = G w) →
      ∫⁻ w, D w * G w ∂ν = ∫⁻ w, D' w * G w ∂ν') :
    ∀ (n : ℕ) {G : (Fin n → S) → ℝ≥0∞} (_ : Measurable G)
      (_ : ∀ (c : Fin n → A) w, G (fun i => act (c i) (w i)) = G w),
      ∫⁻ w, (∏ i, D (w i)) * G w ∂(Measure.pi fun _ => ν) =
        ∫⁻ w, (∏ i, D' (w i)) * G w ∂(Measure.pi fun _ => ν')
  | 0, G, _, _ => by
    rw [lintegral_pi_isEmpty _ _ Fin.elim0, lintegral_pi_isEmpty _ _ Fin.elim0]
    simp
  | n + 1, G, hG, hp => by
    have hprod : ∀ {E : S → ℝ≥0∞} (_ : Measurable E) (m : ℕ),
        Measurable fun w : Fin m → S => ∏ i, E (w i) := fun hE m =>
      Finset.measurable_fun_prod _ fun i _ => hE.comp (measurable_pi_apply i)
    have hGc : Measurable fun p : S × (Fin n → S) => G (Fin.cons p.1 p.2) :=
      hG.comp (measurable_cons measurable_fst measurable_snd)
    have hGx : ∀ x, Measurable fun w : Fin n → S => G (Fin.cons x w) := fun x =>
      hGc.comp (measurable_const.prodMk measurable_id)
    have hcons : ∀ (c₀ : A) (c : Fin n → A) (x : S) (w : Fin n → S),
        G (Fin.cons (act c₀ x) fun i => act (c i) (w i)) = G (Fin.cons x w) := by
      intro c₀ c x w
      rw [← hp (Fin.cons c₀ c : Fin (n + 1) → A) (Fin.cons x w)]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [lintegral_pi_cons _ (measurable_mul (hprod hD _) hG),
      lintegral_pi_cons _ (measurable_mul (hprod hD' _) hG)]
    simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    calc _ = ∫⁻ x, D x * ∫⁻ w : Fin n → S, (∏ i, D' (w i)) * G (Fin.cons x w)
          ∂(Measure.pi fun _ => ν') ∂ν := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_mul (hprod hD _) (hGx x)),
            fold_family act e he hD hD' hfold n (hGx x) fun c w => ?_]
          have h1 := hcons e c x w
          rwa [he] at h1
      _ = ∫⁻ x, D' x * ∫⁻ w : Fin n → S, (∏ i, D' (w i)) * G (Fin.cons x w)
          ∂(Measure.pi fun _ => ν') ∂ν' := by
          refine hfold _ ?_ fun c x => ?_
          · exact Measurable.lintegral_prod_right' (f := fun p : S × (Fin n → S) =>
              (∏ i, D' (p.2 i)) * G (Fin.cons p.1 p.2))
              (((hprod hD' n).comp measurable_snd).mul hGc)
          · refine lintegral_congr fun w => ?_
            have h1 := hcons c (fun _ => e) x w
            simp_rw [he] at h1
            rw [h1]
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_const_mul _ (measurable_mul (hprod hD' _) (hGx x))]

/-- The weights of the links split into the weights of the inner steps and of the closing steps. -/
theorem sum_links_split {S : Type*} {n : ℕ} {M c : S → S → ℝ≥0∞} {D : S → ℝ≥0∞}
    (hM : ∀ w w', M w w' = D w * c w w') (w : Fin n → S) :
    ∑ π : Equiv.Perm (Fin n), links M π w =
      (∏ i, D (w i)) * ∑ π : Equiv.Perm (Fin n), links c π w := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp_rw [links, hM]
  rw [Finset.prod_mul_distrib]

theorem part_planeLegs_eq (v : ℝ → ℝ≥0∞) (hv : Measurable v) {L h : ℝ} (hL : 0 < L)
    (hh : 0 < h) (m j n : ℕ) :
    part (planeLegs L j) (fun w w' => ∑' u, liftKernel L h u w w') (legEnergy v L h m) n =
      part (cellLegs L j) (legKernel (periodicHeat L h)) (legEnergy v L h m) n := by
  have hq := measurable_ofReal_periodicHeat hL hh
  set c : (Fin (j + 1) → Plane) → (Fin (j + 1) → Plane) → ℝ≥0∞ := fun w w' =>
    ENNReal.ofReal (periodicHeat L h (w' 0 - w (Fin.last j))) with hc
  have hcp : ∀ (a a' : Fin (j + 1) → Fin 2 → ℤ) (w w' : Fin (j + 1) → Plane),
      c (fun k => w k + period L (a k)) (fun k => w' k + period L (a' k)) = c w w' := by
    intro a a' w w'
    simp only [hc]
    rw [← periodicHeat_add_period L h (w' 0 - w (Fin.last j)) (a' 0 - a (Fin.last j)), period_sub]
    congr 2
    abel
  unfold part
  congr 1
  simp_rw [sum_links_split (tsum_liftKernel hL hh), sum_links_split (legKernel_split _), mul_assoc]
  refine fold_family (fun (a : Fin (j + 1) → Fin 2 → ℤ) (w : Fin (j + 1) → Plane) k =>
    w k + period L (a k)) (fun _ => 0) (fun w => by simp [period_zero])
    (measurable_steps (by fun_prop) j) (measurable_steps hq j)
    (fun G hG hp => fold_leg hL hh j hG hp) n ?_ fun a w => ?_
  · refine (Finset.measurable_fun_sum _ fun π _ => ?_).mul
      (Real.measurable_exp.comp (measurable_pairSum hv L h m).neg).ennreal_ofReal
    exact Finset.measurable_fun_prod _ fun i _ => hq.comp (by fun_prop)
  · rw [pairSum_add_period]
    congr 1
    refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun i _ => ?_
    exact hcp (a i) (a (π i)) (w i) (w (π i))

end BoseGas2D.Gas.Unfold
