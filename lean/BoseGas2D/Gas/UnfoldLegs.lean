-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.UnfoldHeat

/-!
# Integrals over legs, and the weights of legs

Integrals over legs are split into an integral over the first (or the last) position and an integral
over the others. The weights of legs factorize accordingly.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Unfold

/-! ### Integrals over finite products -/

section Pi

variable {α : Type*} [MeasurableSpace α]

theorem lintegral_pi_cons {n : ℕ} (μ : Fin (n + 1) → Measure α) [∀ i, SigmaFinite (μ i)]
    {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂Measure.pi μ =
      ∫⁻ x, ∫⁻ w : Fin n → α, f (Fin.cons x w) ∂(Measure.pi fun i => μ i.succ) ∂μ 0 := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  have hm := hf.comp h.measurable
  simp only [Function.comp_def] at hm
  rw [← h.lintegral_comp hf, lintegral_prod _ hm.aemeasurable]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

theorem lintegral_pi_snoc {n : ℕ} (μ : Fin (n + 1) → Measure α) [∀ i, SigmaFinite (μ i)]
    {f : (Fin (n + 1) → α) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂Measure.pi μ =
      ∫⁻ w : Fin n → α, ∫⁻ x, f (Fin.snoc w x) ∂μ (Fin.last n)
        ∂(Measure.pi fun i => μ i.castSucc) := by
  have h := (measurePreserving_piFinSuccAbove μ (Fin.last n)).symm
  have hm := hf.comp h.measurable
  simp only [Function.comp_def] at hm
  rw [← h.lintegral_comp hf, lintegral_prod_symm _ hm.aemeasurable]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

theorem lintegral_pi_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (μ : ι → Measure α)
    (f : (ι → α) → ℝ≥0∞) (w₀ : ι → α) : ∫⁻ w, f w ∂Measure.pi μ = f w₀ := by
  have h : ∀ w, f w = f w₀ := fun w => congrArg f (Subsingleton.elim _ _)
  simp_rw [h]
  rw [lintegral_const, Measure.pi_empty_univ, mul_one]

/-- Families of points of a product space. -/
theorem lintegral_pi_prod {ι β S : Type*} [Fintype ι] [MeasurableSpace β] [MeasurableSpace S]
    {μ : Measure α} [SigmaFinite μ] {ν : Measure β} [SigmaFinite ν] {σ : Measure S} [SigmaFinite σ]
    {φ : α × β → S} (hφ : MeasurePreserving φ (μ.prod ν) σ) {f : (ι → S) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f w ∂(Measure.pi fun _ => σ) =
      ∫⁻ X : ι → α, ∫⁻ Q : ι → β, f (fun i => φ (X i, Q i)) ∂(Measure.pi fun _ => ν)
        ∂(Measure.pi fun _ => μ) := by
  have h1 := measurePreserving_pi (fun _ : ι => μ.prod ν) (fun _ => σ) fun _ => hφ
  have h2 := (measurePreserving_arrowProdEquivProdArrow α β ι (fun _ => μ) (fun _ => ν)).symm
  have h3 := h1.comp h2
  have hm : Measurable fun a => f (((fun a i => φ (a i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow α β ι).symm) a) := hf.comp h3.measurable
  rw [← h3.lintegral_comp hf, lintegral_prod _ hm.aemeasurable]
  rfl

theorem measurePreserving_cons {n : ℕ} (μ : Fin (n + 1) → Measure α) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α))
      ((μ 0).prod (Measure.pi fun i => μ i.succ)) (Measure.pi μ) := by
  have h := (measurePreserving_piFinSuccAbove μ 0).symm
  convert! h using 2 with p
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

@[fun_prop]
theorem measurable_cons {n : ℕ} {γ : Type*} [MeasurableSpace γ] {f : γ → α} {g : γ → Fin n → α}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => (Fin.cons (f c) (g c) : Fin (n + 1) → α) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using hf
  · simpa using measurable_pi_iff.1 hg i

@[fun_prop]
theorem measurable_snoc {n : ℕ} {γ : Type*} [MeasurableSpace γ] {f : γ → α} {g : γ → Fin n → α}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => (Fin.snoc (g c) (f c) : Fin (n + 1) → α) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using hf
  · simpa using measurable_pi_iff.1 hg i

end Pi

/-- A finite product of sums is a sum over all choices. -/
theorem prod_tsum {W : Type*} : ∀ {n : ℕ} (f : Fin n → W → ℝ≥0∞),
    ∏ i, ∑' u, f i u = ∑' u : Fin n → W, ∏ i, f i (u i)
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ => W).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, prod_tsum,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun u' => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-! ### The laws of the legs -/

instance sigmaFinite_plane : SigmaFinite (volume : Measure Plane) := inferInstance

instance sigmaFinite_path (j : ℕ) : SigmaFinite (volume : Measure (Fin j → Plane)) := inferInstance

instance sigmaFinite_family {ι : Type*} [Fintype ι] (j : ℕ) :
    SigmaFinite (volume : Measure (ι → Fin j → Plane)) := inferInstance

instance (L : ℝ) (j : ℕ) (k : Fin (j + 1)) :
    SigmaFinite (if k = 0 then volume.restrict (cell L) else volume : Measure Plane) := by
  split_ifs <;> infer_instance

instance (x : Plane) (j : ℕ) (k : Fin (j + 1)) :
    SigmaFinite (if k = 0 then Measure.dirac x else volume : Measure Plane) := by
  split_ifs <;> infer_instance

instance (L : ℝ) (j : ℕ) : SigmaFinite (planeLegs L j) := by unfold planeLegs; infer_instance

instance (L : ℝ) (j : ℕ) : SigmaFinite (cellLegs L j) := by unfold cellLegs; infer_instance

instance (x : Plane) (j : ℕ) : SigmaFinite (startLegs x j) := by unfold startLegs; infer_instance

theorem measurePreserving_planeLegs (L : ℝ) (j : ℕ) :
    MeasurePreserving (fun p : Plane × (Fin j → Plane) => (Fin.cons p.1 p.2 : Fin (j + 1) → Plane))
      ((volume.restrict (cell L)).prod volume) (planeLegs L j) := by
  have h := measurePreserving_cons
    (fun k : Fin (j + 1) => if k = 0 then volume.restrict (cell L) else (volume : Measure Plane))
  simpa [planeLegs, volume_pi] using h

theorem lintegral_planeLegs (L : ℝ) (j : ℕ) {f : (Fin (j + 1) → Plane) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂planeLegs L j = ∫⁻ x in cell L, ∫⁻ Q : Fin j → Plane, f (Fin.cons x Q) := by
  unfold planeLegs
  rw [lintegral_pi_cons _ hf]
  simp [volume_pi]

theorem lintegral_startLegs (x : Plane) (j : ℕ) {f : (Fin (j + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f w ∂startLegs x j = ∫⁻ Q : Fin j → Plane, f (Fin.cons x Q) := by
  unfold startLegs
  rw [lintegral_pi_cons _ hf]
  simp [volume_pi]

/-! ### The weights of the legs -/

theorem legKernel_split (q : Plane → ℝ) {j : ℕ} (w w' : Fin (j + 1) → Plane) :
    legKernel q w w' = (∏ k : Fin j, ENNReal.ofReal (q (w k.succ - w k.castSucc))) *
      ENNReal.ofReal (q (w' 0 - w (Fin.last j))) := by
  unfold legKernel
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hk : ((k.castSucc : Fin (j + 1)) : ℕ) < j := k.isLt
    rw [nextPoint, dite_eq_left hk]
    rfl
  · have hj : ¬((Fin.last j : Fin (j + 1)) : ℕ) < j := by simp
    rw [nextPoint, dite_eq_right hj]

theorem legKernel_cons (q : Plane → ℝ) {j : ℕ} (x : Plane) (w : Fin (j + 1) → Plane)
    (w' : Fin (j + 1 + 1) → Plane) (w'' : Fin (j + 1) → Plane) (h : w' 0 = w'' 0) :
    legKernel q (Fin.cons x w : Fin (j + 1 + 1) → Plane) w' =
      ENNReal.ofReal (q (w 0 - x)) * legKernel q w w'' := by
  rw [legKernel_split, legKernel_split, Fin.prod_univ_succ, h, ← mul_assoc]
  simp [← Fin.succ_last]

theorem liftKernel_eq (L h : ℝ) {j : ℕ} (u : Fin 2 → ℤ) (w w' : Fin (j + 1) → Plane) :
    liftKernel L h u w w' = legKernel (heat h) w fun _ => w' 0 + period L u := by
  rw [liftKernel, legKernel_split, legKernel_split]

theorem measurable_legKernel {γ : Type*} [MeasurableSpace γ] {q : Plane → ℝ}
    (hq : Measurable fun z => ENNReal.ofReal (q z)) {j : ℕ} {f g : γ → Fin (j + 1) → Plane}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun c => legKernel q (f c) (g c) := by
  simp_rw [legKernel_split]
  refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => hq.comp ?_) (hq.comp ?_) <;> fun_prop

@[fun_prop]
theorem measurable_legKernel_heat {γ : Type*} [MeasurableSpace γ] (h : ℝ) {j : ℕ}
    {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => legKernel (heat h) (f c) (g c) :=
  measurable_legKernel (by fun_prop) hf hg

@[fun_prop]
theorem measurable_liftKernel {γ : Type*} [MeasurableSpace γ] (L h : ℝ) (u : Fin 2 → ℤ) {j : ℕ}
    {f g : γ → Fin (j + 1) → Plane} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun c => liftKernel L h u (f c) (g c) := by
  simp_rw [liftKernel_eq]
  fun_prop

/-- The sum over the lifts of the link folds the last step only. -/
theorem tsum_liftKernel {L h : ℝ} (hL : 0 < L) (hh : 0 < h) {j : ℕ} (w w' : Fin (j + 1) → Plane) :
    ∑' u, liftKernel L h u w w' =
      (∏ k : Fin j, ENNReal.ofReal (heat h (w k.succ - w k.castSucc))) *
        ENNReal.ofReal (periodicHeat L h (w' 0 - w (Fin.last j))) := by
  simp_rw [liftKernel_eq, legKernel_split]
  rw [ENNReal.tsum_mul_left, ofReal_periodicHeat hL hh]
  simp_rw [add_sub_right_comm]

/-! ### The interaction -/

theorem torusNorm_nonneg (L : ℝ) (z : Plane) : 0 ≤ torusNorm L z :=
  Real.iInf_nonneg fun _ => norm_nonneg _

theorem torusNorm_add_period (L : ℝ) (z : Plane) (u : Fin 2 → ℤ) :
    torusNorm L (z + period L u) = torusNorm L z := by
  unfold torusNorm
  refine (Equiv.addLeft u).iInf_congr fun u' => ?_
  rw [Equiv.coe_addLeft, period_add, add_assoc]

@[fun_prop]
theorem measurable_torusNorm (L : ℝ) : Measurable (torusNorm L) := by
  unfold torusNorm
  exact Measurable.iInf fun u => by fun_prop

/-- The truncated pair potential on the torus. -/
theorem measurable_pair {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable fun z : Plane => (min (v (torusNorm L z)) m).toReal := by fun_prop

theorem measurable_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] : Measurable (energy v L m : (ι → Plane) → ℝ) := by
  unfold energy
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_) _
  split_ifs
  · fun_prop
  · exact (measurable_pair hv L m).comp (by fun_prop)

theorem energy_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → Plane) : 0 ≤ energy v L m X := by
  unfold energy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- The energy of a family of legs is the sum over the time grid of the energies of the
configurations. -/
theorem pairSum_legEnergy (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ℕ} (w : ι → Fin (j + 1) → Plane) :
    pairSum (legEnergy v L h m) w = h * ∑ k, energy v L m fun i => w i k := by
  have h1 : ∀ i i' : ι, (if i = i' then 0 else legEnergy v L h m (w i) (w i')) =
      ∑ k, h * if i = i' then 0 else (min (v (torusNorm L (w i k - w i' k))) m).toReal := by
    intro i i'
    split_ifs
    · simp
    · rw [legEnergy, Finset.mul_sum]
  have h2 : ∀ g : ι → ι → Fin (j + 1) → ℝ,
      ∑ i, ∑ i', ∑ k, g i i' k = ∑ k, ∑ i, ∑ i', g i i' k := by
    intro g
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  unfold pairSum energy
  simp only [h1]
  rw [h2]
  simp only [← Finset.mul_sum]
  ring

theorem measurable_pairSum {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {j : ℕ} :
    Measurable (pairSum (legEnergy v L h m) : (ι → Fin (j + 1) → Plane) → ℝ) := by
  have h1 : (pairSum (legEnergy v L h m) : (ι → Fin (j + 1) → Plane) → ℝ) =
      fun w => h * ∑ k, energy v L m fun i => w i k := funext fun w => pairSum_legEnergy v L h m w
  rw [h1]
  refine Measurable.const_mul (Finset.measurable_fun_sum _ fun k _ =>
    (measurable_energy hv L m).comp ?_) _
  fun_prop

/-- The interaction of legs is periodic in every position. -/
theorem pairSum_add_period (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : ℕ} (w : ι → Fin (j + 1) → Plane) (c : ι → Fin (j + 1) → Fin 2 → ℤ) :
    pairSum (legEnergy v L h m) (fun i k => w i k + period L (c i k)) =
      pairSum (legEnergy v L h m) w := by
  unfold pairSum legEnergy
  have h1 : ∀ i i' k, torusNorm L (w i k + period L (c i k) - (w i' k + period L (c i' k))) =
      torusNorm L (w i k - w i' k) := by
    intro i i' k
    rw [← torusNorm_add_period L (w i k - w i' k) (c i k - c i' k), period_sub]
    congr 1
    abel
  simp_rw [h1]

end BoseGas2D.Gas.Unfold
