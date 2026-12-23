-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
public import BoseGas2D.Gas.SlabConfig
public import BoseGas2D.Gas.GasLimitKernels
public import BoseGas2D.Gas.UnfoldFold

/-!
# Legs as paths of configurations, and the rotation of the time

A family of legs is a path of configurations. The weight of a path is a product over its steps. The
closing step commutes with the others, and the weight is invariant under lattice shifts, so the period
may begin at any time of the grid.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.Slab

open Unfold

variable {n : ℕ} {L h : ℝ}

/-- The first configuration lies in the cell, the others in the plane. -/
def pathM (L : ℝ) (n j : ℕ) : Measure (Fin (j + 1) → Fin n → Plane) :=
  Measure.pi fun k => if k = 0 then cellConf L n else volume

instance (k : ℕ) (i : Fin (k + 1)) :
    SigmaFinite (if i = 0 then cellConf L n else volume : Measure (Fin n → Plane)) := by
  split_ifs <;> infer_instance

instance (j : ℕ) : SigmaFinite (pathM L n j) := by unfold pathM; infer_instance

instance (j : ℕ) : SigmaFinite (volume : Measure (Fin j → Fin n → Plane)) := inferInstance

/-- The inner steps of a path. -/
def steps (h : ℝ) {j : ℕ} (X : Fin (j + 1) → Fin n → Plane) : ℝ≥0∞ :=
  ∏ k : Fin j, stepK h (X k.castSucc) (X k.succ)

/-- The weight of a closed path with the factor `E k` at the time `k`. -/
def pathWeight (L h : ℝ) (E : ℕ → (Fin n → Plane) → ℝ≥0∞) {j : ℕ}
    (X : Fin (j + 1) → Fin n → Plane) : ℝ≥0∞ :=
  steps h X * closeK L h (X (Fin.last j)) (X 0) * ∏ k : Fin (j + 1), E k (X k)

theorem measurable_steps' (h : ℝ) (j : ℕ) :
    Measurable (steps (n := n) h : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞) := by
  unfold steps
  exact Finset.measurable_fun_prod _ fun k _ => by fun_prop

theorem measurable_factors {E : ℕ → (Fin n → Plane) → ℝ≥0∞} (hE : ∀ k, Measurable (E k)) (j : ℕ) :
    Measurable fun X : Fin (j + 1) → Fin n → Plane => ∏ k : Fin (j + 1), E k (X k) :=
  Finset.measurable_fun_prod _ fun k _ => (hE k).comp (measurable_pi_apply k)

theorem measurable_pathWeight (hL : 0 < L) (hh : 0 < h) {E : ℕ → (Fin n → Plane) → ℝ≥0∞}
    (hE : ∀ k, Measurable (E k)) (j : ℕ) :
    Measurable fun X : Fin (j + 1) → Fin n → Plane => pathWeight L h E X := by
  unfold pathWeight
  exact ((measurable_steps' h j).mul (measurable_closeK hL hh (measurable_pi_apply _)
    (measurable_pi_apply _))).mul (measurable_factors hE j)

/-! ### Potentials -/

theorem _root_.BoseGas2D.Gas.IsPotential.isInv_exp {V : (Fin n → Plane) → ℝ} (hV : IsPotential L V)
    (c : ℝ) : IsInv L fun X => ENNReal.ofReal (Real.exp (c * V X)) := by
  intro π u X
  have h1 : V (act L π u X) = V X := (hV.periodic (X ∘ π) u).trans (hV.symm π X)
  simp only [h1]

theorem _root_.BoseGas2D.Gas.IsPotential.measurable_exp {V : (Fin n → Plane) → ℝ}
    (hV : IsPotential L V) (c : ℝ) : Measurable fun X => ENNReal.ofReal (Real.exp (c * V X)) :=
  (Real.measurable_exp.comp (hV.measurable.const_mul c)).ennreal_ofReal

theorem isPotential_energy {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    IsPotential L (energy v L m : (Fin n → Plane) → ℝ) where
  measurable := Unfold.measurable_energy hv L m
  bounded := Limit.exists_energy_le v L m
  periodic X u := by
    unfold energy
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [add_sub_add_comm, ← Unfold.period_sub, torusNorm_add_period]
  symm π X := by
    unfold energy
    congr 1
    rw [← Equiv.sum_comp π fun i => ∑ k, if i = k then 0 else
      (min (v (torusNorm L (X i - X k))) m).toReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp π fun k => if π i = k then 0 else
      (min (v (torusNorm L (X (π i) - X k))) m).toReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [EmbeddingLike.apply_eq_iff_eq, Function.comp_apply]

/-! ### Exchange of particles and times -/

theorem lintegral_swap {α : Type*} [MeasurableSpace α] (n : ℕ) : ∀ {m : ℕ} (μ : Fin m → Measure α)
    [∀ k, SigmaFinite (μ k)] {f : (Fin n → Fin m → α) → ℝ≥0∞} (_ : Measurable f),
    ∫⁻ w, f w ∂(Measure.pi fun _ : Fin n => Measure.pi μ) =
      ∫⁻ X : Fin m → Fin n → α, f (fun i k => X k i) ∂(Measure.pi fun k => Measure.pi fun _ => μ k)
  | 0, μ, _, f, _ => by
    have h1 : ∀ w : Fin n → Fin 0 → α, f w = f fun _ => Fin.elim0 := fun w =>
      congrArg f (Subsingleton.elim _ _)
    simp_rw [h1]
    rw [lintegral_const, lintegral_const, Measure.pi_univ, Measure.pi_univ]
    simp
  | m + 1, μ, _, f, hf => by
    have hs : Measurable fun X : Fin (m + 1) → Fin n → α => f fun i k => X k i :=
      hf.comp (by fun_prop)
    have hc : ∀ X : Fin n → α, Measurable fun Q : Fin n → Fin m → α =>
        f fun i => (Fin.cons (X i) (Q i) : Fin (m + 1) → α) := fun X =>
      hf.comp (measurable_pi_iff.2 fun i => measurable_cons measurable_const (measurable_pi_apply i))
    rw [lintegral_pi_prod (measurePreserving_cons μ) hf, lintegral_pi_cons _ hs]
    refine lintegral_congr fun X => ?_
    rw [lintegral_swap n (fun k => μ k.succ) (hc X)]
    refine lintegral_congr fun Y => ?_
    congr 1
    funext i k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- Families of legs as paths of configurations. -/
theorem lintegral_legs (L : ℝ) (j : ℕ) {f : (Fin n → Fin (j + 1) → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ w, f w ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ X, f (fun i k => X k i) ∂pathM L n j := by
  unfold planeLegs pathM
  rw [lintegral_swap n _ hf]
  congr 2
  funext k
  split_ifs
  · rfl
  · rfl

theorem lintegral_pathM_cons (L : ℝ) (j : ℕ) {f : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ X, f X ∂pathM L n j =
      ∫⁻ X, (∫⁻ Y : Fin j → Fin n → Plane, f (Fin.cons X Y)) ∂cellConf L n := by
  unfold pathM
  rw [lintegral_pi_cons _ hf]
  simp [volume_pi]

theorem lintegral_pathM_snoc (L : ℝ) (j : ℕ) {f : (Fin (j + 1 + 1) → Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ X, f X ∂pathM L n (j + 1) =
      ∫⁻ Y, (∫⁻ Z, f (Fin.snoc Y Z)) ∂pathM L n j := by
  unfold pathM
  rw [lintegral_pi_snoc _ hf]
  simp [Fin.last_pos.ne']

/-! ### The weight of the paths -/

theorem steps_cons (h : ℝ) {j : ℕ} (Z : Fin n → Plane) (Y : Fin (j + 1) → Fin n → Plane) :
    steps h (Fin.cons Z Y : Fin (j + 1 + 1) → Fin n → Plane) = stepK h Z (Y 0) * steps h Y := by
  unfold steps
  rw [Fin.prod_univ_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc]

theorem steps_snoc (h : ℝ) {j : ℕ} (Y : Fin (j + 1) → Fin n → Plane) (Z : Fin n → Plane) :
    steps h (Fin.snoc Y Z : Fin (j + 1 + 1) → Fin n → Plane) =
      steps h Y * stepK h (Y (Fin.last j)) Z := by
  unfold steps
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

theorem steps_shift (h : ℝ) {j : ℕ} (u : Fin n → Fin 2 → ℤ) (Y : Fin (j + 1) → Fin n → Plane) :
    steps h (fun k => act L 1 u (Y k)) = steps h Y := by
  unfold steps
  simp_rw [stepK_act]

theorem legsWeight_eq {v : ℝ → ℝ≥0∞} {T : ℝ} (hL : 0 < L) (m : ℕ) {j : ℕ}
    (hh : 0 < 1 / T / ((j : ℝ) + 1)) (w : Legs n j) :
    legsWeight v L T m w = pathWeight L (1 / T / (j + 1)) (fun _ X =>
      ENNReal.ofReal (Real.exp (-(1 / T / (j + 1)) * energy v L m X))) fun k i => w i k := by
  unfold legsWeight pathWeight
  rw [sum_links_split (tsum_liftKernel hL hh), pairSum_legEnergy]
  congr 1
  · congr 1
    unfold steps stepK
    exact Finset.prod_comm
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum, neg_mul]

/-! ### Rotation -/

/-- Paths of all configurations, unfolded in the first one. -/
theorem lintegral_paths_eq (hL : 0 < L) (j : ℕ) {f : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ Y, f Y =
      ∑' u : Fin n → Fin 2 → ℤ, ∫⁻ Y, f (fun k => act L 1 u (Y k)) ∂pathM L n j := by
  have hc : Measurable fun p : (Fin n → Plane) × (Fin j → Fin n → Plane) =>
      f (Fin.cons p.1 p.2) := hf.comp (measurable_cons measurable_fst measurable_snd)
  rw [volume_pi, lintegral_pi_cons _ hf, lintegral_conf_eq hL (hc.lintegral_prod_right')]
  refine tsum_congr fun u => ?_
  have hs : Measurable fun Y : Fin (j + 1) → Fin n → Plane => f fun k => act L 1 u (Y k) :=
    hf.comp (measurable_pi_iff.2 fun k => by fun_prop)
  rw [lintegral_pathM_cons L j hs]
  refine lintegral_congr fun X => ?_
  have hp := measurePreserving_pi (fun _ : Fin j => (volume : Measure (Fin n → Plane)))
    (fun _ => volume) fun _ => measurePreserving_act L 1 u
  have hX : Measurable fun Y : Fin j → Fin n → Plane =>
      f (Fin.cons (act L 1 u X) Y) := hc.comp (measurable_const.prodMk measurable_id)
  rw [← hp.lintegral_comp hX, volume_pi]
  refine lintegral_congr fun Y => ?_
  congr 1
  funext k
  refine Fin.cases ?_ (fun k => ?_) k <;> simp

theorem act_neg (u : Fin n → Fin 2 → ℤ) (X : Fin n → Plane) : act L 1 u (act L 1 (-u) X) = X := by
  funext i
  simp [act, Unfold.period_neg]

/-- The cell may be moved from one configuration to another. -/
theorem lintegral_exchange (hL : 0 < L) (j : ℕ)
    {f : (Fin n → Plane) → (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f))
    (hi : ∀ (u : Fin n → Fin 2 → ℤ) Z Y, f (act L 1 u Z) (fun k => act L 1 u (Y k)) = f Z Y) :
    ∫⁻ Z, (∫⁻ Y, f Z Y) ∂cellConf L n = ∫⁻ Y, (∫⁻ Z, f Z Y) ∂pathM L n j := by
  have h1 : ∀ Z, ∫⁻ Y, f Z Y = ∑' u : Fin n → Fin 2 → ℤ,
      ∫⁻ Y, f (act L 1 (-u) Z) Y ∂pathM L n j := by
    intro Z
    have hZ : Measurable fun Y => f Z Y := hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_paths_eq hL j hZ]
    refine tsum_congr fun u => lintegral_congr fun Y => ?_
    conv_lhs => rw [← act_neg (L := L) u Z]
    exact hi u _ Y
  have h2 : ∀ Y, ∫⁻ Z, f Z Y = ∑' u : Fin n → Fin 2 → ℤ,
      ∫⁻ Z, f (act L 1 u Z) Y ∂cellConf L n := fun Y =>
    lintegral_conf_eq hL (hf.comp (measurable_id.prodMk measurable_const))
  have hm : ∀ u : Fin n → Fin 2 → ℤ, Measurable
      fun p : (Fin n → Plane) × (Fin (j + 1) → Fin n → Plane) => f (act L 1 u p.1) p.2 := fun u =>
    hf.comp (((measurable_act L 1 u).comp measurable_fst).prodMk measurable_snd)
  simp_rw [h1, h2]
  rw [lintegral_tsum fun u => ((hm (-u)).lintegral_prod_right' (ν := pathM L n j)).aemeasurable,
    lintegral_tsum fun u => ((hm u).lintegral_prod_left' (μ := cellConf L n)).aemeasurable,
    ← (Equiv.neg (Fin n → Fin 2 → ℤ)).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Equiv.neg_apply, neg_neg]
  exact lintegral_lintegral_swap (hm u).aemeasurable

/-- **Rotation by one step** for functions of all configurations but one. -/
theorem lintegral_rotate_one (hL : 0 < L) (hh : 0 < h) {E : (Fin n → Plane) → ℝ≥0∞}
    (hE : Measurable E) (hEi : IsInv L E) (j : ℕ) {G : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞}
    (hG : Measurable G) (hGi : ∀ (u : Fin n → Fin 2 → ℤ) Y, G (fun k => act L 1 u (Y k)) = G Y) :
    ∫⁻ X : Fin (j + 1 + 1) → Fin n → Plane,
        pathWeight L h (fun _ => E) X * G (fun k => X k.succ) ∂pathM L n (j + 1) =
      ∫⁻ X : Fin (j + 1 + 1) → Fin n → Plane,
        pathWeight L h (fun _ => E) X * G (fun k => X k.castSucc) ∂pathM L n (j + 1) := by
  have hW := measurable_pathWeight hL hh (E := fun _ => E) (fun _ => hE) (j + 1)
  have hm1 : Measurable fun X : Fin (j + 1 + 1) → Fin n → Plane =>
      pathWeight L h (fun _ => E) X * G (fun k => X k.succ) :=
    hW.mul (hG.comp (by fun_prop))
  have hm2 : Measurable fun X : Fin (j + 1 + 1) → Fin n → Plane =>
      pathWeight L h (fun _ => E) X * G (fun k => X k.castSucc) :=
    hW.mul (hG.comp (by fun_prop))
  rw [lintegral_pathM_cons L (j + 1) hm1, lintegral_pathM_snoc L j hm2]
  -- the weight of the remaining configurations
  set R : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞ := fun Y =>
    steps h Y * (∏ k : Fin (j + 1), E (Y k)) * G Y with hR
  have hRm : Measurable R :=
    ((measurable_steps' h j).mul (measurable_factors (E := fun _ => E) (fun _ => hE) j)).mul hG
  have hRi : ∀ (u : Fin n → Fin 2 → ℤ) Y, R (fun k => act L 1 u (Y k)) = R Y := by
    intro u Y
    simp only [hR]
    rw [steps_shift, hGi]
    simp_rw [hEi 1 u]
  have h1 : ∀ (Z : Fin n → Plane) (Y : Fin (j + 1) → Fin n → Plane),
      pathWeight L h (fun _ => E) (Fin.cons Z Y : Fin (j + 1 + 1) → Fin n → Plane) *
        G (fun k => (Fin.cons Z Y : Fin (j + 1 + 1) → Fin n → Plane) k.succ) =
      E Z * stepK h Z (Y 0) * closeK L h (Y (Fin.last j)) Z * R Y := by
    intro Z Y
    unfold pathWeight
    rw [steps_cons, Fin.prod_univ_succ, ← Fin.succ_last]
    simp only [Fin.cons_zero, Fin.cons_succ, hR]
    ring
  have h2 : ∀ (Y : Fin (j + 1) → Fin n → Plane) (Z : Fin n → Plane),
      pathWeight L h (fun _ => E) (Fin.snoc Y Z : Fin (j + 1 + 1) → Fin n → Plane) *
        G (fun k => (Fin.snoc Y Z : Fin (j + 1 + 1) → Fin n → Plane) k.castSucc) =
      E Z * stepK h (Y (Fin.last j)) Z * closeK L h Z (Y 0) * R Y := by
    intro Y Z
    unfold pathWeight
    rw [steps_snoc, Fin.prod_univ_castSucc, ← Fin.castSucc_zero]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hR]
    ring
  simp_rw [h1, h2]
  rw [lintegral_exchange hL j]
  · refine lintegral_congr fun Y => ?_
    have hc1 : Measurable fun Z => E Z * stepK h Z (Y 0) * closeK L h (Y (Fin.last j)) Z :=
      (hE.mul (by fun_prop)).mul (measurable_closeK hL hh measurable_const measurable_id)
    have hc2 : Measurable fun Z => E Z * stepK h (Y (Fin.last j)) Z * closeK L h Z (Y 0) :=
      (hE.mul (by fun_prop)).mul (measurable_closeK hL hh measurable_id measurable_const)
    rw [lintegral_mul_const _ hc1, lintegral_mul_const _ hc2, lintegral_step_closeK hL hh _ _ hE hEi]
  · refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) (hRm.comp measurable_snd)
    · exact hE.comp measurable_fst
    · fun_prop
    · exact measurable_closeK hL hh (by fun_prop) (by fun_prop)
  · intro u Z Y
    have h3 : closeK L h (act L 1 u (Y (Fin.last j))) (act L 1 u Z) =
        closeK L h (Y (Fin.last j)) Z :=
      (closeK_act_left h _ 1 u _).trans (closeK_act_right h _ 1 u _)
    rw [hRi, hEi, stepK_act]
    change _ * closeK L h (act L 1 u (Y (Fin.last j))) (act L 1 u Z) * _ = _
    rw [h3]

/-- The rotation of the time for the law of the paths. -/
theorem lintegral_legsWeight_rotate {v : ℝ → ℝ≥0∞} (hv : Measurable v) {T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m : ℕ) {j r : ℕ} {F : (Fin n → Fin (r + 1) → Plane) → ℝ≥0∞} (hF : Measurable F)
    (hper : ∀ w (u : Fin n → Fin 2 → ℤ), F (fun i k => w i k + period L (u i)) = F w) :
    ∀ (a : ℕ) (har : a + r ≤ j),
      ∫⁻ w : Legs n j, legsWeight v L T m w * (F fun i k => w i ⟨a + k, by omega⟩)
        ∂(Measure.pi fun _ => planeLegs L j) =
      ∫⁻ w : Legs n j, legsWeight v L T m w * (F fun i k => w i ⟨k, by omega⟩)
        ∂(Measure.pi fun _ => planeLegs L j)
  | 0, har => by
    refine lintegral_congr fun w => ?_
    congr 2
    funext i k
    congr 1
    exact Fin.ext (Nat.zero_add _)
  | a + 1, har => by
    rw [← lintegral_legsWeight_rotate hv hL hT m hF hper a (by omega)]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hh : 0 < 1 / T / (((j + 1 : ℕ) : ℝ) + 1) := by positivity
    set E : (Fin n → Plane) → ℝ≥0∞ := fun X =>
      ENNReal.ofReal (Real.exp (-(1 / T / (((j + 1 : ℕ) : ℝ) + 1)) * energy v L m X)) with hE
    have hEm : Measurable E :=
      (Real.measurable_exp.comp ((measurable_energy hv L m).const_mul _)).ennreal_ofReal
    have hEi : IsInv L E := (isPotential_energy hv L m).isInv_exp _
    set G : (Fin (j + 1) → Fin n → Plane) → ℝ≥0∞ := fun Y =>
      F fun i k => Y ⟨a + k, by omega⟩ i with hG
    have hGm : Measurable G := hF.comp (by fun_prop)
    have hGi : ∀ (u : Fin n → Fin 2 → ℤ) Y, G (fun k => act L 1 u (Y k)) = G Y := fun u Y =>
      hper (fun i k => Y ⟨a + k, by omega⟩ i) u
    have hmain := lintegral_rotate_one hL hh hEm hEi j hGm hGi
    have hW := measurable_pathWeight hL hh (E := fun _ => E) (fun _ => hEm) (j + 1)
    have hsw : Measurable fun (w : Legs n (j + 1)) (k : Fin (j + 1 + 1)) (i : Fin n) => w i k := by
      fun_prop
    have hm : ∀ (b : ℕ) (hb : b + r ≤ j + 1), Measurable fun w : Legs n (j + 1) =>
        pathWeight L (1 / T / (((j + 1 : ℕ) : ℝ) + 1)) (fun _ => E) (fun k i => w i k) *
          F fun i k => w i ⟨b + k, by omega⟩ := fun b hb =>
      (hW.comp hsw).mul (hF.comp (by fun_prop))
    simp_rw [legsWeight_eq hL m hh]
    refine Eq.trans (lintegral_legs L (j + 1) (hm (a + 1) har))
      (Eq.trans ?_ (lintegral_legs L (j + 1) (hm a (by omega))).symm)
    refine Eq.trans (lintegral_congr fun X => ?_) hmain
    change pathWeight _ _ _ X * _ = pathWeight _ _ _ X * _
    congr 2
    funext i k
    change X _ i = X _ i
    congr 1
    exact Fin.ext (by simp only [Fin.val_succ]; omega)

end BoseGas2D.Gas.Slab
