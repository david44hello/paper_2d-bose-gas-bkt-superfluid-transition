-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsMix

/-!
# Steps of configurations and the gas of legs

One step of `n` particles is the product of the steps of the particles, with a weight of the
configurations before and after the step. The trace of a product of steps is a gas of legs.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

open Chessboard

section General

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {n : ℕ}

/-- Weights of configurations that do not depend on the labels. -/
structure IsWeight (e : (Fin n → Y) → ℝ≥0∞) : Prop where
  measurable : Measurable e
  relabel : ∀ (π : Equiv.Perm (Fin n)) Z, e (Z ∘ π) = e Z

omit [MeasurableSpace Y] in
theorem prod_relabel (v : Y → Y → ℝ≥0∞) (π : Equiv.Perm (Fin n)) (Z Z' : Fin n → Y) :
    ∏ i, v ((Z ∘ π) i) ((Z' ∘ π) i) = ∏ i, v (Z i) (Z' i) :=
  Equiv.prod_comp π fun i => v (Z i) (Z' i)

/-- One step of all particles. -/
def stepKer (ν : Measure Y) [SigmaFinite ν] {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e)
    {g : Y → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) : ConfKer ν n :=
  ⟨⟨fun Z Z' => e Z * (∏ i, g (Z i) (Z' i)) * e Z',
    ((he.measurable.comp measurable_fst).mul (measurable_prodStep hg measurable_fst
      measurable_snd)).mul (he.measurable.comp measurable_snd)⟩, fun π Z Z' => by
    change e (Z ∘ π) * (∏ i, g ((Z ∘ π) i) ((Z' ∘ π) i)) * e (Z' ∘ π) = _
    rw [he.relabel, he.relabel, prod_relabel]⟩

/-- The weight before a root of a step. -/
def rootKer (ν : Measure Y) [SigmaFinite ν] {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e)
    {v : Y → Y → ℝ≥0∞} (hv : Measurable (Function.uncurry v)) : ConfKer ν n :=
  ⟨⟨fun Z Z' => e Z * ∏ i, v (Z i) (Z' i),
    (he.measurable.comp measurable_fst).mul (measurable_prodStep hv measurable_fst
      measurable_snd)⟩, fun π Z Z' => by
    change e (Z ∘ π) * (∏ i, v ((Z ∘ π) i) ((Z' ∘ π) i)) = _
    rw [he.relabel, prod_relabel]⟩

theorem stepKer_val {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {g : Y → Y → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (Z Z' : Fin n → Y) :
    (stepKer ν he hg).val Z Z' = e Z * (∏ i, g (Z i) (Z' i)) * e Z' := rfl

theorem rootKer_val {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {v : Y → Y → ℝ≥0∞}
    (hv : Measurable (Function.uncurry v)) (Z Z' : Fin n → Y) :
    (rootKer ν he hv).val Z Z' = e Z * ∏ i, v (Z i) (Z' i) := rfl

theorem star_stepKer {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {g : Y → Y → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) (hs : ∀ ξ η, g ξ η = g η ξ) :
    star (stepKer ν he hg) = stepKer ν he hg := by
  refine ConfKer.ext fun Z Z' => ?_
  rw [star_val, stepKer_val, stepKer_val]
  simp_rw [fun i => hs (Z' i) (Z i)]
  ring

theorem rootKer_mul_star {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {v g : Y → Y → ℝ≥0∞}
    (hv : Measurable (Function.uncurry v)) (hg : Measurable (Function.uncurry g))
    (h : ∀ ξ η, ∫⁻ ζ, v ξ ζ * v η ζ ∂ν = g ξ η) :
    rootKer ν he hv * star (rootKer ν he hv) = stepKer ν he hg := by
  refine ConfKer.ext fun Z Z' => ?_
  rw [mul_val, stepKer_val]
  have hm : ∀ i, Measurable fun ζ => v (Z i) ζ * v (Z' i) ζ := fun i =>
    (hv.comp measurable_prodMk_left).mul (hv.comp measurable_prodMk_left)
  have h1 : ∀ X : Fin n → Y, (rootKer ν he hv).val Z X * (star (rootKer ν he hv)).val X Z' =
      e Z * e Z' * ∏ i, v (Z i) (X i) * v (Z' i) (X i) := by
    intro X
    rw [star_val, rootKer_val, rootKer_val, Finset.prod_mul_distrib]
    ring
  simp_rw [h1]
  have hm' : Measurable fun X : Fin n → Y => ∏ i, v (Z i) (X i) * v (Z' i) (X i) :=
    Finset.measurable_fun_prod _ fun i _ => (hm i).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm', lintegral_prod_confM hm]
  simp_rw [h]
  ring

/-- **Decoupling of all particles.** -/
theorem symTr_step_mono {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {v₁ v₂ g₁ g₂ : Y → Y → ℝ≥0∞}
    (hv₁ : Measurable (Function.uncurry v₁)) (hv₂ : Measurable (Function.uncurry v₂))
    (hg₁ : Measurable (Function.uncurry g₁)) (hg₂ : Measurable (Function.uncurry g₂))
    (h₁ : ∀ ξ η, ∫⁻ ζ, v₁ ξ ζ * v₁ η ζ ∂ν = g₁ ξ η) (h₂ : ∀ ξ η, ∫⁻ ζ, v₂ ξ ζ * v₂ η ζ ∂ν = g₂ ξ η)
    {𝓔 : (Y → ℝ≥0∞) → Prop} (h : ∀ e, Measurable e → 𝓔 e → ∀ Φ : Y → ℝ≥0∞, Measurable Φ →
      ∫⁻ z, e z * (∫⁻ x, v₁ z x * Φ x ∂ν) ^ 2 ∂ν ≤ ∫⁻ z, e z * (∫⁻ x, v₂ z x * Φ x ∂ν) ^ 2 ∂ν)
    (hE : ∀ i Z, 𝓔 fun z => e (Function.update Z i z) ^ 2) (p : ℕ)
    (hfin : symTr (dyadicPow (p + 2) (stepKer ν he hg₁)) ≠ ∞) :
    symTr (dyadicPow (p + 2) (stepKer ν he hg₁)) ≤ symTr (dyadicPow (p + 2) (stepKer ν he hg₂)) := by
  rw [← rootKer_mul_star he hv₁ hg₁ h₁] at hfin ⊢
  rw [← rootKer_mul_star he hv₂ hg₂ h₂]
  refine symTr_dyadicPow_mono (fun F hF => ?_) p hfin
  have h3 : ∀ {v : Y → Y → ℝ≥0∞} (hv : Measurable (Function.uncurry v)) (Z : Fin n → Y),
      (∫⁻ Q, (rootKer ν he hv).val Z Q * F Q ∂confM ν n) ^ 2 =
        e Z ^ 2 * (∫⁻ X, (∏ i, v (Z i) (X i)) * F X ∂confM ν n) ^ 2 := by
    intro v hv Z
    have hm : Measurable fun X : Fin n → Y => (∏ i, v (Z i) (X i)) * F X :=
      (measurable_prodStep hv measurable_const measurable_id).mul hF
    rw [← mul_pow, ← lintegral_const_mul _ hm]
    simp_rw [rootKer_val, mul_assoc]
  simp_rw [h3]
  exact form_mono hv₁ hv₂ h (he.measurable.pow_const 2) hE hF

/-- Finite traces of bounded steps. -/
theorem symTr_step_ne_top [IsFiniteMeasure ν] {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e)
    (he1 : ∀ Z, e Z ≤ 1) {g : Y → Y → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hgC : ∀ ξ η, g ξ η ≤ C) (p : ℕ) :
    symTr (dyadicPow p (stepKer ν he hg)) ≠ ∞ := by
  rw [dyadicPow_eq_pw]
  refine symTr_pw_ne_top (C := C ^ n) (ENNReal.pow_ne_top hC) (fun Z Z' => ?_) _
  rw [stepKer_val]
  calc _ ≤ 1 * (∏ _i : Fin n, C) * 1 :=
        mul_le_mul' (mul_le_mul' (he1 Z) (Finset.prod_le_prod fun i _ => hgC _ _)) (he1 Z')
    _ = _ := by simp

/-! ### Legs -/

omit [MeasurableSpace Y] in
/-- The weight of the leg `ξ` followed by `ξ'`, with the step `g k` at the time `k`. -/
def legProd (g : ℕ → Y → Y → ℝ≥0∞) {j : ℕ} (ξ ξ' : Fin (j + 1) → Y) : ℝ≥0∞ :=
  (∏ k : Fin j, g k (ξ k.castSucc) (ξ k.succ)) * g j (ξ (Fin.last j)) (ξ' 0)

theorem measurable_legProd {g : ℕ → Y → Y → ℝ≥0∞} (hg : ∀ k, Measurable (Function.uncurry (g k)))
    {j : ℕ} {X : Type*} [MeasurableSpace X] {f f' : X → Fin (j + 1) → Y} (hf : Measurable f)
    (hf' : Measurable f') : Measurable fun x => legProd g (f x) (f' x) := by
  unfold legProd
  refine Measurable.mul (Finset.measurable_fun_prod _ fun k _ => ?_) ?_
  · exact (hg k).comp (((measurable_pi_apply _).comp hf).prodMk ((measurable_pi_apply _).comp hf))
  · exact (hg j).comp (((measurable_pi_apply _).comp hf).prodMk ((measurable_pi_apply _).comp hf'))

/-- Exchange of particles and times. -/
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
      hf.comp (measurable_pi_iff.2 fun i =>
        Unfold.measurable_cons measurable_const (measurable_pi_apply i))
    rw [Unfold.lintegral_pi_prod (Unfold.measurePreserving_cons μ) hf, Unfold.lintegral_pi_cons _ hs]
    refine lintegral_congr fun X => ?_
    rw [lintegral_swap n (fun k => μ k.succ) (hc X)]
    refine lintegral_congr fun Y => ?_
    congr 1
    funext i k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- The trace of a product of steps as a gas of legs. -/
theorem symTr_steps {e : (Fin n → Y) → ℝ≥0∞} (he : IsWeight e) {g : ℕ → Y → Y → ℝ≥0∞}
    (hg : ∀ k, Measurable (Function.uncurry (g k))) (j : ℕ) :
    symTr (rightProd j fun k => stepKer ν he (hg k)) =
      (n ! : ℝ≥0∞)⁻¹ * ∑ π : Equiv.Perm (Fin n), ∫⁻ ξ : Fin n → Fin (j + 1) → Y,
        (∏ i, legProd g (ξ i) (ξ (π i))) * ∏ k, e (fun i => ξ i k) ^ 2
          ∂(Measure.pi fun _ => Measure.pi fun _ => ν) := by
  rw [symTr_rightProd]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have hm : Measurable fun ξ : Fin n → Fin (j + 1) → Y =>
      (∏ i, legProd g (ξ i) (ξ (π i))) * ∏ k, e (fun i => ξ i k) ^ 2 := by
    refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
      measurable_legProd hg (measurable_pi_apply _) (measurable_pi_apply _))
      (Finset.measurable_fun_prod _ fun k _ => (he.measurable.comp ?_).pow_const 2)
    fun_prop
  rw [lintegral_swap n _ hm]
  refine lintegral_congr fun X => ?_
  simp only [stepKer_val, Finset.prod_mul_distrib, legProd, he.relabel]
  have h1 : ∏ k : Fin (j + 1), e (fun i => X k i) ^ 2 =
      ((∏ k : Fin j, e (X k.castSucc)) * e (X (Fin.last j))) *
        (e (X 0) * ∏ k : Fin j, e (X k.succ)) := by
    rw [← Fin.prod_univ_castSucc (fun k => e (X k)), ← Fin.prod_univ_succ (fun k => e (X k)),
      ← sq, ← Finset.prod_pow]
  rw [h1, Finset.prod_comm (s := Finset.univ (α := Fin n))]
  simp only [Function.comp_apply]
  ring

end General

/-! ### The interaction of the particles at points -/

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

/-- The pair potential, for two particles at points of the torus only. -/
def pairPot (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (ξ η : Site σ) : ℝ :=
  (onPlane ξ * onPlane η).toReal * (min (v (torusNorm L (pos ξ - pos η))) m).toReal

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem pairPot_inl (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (x y : Plane) :
    pairPot v L m (Sum.inl x : Site σ) (Sum.inl y) = (min (v (torusNorm L (x - y))) m).toReal := by
  simp [pairPot, onPlane, pos]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem pairPot_inr_left (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (s : σ) (η : Site σ) :
    pairPot v L m (Sum.inr s) η = 0 := by simp [pairPot, onPlane]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem pairPot_inr_right (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (ξ : Site σ) (s : σ) :
    pairPot v L m ξ (Sum.inr s) = 0 := by simp [pairPot, onPlane]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem pairPot_nonneg (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) (ξ η : Site σ) : 0 ≤ pairPot v L m ξ η :=
  mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_pairPot {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (pairPot v L m : Site σ → Site σ → ℝ)) := by
  unfold pairPot Function.uncurry
  refine Measurable.mul (Measurable.ennreal_toReal ?_) ((Unfold.measurable_pair hv L m).comp ?_)
  · exact (measurable_onPlane.comp measurable_fst).mul (measurable_onPlane.comp measurable_snd)
  · exact (measurable_pos.comp measurable_fst).sub (measurable_pos.comp measurable_snd)

/-- The root of the Boltzmann factor of a configuration for one step. -/
def halfBoltz (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n : ℕ} (Z : Fin n → Site σ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(h / 2 * pairSum (pairPot v L m) Z)))

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem isWeight_halfBoltz {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m n : ℕ) :
    IsWeight (halfBoltz v L h m : (Fin n → Site σ) → ℝ≥0∞) where
  measurable := by
    unfold halfBoltz
    exact (Real.measurable_exp.comp ((measurable_pairSum (measurable_pairPot hv L m)).const_mul
      _).neg).ennreal_ofReal
  relabel π Z := by unfold halfBoltz; rw [pairSum_comp]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem halfBoltz_sq (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n : ℕ} (Z : Fin n → Site σ) :
    halfBoltz v L h m Z ^ 2 = ENNReal.ofReal (Real.exp (-(h * pairSum (pairPot v L m) Z))) := by
  unfold halfBoltz
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem halfBoltz_le_one (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {n : ℕ}
    (Z : Fin n → Site σ) : halfBoltz v L h m Z ≤ 1 :=
  ofReal_exp_neg_le_one (mul_nonneg (by positivity) (pairSum_nonneg (pairPot_nonneg v L m) Z))

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
/-- A particle that waits in a state does not interact. -/
theorem pairSum_update_inr_le (v : ℝ → ℝ≥0∞) (L : ℝ) (m : ℕ) {n : ℕ} (i : Fin n)
    (Z : Fin n → Site σ) (s : σ) (z : Site σ) :
    pairSum (pairPot v L m) (Function.update Z i (Sum.inr s)) ≤
      pairSum (pairPot v L m) (Function.update Z i z) := by
  unfold pairSum
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_)
    (by norm_num)
  split_ifs with hkl
  · exact le_rfl
  by_cases hk : k = i
  · subst hk; simp [pairPot_nonneg]
  by_cases hl : l = i
  · subst hl; simp [pairPot_nonneg]
  · rw [Function.update_of_ne hk, Function.update_of_ne hl, Function.update_of_ne hk,
      Function.update_of_ne hl]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem isLoose_halfBoltz (v : ℝ → ℝ≥0∞) (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (m : ℕ) {n : ℕ}
    (i : Fin n) (Z : Fin n → Site σ) :
    IsLoose fun z => halfBoltz v L h m (Function.update Z i z) ^ 2 := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨s₀⟩⟩
  · exact ⟨⊤, fun x => le_top, fun s => hσ.elim s⟩
  have hle : ∀ (s : σ) (z : Site σ), halfBoltz v L h m (Function.update Z i z) ^ 2 ≤
      halfBoltz v L h m (Function.update Z i (Sum.inr s)) ^ 2 := by
    intro s z
    rw [halfBoltz_sq, halfBoltz_sq]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))
    exact mul_le_mul_of_nonneg_left (pairSum_update_inr_le v L m i Z s z) hh
  exact ⟨_, fun x => hle s₀ (Sum.inl x), fun s => le_antisymm (hle s₀ _) (hle s _)⟩

/-- The interaction energy of two legs. -/
def sitePair (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {j : ℕ} (ξ ξ' : Fin (j + 1) → Site σ) : ℝ :=
  h * ∑ k, pairPot v L m (ξ k) (ξ' k)

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem pairSum_sitePair (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n j : ℕ}
    (ξ : Fin n → Fin (j + 1) → Site σ) :
    pairSum (sitePair v L h m) ξ = h * ∑ k, pairSum (pairPot v L m) fun i => ξ i k := by
  have h1 : ∀ i i' : Fin n, (if i = i' then 0 else sitePair v L h m (ξ i) (ξ i')) =
      ∑ k, h * if i = i' then 0 else pairPot v L m (ξ i k) (ξ i' k) := by
    intro i i'
    split_ifs
    · simp
    · rw [sitePair, Finset.mul_sum]
  have h2 : ∀ g : Fin n → Fin n → Fin (j + 1) → ℝ,
      ∑ i, ∑ i', ∑ k, g i i' k = ∑ k, ∑ i, ∑ i', g i i' k := by
    intro g
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  unfold pairSum
  simp only [h1]
  rw [h2]
  simp only [← Finset.mul_sum]
  ring

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
theorem prod_halfBoltz_sq (v : ℝ → ℝ≥0∞) (L h : ℝ) (m : ℕ) {n j : ℕ}
    (ξ : Fin n → Fin (j + 1) → Site σ) : ∏ k, halfBoltz v L h m (fun i => ξ i k) ^ 2 =
      ENNReal.ofReal (Real.exp (-pairSum (sitePair v L h m) ξ)) := by
  simp_rw [halfBoltz_sq]
  rw [pairSum_sitePair, Finset.mul_sum, ofReal_exp_neg_sum]

/-- The law of the legs with free positions in the cell or in the states. -/
abbrev siteLegs (L : ℝ) (σ : Type) [Finite σ] [MeasurableSpace σ] (j : ℕ) :
    Measure (Fin (j + 1) → Site σ) := Measure.pi fun _ => siteM L σ

/-- The trace of a product of steps as a partition function of legs. -/
theorem symTr_steps_eq_part {v : ℝ → ℝ≥0∞} (hv : Measurable v) (L h : ℝ) (m n : ℕ)
    {g : ℕ → Site σ → Site σ → ℝ≥0∞} (hg : ∀ k, Measurable (Function.uncurry (g k))) (j : ℕ) :
    symTr (rightProd j fun k => stepKer (siteM L σ) (isWeight_halfBoltz hv L h m n) (hg k)) =
      part (siteLegs L σ j) (legProd g) (sitePair v L h m) n := by
  rw [symTr_steps, part]
  congr 1
  simp_rw [prod_halfBoltz_sq, Finset.sum_mul]
  rw [lintegral_finsetSum]
  · rfl
  · intro π _
    refine Measurable.mul (Finset.measurable_fun_prod _ fun i _ =>
      measurable_legProd hg (measurable_pi_apply _) (measurable_pi_apply _)) ?_
    simp_rw [← prod_halfBoltz_sq]
    refine Finset.measurable_fun_prod _ fun k _ =>
      ((isWeight_halfBoltz hv L h m n).measurable.comp ?_).pow_const 2
    fun_prop

end BoseGas2D.Gas.RareArms
