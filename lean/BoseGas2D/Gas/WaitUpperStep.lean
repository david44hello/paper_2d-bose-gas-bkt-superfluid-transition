-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitDefs
public import BoseGas2D.Gas.TiltLimit
public import BoseGas2D.Gas.RareArmsConf
public import BoseGas2D.Gas.RareArmsBoxes
public import BoseGas2D.Gas.WaitUpperSquare

/-!
# One step of a particle with a waiting state and a tilt

The step from `ξ` to `η` gets the factor `exp(f(ξ) - f(η))`, with `f = 0` in the waiting state. After
completion of the square it is compared with a step without a passage between the torus and the state.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds RareArms

/-- The area on the cell and the unit mass on the state, as a sum over one state. -/
theorem waitMeasure_eq (L : ℝ) : waitMeasure L = siteM L Unit := by
  unfold waitMeasure siteM
  have h1 : (Measure.count : Measure Unit) = Measure.dirac () := by
    unfold Measure.count
    rw [Measure.sum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [h1, Measure.map_dirac' measurable_inr]

theorem lintegral_wait (L : ℝ) {F : Site Unit → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂siteM L Unit = (∫⁻ x in cell L, F (Sum.inl x)) + F (Sum.inr ()) := by
  rw [lintegral_siteM L hF, Finset.univ_unique, Finset.sum_singleton]

/-! ### The kernels -/

/-- The amplitude from the waiting state to the points of the torus. -/
def leave (L h : ℝ) (G : Plane → ℝ≥0∞) (y : Plane) : ℝ≥0∞ :=
  ∫⁻ y' in cell L, G y' * pheat L h (y - y')

theorem measurable_leave (L h : ℝ) {G : Plane → ℝ≥0∞} (hG : Measurable G) :
    Measurable (leave L h G) := by
  unfold leave
  exact Measurable.lintegral_prod_right' (f := fun p : Plane × Plane => G p.2 * pheat L h (p.1 - p.2))
    ((hG.comp measurable_snd).mul ((measurable_pheat L h).comp (measurable_fst.sub measurable_snd)))

/-- The step with a waiting state, as one formula. -/
theorem waitStep_eq {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (θ : ℝ) (G₁ G₂ : Plane → ℝ≥0∞)
    (ξ η : Site Unit) : waitStep L h θ G₁ G₂ ξ η =
      onPlane ξ * onPlane η * pheat L h (pos η - pos ξ) +
        onPlane ξ * onState () η * (G₁ (pos ξ) * ENNReal.ofReal θ) +
          onState () ξ * onPlane η * leave L h G₂ (pos η) +
            onState () ξ * onState () η * ENNReal.ofReal θ := by
  rcases ξ with x | s <;> rcases η with y | s' <;>
    simp [waitStep, onPlane, onState, pos, leave, ofReal_periodicHeat hL hh]

/-- The tilt, extended by the value zero in the waiting state. -/
def tilt (f : Plane → ℝ) : Site Unit → ℝ := Sum.elim f fun _ => 0

/-- The step with the tilt. -/
def tiltedStep (L h θ : ℝ) (G₁ G₂ : Plane → ℝ≥0∞) (f : Plane → ℝ) (ξ η : Site Unit) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (tilt f ξ)) * waitStep L h θ G₁ G₂ ξ η *
    ENNReal.ofReal (Real.exp (-tilt f η))

/-- The heat kernel on the torus with the tilt. -/
def tiltHeat (L h : ℝ) (f : Plane → ℝ) (x y : Plane) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (f x)) * pheat L h (y - x) * ENNReal.ofReal (Real.exp (-f y))

/-- The step without a passage between the torus and the state. -/
def freeRoot (L h : ℝ) (f : Plane → ℝ) (ω : Plane → ℝ≥0∞) (b : ℝ≥0∞) (ξ η : Site Unit) : ℝ≥0∞ :=
  onPlane ξ * onPlane η * (ω (pos ξ) * tiltHeat L h f (pos ξ) (pos η)) +
    onState () ξ * onState () η * b

/-- Two steps without a passage between the torus and the state. -/
def freeStep₂ (L h : ℝ) (f : Plane → ℝ) (ω : Plane → ℝ≥0∞) (b : ℝ≥0∞) (ξ η : Site Unit) : ℝ≥0∞ :=
  onPlane ξ * onPlane η * (ω (pos ξ) * ω (pos η) *
    ∫⁻ z in cell L, tiltHeat L h f (pos ξ) z * tiltHeat L h f (pos η) z) +
      onState () ξ * onState () η * b ^ 2

section Measurability

variable {L h : ℝ} {f : Plane → ℝ} {ω : Plane → ℝ≥0∞}

/-- The functions of two sites that occur in the kernels. -/
theorem measurable_parts : (Measurable fun p : Site Unit × Site Unit => onPlane p.1) ∧
    (Measurable fun p : Site Unit × Site Unit => onPlane p.2) ∧
    (Measurable fun p : Site Unit × Site Unit => onState () p.1) ∧
    (Measurable fun p : Site Unit × Site Unit => onState () p.2) ∧
    (Measurable fun p : Site Unit × Site Unit => pos p.1) ∧
    Measurable fun p : Site Unit × Site Unit => pos p.2 :=
  ⟨measurable_onPlane.comp measurable_fst, measurable_onPlane.comp measurable_snd,
    (measurable_onState ()).comp measurable_fst, (measurable_onState ()).comp measurable_snd,
    measurable_pos.comp measurable_fst, measurable_pos.comp measurable_snd⟩

theorem measurable_tilt (hf : Measurable f) : Measurable (tilt f) := hf.sumElim measurable_const

theorem measurable_waitStep (hL : 0 < L) (hh : 0 < h) (θ : ℝ) {G₁ G₂ : Plane → ℝ≥0∞}
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) :
    Measurable (Function.uncurry (waitStep L h θ G₁ G₂ : Site Unit → Site Unit → ℝ≥0∞)) := by
  have h1 : Function.uncurry (waitStep L h θ G₁ G₂ : Site Unit → Site Unit → ℝ≥0∞) = fun p =>
      onPlane p.1 * onPlane p.2 * pheat L h (pos p.2 - pos p.1) +
        onPlane p.1 * onState () p.2 * (G₁ (pos p.1) * ENNReal.ofReal θ) +
          onState () p.1 * onPlane p.2 * leave L h G₂ (pos p.2) +
            onState () p.1 * onState () p.2 * ENNReal.ofReal θ :=
    funext fun p => waitStep_eq hL hh θ G₁ G₂ p.1 p.2
  rw [h1]
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := measurable_parts
  exact ((((m1.mul m2).mul ((measurable_pheat L h).comp (m6.sub m5))).add
    ((m1.mul m4).mul ((hG₁.comp m5).mul_const _))).add
      ((m3.mul m2).mul ((measurable_leave L h hG₂).comp m6))).add ((m3.mul m4).mul_const _)

theorem measurable_tiltedStep (hL : 0 < L) (hh : 0 < h) (θ : ℝ) {G₁ G₂ : Plane → ℝ≥0∞}
    (hG₁ : Measurable G₁) (hG₂ : Measurable G₂) (hf : Measurable f) :
    Measurable (Function.uncurry (tiltedStep L h θ G₁ G₂ f)) := by
  have h1 := measurable_tilt hf
  exact (((Real.measurable_exp.comp (h1.comp measurable_fst)).ennreal_ofReal).mul
    (measurable_waitStep hL hh θ hG₁ hG₂)).mul
      ((Real.measurable_exp.comp (h1.comp measurable_snd).neg).ennreal_ofReal)

theorem measurable_tiltHeat (L h : ℝ) (hf : Measurable f) :
    Measurable (Function.uncurry (tiltHeat L h f)) :=
  (((Real.measurable_exp.comp (hf.comp measurable_fst)).ennreal_ofReal).mul
    ((measurable_pheat L h).comp (measurable_snd.sub measurable_fst))).mul
      ((Real.measurable_exp.comp (hf.comp measurable_snd).neg).ennreal_ofReal)

theorem measurable_freeRoot (L h : ℝ) (hf : Measurable f) (hω : Measurable ω) (b : ℝ≥0∞) :
    Measurable (Function.uncurry (freeRoot L h f ω b)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := measurable_parts
  exact ((m1.mul m2).mul ((hω.comp m5).mul ((measurable_tiltHeat L h hf).comp (m5.prodMk m6)))).add
    ((m3.mul m4).mul_const _)

theorem measurable_freeStep₂ (L h : ℝ) (hf : Measurable f) (hω : Measurable ω) (b : ℝ≥0∞) :
    Measurable (Function.uncurry (freeStep₂ L h f ω b)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := measurable_parts
  have m7 : Measurable fun q : Plane × Plane =>
      ∫⁻ z in cell L, tiltHeat L h f q.1 z * tiltHeat L h f q.2 z := by
    refine Measurable.lintegral_prod_right' (f := fun r : (Plane × Plane) × Plane =>
      tiltHeat L h f r.1.1 r.2 * tiltHeat L h f r.1.2 r.2) ?_
    exact ((measurable_tiltHeat L h hf).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).mul ((measurable_tiltHeat L h hf).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact ((m1.mul m2).mul (((hω.comp m5).mul (hω.comp m6)).mul (m7.comp (m5.prodMk m6)))).add
    ((m3.mul m4).mul_const _)

end Measurability

section Values

variable (L h : ℝ) (f : Plane → ℝ) (ω : Plane → ℝ≥0∞) (b : ℝ≥0∞)

@[simp] theorem freeRoot_inl_inl (x y : Plane) : freeRoot L h f ω b (Sum.inl x) (Sum.inl y) =
    ω x * tiltHeat L h f x y := by simp [freeRoot, onPlane, onState, pos]

@[simp] theorem freeRoot_inl_inr (x : Plane) (s : Unit) :
    freeRoot L h f ω b (Sum.inl x) (Sum.inr s) = 0 := by simp [freeRoot, onPlane, onState]

@[simp] theorem freeRoot_inr_inl (s : Unit) (y : Plane) :
    freeRoot L h f ω b (Sum.inr s) (Sum.inl y) = 0 := by simp [freeRoot, onPlane, onState]

@[simp] theorem freeRoot_inr_inr (s s' : Unit) :
    freeRoot L h f ω b (Sum.inr s) (Sum.inr s') = b := by simp [freeRoot, onPlane, onState]

@[simp] theorem freeStep₂_inl_inl (x y : Plane) : freeStep₂ L h f ω b (Sum.inl x) (Sum.inl y) =
    ω x * ω y * ∫⁻ z in cell L, tiltHeat L h f x z * tiltHeat L h f y z := by
  simp [freeStep₂, onPlane, onState, pos]

@[simp] theorem freeStep₂_inl_inr (x : Plane) (s : Unit) :
    freeStep₂ L h f ω b (Sum.inl x) (Sum.inr s) = 0 := by simp [freeStep₂, onPlane, onState]

@[simp] theorem freeStep₂_inr_inl (s : Unit) (y : Plane) :
    freeStep₂ L h f ω b (Sum.inr s) (Sum.inl y) = 0 := by simp [freeStep₂, onPlane, onState]

@[simp] theorem freeStep₂_inr_inr (s s' : Unit) :
    freeStep₂ L h f ω b (Sum.inr s) (Sum.inr s') = b ^ 2 := by simp [freeStep₂, onPlane, onState]

end Values

variable {L h : ℝ} {f : Plane → ℝ} {ω : Plane → ℝ≥0∞}

theorem measurable_tiltHeat_right (L h : ℝ) (hf : Measurable f) (x : Plane) :
    Measurable (tiltHeat L h f x) := (measurable_tiltHeat L h hf).comp measurable_prodMk_left

/-- The kernel without a passage is a root of the kernel for two steps. -/
theorem lintegral_freeRoot (hf : Measurable f) (hω : Measurable ω) (b : ℝ≥0∞) (ξ η : Site Unit) :
    ∫⁻ ζ, freeRoot L h f ω b ξ ζ * freeRoot L h f ω b η ζ ∂siteM L Unit =
      freeStep₂ L h f ω b ξ η := by
  have hm : Measurable fun ζ => freeRoot L h f ω b ξ ζ * freeRoot L h f ω b η ζ :=
    ((measurable_freeRoot L h hf hω b).comp measurable_prodMk_left).mul
      ((measurable_freeRoot L h hf hω b).comp measurable_prodMk_left)
  rw [lintegral_wait L hm]
  rcases ξ with x | s <;> rcases η with y | s'
  · simp only [freeRoot_inl_inl, freeRoot_inl_inr, mul_zero, add_zero, freeStep₂_inl_inl]
    have hm1 : Measurable fun z => tiltHeat L h f x z * tiltHeat L h f y z :=
      (measurable_tiltHeat_right L h hf x).mul (measurable_tiltHeat_right L h hf y)
    rw [← lintegral_const_mul _ hm1]
    exact lintegral_congr fun z => by ring
  · simp
  · simp
  · simp [sq]

/-- The kernel for two steps on the torus. -/
theorem lintegral_tiltHeat (hL : 0 < L) (hh : 0 < h) (f : Plane → ℝ) (x x' : Plane) :
    ∫⁻ z in cell L, tiltHeat L h f x z * tiltHeat L h f x' z = tiltStep L h f x x' := by
  unfold tiltStep
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (periodicHeat_nonneg L hh _) (periodicHeat_nonneg L hh _)),
    ENNReal.ofReal_mul (periodicHeat_nonneg L hh _), ofReal_periodicHeat hL hh,
    ofReal_periodicHeat hL hh, show f x + f x' - 2 * f z = f x + f x' + -f z + -f z by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), pheat_sub_comm L h x' z]
  unfold tiltHeat
  ring

/-! ### Decoupling for one particle -/

/-- The weights of one particle that are admitted: largest in the state, at most by a factor two. -/
def IsTight (e : Site Unit → ℝ≥0∞) : Prop :=
  (∀ x, e (Sum.inl x) ≤ e (Sum.inr ())) ∧ ∀ x, e (Sum.inr ()) ≤ 2 * e (Sum.inl x)

/-- **Decoupling for one particle.** -/
theorem tilted_mono (hL : 0 < L) (hh : 0 < h) {θ : ℝ} {G₁ G₂ : Plane → ℝ≥0∞} (hG₁ : Measurable G₁)
    (hG₂ : Measurable G₂) (hf : Measurable f) (hω : Measurable ω) {A A' : Set Plane}
    (hA : MeasurableSet A) (hA' : MeasurableSet A') {a S : ℝ≥0∞}
    (hGA : ∀ x, ENNReal.ofReal (Real.exp (f x)) * G₁ x = a * ind A x)
    (hGA' : ∀ x, G₂ x = a * ind A' x * ENNReal.ofReal (Real.exp (f x)))
    (ha : a ≤ 1) (haS : a * S ≤ 1) (hS : (volume.restrict (cell L)) A ≤ S)
    (hS' : (volume.restrict (cell L)) A' ≤ S)
    (hω2 : ∀ x, 1 + a * ind A x + 4 * a * ind A' x ≤ ω x ^ 2) {b : ℝ≥0∞} (hb : 1 + 3 * a * S ≤ b ^ 2)
    (e : Site Unit → ℝ≥0∞) (he : Measurable e) (het : IsTight e) (Φ : Site Unit → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ∫⁻ ζ, e ζ * (∫⁻ ξ, tiltedStep L h θ G₁ G₂ f ζ ξ * Φ ξ ∂siteM L Unit) ^ 2 ∂siteM L Unit ≤
      ∫⁻ ζ, e ζ * (∫⁻ ξ, freeRoot L h f ω (b * ENNReal.ofReal θ) ζ ξ * Φ ξ ∂siteM L Unit) ^ 2
        ∂siteM L Unit := by
  have hv₁ := measurable_tiltedStep hL hh θ hG₁ hG₂ hf
  have hv₂ := measurable_freeRoot L h hf hω (b * ENNReal.ofReal θ)
  have hm : ∀ {v : Site Unit → Site Unit → ℝ≥0∞}, Measurable (Function.uncurry v) →
      Measurable fun ζ => e ζ * (∫⁻ ξ, v ζ ξ * Φ ξ ∂siteM L Unit) ^ 2 := fun hv =>
    he.mul (Measurable.pow_const (Measurable.lintegral_prod_right'
      (hv.mul (hΦ.comp measurable_snd))) 2)
  have hr : ∀ {v : Site Unit → Site Unit → ℝ≥0∞}, Measurable (Function.uncurry v) → ∀ ζ,
      Measurable fun ξ => v ζ ξ * Φ ξ := fun hv ζ => (hv.comp measurable_prodMk_left).mul hΦ
  rw [lintegral_wait L (hm hv₁), lintegral_wait L (hm hv₂)]
  have hT := measurable_tiltHeat L h hf
  set χ : Plane → ℝ≥0∞ := fun z => ∫⁻ y in cell L, tiltHeat L h f z y * Φ (Sum.inl y) with hχdef
  have hχi : Measurable fun p : Plane × Plane => tiltHeat L h f p.1 p.2 * Φ (Sum.inl p.2) :=
    hT.mul (hΦ.comp (measurable_inl.comp measurable_snd))
  have hχ : Measurable χ := hχi.lintegral_prod_right'
  set χ₀ : ℝ≥0∞ := ENNReal.ofReal θ * Φ (Sum.inr ()) with hχ₀
  have h1 : ∀ z : Plane, ∫⁻ ξ, tiltedStep L h θ G₁ G₂ f (Sum.inl z) ξ * Φ ξ ∂siteM L Unit =
      χ z + a * ind A z * χ₀ := fun z => by
    rw [lintegral_wait L (hr hv₁ _)]
    congr 1
    · refine lintegral_congr fun y => ?_
      simp only [tiltedStep, tilt, Sum.elim_inl, waitStep, ofReal_periodicHeat hL hh, tiltHeat]
    · simp only [tiltedStep, tilt, Sum.elim_inl, Sum.elim_inr, waitStep, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, mul_one]
      rw [← mul_assoc, hGA, hχ₀]
      ring
  have h2 : ∫⁻ ξ, tiltedStep L h θ G₁ G₂ f (Sum.inr ()) ξ * Φ ξ ∂siteM L Unit =
      χ₀ + a * ∫⁻ x in cell L, ind A' x * χ x := by
    rw [lintegral_wait L (hr hv₁ _), add_comm]
    congr 1
    · simp [tiltedStep, tilt, waitStep, hχ₀]
    · have hm1 : Measurable fun p : Plane × Plane =>
          a * (ind A' p.2 * (tiltHeat L h f p.2 p.1 * Φ (Sum.inl p.1))) :=
        (((measurable_ind hA').comp measurable_snd).mul (hχi.comp measurable_swap)).const_mul a
      calc ∫⁻ y in cell L, tiltedStep L h θ G₁ G₂ f (Sum.inr ()) (Sum.inl y) * Φ (Sum.inl y)
          = ∫⁻ y in cell L, ∫⁻ x in cell L,
              a * (ind A' x * (tiltHeat L h f x y * Φ (Sum.inl y))) := by
            refine lintegral_congr fun y => ?_
            simp only [tiltedStep, tilt, Sum.elim_inl, Sum.elim_inr, waitStep, Real.exp_zero,
              ENNReal.ofReal_one, one_mul, ofReal_periodicHeat hL hh]
            have hm2 : Measurable fun y' => G₂ y' * pheat L h (y - y') :=
              hG₂.mul ((measurable_pheat L h).comp (measurable_const.sub measurable_id))
            rw [mul_assoc, ← lintegral_mul_const _ hm2]
            refine lintegral_congr fun x => ?_
            rw [hGA']
            unfold tiltHeat
            ring
        _ = ∫⁻ x in cell L, ∫⁻ y in cell L,
              a * (ind A' x * (tiltHeat L h f x y * Φ (Sum.inl y))) :=
            lintegral_lintegral_swap hm1.aemeasurable
        _ = _ := by
            have hm4 : Measurable fun x => ind A' x * χ x := (measurable_ind hA').mul hχ
            rw [← lintegral_const_mul _ hm4]
            refine lintegral_congr fun x => ?_
            have hm3 : Measurable fun y => tiltHeat L h f x y * Φ (Sum.inl y) :=
              hχi.comp measurable_prodMk_left
            rw [lintegral_const_mul _ (hm3.const_mul _), lintegral_const_mul _ hm3]
  have h3 : ∀ z : Plane, ∫⁻ ξ, freeRoot L h f ω (b * ENNReal.ofReal θ) (Sum.inl z) ξ * Φ ξ
      ∂siteM L Unit = ω z * χ z := fun z => by
    have hm3 : Measurable fun y => tiltHeat L h f z y * Φ (Sum.inl y) :=
      hχi.comp measurable_prodMk_left
    rw [lintegral_wait L (hr hv₂ _), hχdef, ← lintegral_const_mul _ hm3]
    simp [mul_assoc]
  have h4 : ∫⁻ ξ, freeRoot L h f ω (b * ENNReal.ofReal θ) (Sum.inr ()) ξ * Φ ξ ∂siteM L Unit =
      b * χ₀ := by
    rw [lintegral_wait L (hr hv₂ _)]
    simp [hχ₀, mul_assoc]
  simp_rw [h1, h2, h3, h4]
  exact square_le hA hA' ha haS hS hS' hω hω2 hb (he.comp measurable_inl) het.1 het.2 hχ χ₀

end BoseGas2D.Gas.WaitUpper
