-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsPi
public import BoseGas2D.Gas.LoopBoundsHeat
public import BoseGas2D.Gas.LoopGas

/-!
# Particles that may wait in a finite set of states

A particle is either at a point of the torus or in one of finitely many states `s`. From the point `x`
it goes to the state `s` with the amplitude `G s x`. For small amplitudes the mixing is bounded by a
field on the torus and a slower decay in the states.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.RareArms

open LoopBounds

variable {σ : Type} [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ]

/-- A point of the plane or a state. -/
abbrev Site (σ : Type) : Type := Plane ⊕ σ

instance isFiniteMeasure_cell (L : ℝ) : IsFiniteMeasure ((volume : Measure Plane).restrict (cell L)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  by_cases hL : 0 < L
  · rw [volume_cell hL]; exact ENNReal.ofReal_lt_top
  · have h : cell L = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hL ?_
      exact (hx 0).1.trans_lt (hx 0).2
    rw [h]; simp

/-- Lebesgue measure on the cell and the counting measure on the states. -/
def siteM (L : ℝ) (σ : Type) [MeasurableSpace σ] : Measure (Site σ) :=
  ((volume : Measure Plane).restrict (cell L)).map Sum.inl + Measure.count.map Sum.inr

instance (L : ℝ) : IsFiniteMeasure (siteM L σ) := by
  unfold siteM; infer_instance

theorem lintegral_siteM (L : ℝ) {F : Site σ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ, F ξ ∂siteM L σ = (∫⁻ x in cell L, F (Sum.inl x)) + ∑ s, F (Sum.inr s) := by
  unfold siteM
  rw [lintegral_add_measure, lintegral_map hF measurable_inl, lintegral_map hF measurable_inr,
    lintegral_count, tsum_fintype]

/-- The position, with the value `0` for the states. -/
def pos : Site σ → Plane := Sum.elim id fun _ => 0

/-- The indicator function of the points. -/
def onPlane : Site σ → ℝ≥0∞ := Sum.elim (fun _ => 1) fun _ => 0

/-- The indicator function of the state `s`. -/
def onState (s : σ) : Site σ → ℝ≥0∞ := Sum.elim (fun _ => 0) fun s' => if s' = s then 1 else 0

/-- The amplitude to the state `s`. -/
def amp (G : σ → Plane → ℝ≥0∞) (a : σ → ℝ≥0∞) (s : σ) : Site σ → ℝ≥0∞ :=
  Sum.elim (G s) fun s' => if s' = s then a s else 0

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
@[fun_prop]
theorem measurable_pos : Measurable (pos : Site σ → Plane) := measurable_id.sumElim measurable_const

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
@[fun_prop]
theorem measurable_onPlane : Measurable (onPlane : Site σ → ℝ≥0∞) :=
  measurable_const.sumElim measurable_const

omit [Fintype σ] in
@[fun_prop]
theorem measurable_onState (s : σ) : Measurable (onState s) :=
  measurable_const.sumElim (Measurable.of_discrete)

omit [Fintype σ] in
theorem measurable_amp {G : σ → Plane → ℝ≥0∞} (hG : ∀ s, Measurable (G s)) (a : σ → ℝ≥0∞) (s : σ) :
    Measurable (amp G a s) := (hG s).sumElim (Measurable.of_discrete)

/-- A free step of a particle at a point. -/
def freeStep (L t : ℝ) (ξ η : Site σ) : ℝ≥0∞ :=
  onPlane ξ * onPlane η * pheat L t (pos η - pos ξ)

/-- A step with mixing. -/
def mixStep (L t : ℝ) (G : σ → Plane → ℝ≥0∞) (a : σ → ℝ≥0∞) (ξ η : Site σ) : ℝ≥0∞ :=
  freeStep L t ξ η + ∑ s, amp G a s ξ * amp G a s η

/-- A step without mixing, with the field `1 + W = ω²`. -/
def fieldStep (L t : ℝ) (ω : Plane → ℝ≥0∞) (b : σ → ℝ≥0∞) (ξ η : Site σ) : ℝ≥0∞ :=
  ω (pos ξ) * freeStep L t ξ η * ω (pos η) + ∑ s, b s ^ 2 * (onState s ξ * onState s η)

/-- A root of the step with mixing. -/
def mixRoot (L t : ℝ) (G : σ → Plane → ℝ≥0∞) (a : σ → ℝ≥0∞) (ξ η : Site σ) : ℝ≥0∞ :=
  freeStep L t ξ η + ∑ s, amp G a s ξ * onState s η

/-- A root of the step with the field. -/
def fieldRoot (L t : ℝ) (ω : Plane → ℝ≥0∞) (b : σ → ℝ≥0∞) (ξ η : Site σ) : ℝ≥0∞ :=
  ω (pos ξ) * freeStep L t ξ η + ∑ s, b s * (onState s ξ * onState s η)

section Measurability

variable {L t : ℝ} {G : σ → Plane → ℝ≥0∞} {a b : σ → ℝ≥0∞} {ω : Plane → ℝ≥0∞}
  {X : Type*} [MeasurableSpace X] {f g : X → Site σ}

omit [Fintype σ] [DecidableEq σ] [DiscreteMeasurableSpace σ] in
theorem measurable_freeStep (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => freeStep L t (f x) (g x) := by
  unfold freeStep
  exact ((measurable_onPlane.comp hf).mul (measurable_onPlane.comp hg)).mul
    ((measurable_pheat L t).comp ((measurable_pos.comp hg).sub (measurable_pos.comp hf)))

theorem measurable_mixStep (hG : ∀ s, Measurable (G s)) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => mixStep L t G a (f x) (g x) := by
  unfold mixStep
  exact (measurable_freeStep hf hg).add (Finset.measurable_fun_sum _ fun s _ =>
    ((measurable_amp hG a s).comp hf).mul ((measurable_amp hG a s).comp hg))

theorem measurable_fieldStep (hω : Measurable ω) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => fieldStep L t ω b (f x) (g x) := by
  unfold fieldStep
  exact (((hω.comp (measurable_pos.comp hf)).mul (measurable_freeStep hf hg)).mul
    (hω.comp (measurable_pos.comp hg))).add (Finset.measurable_fun_sum _ fun s _ =>
    (((measurable_onState s).comp hf).mul ((measurable_onState s).comp hg)).const_mul _)

theorem measurable_mixRoot (hG : ∀ s, Measurable (G s)) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => mixRoot L t G a (f x) (g x) := by
  unfold mixRoot
  exact (measurable_freeStep hf hg).add (Finset.measurable_fun_sum _ fun s _ =>
    ((measurable_amp hG a s).comp hf).mul ((measurable_onState s).comp hg))

theorem measurable_fieldRoot (hω : Measurable ω) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => fieldRoot L t ω b (f x) (g x) := by
  unfold fieldRoot
  exact ((hω.comp (measurable_pos.comp hf)).mul (measurable_freeStep hf hg)).add
    (Finset.measurable_fun_sum _ fun s _ =>
    (((measurable_onState s).comp hf).mul ((measurable_onState s).comp hg)).const_mul _)

end Measurability

section Values

variable (L t : ℝ) (G : σ → Plane → ℝ≥0∞) (a b : σ → ℝ≥0∞) (ω : Plane → ℝ≥0∞)

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem freeStep_inl_inl (x y : Plane) :
    freeStep L t (Sum.inl x : Site σ) (Sum.inl y) = pheat L t (y - x) := by
  simp [freeStep, onPlane, pos]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem freeStep_inr_left (s : σ) (η : Site σ) : freeStep L t (Sum.inr s) η = 0 := by
  simp [freeStep, onPlane]

omit [Fintype σ] [DecidableEq σ] [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem freeStep_inr_right (ξ : Site σ) (s : σ) : freeStep L t ξ (Sum.inr s) = 0 := by
  simp [freeStep, onPlane]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixStep_inl_inl (x y : Plane) : mixStep L t G a (Sum.inl x) (Sum.inl y) =
    pheat L t (y - x) + ∑ s, G s x * G s y := by simp [mixStep, amp]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixStep_inl_inr (x : Plane) (s : σ) : mixStep L t G a (Sum.inl x) (Sum.inr s) =
    G s x * a s := by simp [mixStep, amp]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixStep_inr_inl (s : σ) (y : Plane) : mixStep L t G a (Sum.inr s) (Sum.inl y) =
    a s * G s y := by simp [mixStep, amp]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixStep_inr_inr (s s' : σ) : mixStep L t G a (Sum.inr s) (Sum.inr s') =
    if s = s' then a s ^ 2 else 0 := by
  by_cases h : s = s'
  · subst h; simp [mixStep, amp, sq]
  · simp only [mixStep, amp, Sum.elim_inr, freeStep_inr_left, zero_add, ite_eq_right h]
    refine Finset.sum_eq_zero fun s₁ _ => ?_
    by_cases h1 : s = s₁
    · subst h1; simp [Ne.symm h]
    · simp [h1]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixRoot_inl_inl (x y : Plane) : mixRoot L t G a (Sum.inl x) (Sum.inl y) =
    pheat L t (y - x) := by simp [mixRoot, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixRoot_inl_inr (x : Plane) (s : σ) : mixRoot L t G a (Sum.inl x) (Sum.inr s) =
    G s x := by simp [mixRoot, onState, amp]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixRoot_inr_inl (s : σ) (y : Plane) :
    mixRoot L t G a (Sum.inr s) (Sum.inl y) = 0 := by simp [mixRoot, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem mixRoot_inr_inr (s s' : σ) : mixRoot L t G a (Sum.inr s) (Sum.inr s') =
    if s = s' then a s else 0 := by
  by_cases h : s = s' <;> simp [mixRoot, onState, amp, h]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldStep_inl_inl (x y : Plane) : fieldStep L t ω b (Sum.inl x) (Sum.inl y) =
    ω x * pheat L t (y - x) * ω y := by simp [fieldStep, onState, pos]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldStep_inl_inr (x : Plane) (s : σ) :
    fieldStep L t ω b (Sum.inl x) (Sum.inr s) = 0 := by simp [fieldStep, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldStep_inr_inl (s : σ) (y : Plane) :
    fieldStep L t ω b (Sum.inr s) (Sum.inl y) = 0 := by simp [fieldStep, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldStep_inr_inr (s s' : σ) : fieldStep L t ω b (Sum.inr s) (Sum.inr s') =
    if s = s' then b s ^ 2 else 0 := by
  by_cases h : s = s' <;> simp [fieldStep, onState, h]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldRoot_inl_inl (x y : Plane) : fieldRoot L t ω b (Sum.inl x) (Sum.inl y) =
    ω x * pheat L t (y - x) := by simp [fieldRoot, onState, pos]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldRoot_inl_inr (x : Plane) (s : σ) :
    fieldRoot L t ω b (Sum.inl x) (Sum.inr s) = 0 := by simp [fieldRoot, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldRoot_inr_inl (s : σ) (y : Plane) :
    fieldRoot L t ω b (Sum.inr s) (Sum.inl y) = 0 := by simp [fieldRoot, onState]

omit [MeasurableSpace σ] [DiscreteMeasurableSpace σ] in
@[simp] theorem fieldRoot_inr_inr (s s' : σ) : fieldRoot L t ω b (Sum.inr s) (Sum.inr s') =
    if s = s' then b s else 0 := by
  by_cases h : s = s' <;> simp [fieldRoot, onState, h]

end Values

/-! ### The roots -/

section Roots

variable {L t : ℝ} {G : σ → Plane → ℝ≥0∞} {a b : σ → ℝ≥0∞} {ω : Plane → ℝ≥0∞}

theorem lintegral_pheat_half (hL : 0 < L) (ht : 0 < t) (x y : Plane) :
    ∫⁻ z in cell L, pheat L (t / 2) (z - x) * pheat L (t / 2) (z - y) = pheat L t (y - x) := by
  simp_rw [pheat_sub_comm L (t / 2) _ y]
  rw [lintegral_pheat_mul_pheat hL (half_pos ht) (half_pos ht), add_halves]

theorem lintegral_mixRoot (hL : 0 < L) (ht : 0 < t) (hG : ∀ s, Measurable (G s)) (ξ η : Site σ) :
    ∫⁻ ζ, mixRoot L (t / 2) G a ξ ζ * mixRoot L (t / 2) G a η ζ ∂siteM L σ =
      mixStep L t G a ξ η := by
  have hm : Measurable fun ζ : Site σ =>
      mixRoot L (t / 2) G a ξ ζ * mixRoot L (t / 2) G a η ζ :=
    (measurable_mixRoot hG measurable_const measurable_id).mul
      (measurable_mixRoot hG measurable_const measurable_id)
  rw [lintegral_siteM L hm]
  rcases ξ with x | s <;> rcases η with y | s'
  · simp [lintegral_pheat_half hL ht]
  · simp
  · simp
  · by_cases h : s = s' <;> simp [h, sq]

theorem lintegral_fieldRoot (hL : 0 < L) (ht : 0 < t) (hω : Measurable ω) (ξ η : Site σ) :
    ∫⁻ ζ, fieldRoot L (t / 2) ω b ξ ζ * fieldRoot L (t / 2) ω b η ζ ∂siteM L σ =
      fieldStep L t ω b ξ η := by
  have hm : Measurable fun ζ : Site σ =>
      fieldRoot L (t / 2) ω b ξ ζ * fieldRoot L (t / 2) ω b η ζ :=
    (measurable_fieldRoot hω measurable_const measurable_id).mul
      (measurable_fieldRoot hω measurable_const measurable_id)
  rw [lintegral_siteM L hm]
  rcases ξ with x | s <;> rcases η with y | s'
  · simp only [fieldRoot_inl_inl, fieldRoot_inl_inr, mul_zero, Finset.sum_const_zero, add_zero,
      fieldStep_inl_inl]
    rw [← lintegral_pheat_half hL ht, ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_mul_const _ (by fun_prop)]
    exact lintegral_congr fun z => by ring
  · simp
  · simp
  · by_cases h : s = s' <;> simp [h, sq]

/-! ### Completion of the square -/

theorem two_mul_le_of_mul_eq_one {r r' : ℝ≥0∞} (hr : r * r' = 1) (x y : ℝ≥0∞) :
    2 * (x * y) ≤ r ^ 2 * x ^ 2 + r' ^ 2 * y ^ 2 := by
  have h := two_mul_le_sq_add_sq (r * x) (r' * y)
  calc 2 * (x * y) = 2 * (r * x * (r' * y)) := by
        rw [show r * x * (r' * y) = r * r' * (x * y) by ring, hr, one_mul]
    _ ≤ _ := h
    _ = _ := by ring

theorem sq_sum_le (f : σ → ℝ≥0∞) :
    (∑ s, f s) ^ 2 ≤ 2 * Fintype.card σ * ∑ s, f s ^ 2 := by
  have h1 : ∀ s s', f s * f s' ≤ f s ^ 2 + f s' ^ 2 := fun s s' => by
    refine le_trans ?_ (two_mul_le_sq_add_sq (f s) (f s') |>.trans (by rw [sq, sq]))
    rw [two_mul]; exact le_self_add
  calc (∑ s, f s) ^ 2 = ∑ s, ∑ s', f s * f s' := by rw [sq, Finset.sum_mul_sum]
    _ ≤ ∑ s, ∑ s', (f s ^ 2 + f s' ^ 2) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun s' _ => h1 s s'
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

/-- The pointwise inequality at a point of the torus. -/
theorem square_le {r r' : σ → ℝ≥0∞} (hr : ∀ s, r s * r' s = 1) (g Φ : σ → ℝ≥0∞) (f : ℝ≥0∞) :
    (f + ∑ s, g s * Φ s) ^ 2 ≤ (1 + ∑ s, r s ^ 2 * g s) * f ^ 2 +
      ∑ s, (r' s ^ 2 * g s + 2 * Fintype.card σ * g s ^ 2) * Φ s ^ 2 := by
  have h1 : 2 * (f * ∑ s, g s * Φ s) ≤
      (∑ s, r s ^ 2 * g s) * f ^ 2 + ∑ s, r' s ^ 2 * g s * Φ s ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    calc 2 * (f * (g s * Φ s)) = g s * (2 * (f * Φ s)) := by ring
      _ ≤ g s * (r s ^ 2 * f ^ 2 + r' s ^ 2 * Φ s ^ 2) :=
          mul_le_mul_right (two_mul_le_of_mul_eq_one (hr s) f (Φ s)) (g s)
      _ = _ := by ring
  have h2 := sq_sum_le fun s => g s * Φ s
  calc (f + ∑ s, g s * Φ s) ^ 2
      = f ^ 2 + 2 * (f * ∑ s, g s * Φ s) + (∑ s, g s * Φ s) ^ 2 := by ring
    _ ≤ f ^ 2 + ((∑ s, r s ^ 2 * g s) * f ^ 2 + ∑ s, r' s ^ 2 * g s * Φ s ^ 2) +
          2 * Fintype.card σ * ∑ s, (g s * Φ s) ^ 2 := by gcongr
    _ = _ := by
        rw [Finset.mul_sum]
        simp only [add_mul, Finset.sum_add_distrib, one_mul]
        rw [Finset.sum_congr rfl fun s _ => show 2 * (Fintype.card σ : ℝ≥0∞) * (g s * Φ s) ^ 2 =
          2 * Fintype.card σ * g s ^ 2 * Φ s ^ 2 by ring]
        ring

/-- The weights of one particle that are admitted: largest in the states. -/
def IsLoose (e : Site σ → ℝ≥0∞) : Prop :=
  ∃ e₀, (∀ x, e (Sum.inl x) ≤ e₀) ∧ ∀ s, e (Sum.inr s) = e₀

/-- **Decoupling for one particle.** -/
theorem root_mono (hG : ∀ s, Measurable (G s)) (hω : Measurable ω) {r r' : σ → ℝ≥0∞}
    (hr : ∀ s, r s * r' s = 1) (hω2 : ∀ x, 1 + ∑ s, r s ^ 2 * G s x ≤ ω x ^ 2)
    (hab : ∀ s, a s ^ 2 + (r' s ^ 2 * (∫⁻ x in cell L, G s x) +
      2 * Fintype.card σ * ∫⁻ x in cell L, G s x ^ 2) ≤ b s ^ 2)
    (e : Site σ → ℝ≥0∞) (he : Measurable e) (hl : IsLoose e) (Φ : Site σ → ℝ≥0∞)
    (hΦ : Measurable Φ) :
    ∫⁻ ζ, e ζ * (∫⁻ ξ, mixRoot L t G a ζ ξ * Φ ξ ∂siteM L σ) ^ 2 ∂siteM L σ ≤
      ∫⁻ ζ, e ζ * (∫⁻ ξ, fieldRoot L t ω b ζ ξ * Φ ξ ∂siteM L σ) ^ 2 ∂siteM L σ := by
  obtain ⟨e₀, he1, he2⟩ := hl
  have hm1 : Measurable fun ζ : Site σ =>
      e ζ * (∫⁻ ξ, mixRoot L t G a ζ ξ * Φ ξ ∂siteM L σ) ^ 2 :=
    he.mul (Measurable.pow_const (Measurable.lintegral_prod_right'
      (f := fun p : Site σ × Site σ => mixRoot L t G a p.1 p.2 * Φ p.2)
      ((measurable_mixRoot hG measurable_fst measurable_snd).mul (hΦ.comp measurable_snd))) 2)
  have hm2 : Measurable fun ζ : Site σ =>
      e ζ * (∫⁻ ξ, fieldRoot L t ω b ζ ξ * Φ ξ ∂siteM L σ) ^ 2 :=
    he.mul (Measurable.pow_const (Measurable.lintegral_prod_right'
      (f := fun p : Site σ × Site σ => fieldRoot L t ω b p.1 p.2 * Φ p.2)
      ((measurable_fieldRoot hω measurable_fst measurable_snd).mul (hΦ.comp measurable_snd))) 2)
  rw [lintegral_siteM L hm1, lintegral_siteM L hm2]
  set f : Plane → ℝ≥0∞ := fun z => ∫⁻ x in cell L, pheat L t (x - z) * Φ (Sum.inl x) with hf
  have hfm : Measurable f := Measurable.lintegral_prod_right'
    (f := fun p : Plane × Plane => pheat L t (p.2 - p.1) * Φ (Sum.inl p.2))
    (((measurable_pheat L t).comp (measurable_snd.sub measurable_fst)).mul
      (hΦ.comp (measurable_inl.comp measurable_snd)))
  have hmr : ∀ ζ : Site σ, Measurable fun ξ : Site σ => mixRoot L t G a ζ ξ * Φ ξ := fun ζ =>
    (measurable_mixRoot hG measurable_const measurable_id).mul hΦ
  have hfr : ∀ ζ : Site σ, Measurable fun ξ : Site σ => fieldRoot L t ω b ζ ξ * Φ ξ := fun ζ =>
    (measurable_fieldRoot hω measurable_const measurable_id).mul hΦ
  have hfi : ∀ z : Plane, Measurable fun x : Plane => pheat L t (x - z) * Φ (Sum.inl x) := fun z =>
    ((measurable_pheat L t).comp (measurable_id.sub_const z)).mul (hΦ.comp measurable_inl)
  have h1 : ∀ z : Plane, ∫⁻ ξ, mixRoot L t G a (Sum.inl z) ξ * Φ ξ ∂siteM L σ =
      f z + ∑ s, G s z * Φ (Sum.inr s) := fun z => by
    rw [lintegral_siteM L (hmr _)]
    simp [hf]
  have h2 : ∀ s : σ, ∫⁻ ξ, mixRoot L t G a (Sum.inr s) ξ * Φ ξ ∂siteM L σ =
      a s * Φ (Sum.inr s) := fun s => by
    rw [lintegral_siteM L (hmr _)]
    simp
  have h3 : ∀ z : Plane, ∫⁻ ξ, fieldRoot L t ω b (Sum.inl z) ξ * Φ ξ ∂siteM L σ =
      ω z * f z := fun z => by
    rw [lintegral_siteM L (hfr _), hf, ← lintegral_const_mul _ (hfi z)]
    simp [mul_assoc]
  have h4 : ∀ s : σ, ∫⁻ ξ, fieldRoot L t ω b (Sum.inr s) ξ * Φ ξ ∂siteM L σ =
      b s * Φ (Sum.inr s) := fun s => by
    rw [lintegral_siteM L (hfr _)]
    simp
  simp_rw [h1, h2, h3, h4, he2]
  have hG2 : ∀ s, Measurable fun z => (r' s ^ 2 * G s z + 2 * Fintype.card σ * G s z ^ 2) :=
    fun s => ((hG s).const_mul _).add (((hG s).pow_const 2).const_mul _)
  have hGs : ∀ s, ∫⁻ z in cell L, (r' s ^ 2 * G s z + 2 * Fintype.card σ * G s z ^ 2) =
      r' s ^ 2 * (∫⁻ x in cell L, G s x) + 2 * Fintype.card σ * ∫⁻ x in cell L, G s x ^ 2 := by
    intro s
    rw [lintegral_add_left ((hG s).const_mul _), lintegral_const_mul _ (hG s),
      lintegral_const_mul _ ((hG s).pow_const 2)]
  calc (∫⁻ z in cell L, e (Sum.inl z) * (f z + ∑ s, G s z * Φ (Sum.inr s)) ^ 2) +
        ∑ s, e₀ * (a s * Φ (Sum.inr s)) ^ 2
      ≤ (∫⁻ z in cell L, (e (Sum.inl z) * (ω z * f z) ^ 2 + ∑ s, e₀ *
          Φ (Sum.inr s) ^ 2 * (r' s ^ 2 * G s z + 2 * Fintype.card σ * G s z ^ 2))) +
        ∑ s, e₀ * (a s * Φ (Sum.inr s)) ^ 2 := by
        refine add_le_add_left (lintegral_mono fun z => ?_) _
        calc e (Sum.inl z) * (f z + ∑ s, G s z * Φ (Sum.inr s)) ^ 2
            ≤ e (Sum.inl z) * ((1 + ∑ s, r s ^ 2 * G s z) * f z ^ 2 +
              ∑ s, (r' s ^ 2 * G s z + 2 * Fintype.card σ * G s z ^ 2) * Φ (Sum.inr s) ^ 2) :=
              mul_le_mul_right (square_le hr (fun s => G s z) (fun s => Φ (Sum.inr s)) (f z)) _
          _ ≤ e (Sum.inl z) * (ω z * f z) ^ 2 + e₀ *
              ∑ s, (r' s ^ 2 * G s z + 2 * Fintype.card σ * G s z ^ 2) * Φ (Sum.inr s) ^ 2 := by
              rw [mul_add, mul_pow]
              gcongr
              · exact hω2 z
              · exact he1 z
          _ = _ := by
              rw [Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun s _ => by ring
    _ = (∫⁻ z in cell L, e (Sum.inl z) * (ω z * f z) ^ 2) + ∑ s, e₀ * Φ (Sum.inr s) ^ 2 *
          (a s ^ 2 + (r' s ^ 2 * (∫⁻ x in cell L, G s x) +
            2 * Fintype.card σ * ∫⁻ x in cell L, G s x ^ 2)) := by
        have hm3 : Measurable fun z : Plane => e (Sum.inl z) * (ω z * f z) ^ 2 :=
          (he.comp measurable_inl).mul ((hω.mul hfm).pow_const 2)
        rw [lintegral_add_left hm3,
          lintegral_finsetSum _ fun s _ => (hG2 s).const_mul _, add_assoc,
          ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lintegral_const_mul _ (hG2 s), hGs]
        ring
    _ ≤ (∫⁻ z in cell L, e (Sum.inl z) * (ω z * f z) ^ 2) +
          ∑ s, e₀ * (b s * Φ (Sum.inr s)) ^ 2 := by
        refine add_le_add_right (Finset.sum_le_sum fun s _ => ?_) _
        calc _ ≤ e₀ * Φ (Sum.inr s) ^ 2 * b s ^ 2 := mul_le_mul_right (hab s) _
          _ = _ := by ring

end Roots

end BoseGas2D.Gas.RareArms
