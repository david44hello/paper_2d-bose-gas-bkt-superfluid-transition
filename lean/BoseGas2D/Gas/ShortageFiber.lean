-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageHole

/-!
# Shortage: one more factor

A function `ψ` of `n` positions is multiplied by a Lipschitz function `H` of `n + 1` positions, that is
normalized in the first position. The norm does not change, and the kinetic energy grows at most by
the Dirichlet integral of `H` over the first position.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

/-! ### Bounded measurable functions -/

/-- Bounded measurable functions. -/
def IsBdd {E : Type*} [MeasurableSpace E] (f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ M, ∀ x, |f x| ≤ M

section Bdd

variable {E E' : Type*} [MeasurableSpace E] [MeasurableSpace E'] {f g : E → ℝ}

theorem IsBdd.add (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x + g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  exact ⟨hf.add hg, Mf + Mg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

theorem IsBdd.mul (hf : IsBdd f) (hg : IsBdd g) : IsBdd fun x => f x * g x := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  obtain ⟨hg, Mg, hMg⟩ := hg
  refine ⟨hf.mul hg, Mf * Mg, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) ((abs_nonneg _).trans (hMf x))

theorem isBdd_const (c : ℝ) : IsBdd fun _ : E => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem IsBdd.sq (hf : IsBdd f) : IsBdd fun x => f x ^ 2 := by
  simp_rw [pow_two]
  exact hf.mul hf

theorem IsBdd.comp (hf : IsBdd f) {h : E' → E} (hh : Measurable h) : IsBdd fun x => f (h x) := by
  obtain ⟨hf, Mf, hMf⟩ := hf
  exact ⟨hf.comp hh, Mf, fun x => hMf _⟩

theorem isBdd_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsBdd (f a)) :
    IsBdd fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBdd_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem IsBdd.integrable (hf : IsBdd f) (μ : Measure E) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨hf, M, hM⟩ := hf
  exact Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)

end Bdd

theorem IsTame.isBdd {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {f : E → ℝ} (hf : IsTame f) : IsBdd f := ⟨hf.continuous.measurable, hf.2⟩

theorem IsTame.isBdd_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsTame f) (v : E) :
    IsBdd fun x => fderiv ℝ f x v := by
  obtain ⟨C, -, hC⟩ := hf.exists_fderiv_le
  exact ⟨measurable_fderiv_apply_const ℝ f v, C * ‖v‖, fun x => hC x v⟩

theorem IsTame.isBdd_gradSq {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Plane) → ℝ}
    (hf : IsTame f) : IsBdd (gradSq f) :=
  isBdd_sum _ fun _ _ => isBdd_sum _ fun _ _ => (hf.isBdd_fderiv _).sq

theorem IsTame.isBdd_gradP {f : Plane → ℝ} (hf : IsTame f) : IsBdd (gradP f) :=
  isBdd_sum _ fun _ _ => (hf.isBdd_fderiv _).sq

theorem IsBdd.integrableOn_cells {L : ℝ} (hL : 0 < L) {ι : Type*} [Fintype ι]
    {f : (ι → Plane) → ℝ} (hf : IsBdd f) : IntegrableOn f (cells ι L) := by
  have h : cells ι L = univ.pi fun _ => cell L := by ext; simp [cells]
  have : IsFiniteMeasure ((volume : Measure (ι → Plane)).restrict (cells ι L)) :=
    isFiniteMeasure_restrict.2 (by
      rw [h, volume_pi_pi]
      simp only [Unfold.volume_cell hL, Finset.prod_const]
      exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  exact hf.integrable _

theorem IsBdd.integrableOn_cell {L : ℝ} (hL : 0 < L) {f : Plane → ℝ} (hf : IsBdd f) :
    IntegrableOn f (cell L) := by
  have := isFiniteMeasure_cell hL
  exact hf.integrable _

theorem measurable_cons_left {n : ℕ} (X : Fin n → Plane) :
    Measurable fun z : Plane => (Fin.cons z X : Fin (n + 1) → Plane) :=
  Unfold.measurable_cons measurable_id measurable_const

theorem IsBdd.cons_left {n : ℕ} {f : (Fin (n + 1) → Plane) → ℝ} (hf : IsBdd f) (X : Fin n → Plane) :
    IsBdd fun z => f (Fin.cons z X) := hf.comp (measurable_cons_left X)

/-! ### The square integral over the first position -/

/-- The square integral of `H` over the first position. -/
def area (L : ℝ) {n : ℕ} (H : (Fin (n + 1) → Plane) → ℝ) (X : Fin n → Plane) : ℝ :=
  ∫ z in cell L, H (Fin.cons z X) ^ 2

/-- The factor that depends on the old positions only. -/
def amp (L : ℝ) {n : ℕ} (H : (Fin (n + 1) → Plane) → ℝ) (ψ : (Fin n → Plane) → ℝ)
    (X : Fin n → Plane) : ℝ := ψ X * (√(area L H X))⁻¹

/-- The new function. -/
def grow (L : ℝ) {n : ℕ} (H : (Fin (n + 1) → Plane) → ℝ) (ψ : (Fin n → Plane) → ℝ)
    (Y : Fin (n + 1) → Plane) : ℝ := amp L H ψ (Fin.tail Y) * H Y

theorem grow_cons (L : ℝ) {n : ℕ} (H : (Fin (n + 1) → Plane) → ℝ) (ψ : (Fin n → Plane) → ℝ)
    (z : Plane) (X : Fin n → Plane) :
    grow L H ψ (Fin.cons z X) = amp L H ψ X * H (Fin.cons z X) := by
  rw [grow, Fin.tail_cons]

theorem abs_inv_sqrt_sub_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |(√x)⁻¹ - (√y)⁻¹| ≤ (2 * √a ^ 3)⁻¹ * |x - y| := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hp : √a ≤ √x := Real.sqrt_le_sqrt hx
  have hq : √a ≤ √y := Real.sqrt_le_sqrt hy
  have hx2 := Real.sq_sqrt (ha.le.trans hx)
  have hy2 := Real.sq_sqrt (ha.le.trans hy)
  set p := √x
  set q := √y
  set s := √a
  have hp0 : 0 < p := hs.trans_le hp
  have hq0 : 0 < q := hs.trans_le hq
  have h1 : p⁻¹ - q⁻¹ = (q - p) / (p * q) := by field_simp
  have h2 : x - y = -((q - p) * (p + q)) := by rw [← hx2, ← hy2]; ring
  rw [h1, h2, abs_neg, abs_div, abs_of_pos (mul_pos hp0 hq0), abs_mul,
    abs_of_pos (add_pos hp0 hq0), inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h3 : 2 * s ≤ p + q := by linarith
  have h4 : s * s ≤ p * q := mul_le_mul hp hq hs.le hp0.le
  calc 2 * s ^ 3 = (2 * s) * (s * s) := by ring
    _ ≤ (p + q) * (p * q) := mul_le_mul h3 h4 (by positivity) (by positivity)

theorem hasDerivAt_inv_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (√y)⁻¹) (-(2⁻¹ * (√x)⁻¹ ^ 3)) x := by
  have hs : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  convert! (Real.hasDerivAt_sqrt hx.ne').inv hs using 1
  field_simp

section Fiber

variable {L : ℝ} {n : ℕ} {H : (Fin (n + 1) → Plane) → ℝ} {ψ : (Fin n → Plane) → ℝ} {a : ℝ}

theorem area_lipschitz (hL : 0 < L) (hH : IsTame H) : ∃ C, LipschitzWith C (area L H) := by
  obtain ⟨⟨C, hC⟩, -⟩ := hH.mul hH
  refine ⟨_, LipschitzWith.of_dist_le' (K := C * L ^ 2) fun X X' => ?_⟩
  have hi := fun X : Fin n → Plane => (hH.isBdd.cons_left X).sq.integrableOn_cell hL
  rw [area, area, Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hi X) (hi X')]
  have h : ∀ z ∈ cell L, ‖H (Fin.cons z X) ^ 2 - H (Fin.cons z X') ^ 2‖ ≤ C * dist X X' :=
    fun z _ => by
      have h1 := hC.dist_le_mul (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons z X')
      rw [Real.dist_eq, ← sq, ← sq] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.2)
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simpa using dist_le_pi_dist X X' i
  refine (norm_setIntegral_le_of_norm_le_const (by
    rw [Unfold.volume_cell hL]; exact ENNReal.ofReal_lt_top) h).trans (le_of_eq ?_)
  rw [volume_real_cell hL]
  ring

theorem area_periodic (hH : IsPeriodic L H) (X : Fin n → Plane) (u : Fin n → Fin 2 → ℤ) :
    area L H (fun i => X i + period L (u i)) = area L H X := by
  rw [area, area]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := hH (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons 0 u)
  simp only at h ⊢
  rw [← h]
  congr 2
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Unfold.period_zero]

theorem inv_sqrt_area_tame (hL : 0 < L) (hH : IsTame H) (ha : 0 < a) (hA : ∀ X, a ≤ area L H X) :
    IsTame fun X => (√(area L H X))⁻¹ := by
  obtain ⟨C, hC⟩ := area_lipschitz hL hH
  refine ⟨⟨_, LipschitzWith.of_dist_le' (K := (2 * √a ^ 3)⁻¹ * C) fun X X' => ?_⟩, (√a)⁻¹,
    fun X => ?_⟩
  · have h1 := abs_inv_sqrt_sub_le ha (hA X) (hA X')
    have h2 := hC.dist_le_mul X X'
    rw [Real.dist_eq] at h2 ⊢
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hA X))

theorem amp_tame (hL : 0 < L) (hH : IsTame H) (ha : 0 < a) (hA : ∀ X, a ≤ area L H X)
    (hψ : IsTame ψ) : IsTame (amp L H ψ) := hψ.mul (inv_sqrt_area_tame hL hH ha hA)

theorem grow_tame (hL : 0 < L) (hH : IsTame H) (ha : 0 < a) (hA : ∀ X, a ≤ area L H X)
    (hψ : IsTame ψ) : IsTame (grow L H ψ) :=
  ((amp_tame hL hH ha hA hψ).comp ⟨1, lipschitz_tail⟩).mul hH

theorem grow_periodic (hH : IsPeriodic L H) (hψ : IsPeriodic L ψ) : IsPeriodic L (grow L H ψ) := by
  intro Y u
  have h1 : Fin.tail (fun i => Y i + period L (u i)) =
      fun i => Fin.tail Y i + period L (Fin.tail u i) := rfl
  rw [grow, grow, h1, hH Y u, amp, amp, hψ, area_periodic hH]

theorem amp_sq_mul_area (ha : 0 < a) (hA : ∀ X, a ≤ area L H X) (X : Fin n → Plane) :
    amp L H ψ X ^ 2 * area L H X = ψ X ^ 2 := by
  have h := ha.trans_le (hA X)
  rw [amp, mul_pow, inv_pow, Real.sq_sqrt h.le, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem amp_sq_le (ha : 0 < a) (hA : ∀ X, a ≤ area L H X) (X : Fin n → Plane) :
    amp L H ψ X ^ 2 ≤ a⁻¹ * ψ X ^ 2 := by
  have h := ha.trans_le (hA X)
  rw [amp, mul_pow, inv_pow, Real.sq_sqrt h.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (hA X)) (sq_nonneg _)

/-- **The norm.** -/
theorem integral_grow_sq (hL : 0 < L) (hH : IsTame H) (ha : 0 < a) (hA : ∀ X, a ≤ area L H X)
    (hψ : IsTame ψ) :
    ∫ Y in cells (Fin (n + 1)) L, grow L H ψ Y ^ 2 = ∫ X in cells (Fin n) L, ψ X ^ 2 := by
  rw [integral_cells_cons ((grow_tame hL hH ha hA hψ).isBdd.sq.integrableOn_cells hL)]
  refine integral_congr_ae (ae_of_all _ fun X => ?_)
  simp only [grow_cons, mul_pow]
  rw [integral_const_mul, ← area, amp_sq_mul_area ha hA]

/-! ### Derivatives -/

theorem fderiv_amp {X : Fin n → Plane} (hψ : DifferentiableAt ℝ ψ X)
    (hA : DifferentiableAt ℝ (area L H) X) (h0 : 0 < area L H X) (w : Fin n → Plane) :
    fderiv ℝ (amp L H ψ) X w = fderiv ℝ ψ X w * (√(area L H X))⁻¹ -
      2⁻¹ * ψ X * (√(area L H X))⁻¹ ^ 3 * fderiv ℝ (area L H) X w := by
  have h : HasFDerivAt (amp L H ψ) (ψ X • (-(2⁻¹ * (√(area L H X))⁻¹ ^ 3)) • fderiv ℝ (area L H) X +
      (√(area L H X))⁻¹ • fderiv ℝ ψ X) X :=
    hψ.hasFDerivAt.mul ((hasDerivAt_inv_sqrt h0).comp_hasFDerivAt X hA.hasFDerivAt)
  rw [h.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The derivative of the square integral. -/
theorem fderiv_area (hL : 0 < L) (hH : IsTame H) {X : Fin n → Plane}
    (hA : DifferentiableAt ℝ (area L H) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), DifferentiableAt ℝ H (Fin.cons z X))
    (w : Fin n → Plane) :
    fderiv ℝ (area L H) X w = ∫ z in cell L, 2 * (H (Fin.cons z X) *
      fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)) := by
  have := isFiniteMeasure_cell hL
  obtain ⟨⟨C, hC⟩, -⟩ := hH.mul hH
  have hm := fun X : Fin n → Plane => (hH.isBdd.cons_left X).1
  have h1 := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict (cell L))
    (F := fun (s : ℝ) z => H (Fin.cons z (X + s • w)) ^ 2) (x₀ := 0)
    (s := univ) (bound := fun _ => C * ‖w‖)
    (F' := fun z => 2 * (H (Fin.cons z X) * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)))
    univ_mem
    (Eventually.of_forall fun s => ((hm (X + s • w)).pow_const 2).aestronglyMeasurable)
    ((hH.isBdd.cons_left _).sq.integrableOn_cell hL)
    (((hm X).mul ((hH.isBdd_fderiv _).cons_left X).1).const_mul 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_) (integrable_const _) (hd.mono fun z hz => ?_)
  · have h2 : HasDerivAt (fun s : ℝ => area L H (X + s • w)) (fderiv ℝ (area L H) X w) 0 :=
      hA.hasFDerivAt.hasLineDerivAt w
    exact h2.unique h1.2
  · refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun s s' => ?_)
    have h2 := hC.dist_le_mul (Fin.cons z (X + s • w) : Fin (n + 1) → Plane)
      (Fin.cons z (X + s' • w))
    rw [← sq, ← sq] at h2
    refine h2.trans ?_
    have h3 : dist (Fin.cons z (X + s • w) : Fin (n + 1) → Plane) (Fin.cons z (X + s' • w)) ≤
        ‖w‖ * dist s s' := by
      rw [cons_add_smul, cons_add_smul, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_cons_zero_le w) (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_left h3 C.2).trans (le_of_eq ?_)
    simp
    ring
  · have h2 : HasDerivAt (fun s : ℝ => H ((Fin.cons z X : Fin (n + 1) → Plane) +
        s • (Fin.cons 0 w : Fin (n + 1) → Plane)))
        (fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)) 0 :=
      hz.hasFDerivAt.hasLineDerivAt _
    have h3 := h2.pow 2
    simp_rw [cons_add_smul]
    convert! h3 using 1
    simp
    ring

/-- The normalization projects the derivatives in the old positions. -/
theorem integral_old_direction_le (hL : 0 < L) (hH : IsTame H) (ha : 0 < a)
    (hA : ∀ X, a ≤ area L H X) {X : Fin n → Plane}
    (hψ : DifferentiableAt ℝ ψ X) (hAd : DifferentiableAt ℝ (area L H) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), DifferentiableAt ℝ H (Fin.cons z X))
    (w : Fin n → Plane) :
    ∫ z in cell L, (fderiv ℝ (amp L H ψ) X w * H (Fin.cons z X) +
        amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)) ^ 2 ≤
      fderiv ℝ ψ X w ^ 2 + a⁻¹ * ψ X ^ 2 * ∫ z in cell L,
        fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w) ^ 2 := by
  have h0 : 0 < area L H X := ha.trans_le (hA X)
  have hHb := hH.isBdd.cons_left X
  have hD := (hH.isBdd_fderiv (Fin.cons 0 w)).cons_left X
  have hDA := fderiv_area hL hH hAd hd w
  have hq := amp_sq_le (ψ := ψ) ha hA X
  have hF := fderiv_amp hψ hAd h0 w
  set Da := fderiv ℝ (amp L H ψ) X w with hDadef
  set I := ∫ z in cell L, fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w) ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun z => sq_nonneg _
  have h1 : ∀ z, (Da * H (Fin.cons z X) +
        amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)) ^ 2 =
      (Da ^ 2 * H (Fin.cons z X) ^ 2 + Da * amp L H ψ X * (2 * (H (Fin.cons z X) *
          fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)))) +
        amp L H ψ X ^ 2 * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w) ^ 2 := fun z => by
    ring
  have b1 := (isBdd_const (Da ^ 2)).mul hHb.sq
  have b2 := (isBdd_const (Da * amp L H ψ X)).mul ((isBdd_const 2).mul (hHb.mul hD))
  have i1 := b1.integrableOn_cell hL
  have i2 := b2.integrableOn_cell hL
  have i3 := ((isBdd_const (amp L H ψ X ^ 2)).mul hD.sq).integrableOn_cell hL
  have h2 : ∫ z in cell L, (Da * H (Fin.cons z X) +
        amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 w)) ^ 2 =
      Da ^ 2 * area L H X + Da * amp L H ψ X * fderiv ℝ (area L H) X w + amp L H ψ X ^ 2 * I := by
    simp_rw [h1]
    rw [integral_add ((b1.add b2).integrableOn_cell hL) i3, integral_add i1 i2,
      integral_const_mul (Da ^ 2), integral_const_mul (Da * amp L H ψ X),
      integral_const_mul (amp L H ψ X ^ 2), ← hDA, ← hI, area]
  rw [h2]
  have hr : (√(area L H X))⁻¹ ^ 2 * area L H X = 1 := by
    rw [inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  have hqI := mul_le_mul_of_nonneg_right hq hI0
  have hamp : amp L H ψ X = ψ X * (√(area L H X))⁻¹ := rfl
  set r := (√(area L H X))⁻¹
  set A := area L H X
  set dA := fderiv ℝ (area L H) X w
  set P := fderiv ℝ ψ X w
  have h3 : Da ^ 2 * A + Da * amp L H ψ X * dA = P ^ 2 - (2⁻¹ * ψ X * r ^ 2 * dA) ^ 2 := by
    rw [hF, hamp]
    linear_combination (P - 2⁻¹ * ψ X * r ^ 2 * dA) ^ 2 * hr
  rw [h3]
  have := sq_nonneg (2⁻¹ * ψ X * r ^ 2 * dA)
  linarith

theorem fderiv_grow {X : Fin n → Plane} {z : Plane} (hq : DifferentiableAt ℝ (amp L H ψ) X)
    (hh : DifferentiableAt ℝ H (Fin.cons z X)) (e : Plane) (w : Fin n → Plane) :
    fderiv ℝ (grow L H ψ) (Fin.cons z X) (Fin.cons e w) =
      fderiv ℝ (amp L H ψ) X w * H (Fin.cons z X) +
        amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons e w) := by
  set Y : Fin (n + 1) → Plane := Fin.cons z X with hY
  have hYt : Fin.tail Y = X := by simp [hY]
  have h1 : HasFDerivAt (fun Y' : Fin (n + 1) → Plane => amp L H ψ (Fin.tail Y'))
      ((fderiv ℝ (amp L H ψ) X).comp (tailL n)) Y :=
    HasFDerivAt.comp Y (g := amp L H ψ)
      (by rw [hYt]; exact hq.hasFDerivAt) (tailL n).hasFDerivAt
  have h2 : HasFDerivAt (grow L H ψ) _ Y := h1.mul hh.hasFDerivAt
  have ht : tailL n (Fin.cons e w) = w := by rw [tailL_apply, Fin.tail_cons]
  rw [h2.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hYt,
    ContinuousLinearMap.comp_apply, ht]
  ring

/-- The kinetic energy over the first position. -/
theorem integral_fiber_le (hL : 0 < L) (hH : IsTame H) (ha : 0 < a) (hA : ∀ X, a ≤ area L H X)
    {g : ℝ} {X : Fin n → Plane}
    (hg : ∫ z in cell L, gradSq H (Fin.cons z X) ≤ g)
    (hψ : DifferentiableAt ℝ ψ X) (hAd : DifferentiableAt ℝ (area L H) X)
    (hq : DifferentiableAt ℝ (amp L H ψ) X)
    (hd : ∀ᵐ z ∂(volume.restrict (cell L)), DifferentiableAt ℝ H (Fin.cons z X)) :
    ∫ z in cell L, gradSq (grow L H ψ) (Fin.cons z X) ≤ gradSq ψ X + a⁻¹ * g * ψ X ^ 2 := by
  have hHb := hH.isBdd.cons_left X
  have hD := fun v => (hH.isBdd_fderiv v).cons_left X
  set v₀ : Fin 2 → Fin (n + 1) → Plane := fun e => Fin.cons (EuclideanSpace.single e 1) 0 with hv₀
  set w₁ : Fin n → Fin 2 → Fin n → Plane := fun i e => Pi.single i (EuclideanSpace.single e 1)
    with hw₁
  have b2 : IsBdd fun z => ∑ e : Fin 2, fderiv ℝ H (Fin.cons z X) (v₀ e) ^ 2 :=
    isBdd_sum _ fun e _ => (hD (v₀ e)).sq
  have b3 : ∀ i e, IsBdd fun z => (fderiv ℝ (amp L H ψ) X (w₁ i e) * H (Fin.cons z X) +
      amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e))) ^ 2 := fun i e =>
    (((isBdd_const _).mul hHb).add ((isBdd_const _).mul (hD _))).sq
  have b4 := isBdd_sum Finset.univ fun i _ => isBdd_sum Finset.univ fun e _ => b3 i e
  have b6 := (isBdd_const (E := Plane) (amp L H ψ X ^ 2)).mul b2
  have h1 : ∫ z in cell L, gradSq (grow L H ψ) (Fin.cons z X) =
      ∫ z in cell L, (amp L H ψ X ^ 2 * ∑ e : Fin 2, fderiv ℝ H (Fin.cons z X) (v₀ e) ^ 2 +
        ∑ i, ∑ e, (fderiv ℝ (amp L H ψ) X (w₁ i e) * H (Fin.cons z X) +
          amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e))) ^ 2) := by
    refine integral_congr_ae (hd.mono fun z hz => ?_)
    simp only
    rw [gradSq_cons]
    simp_rw [fderiv_grow hq hz]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_zero]
    ring
  rw [h1, integral_add (b6.integrableOn_cell hL) (b4.integrableOn_cell hL), integral_const_mul,
    integral_finsetSum _ fun e _ => (hD (v₀ e)).sq.integrableOn_cell hL,
    integral_finsetSum _ fun i _ =>
      (isBdd_sum Finset.univ fun e _ => b3 i e).integrableOn_cell hL]
  simp_rw [integral_finsetSum Finset.univ fun e _ => (b3 _ e).integrableOn_cell hL]
  have h5 : ∑ i, ∑ e, ∫ z in cell L, (fderiv ℝ (amp L H ψ) X (w₁ i e) * H (Fin.cons z X) +
        amp L H ψ X * fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e))) ^ 2 ≤
      gradSq ψ X + a⁻¹ * ψ X ^ 2 * ∑ i, ∑ e, ∫ z in cell L,
        fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e)) ^ 2 := by
    rw [gradSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e _ => integral_old_direction_le hL hH ha hA hψ hAd hd (w₁ i e)
  have h6 : (∑ e : Fin 2, ∫ z in cell L, fderiv ℝ H (Fin.cons z X) (v₀ e) ^ 2) +
      ∑ i, ∑ e, ∫ z in cell L, fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e)) ^ 2 ≤ g := by
    refine le_trans (le_of_eq ?_) hg
    simp_rw [gradSq_cons]
    have b7 := fun i : Fin n => isBdd_sum Finset.univ fun (e : Fin 2) _ =>
      (hD (Fin.cons 0 (w₁ i e))).sq
    have b9 := isBdd_sum Finset.univ fun (i : Fin n) _ => b7 i
    rw [integral_add (b2.integrableOn_cell hL) (b9.integrableOn_cell hL),
      integral_finsetSum _ fun e _ => (hD (v₀ e)).sq.integrableOn_cell hL,
      integral_finsetSum _ fun i _ => (b7 i).integrableOn_cell hL]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun e _ => (hD (Fin.cons 0 (w₁ i e))).sq.integrableOn_cell hL]
  set S₁ := ∑ e : Fin 2, ∫ z in cell L, fderiv ℝ H (Fin.cons z X) (v₀ e) ^ 2
  set S₂ := ∑ i, ∑ e, ∫ z in cell L, fderiv ℝ H (Fin.cons z X) (Fin.cons 0 (w₁ i e)) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun e _ => integral_nonneg fun z => sq_nonneg _
  have h8 := mul_le_mul_of_nonneg_right (amp_sq_le (ψ := ψ) ha hA X) hS₁
  have h9 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (inv_nonneg.2 ha.le) (sq_nonneg (ψ X)))
  linarith

/-- **The kinetic energy.** -/
theorem integral_gradSq_grow_le (hL : 0 < L) (hH : IsTame H) (ha : 0 < a)
    (hA : ∀ X, a ≤ area L H X) (hψt : IsTame ψ) {g : ℝ}
    (hg : ∀ᵐ X : Fin n → Plane, ∫ z in cell L, gradSq H (Fin.cons z X) ≤ g) :
    ∫ Y in cells (Fin (n + 1)) L, gradSq (grow L H ψ) Y ≤
      (∫ X in cells (Fin n) L, gradSq ψ X) + a⁻¹ * g * ∫ X in cells (Fin n) L, ψ X ^ 2 := by
  have hT := grow_tame hL hH ha hA hψt
  have b2 := hψt.isBdd_gradSq
  have b3 : IsBdd fun X => a⁻¹ * g * ψ X ^ 2 := (isBdd_const _).mul hψt.isBdd.sq
  have i1 := hT.isBdd_gradSq.integrableOn_cells hL
  rw [integral_cells_cons i1, ← integral_const_mul,
    ← integral_add (b2.integrableOn_cells hL) (b3.integrableOn_cells hL)]
  refine integral_mono_ae (integrableOn_prod i1).integral_prod_left
    ((b2.add b3).integrableOn_cells hL) (ae_restrict_of_ae ?_)
  obtain ⟨CH, hCH⟩ := hH.1
  obtain ⟨Cψ, hCψ⟩ := hψt.1
  obtain ⟨CA, hCA⟩ := area_lipschitz hL hH
  obtain ⟨Cq, hCq⟩ := (amp_tame hL hH ha hA hψt).1
  filter_upwards [hg, hCψ.ae_differentiableAt, hCA.ae_differentiableAt, hCq.ae_differentiableAt,
    ae_cons hCH.ae_differentiableAt] with X h1 h2 h3 h4 h5
  exact integral_fiber_le hL hH ha hA h1 h2 h3 h4 (ae_restrict_of_ae h5)

end Fiber

end BoseGas2D.Gas.Shortage
