-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ColouringTensor

/-!
# Coloured states

Functions `p_c` with `∑_c p_c² = 1` split a function `f` of the positions of the particles into the
functions `∏_i p_{s(i)}(x_i) f`, one for each colouring `s` of the particles. The norm is the sum of the
norms of the parts, and the energy is the sum of the energies of the parts with the potential lowered
by the field `∑_c |∇p_c|²`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Colouring

variable {ι κ γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype γ]

/-- The product of the functions of the colours of the particles. -/
def colProd (p : γ → Plane → ℝ) (s : ι → γ) (X : ι → Plane) : ℝ := ∏ i, p (s i) (X i)

/-- The part of a function that belongs to a colouring of the particles. -/
def col (p : γ → Plane → ℝ) (s : ι → γ) (f : (ι → Plane) → ℝ) (X : ι → Plane) : ℝ :=
  colProd p s X * f X

/-- The derivative of the function of a colour in a coordinate direction. -/
def dcol (p : γ → Plane → ℝ) (c : γ) (k : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ (p c) x (EuclideanSpace.single k 1)

/-- The field `∑_c |∇p_c|²`. -/
def field (p : γ → Plane → ℝ) (x : Plane) : ℝ := ∑ c, ∑ k, dcol p c k x ^ 2

/-- The energy of the particles in the field. -/
def fieldSum (p : γ → Plane → ℝ) (X : ι → Plane) : ℝ := ∑ i, field p (X i)

/-! ### Derivatives -/

omit [DecidableEq ι] [Fintype γ] in
theorem contDiff_colProd {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c)) (s : ι → γ) :
    ContDiff ℝ 1 (colProd p s) :=
  contDiff_prod fun i _ => (hp (s i)).comp (contDiff_pi.mp contDiff_id i)

omit [DecidableEq ι] [Fintype γ] in
theorem contDiff_col {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c)) (s : ι → γ)
    {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (col p s f) :=
  (contDiff_colProd hp s).mul hf

omit [Fintype γ] in
theorem pd_colProd {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c)) (s : ι → γ) (i : ι)
    (k : Fin 2) (X : ι → Plane) : pd i k (colProd p s) X =
      ∏ j, if j = i then dcol p (s j) k (X j) else p (s j) (X j) := by
  have h1 : ∀ j ∈ Finset.univ, HasFDerivAt (fun X : ι → Plane => p (s j) (X j))
      ((fderiv ℝ (p (s j)) (X j)).comp (ContinuousLinearMap.proj (R := ℝ) j)) X := fun j _ =>
    ((hp (s j)).differentiable (by simp) (X j)).hasFDerivAt.comp X
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Plane) j).hasFDerivAt
  have h2 := HasFDerivAt.finsetProd h1
  unfold pd
  rw [show colProd p s = fun X : ι → Plane => ∏ j, p (s j) (X j) from rfl, h2.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, mul_comm,
    Pi.single_eq_same]
  · congr 1
    exact Finset.prod_congr rfl fun j hj => (ite_eq_right (Finset.ne_of_mem_erase hj)).symm
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-! ### Sums over the colourings -/

omit [DecidableEq ι] in
theorem sum_colProd_sq [DecidableEq ι] {p : γ → Plane → ℝ} (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1)
    (X : ι → Plane) : ∑ s : ι → γ, colProd p s X ^ 2 = 1 := by
  simp only [colProd, ← Finset.prod_pow]
  rw [← Fintype.prod_sum fun i c => p c (X i) ^ 2]
  simp [hp1]

theorem sum_pd_colProd_sq {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) (i : ι) (k : Fin 2) (X : ι → Plane) :
    ∑ s : ι → γ, pd i k (colProd p s) X ^ 2 = ∑ c, dcol p c k (X i) ^ 2 := by
  simp only [pd_colProd hp, ← Finset.prod_pow]
  rw [← Fintype.prod_sum fun j c => (if j = i then dcol p c k (X j) else p c (X j)) ^ 2]
  have : ∀ j, ∑ c, (if j = i then dcol p c k (X j) else p c (X j)) ^ 2 =
      if j = i then ∑ c, dcol p c k (X j) ^ 2 else 1 := fun j => by
    split_ifs with h
    · rfl
    · exact hp1 _
  simp only [this, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- The derivative of `∑_c p_c² = 1`. -/
theorem sum_mul_dcol {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) (k : Fin 2) (x : Plane) : ∑ c, p c x * dcol p c k x = 0 := by
  have h1 : HasFDerivAt (fun x => ∑ c, p c x * p c x)
      (∑ c, (p c x • fderiv ℝ (p c) x + p c x • fderiv ℝ (p c) x)) x :=
    HasFDerivAt.fun_sum fun c _ =>
      ((hp c).differentiable (by simp) x).hasFDerivAt.fun_mul
        ((hp c).differentiable (by simp) x).hasFDerivAt
  have h2 : (fun x => ∑ c, p c x * p c x) = fun _ => 1 := funext fun x => by
    simpa only [sq] using hp1 x
  rw [h2] at h1
  have h3 := congrArg (fun A : Plane →L[ℝ] ℝ => A (EuclideanSpace.single k 1))
    (h1.unique (hasFDerivAt_const (1 : ℝ) x))
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply, Finset.sum_add_distrib] at h3
  unfold dcol
  linarith

theorem sum_colProd_mul_pd {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) (i : ι) (k : Fin 2) (X : ι → Plane) :
    ∑ s : ι → γ, colProd p s X * pd i k (colProd p s) X = 0 := by
  simp only [pd_colProd hp]
  simp only [colProd, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun j c => p c (X j) * if j = i then dcol p c k (X j) else p c (X j)]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simpa using sum_mul_dcol hp hp1 k (X i)

/-- **Localization of the kinetic energy**, at a point. -/
theorem sum_gdot_col {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) (X : ι → Plane) :
    ∑ s : ι → γ, gdot (col p s f) (col p s f) X = gdot f f X + fieldSum p X * (f X * f X) := by
  have h1 : ∀ i k, ∑ s : ι → γ, pd i k (col p s f) X * pd i k (col p s f) X =
      pd i k f X * pd i k f X + (∑ c, dcol p c k (X i) ^ 2) * (f X * f X) := by
    intro i k
    have h2 : ∀ s : ι → γ, pd i k (col p s f) X * pd i k (col p s f) X =
        pd i k (colProd p s) X ^ 2 * (f X * f X) +
          colProd p s X * pd i k (colProd p s) X * (2 * f X * pd i k f X) +
          colProd p s X ^ 2 * (pd i k f X * pd i k f X) := fun s => by
      rw [show col p s f = fun X => colProd p s X * f X from rfl, pd_mul i k (contDiff_colProd hp s) hf]
      ring
    simp only [h2, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pd_colProd_sq hp hp1,
      sum_colProd_mul_pd hp hp1, sum_colProd_sq hp1]
    ring
  unfold gdot
  rw [Finset.sum_comm]
  have h3 : ∀ i, ∑ s : ι → γ, ∑ k, pd i k (col p s f) X * pd i k (col p s f) X =
      ∑ k, pd i k f X * pd i k f X + field p (X i) * (f X * f X) := fun i => by
    rw [Finset.sum_comm]
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [field, Finset.sum_comm]
  simp only [h3, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

/-! ### The field -/

theorem period_shift_fderiv {L : ℝ} {g : Plane → ℝ} (hg : ∀ x (u : Fin 2 → ℤ), g (x + period L u) = g x)
    (x : Plane) (u : Fin 2 → ℤ) : fderiv ℝ g (x + period L u) = fderiv ℝ g x := by
  rw [← fderiv_comp_add_right]
  simp only [hg]

theorem continuous_field {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c)) :
    Continuous (field p) := by
  unfold field dcol
  exact continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun k _ =>
    (((hp c).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

theorem field_nonneg (p : γ → Plane → ℝ) (x : Plane) : 0 ≤ field p x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exists_field_le {L : ℝ} (hL : 0 < L) {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) : ∃ B, ∀ x, field p x ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Plane) (2 * L)).exists_bound_of_continuousOn
    (continuous_field hp).continuousOn
  refine ⟨B, fun x => ?_⟩
  obtain ⟨u, hu⟩ := exists_mem_cell hL x
  have h1 : field p (x + period L u) = field p x := by
    simp only [field, dcol, period_shift_fderiv (hpp _)]
  rw [← h1]
  exact (le_abs_self _).trans (hB _ (mem_closedBall_zero_iff.2 (norm_le_of_mem_cell hL hu)))

omit [DecidableEq ι] in
theorem measurable_fieldSum {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c)) :
    Measurable (fieldSum p : (ι → Plane) → ℝ) := by
  unfold fieldSum
  exact Finset.measurable_sum _ fun i _ => (continuous_field hp).measurable.comp (measurable_pi_apply i)

omit [DecidableEq ι] in
theorem exists_abs_fieldSum_le {L : ℝ} (hL : 0 < L) {p : γ → Plane → ℝ}
    (hp : ∀ c, ContDiff ℝ 1 (p c)) (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) :
    ∃ B, ∀ X : ι → Plane, |fieldSum p X| ≤ B := by
  obtain ⟨B, hB⟩ := exists_field_le hL hp hpp
  refine ⟨∑ _i : ι, B, fun X => ?_⟩
  have h0 : 0 ≤ fieldSum p X := Finset.sum_nonneg fun i _ => field_nonneg p _
  rw [abs_of_nonneg h0]
  exact Finset.sum_le_sum fun i _ => hB _

/-- The squares of the two coordinates of a linear form add up to at most the square of its norm. -/
theorem sum_apply_sq_le (A : Plane →L[ℝ] ℝ) :
    ∑ k : Fin 2, A (EuclideanSpace.single k 1) ^ 2 ≤ ‖A‖ ^ 2 := by
  set S := ∑ k : Fin 2, A (EuclideanSpace.single k 1) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let v : Plane := ∑ k : Fin 2, A (EuclideanSpace.single k 1) • EuclideanSpace.single k 1
  have h1 : A v = S := by simp [v, hS, sq]
  have h2 : ‖v‖ ^ 2 = S := by
    rw [EuclideanSpace.norm_sq_eq, hS]
    refine Finset.sum_congr rfl fun k _ => ?_
    fin_cases k <;> simp [v]
  have h3 : S ≤ ‖A‖ * ‖v‖ := h1 ▸ (le_abs_self _).trans (A.le_opNorm v)
  have h4 : S * S ≤ ‖A‖ ^ 2 * S := by
    calc S * S ≤ (‖A‖ * ‖v‖) * (‖A‖ * ‖v‖) := mul_self_le_mul_self hS0 h3
      _ = ‖A‖ ^ 2 * S := by rw [← h2]; ring
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · exact le_of_mul_le_mul_right h4 h

theorem field_le (p : γ → Plane → ℝ) (x : Plane) : field p x ≤ ∑ c, ‖fderiv ℝ (p c) x‖ ^ 2 :=
  Finset.sum_le_sum fun _ _ => sum_apply_sq_le _

/-! ### Norm and energy of the parts -/

/-- The norm of a function is the sum of the norms of its parts. -/
theorem sum_ip_col {L : ℝ} (hL : 0 < L) {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∑ s : ι → γ, ip L (col p s f) (col p s f) = ip L f f := by
  have h0 : ∀ s ∈ (Finset.univ : Finset (ι → γ)),
      IntegrableOn (fun X => col p s f X * col p s f X) (cells ι L) := fun s _ =>
    integrableOn_cells hL
      ((contDiff_col hp s hf).continuous.mul (contDiff_col hp s hf).continuous)
  unfold ip
  rw [← integral_finsetSum _ h0]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have h1 : ∀ s : ι → γ, col p s f X * col p s f X = colProd p s X ^ 2 * (f X * f X) := fun s => by
    unfold col; ring
  simp only [h1, ← Finset.sum_mul, sum_colProd_sq hp1, one_mul]

/-- **Localization of the energy.** -/
theorem sum_en_col {L : ℝ} (hL : 0 < L) {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x)
    (hp1 : ∀ x, ∑ c, p c x ^ 2 = 1) {U : (ι → Plane) → ℝ} (hU : Measurable U)
    (hB : ∃ B, ∀ X, |U X| ≤ B) {f : (ι → Plane) → ℝ} (hf : ContDiff ℝ 1 f) :
    ∑ s : ι → γ, en L (fun X => U X - fieldSum p X) (col p s f) (col p s f) = en L U f f := by
  have hU' : Measurable fun X => U X - fieldSum p X := hU.sub (measurable_fieldSum hp)
  have hB' : ∃ B, ∀ X, |U X - fieldSum p X| ≤ B := by
    obtain ⟨B₁, h₁⟩ := hB
    obtain ⟨B₂, h₂⟩ := exists_abs_fieldSum_le (ι := ι) hL hp hpp
    exact ⟨B₁ + B₂, fun X => (abs_sub _ _).trans (add_le_add (h₁ X) (h₂ X))⟩
  unfold en
  rw [← integral_finsetSum _ fun s _ =>
    integrableOn_en hL hU' hB' (contDiff_col hp s hf) (contDiff_col hp s hf)]
  refine integral_congr_ae (.of_forall fun X => ?_)
  have h1 : ∀ s : ι → γ, col p s f X * col p s f X = colProd p s X ^ 2 * (f X * f X) := fun s => by
    unfold col; ring
  simp only [Finset.sum_add_distrib, sum_gdot_col hp hp1 hf, ← Finset.mul_sum, h1, ← Finset.sum_mul,
    sum_colProd_sq hp1]
  ring

/-! ### The parts are trial functions -/

omit [DecidableEq ι] [Fintype γ] in
theorem col_mem {L : ℝ} {p : γ → Plane → ℝ} (hp : ∀ c, ContDiff ℝ 1 (p c))
    (hpp : ∀ c x (u : Fin 2 → ℤ), p c (x + period L u) = p c x) (s : ι → γ) {D : ι → Set Plane}
    {f : (ι → Plane) → ℝ} (hf : f ∈ trialSpan L D) :
    col p s f ∈ trialSpan L fun i => {x | p (s i) x ≠ 0} := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, h1, h2, -, rfl⟩ := hf
    refine Submodule.subset_span ⟨fun i x => p (s i) x * g i x, fun i => (hp _).mul (h1 i),
      fun i x u => by simp only [hpp, h2], fun i x hx => ?_, ?_⟩
    · have : p (s i) x = 0 := by simpa using hx
      simp only [this, zero_mul]
    · funext X
      simp only [col, colProd, Finset.prod_mul_distrib]
  | zero =>
    have : col p s 0 = 0 := by funext X; simp [col]
    rw [this]
    exact zero_mem _
  | add f g _ _ hf hg =>
    have : col p s (f + g) = col p s f + col p s g := by funext X; simp [col, mul_add]
    rw [this]
    exact add_mem hf hg
  | smul c f _ hf =>
    have : col p s (c • f) = c • col p s f := by funext X; simp [col, mul_left_comm]
    rw [this]
    exact Submodule.smul_mem _ c hf

omit [DecidableEq ι] [DecidableEq κ] in
theorem comp_equiv_mem {L : ℝ} (σ : κ ≃ ι) {f : (ι → Plane) → ℝ}
    (hf : f ∈ trialSpan L fun _ => univ) :
    (fun Y : κ → Plane => f (Y ∘ σ.symm)) ∈ trialSpan L fun _ => univ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, h1, h2, -, rfl⟩ := hf
    refine Submodule.subset_span ⟨fun a => g (σ a), fun a => h1 _, fun a => h2 _,
      fun a x hx => absurd (mem_univ x) hx, ?_⟩
    funext Y
    change ∏ i, g i (Y (σ.symm i)) = ∏ a, g (σ a) (Y a)
    rw [← σ.prod_comp]
    simp
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

omit [DecidableEq ι] [DecidableEq κ] [Fintype γ] in
/-- New names for the particles, for the part of a colouring. -/
theorem col_equiv (p : γ → Plane → ℝ) (σ : κ ≃ ι) {s : ι → γ} {s' : κ → γ} (h : ∀ a, s (σ a) = s' a)
    (F : (κ → Plane) → ℝ) (X : ι → Plane) :
    col p s (fun X => F (X ∘ σ)) X = col p s' F (X ∘ σ) := by
  simp only [col, colProd]
  rw [← σ.prod_comp]
  simp only [h, Function.comp_apply]

end BoseGas2D.Gas.Colouring
