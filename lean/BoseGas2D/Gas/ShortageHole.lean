-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ShortageCutoff

/-!
# Shortage: the correlation hole

The function `hole k Y` of `n + 1` positions is one minus the largest of the values `k (Y₀ - Y_i)`. It
vanishes when the first particle is close to another one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Shortage

/-! ### Bounded Lipschitz functions -/

/-- Bounded Lipschitz functions. -/
def IsTame {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : Prop :=
  (∃ C, LipschitzWith C f) ∧ ∃ M, ∀ x, |f x| ≤ M

section Tame

variable {E E' : Type*} [PseudoMetricSpace E] [PseudoMetricSpace E'] {f g : E → ℝ}

theorem IsTame.mul (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x * g x := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨⟨Cg, hCg⟩, Mg, hMg⟩ := hg
  refine ⟨⟨_, LipschitzWith.of_dist_le' (K := Mf * Cg + Mg * Cf) fun x y => ?_⟩, Mf * Mg,
    fun x => ?_⟩
  · have h1 := hCf.dist_le_mul x y
    have h2 := hCg.dist_le_mul x y
    rw [Real.dist_eq] at h1 h2 ⊢
    have h3 : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
    have hMf0 := (abs_nonneg _).trans (hMf x)
    have hMg0 := (abs_nonneg _).trans (hMg x)
    exact add_le_add (mul_le_mul (hMf x) h2 (abs_nonneg _) hMf0)
      (mul_le_mul (hMg y) h1 (abs_nonneg _) hMg0)
  · rw [abs_mul]
    exact mul_le_mul (hMf x) (hMg x) (abs_nonneg _) ((abs_nonneg _).trans (hMf x))

theorem IsTame.add (hf : IsTame f) (hg : IsTame g) : IsTame fun x => f x + g x := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨⟨Cg, hCg⟩, Mg, hMg⟩ := hg
  exact ⟨⟨_, hCf.add hCg⟩, Mf + Mg, fun x => (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩

theorem isTame_const (c : ℝ) : IsTame fun _ : E => c :=
  ⟨⟨0, LipschitzWith.const c⟩, |c|, fun _ => le_rfl⟩

theorem IsTame.comp (hf : IsTame f) {h : E' → E} (hh : ∃ C, LipschitzWith C h) :
    IsTame fun x => f (h x) := by
  obtain ⟨⟨Cf, hCf⟩, Mf, hMf⟩ := hf
  obtain ⟨C, hC⟩ := hh
  exact ⟨⟨_, hCf.comp hC⟩, Mf, fun x => hMf _⟩

theorem isTame_sum {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsTame (f a)) :
    IsTame fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTame_const 0
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem isTame_prod {α : Type*} (s : Finset α) {f : α → E → ℝ} (hf : ∀ a ∈ s, IsTame (f a)) :
    IsTame fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTame_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun a' ha' => hf a' (Finset.mem_insert_of_mem ha'))

theorem IsTame.continuous (hf : IsTame f) : Continuous f := by
  obtain ⟨⟨C, hC⟩, -⟩ := hf
  exact hC.continuous

end Tame

theorem IsTame.exists_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : IsTame f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, |fderiv ℝ f x v| ≤ C * ‖v‖ := by
  obtain ⟨⟨C, hC⟩, -⟩ := hf
  refine ⟨C, C.2, fun x v => ?_⟩
  exact ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hC) (norm_nonneg _))

/-! ### The first position and the others -/

section Cons

variable {n : ℕ}

theorem cons_add_smul (z : Plane) (X w : Fin n → Plane) (s : ℝ) :
    (Fin.cons z (X + s • w) : Fin (n + 1) → Plane) =
      Fin.cons z X + s • (Fin.cons 0 w : Fin (n + 1) → Plane) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem norm_cons_zero_le (w : Fin n → Plane) :
    ‖(Fin.cons 0 w : Fin (n + 1) → Plane)‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simpa using norm_le_pi_norm w i

theorem single_zero_eq_cons (x : Plane) :
    (Pi.single 0 x : Fin (n + 1) → Plane) = Fin.cons x 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem single_succ_eq_cons (i : Fin n) (x : Plane) :
    (Pi.single i.succ x : Fin (n + 1) → Plane) = Fin.cons 0 (Pi.single i x) := by
  funext i'
  refine Fin.cases ?_ (fun i' => ?_) i'
  · simp
  · simp [Pi.single_apply]

/-- The gradient in the first position and in the others. -/
theorem gradSq_cons (f : (Fin (n + 1) → Plane) → ℝ) (Y : Fin (n + 1) → Plane) :
    gradSq f Y =
      ∑ k : Fin 2, (fderiv ℝ f Y (Fin.cons (EuclideanSpace.single k 1) 0)) ^ 2 +
      ∑ i : Fin n, ∑ k : Fin 2,
        (fderiv ℝ f Y (Fin.cons 0 (Pi.single i (EuclideanSpace.single k 1)))) ^ 2 := by
  rw [gradSq, Fin.sum_univ_succ]
  simp_rw [single_zero_eq_cons, single_succ_eq_cons]

theorem lipschitz_tail : LipschitzWith 1 (Fin.tail : (Fin (n + 1) → Plane) → Fin n → Plane) := by
  refine LipschitzWith.of_dist_le_mul fun Y Y' => ?_
  rw [NNReal.coe_one, one_mul]
  exact (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist Y Y' i.succ

theorem lipschitz_head : LipschitzWith 1 fun Y : Fin (n + 1) → Plane => Y 0 := by
  refine LipschitzWith.of_dist_le_mul fun Y Y' => ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_le_pi_dist Y Y' 0

/-- The projection to the other positions as a linear map. -/
def tailL (n : ℕ) : (Fin (n + 1) → Plane) →L[ℝ] (Fin n → Plane) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

theorem tailL_apply (Y : Fin (n + 1) → Plane) : tailL n Y = Fin.tail Y := rfl

/-- The displacement of the first particle from another one as a linear map. -/
def diffL (i : Fin n) : (Fin (n + 1) → Plane) →L[ℝ] Plane :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) i.succ

end Cons

theorem measurable_gradSq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Plane) → ℝ) :
    Measurable (gradSq f) :=
  Finset.measurable_fun_sum _ fun _ _ => Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_fderiv_apply_const ℝ f _).pow_const 2

theorem gradSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Plane) → ℝ)
    (X : ι → Plane) : 0 ≤ gradSq f X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ### The hole -/

/-- Properties of the cutoff. -/
structure IsCut (L : ℝ) (k : Plane → ℝ) : Prop where
  lipschitz : ∃ C, LipschitzWith C k
  nonneg : ∀ w, 0 ≤ k w
  le_one : ∀ w, k w ≤ 1
  period : ∀ w u, k (w + period L u) = k w

/-- One minus the largest value of the cutoff at the distances from the first particle. -/
def hole (k : Plane → ℝ) {n : ℕ} (Y : Fin (n + 1) → Plane) : ℝ :=
  1 - ⨆ i : Fin n, k (Y 0 - Y i.succ)

section Hole

variable {L : ℝ} {k : Plane → ℝ} {n : ℕ}

theorem le_iSup_cut (Y : Fin (n + 1) → Plane) (i : Fin n) :
    k (Y 0 - Y i.succ) ≤ ⨆ i : Fin n, k (Y 0 - Y i.succ) :=
  le_ciSup (f := fun i : Fin n => k (Y 0 - Y i.succ)) (Finite.bddAbove_range _) i

theorem hole_le_one (hk : IsCut L k) (Y : Fin (n + 1) → Plane) : hole k Y ≤ 1 :=
  sub_le_self _ (Real.iSup_nonneg fun _ => hk.nonneg _)

theorem hole_nonneg (hk : IsCut L k) (Y : Fin (n + 1) → Plane) : 0 ≤ hole k Y :=
  sub_nonneg.2 (Real.iSup_le (fun _ => hk.le_one _) zero_le_one)

theorem hole_add_le (Y : Fin (n + 1) → Plane) (i : Fin n) :
    hole k Y + k (Y 0 - Y i.succ) ≤ 1 := by
  have := le_iSup_cut (k := k) Y i
  rw [hole]
  linarith

theorem one_sub_sum_le_hole (hk : IsCut L k) (Y : Fin (n + 1) → Plane) :
    1 - ∑ i : Fin n, k (Y 0 - Y i.succ) ≤ hole k Y := by
  refine sub_le_sub_left (Real.iSup_le (fun i => ?_) (Finset.sum_nonneg fun _ _ => hk.nonneg _)) _
  exact Finset.single_le_sum (f := fun i : Fin n => k (Y 0 - Y i.succ))
    (fun _ _ => hk.nonneg _) (Finset.mem_univ i)

theorem hole_eq_zero (hk : IsCut L k) {Y : Fin (n + 1) → Plane} {i : Fin n}
    (hi : k (Y 0 - Y i.succ) = 1) : hole k Y = 0 := by
  have h1 := hole_add_le (k := k) Y i
  have h2 := hole_nonneg hk Y
  linarith

theorem hole_tame (hk : IsCut L k) : IsTame (hole k : (Fin (n + 1) → Plane) → ℝ) := by
  obtain ⟨C, hC⟩ := hk.lipschitz
  refine ⟨⟨_, LipschitzWith.of_le_add_mul' (2 * C) fun Y Y' => ?_⟩, 1, fun Y => ?_⟩
  · have h1 : ⨆ i : Fin n, k (Y' 0 - Y' i.succ) ≤
        (⨆ i : Fin n, k (Y 0 - Y i.succ)) + 2 * C * dist Y Y' := by
      have h0 : 0 ≤ ⨆ i : Fin n, k (Y 0 - Y i.succ) := Real.iSup_nonneg fun _ => hk.nonneg _
      refine Real.iSup_le (fun i => ?_) (by positivity)
      have h2 := le_iSup_cut (k := k) Y i
      have h3 := (le_abs_self _).trans (hC.dist_le_mul (Y' 0 - Y' i.succ) (Y 0 - Y i.succ))
      have h4 : dist (Y' 0 - Y' i.succ) (Y 0 - Y i.succ) ≤ 2 * dist Y Y' := by
        refine (dist_sub_sub_le _ _ _ _).trans ?_
        rw [dist_comm Y Y']
        have := dist_le_pi_dist Y' Y 0
        have := dist_le_pi_dist Y' Y i.succ
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 C.2
      have h6 : k (Y' 0 - Y' i.succ) - k (Y 0 - Y i.succ) ≤
          C * dist (Y' 0 - Y' i.succ) (Y 0 - Y i.succ) := h3
      have h7 : (C : ℝ) * (2 * dist Y Y') = 2 * C * dist Y Y' := by ring
      have h8 : (C : ℝ) * dist (Y' 0 - Y' i.succ) (Y 0 - Y i.succ) ≤ C * (2 * dist Y Y') := h5
      linarith
    rw [hole, hole]
    linarith
  · rw [abs_of_nonneg (hole_nonneg hk Y)]
    exact hole_le_one hk Y

theorem hole_periodic (hk : IsCut L k) : IsPeriodic L (hole k : (Fin (n + 1) → Plane) → ℝ) := by
  intro Y u
  rw [hole, hole]
  congr 1
  refine iSup_congr fun i => ?_
  have h : Y 0 + period L (u 0) - (Y i.succ + period L (u i.succ)) =
      Y 0 - Y i.succ + period L (u 0 - u i.succ) := by rw [Unfold.period_sub]; abel
  rw [h, hk.period]

/-- Where everything is differentiable, the gradient of the hole is that of one of the cutoffs. -/
theorem gradSq_hole_le {Y : Fin (n + 1) → Plane}
    (hd : DifferentiableAt ℝ (hole k) Y) (hdk : ∀ i : Fin n, DifferentiableAt ℝ k (Y 0 - Y i.succ)) :
    gradSq (hole k) Y ≤ 2 * ∑ i : Fin n, gradP k (Y 0 - Y i.succ) := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · have h1 : (hole k : (Fin (n + 1) → Plane) → ℝ) = fun _ => 1 := by
      funext Y
      rw [hole, Real.iSup_of_isEmpty, sub_zero]
    simp [h1, gradSq]
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => k (Y 0 - Y i.succ))
  have hf : HasFDerivAt (fun Y' : Fin (n + 1) → Plane => k (Y' 0 - Y' i.succ))
      ((fderiv ℝ k (Y 0 - Y i.succ)).comp (diffL i)) Y :=
    HasFDerivAt.comp Y (g := k) (hdk i).hasFDerivAt (diffL i).hasFDerivAt
  have hmax : IsLocalMax (fun Y' : Fin (n + 1) → Plane => hole k Y' + k (Y' 0 - Y' i.succ)) Y := by
    refine Eventually.of_forall fun Y' => ?_
    refine (hole_add_le Y' i).trans (le_of_eq ?_)
    simp only at hi ⊢
    rw [hole, ← hi]
    ring
  have h0 := hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.add hf)
  have hD : ∀ v : Fin (n + 1) → Plane,
      fderiv ℝ (hole k) Y v = -fderiv ℝ k (Y 0 - Y i.succ) (v 0 - v i.succ) := fun v => by
    have := congrArg (fun T : (Fin (n + 1) → Plane) →L[ℝ] ℝ => T v) h0
    have h2 : fderiv ℝ (hole k) Y v + fderiv ℝ k (Y 0 - Y i.succ) (v 0 - v i.succ) = 0 := this
    linarith
  have h1 : gradSq (hole k) Y = 2 * gradP k (Y 0 - Y i.succ) := by
    rw [gradSq_cons]
    simp_rw [hD, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_eq_single i]
    · simp [gradP]
      ring
    · intro i' _ hne
      simp [hne.symm]
    · simp
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact Finset.single_le_sum (f := fun i : Fin n => gradP k (Y 0 - Y i.succ))
    (fun _ _ => gradP_nonneg _ _) (Finset.mem_univ i)

end Hole

/-! ### The logarithmic cutoff as a cutoff -/

section Cut

variable {L b₀ b : ℝ}

theorem isCut_cut (h₀ : 0 < b₀) (h : b₀ < b) : IsCut L (cut L b₀ b) :=
  ⟨⟨_, cut_lipschitz h₀ h⟩, cut_nonneg h₀ h, cut_le_one h₀ h, cut_period⟩

theorem integral_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫ w in cell L, cut L b₀ b w ≤ Real.pi * b ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (cut_nonneg h₀ h))
    (cut_lipschitz h₀ h).continuous.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_cut_le hL h₀ h)

theorem integral_gradP_cut_le (hL : 0 < L) (h₀ : 0 < b₀) (h : b₀ < b) :
    ∫ w in cell L, gradP (cut L b₀ b) w ≤ 2 * Real.pi / Real.log (b / b₀) := by
  have hl := log_ratio_pos h₀ h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gradP_nonneg _))
    (measurable_gradP _).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (lintegral_gradP_cut_le hL h₀ h)

end Cut

end BoseGas2D.Gas.Shortage
