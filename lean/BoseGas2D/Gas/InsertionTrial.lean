-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.InsertionArea
public import BoseGas2D.Gas.InsertionWaves

/-!
# Insertion: the trial functions

From a function `ψ` of `n` positions and a wave of the first position we make a function of `n + 1`
positions that vanishes when the first particle is close to another one.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoseGas2D.Gas.Insertion

/-- The factor that depends on the old positions only. -/
def amp (L : ℝ) (k : Plane → ℝ) {n : ℕ} (ψ : (Fin n → Plane) → ℝ) (X : Fin n → Plane) : ℝ :=
  ψ X * (√(holeArea L k X))⁻¹

/-- The trial functions. -/
def trial (L : ℝ) (k : Plane → ℝ) {n : ℕ} (ψ : (Fin n → Plane) → ℝ) {M : ℕ} (j : WaveIndex M)
    (Y : Fin (n + 1) → Plane) : ℝ :=
  amp L k ψ (Fin.tail Y) * wave L j (Y 0) * hole k Y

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

section Trial

variable {L : ℝ} {k : Plane → ℝ} {n : ℕ} {ψ : (Fin n → Plane) → ℝ} {a : ℝ} {M : ℕ}

theorem inv_sqrt_area_tame (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) :
    IsTame fun X : Fin n → Plane => (√(holeArea L k X))⁻¹ := by
  obtain ⟨C, hC⟩ := holeArea_lipschitz (n := n) hL hk
  refine ⟨⟨_, LipschitzWith.of_dist_le' (K := (2 * √a ^ 3)⁻¹ * C) fun X X' => ?_⟩, (√a)⁻¹,
    fun X => ?_⟩
  · have h1 := abs_inv_sqrt_sub_le ha (hA X) (hA X')
    have h2 := hC.dist_le_mul X X'
    rw [Real.dist_eq] at h2 ⊢
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (hA X))

theorem amp_tame (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) (hψ : IsTame ψ) : IsTame (amp L k ψ) :=
  hψ.mul (inv_sqrt_area_tame hL hk ha hA)

theorem trial_tame (hL : 0 < L) (hk : IsCut L k) (ha : 0 < a)
    (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X) (hψ : IsTame ψ) (j : WaveIndex M) :
    IsTame (trial L k ψ j) :=
  (((amp_tame hL hk ha hA hψ).comp ⟨1, lipschitz_tail⟩).mul
    (IsTame.comp (f := wave L j) ⟨wave_lipschitz j, √2, abs_wave_le j⟩ ⟨1, lipschitz_head⟩)).mul
      (hole_tame hk)

theorem trial_periodic (hL : 0 < L) (hk : IsCut L k) (hψ : IsPeriodic L ψ) (j : WaveIndex M) :
    IsPeriodic L (trial L k ψ j) := by
  intro Y u
  have h1 : Fin.tail (fun i => Y i + period L (u i)) =
      fun i => Fin.tail Y i + period L (Fin.tail u i) := rfl
  rw [trial, trial, h1, hole_periodic hk Y u, wave_period hL, amp, amp, hψ, holeArea_periodic hk]

theorem trial_invariant (hψ : ∀ (σ : Equiv.Perm (Fin n)) X, ψ (X ∘ σ) = ψ X) (j : WaveIndex M) :
    IsInvariant (fixZero n) (trial L k ψ j) := by
  intro π hπ Y
  obtain ⟨σ, hσ⟩ := exists_perm_tail hπ
  have h1 : Fin.tail (Y ∘ π) = Fin.tail Y ∘ σ := by
    funext i
    simp [Fin.tail, hσ]
  have h2 : (Y ∘ π) 0 = Y 0 := by rw [Function.comp_apply, mem_fixZero.1 hπ]
  rw [trial, trial, h1, h2, hole_invariant π hπ Y, amp, amp, hψ, holeArea_comp]

theorem trial_cons (z : Plane) (X : Fin n → Plane) (j : WaveIndex M) :
    trial L k ψ j (Fin.cons z X) =
      amp L k ψ X * wave L j z * hole k (Fin.cons z X : Fin (n + 1) → Plane) := by
  rw [trial, Fin.tail_cons, Fin.cons_zero]

theorem sum_trial_sq (z : Plane) (X : Fin n → Plane) :
    ∑ j : WaveIndex M, trial L k ψ j (Fin.cons z X) ^ 2 =
      Fintype.card (WaveIndex M) * (amp L k ψ X ^ 2 *
        hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2) := by
  rw [← sum_wave_sq (L := L) (M := M) z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [trial_cons]
  ring

theorem amp_sq_mul_area (ha : 0 < a) (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X)
    (X : Fin n → Plane) : amp L k ψ X ^ 2 * holeArea L k X = ψ X ^ 2 := by
  have h := ha.trans_le (hA X)
  rw [amp, mul_pow, inv_pow, Real.sq_sqrt h.le, mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

theorem amp_sq_le (ha : 0 < a) (hA : ∀ X : Fin n → Plane, a ≤ holeArea L k X)
    (X : Fin n → Plane) : amp L k ψ X ^ 2 ≤ a⁻¹ * ψ X ^ 2 := by
  have h := ha.trans_le (hA X)
  rw [amp, mul_pow, inv_pow, Real.sq_sqrt h.le, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (hA X)) (sq_nonneg _)

/-! ### Derivatives -/

theorem hasDerivAt_inv_sqrt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => (√y)⁻¹) (-(2⁻¹ * (√x)⁻¹ ^ 3)) x := by
  have hs : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  convert! (Real.hasDerivAt_sqrt hx.ne').inv hs using 1
  field_simp

theorem hasFDerivAt_amp {X : Fin n → Plane} (hψ : DifferentiableAt ℝ ψ X)
    (hA : DifferentiableAt ℝ (holeArea L k) X) (h0 : 0 < holeArea L k X) :
    HasFDerivAt (amp L k ψ) (ψ X • (-(2⁻¹ * (√(holeArea L k X))⁻¹ ^ 3)) • fderiv ℝ (holeArea L k) X +
      (√(holeArea L k X))⁻¹ • fderiv ℝ ψ X) X :=
  hψ.hasFDerivAt.mul ((hasDerivAt_inv_sqrt h0).comp_hasFDerivAt X hA.hasFDerivAt)

theorem fderiv_amp {X : Fin n → Plane} (hψ : DifferentiableAt ℝ ψ X)
    (hA : DifferentiableAt ℝ (holeArea L k) X) (h0 : 0 < holeArea L k X) (w : Fin n → Plane) :
    fderiv ℝ (amp L k ψ) X w = fderiv ℝ ψ X w * (√(holeArea L k X))⁻¹ -
      2⁻¹ * ψ X * (√(holeArea L k X))⁻¹ ^ 3 * fderiv ℝ (holeArea L k) X w := by
  rw [(hasFDerivAt_amp hψ hA h0).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem fderiv_mul_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ}
    {f' g' h' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) (v : E) : fderiv ℝ (fun y => f y * g y * h y) x v =
      (f' v * g x + f x * g' v) * h x + f x * g x * h' v := by
  have h1 : HasFDerivAt (fun y => f y * g y * h y) _ x := (hf.mul hg).mul hh
  rw [h1.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply]
  ring

/-- The projection to the first position as a linear map. -/
def headL (n : ℕ) : (Fin (n + 1) → Plane) →L[ℝ] Plane :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Plane) 0

theorem headL_apply (Y : Fin (n + 1) → Plane) : headL n Y = Y 0 := rfl

theorem hasFDerivAt_comp_head {f : Plane → ℝ} {f' : Plane →L[ℝ] ℝ} {Y : Fin (n + 1) → Plane}
    (hf : HasFDerivAt f f' (Y 0)) :
    HasFDerivAt (fun Y' : Fin (n + 1) → Plane => f (Y' 0)) (f'.comp (headL n)) Y :=
  HasFDerivAt.comp Y (g := f) hf (headL n).hasFDerivAt

theorem hasFDerivAt_comp_tail {f : (Fin n → Plane) → ℝ} {f' : (Fin n → Plane) →L[ℝ] ℝ}
    {Y : Fin (n + 1) → Plane} (hf : HasFDerivAt f f' (Fin.tail Y)) :
    HasFDerivAt (fun Y' : Fin (n + 1) → Plane => f (Fin.tail Y')) (f'.comp (tailL n)) Y :=
  HasFDerivAt.comp Y (g := f) hf (tailL n).hasFDerivAt

/-- The derivative of a trial function. -/
theorem fderiv_trial {X : Fin n → Plane} {z : Plane} (hq : DifferentiableAt ℝ (amp L k ψ) X)
    (hh : DifferentiableAt ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)) (j : WaveIndex M)
    (e : Plane) (w : Fin n → Plane) :
    fderiv ℝ (trial L k ψ j) (Fin.cons z X) (Fin.cons e w) =
      (fderiv ℝ (amp L k ψ) X w * wave L j z + amp L k ψ X * waveD L j z e) *
        hole k (Fin.cons z X : Fin (n + 1) → Plane) +
      amp L k ψ X * wave L j z *
        fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane) (Fin.cons e w) := by
  set Y : Fin (n + 1) → Plane := Fin.cons z X with hY
  have hY0 : Y 0 = z := by simp [hY]
  have hYt : Fin.tail Y = X := by simp [hY]
  have h1 : HasFDerivAt (fun Y' : Fin (n + 1) → Plane => amp L k ψ (Fin.tail Y'))
      ((fderiv ℝ (amp L k ψ) X).comp (tailL n)) Y :=
    hasFDerivAt_comp_tail (by rw [hYt]; exact hq.hasFDerivAt)
  have h2 : HasFDerivAt (fun Y' : Fin (n + 1) → Plane => wave L j (Y' 0))
      ((fderiv ℝ (wave L j) z).comp (headL n)) Y :=
    hasFDerivAt_comp_head (by rw [hY0]; exact (differentiableAt_wave j z).hasFDerivAt)
  have h3 := fderiv_mul_mul h1 h2 hh.hasFDerivAt (Fin.cons e w)
  have ht : tailL n (Fin.cons e w) = w := by rw [tailL_apply, Fin.tail_cons]
  have h4 : trial L k ψ j = fun Y' => amp L k ψ (Fin.tail Y') * wave L j (Y' 0) * hole k Y' := rfl
  rw [h4, h3, hYt, hY0, ContinuousLinearMap.comp_apply, ht, ContinuousLinearMap.comp_apply,
    headL_apply, Fin.cons_zero, fderiv_wave]

/-- The sum over the waves of the squared gradients. -/
theorem sum_gradSq_trial_le {κ : ℝ}
    (hκ : (2 * Real.pi / L) ^ 2 * (2 * (M : ℝ) ^ 2) ≤ κ) {X : Fin n → Plane} {z : Plane}
    (hq : DifferentiableAt ℝ (amp L k ψ) X)
    (hh : DifferentiableAt ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)) :
    ∑ j : WaveIndex M, gradSq (trial L k ψ j) (Fin.cons z X) ≤ (Fintype.card (WaveIndex M) : ℝ) *
      (amp L k ψ X ^ 2 * (κ * hole k (Fin.cons z X : Fin (n + 1) → Plane) ^ 2 +
          ∑ e : Fin 2, fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
            (Fin.cons (EuclideanSpace.single e 1) 0) ^ 2) +
        ∑ i : Fin n, ∑ e : Fin 2,
          (fderiv ℝ (amp L k ψ) X (Pi.single i (EuclideanSpace.single e 1)) *
              hole k (Fin.cons z X : Fin (n + 1) → Plane) +
            amp L k ψ X * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
              (Fin.cons 0 (Pi.single i (EuclideanSpace.single e 1)))) ^ 2) := by
  set N : ℝ := (Fintype.card (WaveIndex M) : ℝ) with hN
  set h := hole k (Fin.cons z X : Fin (n + 1) → Plane) with hhdef
  set q := amp L k ψ X with hqdef
  have hD0 : ∀ j : WaveIndex M, waveD L j z 0 = 0 := fun j => by simp [waveD, phase]
  simp_rw [gradSq_cons]
  rw [Finset.sum_add_distrib, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · have h1 : ∀ e : Fin 2, ∑ j : WaveIndex M, fderiv ℝ (trial L k ψ j) (Fin.cons z X)
        (Fin.cons (EuclideanSpace.single e 1) 0) ^ 2 =
        q ^ 2 * (h ^ 2 * ∑ j : WaveIndex M, waveD L j z (EuclideanSpace.single e 1) ^ 2 +
          N * fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
            (Fin.cons (EuclideanSpace.single e 1) 0) ^ 2) := fun e => by
      have hs := sum_wave_sq (L := L) (M := M) z
      have hc := sum_wave_mul_waveD (L := L) (M := M) z (EuclideanSpace.single e 1)
      set D := fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
        (Fin.cons (EuclideanSpace.single e 1) 0)
      have h2 : ∀ j : WaveIndex M, fderiv ℝ (trial L k ψ j) (Fin.cons z X)
          (Fin.cons (EuclideanSpace.single e 1) 0) ^ 2 =
          q ^ 2 * h ^ 2 * waveD L j z (EuclideanSpace.single e 1) ^ 2 +
            2 * q ^ 2 * h * D * (wave L j z * waveD L j z (EuclideanSpace.single e 1)) +
              q ^ 2 * D ^ 2 * wave L j z ^ 2 := fun j => by
        rw [fderiv_trial hq hh, map_zero]
        ring
      simp_rw [h2]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hs, hc]
      ring
    rw [Finset.sum_comm]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (sum_waveD_sq_le (M := M) hκ z) (sq_nonneg h)
    calc _ ≤ q ^ 2 * (h ^ 2 * (N * κ) + N * ∑ e : Fin 2,
          fderiv ℝ (hole k) (Fin.cons z X : Fin (n + 1) → Plane)
            (Fin.cons (EuclideanSpace.single e 1) 0) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add_left h3 _) (sq_nonneg _)
      _ = _ := by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hN, ← sum_wave_sq (L := L) (M := M) z, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_trial hq hh, hD0]
    ring

end Trial

end BoseGas2D.Gas.Insertion
