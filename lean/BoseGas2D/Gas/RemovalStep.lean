-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.TrialBasic

/-!
# Outside and inside

Insertion of several particles, the effect of a weak error field on the particles outside, and the price of
the particles inside a set of boxes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold

/-- The field bound for the field `u`, with the constant `G`, for at most `n` particles. -/
@[expose] def HasField (v : ℝ → ℝ≥0∞) (L T u ρ : ℝ) (m k n : ℕ) (G : ℝ) : Prop :=
  ∀ j ≤ n, ∀ B : Finset (Fin 2 → ZMod k), B.Nonempty →
    fieldTrace v L T m j (fun X => u * boxCount L k B X) ≤
      Real.exp (G * (u / T * (ρ * B.card * (L / k) ^ 2))) * fieldTrace v L T m j 0

theorem fieldTrace_zero (v : ℝ → ℝ≥0∞) (L T : ℝ) (m n : ℕ) :
    fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by
  unfold fieldTrace
  congr 1
  funext X
  exact sub_zero _

theorem fieldTrace_pos {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T : ℝ} (hL : 0 < L) (hT : 0 < T)
    (m n : ℕ) {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) : 0 < fieldTrace v L T m n W :=
  boseTrace_pos hL (isPotential_sub (isPotential_energy hv L m n) hW) (by positivity)

/-- Removal of several particles. -/
theorem fieldTrace_sub_le {v : ℝ → ℝ≥0∞} {L T ρ A : ℝ} {m n : ℕ}
    (h : ∀ j, ((j + 1 : ℕ) : ℝ) ≤ 8 * ρ * L ^ 2 →
      fieldTrace v L T m j 0 ≤ Real.exp A * fieldTrace v L T m (j + 1) 0)
    (hn : (n : ℝ) ≤ 8 * ρ * L ^ 2) {i : ℕ} (hi : i ≤ n) :
    fieldTrace v L T m (n - i) 0 ≤ Real.exp (A * i) * fieldTrace v L T m n 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := h (n - (i + 1)) (le_trans (by exact_mod_cast (by omega : n - (i + 1) + 1 ≤ n)) hn)
    rw [show n - (i + 1) + 1 = n - i by omega] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le).trans_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **The outside.** The error field `ϑ u` costs the part `ϑ` of the constant. -/
theorem outside_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T u ρ G ϑ : ℝ} (hL : 0 < L) (hT : 0 < T)
    {m k n j : ℕ} (hG : HasField v L T u ρ m k n G) (hj : j ≤ n) (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    {N : Finset (Fin 2 → ZMod k)} (hN : N.Nonempty) :
    boseTrace L j (fun X => energy v L m X - ϑ * u * boxCount L k N X) (1 / T) ≤
      Real.exp (ϑ * G * (u / T * (ρ * N.card * (L / k) ^ 2))) *
        fieldTrace v L T m j 0 := by
  have hW := isPotential_const_mul (isPotential_boxCount hL k N j) (u)
  have hE := isPotential_energy hv L m j
  have ht : 0 < 1 / T := by positivity
  set A := u / T * (ρ * N.card * (L / k) ^ 2)
  set Z := fieldTrace v L T m j 0 with hZ
  have hZ0 : 0 < Z := fieldTrace_pos hv hL hT m j (isPotential_const L j 0)
  have hZ1 := fieldTrace_pos hv hL hT m j hW
  have key := boseTrace_convex hL (n := j) (α := Fin 2)
    (U := ![energy v L m, fun X => energy v L m X - u * boxCount L k N X])
    (fun a => by
      fin_cases a
      · exact hE
      · exact isPotential_sub hE hW) ht (θ := ![1 - ϑ, ϑ])
    (fun a => by
      fin_cases a
      · exact sub_nonneg.2 h1
      · exact h0) (by simp [Fin.sum_univ_two])
  rw [Fin.prod_univ_two] at key
  change _ ≤ boseTrace L j (energy v L m) (1 / T) ^ (1 - ϑ) *
    fieldTrace v L T m j (fun X => u * boxCount L k N X) ^ ϑ at key
  rw [← fieldTrace_zero, ← hZ] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · congr 1
    funext X
    rw [Fin.sum_univ_two]
    change _ = (1 - ϑ) * energy v L m X + ϑ * (energy v L m X - u * boxCount L k N X)
    ring
  · calc _ ≤ Z ^ (1 - ϑ) * (Real.exp (G * A) * Z) ^ ϑ := by
          gcongr
          exact hG j hj N hN
      _ = Real.exp (ϑ * G * A) * Z := by
          rw [Real.mul_rpow (Real.exp_pos _).le hZ0.le, ← Real.exp_mul, mul_left_comm,
            ← Real.rpow_add hZ0, sub_add_cancel, Real.rpow_one]
          congr 2
          ring

/-- **The inside.** The price of the crowded boxes beats the fields and the insertion. -/
theorem inside_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L c' Λ u t b : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hc' : 0 ≤ c') (htu : 1 ≤ t * u) (hc : (Λ + b + 1) * u ≤ 2⁻¹ * c')
    {k s m n : ℕ} (hs : 0 < s)
    (hloc : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c' * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) {D : Set Plane} {N : Finset (Fin 2 → ZMod k)}
    (hD : ∀ x ∈ D, boxOf L k x ∈ N) (hWf : ∀ f : (Fin n → Plane) → ℝ, IsNice L f →
      ∫ X in cells (Fin n) L, W X * f X ^ 2 ≤
        4⁻¹ * formEnergy L (energy v L m) f + Λ * u * n * ∫ X in cells (Fin n) L, f X ^ 2)
    (q a : ℝ) (hq : q + a = b * u) :
    boseRegion L n D (fun X => energy v L m X - W X - q * n) t ≤
      ENNReal.ofReal (Real.exp (t * (2⁻¹ * c' * (N.card * s ^ 2)))) *
        (ENNReal.ofReal (Real.exp (-(t * a * n))) *
          (ENNReal.ofReal (Real.exp (-n)) * boseRegion L n D 0 (t / 2))) := by
  refine (boseRegion_le_mul (Real.exp_pos _).le fun f hf => peierlsTerm_le ht
    (formEnergy_region_ge (b := q * n) hv hL hc' hs hloc hW hD hf
      (hWf f (isNice_of_isTrial hf)))).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
  gcongr
  have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le h1)
  have h3 := mul_le_mul_of_nonneg_right htu h1
  have h4 : t * n * (q + a) = t * n * (b * u) := by rw [hq]
  nlinarith

/-- A smaller price for the crowded boxes. -/
theorem local_energy_mono {v : ℝ → ℝ≥0∞} {L c₁ c₂ : ℝ} (hL : 0 < L) {k m i : ℕ} (h0 : 0 ≤ c₁)
    (h : c₁ ≤ c₂) {f : (Fin i → Plane) → ℝ} (hf : IsNice L f)
    (hlocal : ∫ X in cells (Fin i) L, c₂ * crowded L k X * f X ^ 2 ≤
      ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2)) :
    ∫ X in cells (Fin i) L, c₁ * crowded L k X * f X ^ 2 ≤
      ∫ X in cells (Fin i) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) := by
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun X => by positivity) ?_
    (ae_of_all _ fun X => ?_)) hlocal
  · simp_rw [mul_assoc]
    exact (hf.sq.integrableOn_mul hL (measurable_crowded L k i)
      fun X => crowded_le L k X).const_mul _
  · simp only
    gcongr

end BoseGas2D.Gas.Removal
