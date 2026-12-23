-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.WaitUpperHolder
public import BoseGas2D.Gas.WaitUpperAtoms
public import BoseGas2D.Gas.RareArmsPotential

/-!
# The gas with a waiting state on the time grid

The bounds are put together for the amplitudes of the theorem: on a grid that is fine enough the
partition function with a waiting state is at most a sum of partition functions with a tilt.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.WaitUpper

open LoopBounds RareArms Chessboard

variable {L : ℝ} {k : ℕ}

theorem measurable_boxAmplitude (L : ℝ) (k : ℕ) (c : Fin 2 → ZMod k) (a : ℝ) :
    Measurable (boxAmplitude L k c a) := by
  classical
  unfold boxAmplitude
  exact Measurable.ite (measurableSet_boxOf L k {c}) measurable_const measurable_const

theorem boxAmplitude_le (L : ℝ) (k : ℕ) (c : Fin 2 → ZMod k) (a : ℝ) (x : Plane) :
    boxAmplitude L k c a x ≤ ENNReal.ofReal a := by
  unfold boxAmplitude
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- The amplitude to the state, with the tilt. -/
theorem tilt_enter {c' : Fin 2 → ZMod k} {f : Plane → ℝ} (hf : ∀ x, boxOf L k x = c' → f x = 0)
    (a : ℝ) (x : Plane) : ENNReal.ofReal (Real.exp (f x)) * boxAmplitude L k c' a x =
      ENNReal.ofReal a * ind {x | boxOf L k x = c'} x := by
  by_cases hx : boxOf L k x = c'
  · simp [boxAmplitude, ind, hx, hf x hx]
  · simp [boxAmplitude, ind, hx]

/-- The amplitude from the state, with the tilt. -/
theorem tilt_leave {c : Fin 2 → ZMod k} {f : Plane → ℝ} {F : ℝ}
    (hf : ∀ x, boxOf L k x = c → f x = F) {h κ : ℝ} (hh : 0 ≤ h * κ) (x : Plane) :
    boxAmplitude L k c (h * (κ * Real.exp F)) x =
      ENNReal.ofReal (h * κ) * ind {x | boxOf L k x = c} x * ENNReal.ofReal (Real.exp (f x)) := by
  by_cases hx : boxOf L k x = c
  · simp [boxAmplitude, ind, hx, hf x hx, ← ENNReal.ofReal_mul hh, mul_assoc]
  · simp [boxAmplitude, ind, hx]

/-- The field on the two boxes is large enough for the completion of the square. -/
theorem field_ge {c c' : Fin 2 → ZMod k} {h κ : ℝ} (hh : 0 ≤ h) (hκ : 0 ≤ κ) (x : Plane) :
    1 + ENNReal.ofReal (h * κ) * ind {x | boxOf L k x = c'} x +
      4 * ENNReal.ofReal (h * κ) * ind {x | boxOf L k x = c} x ≤
        ENNReal.ofReal (Real.exp (h * boxField L k {c, c'} (5 / 2 * κ) x)) ^ 2 := by
  have ha : 0 ≤ h * κ := mul_nonneg hh hκ
  have key : ∀ i i' W : ℝ, 0 ≤ i → 0 ≤ i' → i' + 4 * i ≤ 5 * W →
      1 + ENNReal.ofReal (h * κ) * ENNReal.ofReal i' + 4 * ENNReal.ofReal (h * κ) * ENNReal.ofReal i ≤
        ENNReal.ofReal (Real.exp (h * (5 / 2 * κ * W))) ^ 2 := by
    intro i i' W hi hi' hW
    rw [← ENNReal.ofReal_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul ha,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (Real.add_one_le_exp _)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hW ha]
  have hc : ∀ d : Fin 2 → ZMod k, ind {x | boxOf L k x = d} x =
      ENNReal.ofReal (if boxOf L k x = d then 1 else 0) := by
    intro d
    by_cases hx : boxOf L k x = d <;> simp [ind, hx]
  rw [hc, hc]
  unfold boxField
  refine key _ _ _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : boxOf L k x = c <;> by_cases h2 : boxOf L k x = c' <;> simp [h1, h2] <;>
    split_ifs <;> norm_num

theorem sum_boxField (B : Finset (Fin 2 → ZMod k)) (g : ℝ) {n : ℕ} (X : Fin n → Plane) :
    ∑ i, boxField L k B g (X i) = g * boxCount L k B X := by
  classical
  have h1 : (boxCount L k B X : ℝ) = ∑ i, if boxOf L k (X i) ∈ B then (1 : ℝ) else 0 := by
    unfold boxCount
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by congr
  rw [h1, Finset.mul_sum]
  unfold boxField
  exact Finset.sum_congr rfl fun i _ => by congr

/-- The weight of a particle that waits for the whole period. -/
theorem wait_weight (β h E z : ℝ) (p i : ℕ) (hβ : h * 2 ^ (p + 1) = β) :
    (((ENNReal.ofReal (Real.exp (h * z)) * ENNReal.ofReal (Real.exp (-h * E))) ^ 2) ^ (2 ^ p - 1 + 1)) ^ i =
      ENNReal.ofReal (Real.exp (-β * (E - z) * i)) := by
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 2
  rw [← hβ]
  push_cast
  ring

/-- **The bound on the time grid.** -/
theorem waitTrace_le_sum [NeZero k] {v : ℝ → ℝ≥0∞} (hv : Measurable v) (hL : 0 < L) {β h : ℝ}
    (hh : 0 < h) {κ : ℝ} (hκ : 0 < κ) (E F : ℝ) {c c' : Fin 2 → ZMod k} {f : Plane → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (hfc : ∀ x, boxOf L k x = c → f x = F)
    (hfc' : ∀ x, boxOf L k x = c' → f x = 0) (m n : ℕ) (hmn : Real.exp (2 * h * (n ^ 2 * m)) ≤ 2)
    (hs : h * (κ * (1 + (L / k) ^ 2)) ≤ 1) (q : ℕ) (hβ : h * 2 ^ (q + 2 + 1) = β) :
    waitTrace v L h (Real.exp (-h * E)) (boxAmplitude L k c' (h * κ))
        (boxAmplitude L k c (h * (κ * Real.exp F))) m n (2 ^ (q + 2 + 1) - 1) ≤
      ∑ i ∈ Finset.range (n + 1), ENNReal.ofReal (Real.exp (-β * (E - 5 / 2 * κ * (1 + (L / k) ^ 2)) * i)) *
        tiltTrace L h (n - i) (2 ^ (q + 2) - 1)
          (fun X => energy v L m X - 5 / 2 * κ * boxCount L k {c, c'} X) f := by
  have ha0 : 0 < h * κ := mul_pos hh hκ
  have hs0 : 0 ≤ (L / k) ^ 2 := sq_nonneg _
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hs1 : h * κ + h * κ * (L / k) ^ 2 ≤ 1 := by linarith [hs, mul_add (h * κ) 1 ((L / k) ^ 2)]
  have has0 : 0 ≤ h * κ * (L / k) ^ 2 := by positivity
  set ω : Plane → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (h * boxField L k {c, c'} (5 / 2 * κ) x)) with hω
  have hωm : Measurable ω := (Real.measurable_exp.comp
    ((isField_boxField hL k {c, c'} (5 / 2 * κ)).measurable.const_mul h)).ennreal_ofReal
  have hωsq : ∀ x, ω x ^ 2 =
      ENNReal.ofReal (Real.exp (2 * h * boxField L k {c, c'} (5 / 2 * κ) x)) := fun x => by
    simp only [hω]
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  set b : ℝ≥0∞ := ENNReal.ofReal (Real.exp (h * (5 / 2 * κ * (1 + (L / k) ^ 2)))) with hbdef
  have hb : 1 + 3 * ENNReal.ofReal (h * κ) * ENNReal.ofReal ((L / k) ^ 2) ≤ b ^ 2 := by
    rw [hbdef, ← ENNReal.ofReal_one, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.add_one_le_exp _))
    push_cast
    nlinarith
  set B : ℝ≥0∞ := ENNReal.ofReal (h * κ) + ENNReal.ofReal (h * (κ * Real.exp F)) with hB
  have hbox : ∀ d : Fin 2 → ZMod k, MeasurableSet {x : Plane | boxOf L k x = d} := fun d =>
    measurableSet_boxOf L k {d}
  have h1 := waitTrace_le hv hL hh (θ := Real.exp (-h * E))
    (measurable_boxAmplitude L k c' (h * κ)) (measurable_boxAmplitude L k c (h * (κ * Real.exp F)))
    (B := B) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
    (fun x => (boxAmplitude_le L k c' _ x).trans le_self_add)
    (fun x => (boxAmplitude_le L k c _ x).trans le_add_self) hf hM hωm (hbox c') (hbox c)
    (tilt_enter hfc' (h * κ)) (tilt_leave hfc ha0.le)
    (ENNReal.ofReal_le_one.2 (by linarith))
    (by rw [← ENNReal.ofReal_mul ha0.le]; exact ENNReal.ofReal_le_one.2 (by linarith))
    (volume_box_le hL hk c') (volume_box_le hL hk c) (field_ge hh.le hκ.le) hb m n hmn q
  refine h1.trans_eq ?_
  rw [dyadicPow_eq_pw, ← rightProd_const,
    symTr_steps_eq_part hv L (2 * h) m n (g := fun _ => freeStep₂ L h f ω _)
      (fun _ => measurable_freeStep₂ L h hf hωm _),
    part_split hv L (2 * h) m _ (measurable_freeStep₂ L h hf hωm _) (fun x => freeStep₂_inl_inr ..)
      fun x => freeStep₂_inr_inl ..]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [part_torus_eq hL hh m _ (n - i) f _ hωsq, freeStep₂_inr_inr, hbdef, wait_weight β h E _ (q + 2) i hβ]
  simp_rw [sum_boxField]

end BoseGas2D.Gas.WaitUpper
