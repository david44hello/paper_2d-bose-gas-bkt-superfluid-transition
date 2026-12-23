-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.RemovalStep
import BoseGas2D.Gas.TrialBasic

/-!
# A box with enough particles

By translation invariance and convexity a field on the configurations with at least half of the mean
number of particles in one box raises the partition function by a definite factor.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold

/-! ### Constants in the potential -/

theorem ofReal_boseTrace {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (boseTrace L n U t) = boseRegion L n univ U t :=
  le_antisymm (boseTrace_le_region hL hU ht) (boseRegion_le_trace hL hU ht _)

theorem boseTrace_anti {L : ℝ} (hL : 0 < L) {n : ℕ} {U U' : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (hU' : IsPotential L U') {t : ℝ} (ht : 0 < t) (h : ∀ X, U X ≤ U' X) :
    boseTrace L n U' t ≤ boseTrace L n U t := by
  rw [← ENNReal.ofReal_le_ofReal_iff (boseTrace_pos hL hU ht).le, ofReal_boseTrace hL hU ht,
    ofReal_boseTrace hL hU' ht]
  exact boseRegion_anti hL hU hU' ht fun X _ => h X

theorem peierlsTerm_sub_const {L : ℝ} (hL : 0 < L) {n : ℕ} {U f : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (hf : IsNice L f) (t c : ℝ) :
    peierlsTerm L (fun X => U X - c) t f = Real.exp (t * c) * peierlsTerm L U t f := by
  have h1 := formEnergy_sub hL hU (isPotential_const L n 0) hf c
  simp only [sub_zero, zero_mul, integral_zero] at h1
  unfold peierlsTerm
  rw [h1]
  rcases eq_or_ne (∫ X in cells (Fin n) L, f X ^ 2) 0 with h0 | h0
  · simp [h0]
  · rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- A constant in the potential is a factor. -/
theorem boseRegion_sub_const {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) (D : Set Plane) (t c : ℝ) :
    boseRegion L n D (fun X => U X - c) t ≤ ENNReal.ofReal (Real.exp (t * c)) * boseRegion L n D U t :=
  boseRegion_le_mul (Real.exp_pos _).le fun _ hf =>
    (peierlsTerm_sub_const hL hU (isNice_of_isTrial hf) t c).le

theorem boseTrace_sub_const_le {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    boseTrace L n (fun X => U X - c) t ≤ Real.exp (t * c) * boseTrace L n U t := by
  have h := boseRegion_sub_const hL hU univ t c
  rwa [← ofReal_boseTrace hL hU ht, ← ofReal_boseTrace hL (isPotential_sub hU
    (isPotential_const L n c)) ht, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (boseTrace_pos hL hU ht).le)] at h

theorem le_boseTrace_sub_const {L : ℝ} (hL : 0 < L) {n : ℕ} {U : (Fin n → Plane) → ℝ}
    (hU : IsPotential L U) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Real.exp (t * c) * boseTrace L n U t ≤ boseTrace L n (fun X => U X - c) t := by
  have h := boseTrace_sub_const_le hL (isPotential_sub hU (isPotential_const L n c)) ht (-c)
  simp only [sub_neg_eq_add, sub_add_cancel] at h
  calc _ ≤ Real.exp (t * c) * (Real.exp (t * -c) * boseTrace L n (fun X => U X - c) t) := by gcongr
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_mul]

/-! ### Functions of the number of particles in a box -/

theorem boxCount_le (L : ℝ) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) {n : ℕ} (X : Fin n → Plane) :
    boxCount L k B X ≤ n := by
  unfold boxCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem isPotential_comp_boxCount {L : ℝ} (hL : 0 < L) (k : ℕ) (B : Finset (Fin 2 → ZMod k)) (n : ℕ)
    (g : ℕ → ℝ) : IsPotential L fun X : Fin n → Plane => g (boxCount L k B X) := by
  have h := isPotential_boxCount hL k B n
  refine ⟨?_, ?_, fun X u => ?_, fun π X => ?_⟩
  · have h1 : Measurable fun X : Fin n → Plane => boxCount L k B X := by
      have := Nat.measurable_floor.comp h.measurable
      simpa [Function.comp_def] using this
    exact (measurable_of_countable g).comp h1
  · refine ⟨∑ j ∈ Finset.range (n + 1), |g j|, fun X => ?_⟩
    exact Finset.single_le_sum (f := fun j => |g j|) (fun j _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (boxCount_le L k B X)))
  · have := h.periodic X u
    simp only [Nat.cast_inj] at this
    simp only [this]
  · have := h.symm π X
    simp only [Nat.cast_inj] at this
    simp only [this]

/-! ### Translations -/

/-- The translation that takes the box `b` to the box zero. -/
noncomputable def toZero (L : ℝ) {k : ℕ} (b : Fin 2 → ZMod k) : Plane :=
  WithLp.toLp 2 fun i => -((b i).val * (L / k))

theorem boxOf_add_toZero {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (b : Fin 2 → ZMod k) (x : Plane) :
    boxOf L k (x + toZero L b) = boxOf L k x - b := by
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  funext i
  have h : (x + toZero L b) i * k / L = x i * k / L - ((b i).val : ℕ) := by
    simp only [PiLp.add_apply, toZero]
    field_simp
    ring
  simp only [boxOf, Pi.sub_apply]
  rw [h, Int.floor_sub_natCast]
  push_cast
  simp

theorem boxCount_translate {L : ℝ} (hL : 0 < L) {k : ℕ} [NeZero k] (b : Fin 2 → ZMod k) {n : ℕ}
    (X : Fin n → Plane) :
    boxCount L k {0} (fun i => X i + toZero L b) = boxCount L k {b} X := by
  unfold boxCount
  simp only [boxOf_add_toZero hL, Finset.mem_singleton, sub_eq_zero]

theorem sum_boxCount (L : ℝ) {k : ℕ} [NeZero k] {n : ℕ} (X : Fin n → Plane) :
    ∑ b, (boxCount L k {b} X : ℝ) = n := by
  unfold boxCount
  simp only [Finset.mem_singleton]
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin 2 → ZMod k))) (f := fun i => boxOf L k (X i))
    fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h.symm

/-- **The mean number of particles in a box**, in the exponent of the field on one box. -/
theorem mean_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (m n : ℕ)
    {k : ℕ} [NeZero k] (a : ℝ) :
    Real.exp (t * (a * (n / k ^ 2))) * boseTrace L n (energy v L m) t ≤
      boseTrace L n (fun X => energy v L m X - a * boxCount L k {0} X) t := by
  have hE := isPotential_energy hv L m n
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have hcard : (Fintype.card (Fin 2 → ZMod k) : ℝ) = k ^ 2 := by simp [ZMod.card]
  have hU : ∀ b : Fin 2 → ZMod k, IsPotential L
      fun X : Fin n → Plane => energy v L m X - a * boxCount L k {b} X := fun b =>
    isPotential_sub hE (isPotential_const_mul (isPotential_boxCount hL k {b} n) a)
  have h1 := boseTrace_convex hL hU ht (θ := fun _ => ((k : ℝ) ^ 2)⁻¹) (fun _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp)
  have h2 : ∀ b : Fin 2 → ZMod k,
      boseTrace L n (fun X => energy v L m X - a * boxCount L k {b} X) t =
        boseTrace L n (fun X => energy v L m X - a * boxCount L k {0} X) t := fun b => by
    rw [← boseTrace_translate hL (hU 0) ht (toZero L b)]
    congr 1
    funext X
    rw [boxCount_translate hL]
    congr 1
    exact (energy_translate v L m X _).symm
  simp only [h2] at h1
  have hZ := boseTrace_pos hL (hU 0) ht
  rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast (_ ^ _) (Fintype.card _),
    ← Real.rpow_mul hZ.le, hcard, inv_mul_cancel₀ (by positivity), Real.rpow_one] at h1
  refine (le_boseTrace_sub_const hL hE ht _).trans (le_trans (le_of_eq ?_) h1)
  congr 1
  funext X
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_boxCount, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp

/-- The exponents of the last step. -/
theorem enough_exponents {s M q F ε Λ x y z : ℝ} (hε : 0 ≤ ε) (hΛ : 0 < Λ)
    (hF : 2 * F ≤ Λ * (s * M)) (hq : 2 * M ≤ q) (hs : 0 ≤ s)
    (h1 : Real.exp (s * ε * q) * Real.exp z ≤ Real.exp (s * ε * M) * Real.exp y)
    (h2 : Real.exp y ≤ Real.exp x ^ (1 / 2 : ℝ) * (Real.exp F * Real.exp z) ^ (ε / Λ) *
      Real.exp z ^ (1 / 2 - ε / Λ)) : Real.exp (ε * (s * M)) * Real.exp z ≤ Real.exp x := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at h1
  rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add,
    ← Real.exp_add, Real.exp_le_exp] at h2
  rw [← Real.exp_add, Real.exp_le_exp]
  have h3 : ε / Λ * (2 * F) ≤ ε * (s * M) := by
    calc _ ≤ ε / Λ * (Λ * (s * M)) := by gcongr
      _ = _ := by field_simp
  have h4 : s * ε * (2 * M) ≤ s * ε * q := by gcongr
  linarith

/-- **A box with enough particles.** `M` is half of the mean number of particles of a box, and `H` a
number that is exceeded with a small weight only. -/
theorem enough_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T u M H Λ F ε : ℝ} (hL : 0 < L) (hT : 0 < T)
    {m n k : ℕ} [NeZero k] (hu : 0 < u) (hε : 0 ≤ ε) (hΛ : 0 < Λ) (hεΛ : 2 * ε ≤ Λ) (hH : 0 ≤ H)
    (hM : 0 ≤ M) (hmean : 2 * M ≤ n / k ^ 2)
    (hcrowd : fieldTrace v L T m n (fun X =>
      Λ * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0) ≤
        Real.exp F * fieldTrace v L T m n 0)
    (hF : 2 * F ≤ Λ * (u / T * M)) :
    Real.exp (ε * (u / T * M)) * fieldTrace v L T m n 0 ≤
      fieldTrace v L T m n
        fun X => 2 * ε * u * H * if M ≤ boxCount L k {0} X then 1 else 0 := by
  have ht : 0 < 1 / T := by positivity
  have hE := isPotential_energy hv L m n
  have hg : ∀ g : ℕ → ℝ, IsPotential L fun X : Fin n → Plane => g (boxCount L k {0} X) :=
    isPotential_comp_boxCount hL k {0} n
  have hP1 : IsPotential L fun X : Fin n → Plane =>
      2 * ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0 :=
    hg fun j => 2 * ε * u * H * if M ≤ j then 1 else 0
  have hP2 : IsPotential L fun X : Fin n → Plane =>
      Λ * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0 :=
    hg fun j => Λ * u * if H ≤ j then (j : ℝ) else 0
  have hP3 : IsPotential L fun X : Fin n → Plane =>
      energy v L m X - ((ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0) +
        ε * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0) :=
    isPotential_sub hE (hg fun j => (ε * u * H * if M ≤ j then (1 : ℝ) else 0) +
      ε * u * if H ≤ j then (j : ℝ) else 0)
  have h1 := mean_le hv hL ht m n (k := k) (ε * u)
  -- the number of particles in the box
  have h2 : boseTrace L n (fun X => energy v L m X - ε * u * boxCount L k {0} X) (1 / T) ≤
      Real.exp (1 / T * (ε * u * M)) * boseTrace L n (fun X : Fin n → Plane =>
        energy v L m X - ((ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0) +
          ε * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0)) (1 / T) := by
    refine (boseTrace_anti hL (isPotential_sub hP3 (isPotential_const L n (ε * u * M)))
      (isPotential_sub hE (isPotential_const_mul (isPotential_boxCount hL k {0} n) _)) ht
      fun X => ?_).trans (boseTrace_sub_const_le hL hP3 ht _)
    have h3 : (boxCount L k {0} X : ℝ) ≤ M + (H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0) +
        if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0 := by
      split_ifs <;> linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε hu.le)
    linarith
  -- three potentials
  have h3 := boseTrace_convex hL (n := n) (α := Fin 3)
    (U := ![fun X => energy v L m X - 2 * ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0,
      fun X => energy v L m X -
        Λ * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0,
      energy v L m])
    (fun a => by
      fin_cases a
      · exact isPotential_sub hE hP1
      · exact isPotential_sub hE hP2
      · exact hE) ht (θ := ![1 / 2, ε / Λ, 1 / 2 - ε / Λ])
    (fun a => by
      fin_cases a
      · change (0 : ℝ) ≤ 1 / 2
        norm_num
      · change 0 ≤ ε / Λ
        positivity
      · change 0 ≤ 1 / 2 - ε / Λ
        have : ε / Λ ≤ 1 / 2 := by rw [div_le_iff₀ hΛ]; linarith
        linarith)
    (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring)
  have h4 : (fun X : Fin n → Plane => ∑ a : Fin 3, (![1 / 2, ε / Λ, 1 / 2 - ε / Λ] : Fin 3 → ℝ) a *
      (![fun X => energy v L m X - 2 * ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0,
        fun X => energy v L m X -
          Λ * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0,
        energy v L m] : Fin 3 → (Fin n → Plane) → ℝ) a X) = fun X : Fin n → Plane =>
      energy v L m X - ((ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0) +
        ε * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0) := by
    funext X
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  rw [h4, Fin.prod_univ_three] at h3
  change _ ≤ fieldTrace v L T m n (fun X : Fin n → Plane =>
      2 * ε * u * H * if M ≤ boxCount L k {0} X then (1 : ℝ) else 0) ^ (1 / 2 : ℝ) *
    fieldTrace v L T m n (fun X : Fin n → Plane =>
      Λ * u * if H ≤ boxCount L k {0} X then (boxCount L k {0} X : ℝ) else 0) ^ (ε / Λ) *
    boseTrace L n (energy v L m) (1 / T) ^ (1 / 2 - ε / Λ) at h3
  have hx := fieldTrace_pos hv hL hT m n hP1
  have hy := boseTrace_pos hL hP3 ht
  have hz : 0 < fieldTrace v L T m n 0 := fieldTrace_pos hv hL hT m n (isPotential_const L n 0)
  rw [← fieldTrace_zero] at h1 h3
  have h5 := h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (fieldTrace_pos hv hL hT m n hP2).le hcrowd (by positivity))
    (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg hz.le _))
  have h6 := h1.trans h2
  rw [← Real.exp_log hx, ← Real.exp_log hz]
  rw [← Real.exp_log hx, ← Real.exp_log hy, ← Real.exp_log hz] at h5
  rw [← Real.exp_log hy, ← Real.exp_log hz] at h6
  have h7 : ∀ w : ℝ, 1 / T * (ε * u * w) = u / T * ε * w := fun w => by ring
  rw [h7, h7] at h6
  exact enough_exponents hε hΛ hF hmean (by positivity) h6 h5

end BoseGas2D.Gas.Removal
