-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.ArmDefs
import BoseGas2D.Gas.IsolationBoundCompare
import BoseGas2D.Gas.IsolationBoundScale
import BoseGas2D.Gas.FieldBoundBoxes
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.FieldBoundStep
import BoseGas2D.Gas.Slab
import BoseGas2D.Gas.SlabMean

/-!
# The probability of many close pairs

The probability is bounded by the exponential moment of the time average of the number of close pairs
and the one of the number of visits of long paths.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.IsolationBound

variable {v : ℝ → ℝ≥0∞} {L T : ℝ} {n : ℕ}

/-! ### Means -/

theorem measurable_legsWeight (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m j : ℕ) :
    Measurable fun w : Legs n j => legsWeight v L T m w := by
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hh : 0 < 1 / T / ((j : ℝ) + 1) := by positivity
  have hU := Slab.isPotential_energy (n := n) hv L m
  simp_rw [Slab.legsWeight_eq hL m hh]
  exact (Slab.measurable_pathWeight hL hh (fun _ => hU.measurable_exp _) j).comp
    (Slab.swap_measurable n j)

/-- A function below a combination of two functions. -/
theorem gridMean_le_two (hv : Measurable v) (hL : 0 < L) (hT : 0 < T) (m : ℕ) {j : ℕ}
    {F E₁ E₂ : Legs n j → ℝ≥0∞} (hE : Measurable E₁) {c₁ c₂ : ℝ≥0∞} (h₁ : c₁ ≠ ∞) (h₂ : c₂ ≠ ∞)
    (h : ∀ w, F w ≤ c₁ * E₁ w + c₂ * E₂ w) :
    gridMean v L T m F ≤ c₁ * gridMean v L T m E₁ + c₂ * gridMean v L T m E₂ := by
  have hw := measurable_legsWeight (n := n) hv hL hT m j
  have hm : Measurable fun w : Legs n j => c₁ * (legsWeight v L T m w * E₁ w) :=
    (hw.mul hE).const_mul c₁
  have h3 : ∫⁻ w, legsWeight v L T m w * F w ∂(Measure.pi fun _ => planeLegs L j) ≤
      c₁ * ∫⁻ w, legsWeight v L T m w * E₁ w ∂(Measure.pi fun _ => planeLegs L j) +
        c₂ * ∫⁻ w, legsWeight v L T m w * E₂ w ∂(Measure.pi fun _ => planeLegs L j) := by
    rw [← lintegral_const_mul' _ _ h₁, ← lintegral_const_mul' _ _ h₂,
      ← lintegral_add_left hm]
    refine lintegral_mono fun w => (mul_le_mul' le_rfl (h w)).trans (le_of_eq ?_)
    ring
  unfold gridMean
  refine (mul_le_mul' le_rfl h3).trans (le_of_eq ?_)
  ring

/-! ### The time zero -/

open Classical in
/-- The event of many close pairs has the same probability at all times. -/
theorem gridMean_close_eq (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m : ℕ) {j k : ℕ} [NeZero k]
    (r A : ℝ) (U : Finset (Fin 2 → ZMod k)) (a : Fin (j + 1)) :
    gridMean v L T m (fun w : Legs n j =>
        if ∀ b ∈ U, A < (nearCount L r k {b} (fun i => w i a) : ℝ) then 1 else 0) =
      gridMean v L T m (fun w : Legs n j =>
        if ∀ b ∈ U, A < (nearCount L r k {b} (fun i => w i 0) : ℝ) then 1 else 0) := by
  have hpot := fun b => FieldBound.isPotential_nearCount hL r k {b} n
  refine gridMean_rotate hv hL hT m n (r := 0) (a : ℕ) (by omega)
    (fun Y : Fin n → Fin (0 + 1) → Plane =>
      if ∀ b ∈ U, A < (nearCount L r k {b} (fun i => Y i 0) : ℝ) then 1 else 0) ?_ ?_ ?_
  · refine Measurable.ite ?_ measurable_const measurable_const
    have h : {Y : Fin n → Fin (0 + 1) → Plane |
        ∀ b ∈ U, A < (nearCount L r k {b} (fun i => Y i 0) : ℝ)} =
          ⋂ b ∈ U, {Y | A < (nearCount L r k {b} (fun i => Y i 0) : ℝ)} := by
      ext Y; simp
    rw [h]
    exact .biInter (to_countable _) fun b _ => measurableSet_lt measurable_const
      ((hpot b).measurable.comp (by fun_prop : Measurable fun (Y : Fin n → Fin (0 + 1) → Plane)
        (i : Fin n) => Y i 0))
  · intro Y u
    have h : ∀ b, (nearCount L r k {b} (fun i => Y i 0 + period L (u i)) : ℝ) =
        nearCount L r k {b} fun i => Y i 0 := fun b => (hpot b).periodic (fun i => Y i 0) u
    simp only [h]
  · intro Y π
    have h : ∀ b, (nearCount L r k {b} (fun i => Y (π i) 0) : ℝ) =
        nearCount L r k {b} fun i => Y i 0 := fun b => (hpot b).symm π fun i => Y i 0
    simp only [h]

/-! ### The two exponential moments -/

/-- The paths during the first part `2^{-q}` of the period. -/
def firstPart {p : ℕ} (q : ℕ) (w : Legs n (2 ^ p - 1)) : Fin n → Fin (2 ^ (p - q) + 1) → Plane :=
  fun i k' => w i ⟨min k' (2 ^ p - 1), by omega⟩

open Classical in
/-- The number of visits of long paths. -/
noncomputable def longVisits (L d : ℝ) {k : ℕ} [NeZero k] (U : Finset (Fin 2 → ZMod k)) {p : ℕ}
    (q : ℕ) (w : Legs n (2 ^ p - 1)) : ℝ :=
  ∑ i, ((U.filter fun c => IsLong d (firstPart q w i) ∧ Visits L 1 c (firstPart q w i)).card : ℝ)

/-- The sum of the field over the first part of the period. -/
noncomputable def closeSum (L r θ : ℝ) {k : ℕ} (B : Finset (Fin 2 → ZMod k)) {p : ℕ} (q : ℕ)
    (w : Legs n (2 ^ p - 1)) : ℝ :=
  ∑ k' : Fin (2 ^ p - 1 + 1), if (k' : ℕ) < 2 ^ (p - q) then
    θ * (nearCount L r k B (fun i => w i k') : ℝ) else 0

section Two

variable {r d θ : ℝ} {k p q : ℕ} [NeZero k]

theorem closeSum_ge (hL : 0 < L) (hr : 0 < r) (hrk : r < L / k) (hd : d ≤ r / 4) (hθ : 0 ≤ θ)
    (U : Finset (Fin 2 → ZMod k)) (w : Legs n (2 ^ p - 1)) :
    ((2 ^ (p - q) : ℕ) : ℝ) *
        (θ * ((nearCount L r k U (fun i => w i 0) : ℝ) - 5 * longVisits L d U q w)) ≤
      closeSum L (2 * r) θ (boxNear 1 U) q w := by
  classical
  have hM : 2 ^ (p - q) ≤ 2 ^ p - 1 + 1 := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le p q)
  rw [← Slab.sum_ite_lt hM]
  unfold closeSum
  refine Finset.sum_le_sum fun k' _ => ?_
  split_ifs with hk
  · refine mul_le_mul_of_nonneg_left ?_ hθ
    have h := nearCount_compare hL hr hrk hd U (firstPart q w) ⟨k', by omega⟩
    have h0 : (fun i => firstPart q w i 0) = fun i => w i 0 := by
      funext i
      exact congrArg (w i) (Fin.ext (by simp))
    have h1 : (fun i => firstPart q w i ⟨k', by omega⟩) = fun i => w i k' := by
      funext i
      refine congrArg (w i) (Fin.ext ?_)
      have := k'.2
      simp only
      omega
    rw [h0, h1] at h
    have h2 : (nearCount L r k U (fun i => w i 0) : ℝ) ≤
        nearCount L (2 * r) k (boxNear 1 U) (fun i => w i k') + 5 * longVisits L d U q w := by
      unfold longVisits
      exact_mod_cast h
    linarith
  · exact le_rfl

/-- One of the two quantities is large. -/
theorem one_le_exp_add {x Φ A N : ℝ} (h : x ≤ Φ ∨ A ≤ N) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-x)) * ENNReal.ofReal (Real.exp Φ) +
      ENNReal.ofReal (Real.exp (-A)) * ENNReal.ofReal (Real.exp N) := by
  have key : ∀ {y z : ℝ}, y ≤ z →
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal (Real.exp z) := fun {y z} hyz => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  rcases h with h | h
  · exact (key h).trans le_self_add
  · exact (key h).trans le_add_self

theorem measurable_closeSum (hL : 0 < L) (r θ : ℝ) (B : Finset (Fin 2 → ZMod k)) (q : ℕ) :
    Measurable fun w : Legs n (2 ^ p - 1) => closeSum L r θ B q w := by
  unfold closeSum
  refine Finset.measurable_fun_sum _ fun k' _ => ?_
  split_ifs
  · exact ((FieldBound.isPotential_nearCount hL r k B n).measurable.comp
      (by fun_prop : Measurable fun (w : Legs n (2 ^ p - 1)) (i : Fin n) => w i k')).const_mul θ
  · exact measurable_const

open Classical in
/-- **Two exponential moments.** -/
theorem gridMean_close_le (hv : IsRepulsive v) (hL : 0 < L) (hT : 0 < T) (m : ℕ) (hr : 0 < r)
    (hrk : r < L / k) (hd : d ≤ r / 4) (hθ : 0 < θ) (hqp : q ≤ p) (U : Finset (Fin 2 → ZMod k))
    {A S₁ S₂ : ℝ}
    (h₁ : gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
      (1 / T / 2 ^ p * closeSum L (2 * r) θ (boxNear 1 U) q w))) ≤ ENNReal.ofReal S₁)
    (h₂ : gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
      (longVisits L d U q w))) ≤ ENNReal.ofReal S₂) (hS₁ : 0 ≤ S₁) (hS₂ : 0 ≤ S₂) :
    gridMean v L T m (fun w : Legs n (2 ^ p - 1) =>
        if ∀ b ∈ U, A < (nearCount L r k {b} (fun i => w i 0) : ℝ) then 1 else 0) ≤
      ENNReal.ofReal (Real.exp (-(θ * (1 / T / 2 ^ q) * (A * U.card) / 2)) * S₁ +
        Real.exp (-(A * U.card / 10)) * S₂) := by
  have hh : 0 < 1 / T / 2 ^ p := by positivity
  have ht : 0 < 1 / T / 2 ^ q := by positivity
  have hM : 1 / T / 2 ^ p * ((2 ^ (p - q) : ℕ) : ℝ) = 1 / T / 2 ^ q := by
    have h2 : (2 : ℝ) ^ p = 2 ^ q * 2 ^ (p - q) := by rw [← pow_add, Nat.add_sub_cancel' hqp]
    rw [h2]
    push_cast
    field_simp
  refine (gridMean_le_two hv.measurable hL hT m
    (E₁ := fun w => ENNReal.ofReal (Real.exp
      (1 / T / 2 ^ p * closeSum L (2 * r) θ (boxNear 1 U) q w)))
    (E₂ := fun w => ENNReal.ofReal (Real.exp (longVisits L d U q w)))
    (c₁ := ENNReal.ofReal (Real.exp (-(θ * (1 / T / 2 ^ q) * (A * U.card) / 2))))
    (c₂ := ENNReal.ofReal (Real.exp (-(A * U.card / 10))))
    (((measurable_closeSum hL (2 * r) θ (boxNear 1 U) q).const_mul _).exp.ennreal_ofReal)
    ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top fun w => ?_).trans ?_
  · split_ifs with hw
    · refine one_le_exp_add ?_
      have h3 := card_mul_le_nearCount hw
      have h4 := mul_le_mul_of_nonneg_left (closeSum_ge (q := q) hL hr hrk hd hθ.le U w) hh.le
      rw [← mul_assoc, hM] at h4
      by_contra hcon
      push Not at hcon
      obtain ⟨h5, h6⟩ := hcon
      have h7 : A * U.card / 2 < (nearCount L r k U (fun i => w i 0) : ℝ) -
          5 * longVisits L d U q w := by linarith
      have h8 : 1 / T / 2 ^ q * (θ * (A * U.card / 2)) < 1 / T / 2 ^ q *
          (θ * ((nearCount L r k U (fun i => w i 0) : ℝ) - 5 * longVisits L d U q w)) := by gcongr
      have h9 : 1 / T / 2 ^ q * (θ * (A * U.card / 2)) =
          θ * (1 / T / 2 ^ q) * (A * U.card) / 2 := by ring
      linarith
    · exact zero_le
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    gcongr

end Two

/-- The exponential moment of the time average of the number of close pairs. -/
theorem closeSum_moment {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T ρ C θ r : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hρ : 0 < ρ) (hu : 0 ≤ energyScale ρ) (hC : 0 < C) (m n k q : ℕ) [NeZero k]
    (U : Finset (Fin 2 → ZMod k))
    (h : fieldTrace v L T m n (fun X => θ * nearCount L (2 * r) k (boxNear 1 U) X) ≤
      Real.exp (C * energyScale ρ / T * (ρ * (boxNear 1 U).card * (L / k) ^ 2)) *
        fieldTrace v L T m n 0) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, q ≤ p →
      gridMean v L T m (fun w : Legs n (2 ^ p - 1) => ENNReal.ofReal (Real.exp
        (1 / T / 2 ^ p * closeSum L (2 * r) θ (boxNear 1 U) q w))) ≤
        ENNReal.ofReal (2 * Real.exp
          (9 * C * (energyScale ρ * (1 / T / 2 ^ q) * (ρ * (L / k) ^ 2)) * U.card)) := by
  have hW : IsPotential L fun X : Fin n → Plane =>
      θ * (nearCount L (2 * r) k (boxNear 1 U) X : ℝ) :=
    FieldBound.isPotential_const_mul (FieldBound.isPotential_nearCount hL _ k _ n) θ
  obtain ⟨p₀, hp₀⟩ := exists_gridMean_slab_le hv hL hT m n q hW
  refine ⟨p₀, fun p hp hqp => (hp₀ p hp hqp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hZ₀ : 0 < fieldTrace v L T m n 0 :=
    FieldBound.fieldTrace_pos hv.measurable hL hT m n (FieldBound.isPotential_const L n 0)
  have hZ₁ := FieldBound.fieldTrace_pos hv.measurable hL hT m n hW
  refine mul_le_mul_of_nonneg_left ((ratio_rpow_le hZ₀ hZ₁.le h q).trans
    (Real.exp_le_exp.2 ?_)) (by norm_num)
  have h9 : ((boxNear 1 U).card : ℝ) ≤ 9 * U.card := by
    have h2 := FieldBound.card_boxNear_le 1 U
    have h3 : (boxNear 1 U).card ≤ 9 * U.card := h2.trans (by omega)
    exact_mod_cast h3
  calc C * energyScale ρ / T * (ρ * (boxNear 1 U).card * (L / k) ^ 2) / 2 ^ q
      ≤ C * energyScale ρ / T * (ρ * (9 * U.card) * (L / k) ^ 2) / 2 ^ q := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas.IsolationBound
