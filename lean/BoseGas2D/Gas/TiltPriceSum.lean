-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.TiltPriceField
import BoseGas2D.Gas.TiltPriceMix
import BoseGas2D.Gas.FieldBoundPotential
import BoseGas2D.Gas.TrialBasic

/-!
# The price of the tilt

The field of the tilt is a sum over layers. Convexity and the bound for a field on a set of boxes give the
price of the sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.TiltPrice

open FieldBound (isPotential_const_mul isPotential_boxCount card_boxNear_le subset_boxNear)

theorem isPotential_add {L : ℝ} {n : ℕ} {U W : (Fin n → Plane) → ℝ} (hU : IsPotential L U)
    (hW : IsPotential L W) : IsPotential L fun X => U X + W X where
  measurable := hU.measurable.add hW.measurable
  bounded := by
    obtain ⟨B, hB⟩ := hU.bounded
    obtain ⟨B', hB'⟩ := hW.bounded
    exact ⟨B + B', fun X => (abs_add_le _ _).trans (add_le_add (hB X) (hB' X))⟩
  periodic := fun X u => by simp only [hU.periodic X u, hW.periodic X u]
  symm := fun π X => by simp only [hU.symm π X, hW.symm π X]

theorem isPotential_sum {L : ℝ} {n : ℕ} {α : Type*} [Fintype α] {U : α → (Fin n → Plane) → ℝ}
    (hU : ∀ a, IsPotential L (U a)) : IsPotential L fun X => ∑ a, U a X where
  measurable := Finset.measurable_fun_sum _ fun a _ => (hU a).measurable
  bounded := by
    choose B hB using fun a => (hU a).bounded
    exact ⟨∑ a, B a, fun X => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => hB a X)⟩
  periodic := fun X u => Finset.sum_congr rfl fun a _ => (hU a).periodic X u
  symm := fun π X => Finset.sum_congr rfl fun a _ => (hU a).symm π X

/-- The field of the tilt is an admitted potential. -/
theorem isPotential_field {L : ℝ} (hL : 0 < L) (lam : ℝ) (D : ℕ) {k : ℕ} [NeZero k]
    (c : Fin 2 → ZMod k) (n : ℕ) :
    IsPotential L fun X : Fin n → Plane => ∑ i, ‖fderiv ℝ (tilt L lam D c) (X i)‖ ^ 2 where
  measurable := by
    have h : Continuous (fderiv ℝ (tilt L lam D c)) :=
      (contDiff_tilt L lam D c).continuous_fderiv (by norm_num)
    exact Finset.measurable_fun_sum _ fun i _ =>
      ((h.comp (continuous_apply i)).norm.pow 2).measurable
  bounded := by
    refine ⟨∑ _i : Fin n, 40 * lam ^ 2 * (k / L) ^ 2, fun X => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
    refine Finset.sum_le_sum fun i _ => (norm_fderiv_tilt_sq L lam D c (X i)).trans ?_
    refine div_le_self (by positivity) (one_le_pow₀ ?_)
    linarith [Nat.cast_nonneg (α := ℝ) (sep (boxOf L k (X i)) c)]
  periodic := fun X u => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun y => tilt L lam D c (y + period L (u i))) = tilt L lam D c :=
      funext fun y => tilt_periodic hL lam D c y (u i)
    rw [← fderiv_comp_add_right, h]
  symm := fun π X => Equiv.sum_comp π fun i => ‖fderiv ℝ (tilt L lam D c) (X i)‖ ^ 2

section

variable {k : ℕ} [NeZero k]

/-- The two boxes and the layers. -/
def layer (c c' : Fin 2 → ZMod k) {R : ℕ} : Option (Fin R) → Finset (Fin 2 → ZMod k)
  | none => {c, c'}
  | some r => boxNear (r : ℕ) {c}

/-- The weights of the two boxes and of the layers. -/
def weight (q : ℝ) {R : ℕ} : Option (Fin R) → ℝ
  | none => 1 / 2
  | some r => 160 * q * (1 / (1 + (r : ℕ) : ℝ) ^ 3)

theorem layer_nonempty (c c' : Fin 2 → ZMod k) {R : ℕ} (o : Option (Fin R)) :
    (layer c c' o).Nonempty := by
  rcases o with _ | r
  · exact ⟨c, by simp [layer]⟩
  · exact ⟨c, subset_boxNear _ _ (Finset.mem_singleton_self c)⟩

theorem weight_nonneg {q : ℝ} (hq : 0 ≤ q) {R : ℕ} (o : Option (Fin R)) : 0 ≤ weight q o := by
  rcases o with _ | r <;> simp only [weight] <;> positivity

theorem sum_weight_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 900) (R : ℕ) :
    ∑ o : Option (Fin R), weight q o ≤ 1 := by
  rw [Fintype.sum_option]
  simp only [weight, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_cube_le R) (by positivity : 0 ≤ 160 * q)
  linarith

/-- The mean area of the layers. -/
theorem sum_weight_card_le {q : ℝ} (hq : 0 ≤ q) (c c' : Fin 2 → ZMod k) (D : ℕ) :
    ∑ o : Option (Fin (2 * D + 1)), weight q o * (layer c c' o).card ≤
      1 + 160 * q * (8 + 4 * Real.log (1 + D)) := by
  rw [Fintype.sum_option]
  have h1 : ((layer c c' (none : Option (Fin (2 * D + 1)))).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have h2 : ∀ r : Fin (2 * D + 1), weight q (some r) * ((layer c c' (some r)).card : ℝ) ≤
      160 * q * (1 / (1 + (r : ℕ) : ℝ) ^ 3 * (2 * (r : ℕ) + 1) ^ 2) := by
    intro r
    have h3 : ((layer c c' (some r)).card : ℝ) ≤ (2 * (r : ℕ) + 1) ^ 2 := by
      have := card_boxNear_le (r : ℕ) {c}
      rw [Finset.card_singleton, one_mul] at this
      exact_mod_cast this
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 (weight_nonneg hq (some r))
  have h4 := (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => h2 r)
  rw [← Finset.mul_sum] at h4
  have h5 := mul_le_mul_of_nonneg_left (sum_area_le D) (by positivity : 0 ≤ 160 * q)
  have h6 : weight q (none : Option (Fin (2 * D + 1))) = 1 / 2 := rfl
  rw [h6]
  linarith

/-- **The price of the tilt**, from the bound for a field on a set of boxes. -/
theorem tilt_price {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T ρ u C₀ K lam : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hρ : 0 < ρ) (hu : 0 < u) (hC₀ : 0 < C₀) (hK1 : 1 ≤ K)
    (hK : K ≤ (L / k) ^ 2 * u) (hK4 : (L / k) ^ 2 * u ≤ 4 * K) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1 / 30) (m n D : ℕ) (c c' : Fin 2 → ZMod k)
    (h : ∀ B : Finset (Fin 2 → ZMod k), B.Nonempty →
      fieldTrace v L T m n (fun X => 2 * u * boxCount L k B X) ≤
        Real.exp (C₀ * u / T * (ρ * B.card * (L / k) ^ 2)) * fieldTrace v L T m n 0) :
    fieldTrace v L T m n (fun X => ∑ i, ‖fderiv ℝ (tilt L lam D c) (X i)‖ ^ 2 +
        u * boxCount L k {c, c'} X) ≤
      Real.exp (C₀ * (4 * K + 1280) * (ρ / T) * (1 + lam ^ 2 * Real.log (1 + D))) *
        fieldTrace v L T m n 0 := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hW : ∀ B : Finset (Fin 2 → ZMod k),
      IsPotential L fun X : Fin n → Plane => 2 * u * (boxCount L k B X : ℝ) :=
    fun B => isPotential_const_mul (isPotential_boxCount hL k B n) _
  have hZ : 0 ≤ fieldTrace v L T m n 0 := by
    have h2 : fieldTrace v L T m n 0 = boseTrace L n (energy v L m) (1 / T) := by simp [fieldTrace]
    rw [h2]
    exact (boseTrace_pos hL (FieldBound.isPotential_energy hv L m n) (by positivity)).le
  set q := lam ^ 2 * (k / L) ^ 2 / u with hq
  have hq0 : 0 ≤ q := by positivity
  have hkL : (k / L) ^ 2 * ((L / k) ^ 2 * u) = u := by field_simp
  have hqlam : q ≤ lam ^ 2 := by
    rw [hq, div_le_iff₀ hu]
    have h1 : (k / L) ^ 2 * 1 ≤ (k / L) ^ 2 * ((L / k) ^ 2 * u) := by
      gcongr
      exact hK1.trans hK
    rw [hkL, mul_one] at h1
    gcongr
  have hlam2 : lam ^ 2 ≤ 1 / 900 := by
    calc lam ^ 2 ≤ (1 / 30) ^ 2 := by gcongr
      _ = _ := by norm_num
  have hmix := fieldTrace_mix hv hL hT m n (α := Option (Fin (2 * D + 1)))
    (W := fun o X => 2 * u * boxCount L k (layer c c' o) X)
    (E := fun o => C₀ * u / T * (ρ * (layer c c' o).card * (L / k) ^ 2)) (θ := weight q)
    (fun o => hW _) (weight_nonneg hq0) (sum_weight_le hq0 (hqlam.trans hlam2) _)
    (fun o => h _ (layer_nonempty c c' o))
  refine (fieldTrace_mono hv hL hT m
    (isPotential_add (isPotential_field hL lam D c n)
      (isPotential_const_mul (isPotential_boxCount hL k _ n) u))
    (isPotential_sum fun o => isPotential_const_mul (hW _) (weight q o)) fun X => ?_).trans
    (hmix.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hZ))
  · rw [Fintype.sum_option, add_comm]
    refine add_le_add (le_of_eq ?_) ((field_sum_le L lam D c X).trans
      (le_of_eq (Finset.sum_congr rfl fun r _ => ?_)))
    · simp only [weight, layer]
      ring
    · simp only [weight, layer, hq]
      field_simp
      ring
  · have h1 := sum_weight_card_le hq0 c c' D
    have hℓ : 0 ≤ Real.log (1 + D) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D])
    have hs : 0 < (L / k) ^ 2 * u := by positivity
    have h2 : (L / k) ^ 2 * u * q = lam ^ 2 := by
      rw [hq]
      field_simp
    calc _ = C₀ * (ρ / T) * ((L / k) ^ 2 * u *
          ∑ o : Option (Fin (2 * D + 1)), weight q o * (layer c c' o).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by ring
      _ ≤ C₀ * (ρ / T) * ((L / k) ^ 2 * u * (1 + 160 * q * (8 + 4 * Real.log (1 + D)))) := by
          gcongr
      _ = C₀ * (ρ / T) * ((L / k) ^ 2 * u + 160 * lam ^ 2 * (8 + 4 * Real.log (1 + D))) := by
          rw [← h2]
          ring
      _ ≤ C₀ * (ρ / T) * ((4 * K + 1280) * (1 + lam ^ 2 * Real.log (1 + D))) := by
          have h3 : 0 ≤ lam ^ 2 * Real.log (1 + D) := by positivity
          have h4 : 0 ≤ K * (lam ^ 2 * Real.log (1 + D)) := by positivity
          gcongr
          linarith
      _ = _ := by ring

end

end BoseGas2D.Gas.TiltPrice
