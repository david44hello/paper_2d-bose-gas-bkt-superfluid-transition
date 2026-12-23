-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RareArmsMain
import BoseGas2D.Gas.FieldBound
import BoseGas2D.Gas.Insertion

/-!
# Scales and constants
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.RareArms

/-- The logarithm of `1/ρ` is large for the densities that occur, and so is `u/T`. -/
theorem scales_of_isLow {ρ T : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < Real.exp (-Real.exp 160))
    (hlow : IsLow ρ T) : 0 < energyScale ρ ∧ energyScale ρ ≤ ρ ∧ 160 ≤ energyScale ρ / T := by
  obtain ⟨hT, hTle⟩ := hlow
  have h1 : Real.exp 160 < Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_lt_log hρ hρ1
    rw [Real.log_exp] at this
    linarith
  have h2 : (1 : ℝ) ≤ Real.exp 160 := Real.one_le_exp (by norm_num)
  have hl : 0 < Real.log (1 / ρ) := by linarith
  have h3 : 160 < Real.log (Real.log (1 / ρ)) := by
    rw [Real.lt_log_iff_exp_lt hl]; exact h1
  unfold energyScale
  refine ⟨div_pos hρ hl, div_le_self hρ.le (by linarith), ?_⟩
  rw [le_div_iff₀ hT]
  calc 160 * T ≤ Real.log (Real.log (1 / ρ)) * (ρ / (Real.log (1 / ρ) * Real.log (Real.log (1 / ρ)))) :=
        mul_le_mul h3.le hTle hT.le (by linarith)
    _ = _ := by
        have : Real.log (Real.log (1 / ρ)) ≠ 0 := by linarith
        field_simp

/-- Fine boxes with sides of the order `√τ`. -/
theorem exists_fine_boxes {s τ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (h : τ ≤ s ^ 2) :
    ∃ M : ℕ, 0 < M ∧ (s / M) ^ 2 ≤ τ ∧ τ / 4 ≤ (s / M) ^ 2 ∧ (M : ℝ) ^ 2 ≤ 4 * s ^ 2 / τ := by
  have hq : 0 < √τ := Real.sqrt_pos.2 hτ
  have hq2 : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have h1 : 1 ≤ s / √τ := by
    rw [le_div_iff₀ hq, one_mul]
    exact Real.sqrt_le_iff.2 ⟨hs.le, h⟩
  have hM := Nat.le_ceil (s / √τ)
  have hM' := Nat.ceil_lt_add_one (by positivity : 0 ≤ s / √τ)
  have hM0 : 0 < ⌈s / √τ⌉₊ := Nat.ceil_pos.2 (by positivity)
  set M := ⌈s / √τ⌉₊
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hM2 : (M : ℝ) ≤ 2 * (s / √τ) := by linarith
  refine ⟨M, hM0, ?_, ?_, ?_⟩
  · have h2 : s / M ≤ √τ := by
      rw [div_le_iff₀ hMr]
      calc s = √τ * (s / √τ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hM hq.le
    calc (s / M) ^ 2 ≤ √τ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = τ := hq2
  · have h2 : √τ / 2 ≤ s / M := by
      rw [le_div_iff₀ hMr]
      calc √τ / 2 * M ≤ √τ / 2 * (2 * (s / √τ)) := mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ = s := by field_simp
    calc τ / 4 = (√τ / 2) ^ 2 := by rw [div_pow, hq2]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 2
  · calc (M : ℝ) ^ 2 ≤ (2 * (s / √τ)) ^ 2 := pow_le_pow_left₀ hMr.le hM2 2
      _ = 4 * s ^ 2 / τ := by rw [mul_pow, div_pow, hq2]; ring

/-- From the power of the mean to the mean. -/
theorem le_of_pow_le_scaled {x : ℝ≥0∞} {A B : ℝ} {K J : ℕ} (hJ : J ≠ 0) (hKJ : K ≤ J)
    (h : x ^ J ≤ ENNReal.ofReal (2 * Real.exp A) ^ K) (hAB : K * A ≤ J * B) :
    x ≤ ENNReal.ofReal (2 * Real.exp B) := by
  refine Chessboard.le_of_pow_le_pow hJ (h.trans ?_)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_right₀ one_le_two hKJ) (Real.exp_le_exp.2 hAB) (Real.exp_pos _).le
    (by positivity)

/-- The constants of the exponent. Here `K` of the `J` steps belong to the window, `R = β/τ`, `s = L/k`
and `N` is the sum of the numbers of boxes with their weights. -/
theorem exponent_le {K J R τ u ρ s M N ℓ C_F C_I : ℝ} (hK : 0 ≤ K) (hKJ : K ≤ J) (hKR : K * R = 5 * J)
    (hτ : 0 < τ) (hρ : 0 < ρ) (hτ1 : 1 ≤ τ * u) (hτ2 : τ * u ≤ 2) (huρ : u ≤ ρ)
    (hM : M ^ 2 ≤ 4 * s ^ 2 / τ) (hN : 0 ≤ N) (hF : 0 ≤ C_F) (hI : 0 ≤ C_I) :
    K * (C_F * (R * (τ * u)) * (ρ * s ^ 2 * N) + 2 * (ℓ ^ 2 * M ^ 2 * N)) ≤
      J * ((10 * C_F + 8 * ℓ ^ 2 + 160 * C_I + 1) * (ρ * s ^ 2 * N)) := by
  have hJ : 0 ≤ J := hK.trans hKJ
  set Q := ρ * s ^ 2 * N with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h1 : K * (C_F * (R * (τ * u)) * Q) ≤ J * (10 * C_F * Q) := by
    calc K * (C_F * (R * (τ * u)) * Q) = K * R * (C_F * Q) * (τ * u) := by ring
      _ = 5 * J * (C_F * Q) * (τ * u) := by rw [hKR]
      _ ≤ 5 * J * (C_F * Q) * 2 := mul_le_mul_of_nonneg_left hτ2 (by positivity)
      _ = _ := by ring
  have h2 : M ^ 2 ≤ 4 * (ρ * s ^ 2) := by
    refine hM.trans ?_
    rw [div_le_iff₀ hτ]
    have h3 : 1 ≤ τ * ρ := hτ1.trans (mul_le_mul_of_nonneg_left huρ hτ.le)
    calc 4 * s ^ 2 = 4 * s ^ 2 * 1 := by ring
      _ ≤ 4 * s ^ 2 * (τ * ρ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have h4 : 2 * (ℓ ^ 2 * M ^ 2 * N) ≤ 8 * ℓ ^ 2 * Q := by
    calc 2 * (ℓ ^ 2 * M ^ 2 * N) = 2 * ℓ ^ 2 * N * M ^ 2 := by ring
      _ ≤ 2 * ℓ ^ 2 * N * (4 * (ρ * s ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [hQ]; ring
  have h5 : K * (2 * (ℓ ^ 2 * M ^ 2 * N)) ≤ J * (8 * ℓ ^ 2 * Q) :=
    mul_le_mul hKJ h4 (by positivity) hJ
  have h6 : 0 ≤ J * ((160 * C_I + 1) * Q) := by positivity
  calc _ = K * (C_F * (R * (τ * u)) * Q) + K * (2 * (ℓ ^ 2 * M ^ 2 * N)) := by ring
    _ ≤ J * (10 * C_F * Q) + J * (8 * ℓ ^ 2 * Q) + J * ((160 * C_I + 1) * Q) :=
        (add_le_add h1 h5).trans (le_add_of_nonneg_right h6)
    _ = _ := by ring

open Classical in
/-- The field of the states is at most a sum of fields of the order `u`. -/
theorem stateW_le_fields {D k M : ℕ} [NeZero (k * M)] (hk : 0 < k) (hM : 0 < M)
    {Ω : Fin D → Finset (Fin 2 → ZMod k)} {b : Fin D → ℝ} (L : ℝ) {τ C u : ℝ} (hτ : 0 < τ) (hC : 0 < C)
    (hb : ∀ d, 1 ≤ b d) (hτu : 1 ≤ τ * u) (x : Plane) : stateW M Ω L τ C b x ≤ ENNReal.ofReal
      (∑ d, Real.exp (-b d) * boxField L k (Ω d) (640 * C * lineSum ^ 2 * u) x) := by
  refine (stateW_le hk hM hτ hC hb x).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [boxField]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have h1 : 640 * C * lineSum ^ 2 / τ ≤ 640 * C * lineSum ^ 2 * u := by
    rw [div_le_iff₀ hτ]
    calc 640 * C * lineSum ^ 2 = 640 * C * lineSum ^ 2 * 1 := by ring
      _ ≤ 640 * C * lineSum ^ 2 * (τ * u) := mul_le_mul_of_nonneg_left hτu (by positivity)
      _ = _ := by ring
  split_ifs
  · rw [mul_one, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  · simp

/-- The partition functions with the sum of the fields, for all numbers of particles up to `n`. -/
theorem boseTrace_states_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L T u ρ C_F Λ K_F : ℝ} (hL : 0 < L)
    (hT : 0 < T) {m k D n : ℕ} (hm : 1 ≤ m) (hk : 0 < k)
    (hn : (n : ℝ) ≤ 4 * ρ * L ^ 2) (hK : K_F ≤ (L / k) ^ 2 * u)
    {Ω : Fin D → Finset (Fin 2 → ZMod k)} {b : Fin D → ℝ} (hbs : ∑ d, Real.exp (-b d) ≤ 1)
    (hF : ∀ (m n k : ℕ) (B : Finset (Fin 2 → ZMod k)), 1 ≤ m → (n : ℝ) ≤ 4 * ρ * L ^ 2 → 0 < k →
      K_F ≤ (L / k) ^ 2 * u → B.Nonempty → fieldTrace v L T m n (fun X => Λ * u * boxCount L k B X) ≤
        Real.exp (C_F * u / T * (ρ * B.card * (L / k) ^ 2)) * fieldTrace v L T m n 0) :
    ∀ i ≤ n, boseTrace L i (fieldEnergy v L m fun x =>
        ∑ d, Real.exp (-b d) * boxField L k (Ω d) (Λ * u) x) (1 / T) ≤
      Real.exp (C_F * u / T * (ρ * (L / k) ^ 2 * ∑ d, Real.exp (-b d) * (Ω d).card)) *
        fieldTrace v L T m i 0 := by
  intro i hi
  have hi4 : (i : ℝ) ≤ 4 * ρ * L ^ 2 := le_trans (by exact_mod_cast hi) hn
  have h1 := boseTrace_fields_le hv hL hT m i k Ω (Λ * u)
    (θ := fun d => Real.exp (-b d)) (fun d => (Real.exp_pos _).le) hbs
    (E := fun d => C_F * u / T * (ρ * (Ω d).card * (L / k) ^ 2)) fun d => by
      rcases (Ω d).eq_empty_or_nonempty with h0 | h0
      · have h2 : (fun X : Fin i → Plane => Λ * u * (boxCount L k (Ω d) X : ℝ)) = 0 := by
          funext X; simp [h0, boxCount]
        rw [h2, h0]; simp
      · exact hF m i k (Ω d) hm hi4 hk hK h0
  refine h1.trans (le_of_eq ?_)
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

end BoseGas2D.Gas.RareArms
