-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.GridLaw
public import BoseGas2D.Gas.GridUpperBoxes
import BoseGas2D.Gas.SlabMean

/-!
# The scale of the boxes, the sum over the waiting particles and the normalization
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Nat

namespace BoseGas2D.Gas.GridUpper

/-- A grid of boxes with `K ≤ s² u ≤ 4K`. -/
theorem exists_boxes {K u L : ℝ} (hK : 0 < K) (hu : 0 < u) (hL : 2 / √(u / K) ≤ L) :
    ∃ k : ℕ, 0 < k ∧ K ≤ (L / k) ^ 2 * u ∧ (L / k) ^ 2 * u ≤ 4 * K := by
  set r := √(u / K) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = u / K := Real.sq_sqrt (by positivity)
  have hu' : u = r ^ 2 * K := by rw [hr2]; field_simp
  have h1 : 2 ≤ L * r := (div_le_iff₀ hr0).1 hL
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h2 := Nat.floor_le (by positivity : 0 ≤ L * r)
  have h3 := Nat.lt_floor_add_one (L * r)
  have hk : 0 < ⌊L * r⌋₊ := Nat.floor_pos.2 (by linarith)
  have hk' : (0 : ℝ) < ⌊L * r⌋₊ := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ ⌊L * r⌋₊ := by exact_mod_cast hk
  have h4 : 1 ≤ L / ⌊L * r⌋₊ * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk']
    linarith
  have h5 : L / ⌊L * r⌋₊ * r ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk']
    linarith
  have h6 : (L / ⌊L * r⌋₊) ^ 2 * u = (L / ⌊L * r⌋₊ * r) ^ 2 * K := by
    rw [mul_pow, mul_assoc, ← hu']
  refine ⟨⌊L * r⌋₊, hk, ?_, ?_⟩ <;> rw [h6]
  · exact le_mul_of_one_le_left hK.le (one_le_pow₀ h4)
  · refine mul_le_mul_of_nonneg_right ?_ hK.le
    calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      _ = 4 := by norm_num

theorem sum_exp_neg_le (N : ℕ) : ∑ i ∈ Finset.range N, Real.exp (-(i : ℝ)) ≤ 2 := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2 : ∀ i ∈ Finset.range N, Real.exp (-(i : ℝ)) ≤ (1 / 2 : ℝ) ^ i := fun i _ => by
    rw [show -(i : ℝ) = i * (-1) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 i
  exact (Finset.sum_le_sum h2).trans (sum_geometric_two_le N)

/-- The sum over the number `i` of the particles that wait. -/
theorem sum_wait_le {N : ℕ} {W Z : ℕ → ℝ} {b A Q : ℝ} (hb : A + 1 ≤ b)
    (hW : ∀ i ≤ N, W i ≤ Real.exp Q * Z i) (hZ : ∀ i ≤ N, Z i ≤ Real.exp (A * i) * Z 0)
    (h0 : 0 ≤ Z 0) :
    ∑ i ∈ Finset.range (N + 1), Real.exp (-b * i) * W i ≤ 2 * Real.exp Q * Z 0 := by
  have h1 : ∀ i ∈ Finset.range (N + 1),
      Real.exp (-b * i) * W i ≤ Real.exp (-(i : ℝ)) * (Real.exp Q * Z 0) := fun i hi => by
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    calc _ ≤ Real.exp (-b * i) * (Real.exp Q * (Real.exp (A * i) * Z 0)) := by
          gcongr
          exact (hW i hi').trans (by gcongr; exact hZ i hi')
      _ = Real.exp (-b * i + A * i) * (Real.exp Q * Z 0) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
          gcongr
          nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_exp_neg_le _) (by positivity)

/-- **Normalization.** The partition function is at most twice the one on a fine time grid. -/
theorem exists_fieldTrace_le_gridPart {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) {L T : ℝ} (hL : 0 < L)
    (hT : 0 < T) (m n : ℕ) : 0 < fieldTrace v L T m n 0 ∧ ∃ p₀ : ℕ, ∀ p ≥ p₀,
      ENNReal.ofReal (fieldTrace v L T m n 0) ≤ 2 * gridPart v L T m (2 ^ p - 1) n := by
  have hvm := hv.measurable
  have ht : 0 < 1 / T := one_div_pos.2 hT
  have hU := Slab.isPotential_energy (n := n) hvm L m
  have hU0 := Limit.energy_nonneg (ι := Fin n) v L m
  have hR : boseTrace L n (energy v L m) (1 / T) = fieldTrace v L T m n 0 := by
    unfold fieldTrace
    simp only [Pi.zero_apply, sub_zero]
  have hpos : 0 < fieldTrace v L T m n 0 := hR ▸ Slab.boseTrace_pos_of_nonneg hL hU hU0 ht
  refine ⟨hpos, ?_⟩
  have hj : Tendsto (fun p : ℕ => 2 ^ p - 1) atTop atTop :=
    tendsto_atTop_mono (fun p => Nat.le_sub_one_of_lt Nat.lt_two_pow_self) tendsto_id
  have h1 := (Slab.tendsto_gridTrace hL hU hU0 ht).comp hj
  rw [hR] at h1
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (h1.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  refine ⟨p₀, fun p hp => ?_⟩
  have h2 : fieldTrace v L T m n 0 / 2 <
      Slab.gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) (2 ^ p - 1) := hp₀ p hp
  have h3 : gridPart v L T m (2 ^ p - 1) n = ENNReal.ofReal
      (Slab.gridTrace L (1 / T) (energy v L m : (Fin n → Plane) → ℝ) (2 ^ p - 1)) := by
    have h4 := (Slab.factorial_mul_gridPart v L T m (2 ^ p - 1) n).trans
      (Slab.lintegral_legsWeight hvm hL hT m (2 ^ p - 1))
    exact (ENNReal.mul_right_inj (Slab.factorial_ne_zero' n) (ENNReal.natCast_ne_top _)).1 h4
  rw [h3, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem sum_sum_ofReal {α : Type*} [Fintype α] {g : α → α → ℝ} (hg : ∀ a b, 0 ≤ g a b) :
    ∑ a, ∑ b, ENNReal.ofReal (g a b) = ENNReal.ofReal (∑ a, ∑ b, g a b) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => hg a b]
  exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_sum_of_nonneg fun b _ => hg a b).symm

/-- **One pair of boxes.**The gain `e^{-F}` of the tilt against its price. -/
theorem pair_le {a b γ G γ₀ F A lam C₂ ℓ X Z P : ℝ} (hP : 0 ≤ P) (hZ : 0 ≤ Z) (ha : a ≤ b)
    (hG : G ≤ -γ₀ * γ) (hF : lam * ℓ - A * lam ≤ F) (hℓ : 0 ≤ ℓ) (hC₂ : 0 < C₂)
    (hlam : 0 < lam) (hlam2 : C₂ * lam ≤ 1 / 2) (hX0 : 0 ≤ X)
    (hX : X ≤ 2 * Real.exp (C₂ * (1 + lam ^ 2 * ℓ)) * Z) :
    P / Real.exp F * Real.exp a * Real.exp G * (X + Z) ≤
      3 * P * Real.exp b * Real.exp C₂ * Real.exp (A * lam) * Z *
        (Real.exp (-γ₀ * γ) * Real.exp (ℓ * -(lam / 2))) := by
  have h1 : X + Z ≤ 3 * Real.exp (C₂ * (1 + lam ^ 2 * ℓ)) * Z := by
    have h2 : 1 ≤ Real.exp (C₂ * (1 + lam ^ 2 * ℓ)) := Real.one_le_exp (by positivity)
    nlinarith
  have h3 : -F + C₂ * (1 + lam ^ 2 * ℓ) ≤ C₂ + A * lam + ℓ * -(lam / 2) := by
    have h4 : C₂ * lam * (lam * ℓ) ≤ 1 / 2 * (lam * ℓ) :=
      mul_le_mul_of_nonneg_right hlam2 (by positivity)
    nlinarith
  rw [div_eq_mul_inv, ← Real.exp_neg]
  calc _ ≤ P * Real.exp (-F) * Real.exp b * Real.exp (-γ₀ * γ) *
        (3 * Real.exp (C₂ * (1 + lam ^ 2 * ℓ)) * Z) := by gcongr
    _ = 3 * P * Real.exp b * Z * Real.exp (-γ₀ * γ) *
        Real.exp (-F + C₂ * (1 + lam ^ 2 * ℓ)) := by rw [Real.exp_add]; ring
    _ ≤ 3 * P * Real.exp b * Z * Real.exp (-γ₀ * γ) *
        Real.exp (C₂ + A * lam + ℓ * -(lam / 2)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end BoseGas2D.Gas.GridUpper
