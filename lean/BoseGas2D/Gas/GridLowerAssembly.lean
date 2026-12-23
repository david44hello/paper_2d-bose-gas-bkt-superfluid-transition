-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.SurviveDefs
public import BoseGas2D.Gas.FlagMix
import BoseGas2D.Gas.GridLowerGeometry
import BoseGas2D.Gas.GridLowerMeasurable
import BoseGas2D.Gas.GridLowerWeights

/-!
# Lower bounds at fixed scales

The bounds for the weights of the flags, the extraction at given anchors and the rarity of the flags
give the lower bounds for the winding and for the one-particle density matrix on one time grid.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal Nat

namespace BoseGas2D.Gas.GridLower

open Planar (Vertex supDist condVariance currentAffinity)

/-- The lower bounds for all weights with rare flags, on the grid of `k × k` cells. -/
def MixBounds (k : ℕ) [NeZero k] (M : ℕ) (p q c : ℝ) : Prop :=
  ∀ w : Finset (Vertex k) → ℝ≥0∞, ∑ F, w F ≠ ⊤ →
    (∀ V : Finset (Vertex k), ∑ F with V ⊆ F, w F ≤ ENNReal.ofReal (q ^ V.card) * ∑ F, w F) →
      (ENNReal.ofReal c * ∑ F, w F ≤ ∑ F, w F * ENNReal.ofReal (worstMean p F (condVariance M))) ∧
      (∀ a b : Vertex k, ENNReal.ofReal (c * (1 + (supDist a b : ℝ)) ^ (-(1 / 2) : ℝ)) * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F fun m => currentAffinity M m a b)) ∧
      ∀ b : Vertex k, ENNReal.ofReal c * ∑ F, w F ≤
        ∑ F, w F * ENNReal.ofReal (worstMean p F (eastPresent b))

/-- The weights of the sets of flagged vertices at given anchors. -/
structure IsExtraction (v : ℝ → ℝ≥0∞) (k : ℕ) [NeZero k] (s h r₀ ν α q₁ p : ℝ) (m j' n M K₁ M₁ : ℕ)
    (w : Finset (Vertex k) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞) : Prop where
  measurable : ∀ F, Measurable (Function.uncurry (w F))
  total : ∀ A b, ∑ F, w F A b = ∫⁻ y, cutDensity v (k * s) h m j' A b y
  variance : ∀ A b (g : (Fin (n + 1) → Plane) → ℝ), Measurable g →
    (∀ y (σ : Equiv.Perm (Fin (n + 1))) (u : Fin (n + 1) → Fin 2 → ℤ),
      g (fun i => y (σ i) + period (k * s) (u i)) = g y) →
        ∑ F, w F A b * ENNReal.ofReal (worstMean p F (condVariance M)) ≤
          ∫⁻ y, cutDensity v (k * s) h m j' A b y *
            ENNReal.ofReal ((∑ i, (y i 0 - A i 0) / (k * s) - g y) ^ 2)
  overlap : ∀ A b (x x' : Vertex k) (z : Plane), ENNReal.ofReal (s ^ 2 / 4) ≤
      volume {a | a ∈ cell (k * s) ∧ boxOf (k * s) k a = vertexBox x ∧
        boxOf (k * s) k (a + z) = vertexBox x'} →
    ENNReal.ofReal (1 / 32) * (n ! * ∑ F, w F A b * ENNReal.ofReal
        (worstMean p F (if x = x' then eastPresent x else fun m => currentAffinity M m x x'))) ≤
      ∫⁻ a in {a | a ∈ cell (k * s) ∧ boxOf (k * s) k a = vertexBox x ∧
          boxOf (k * s) k (a + z) = vertexBox x'},
        ∫⁻ Y in {Y : Fin n → Plane | ∀ i, Y i ∈ cell (k * s)},
          (unlabelled (k * s) (cutDensity v (k * s) h m j' A b)
              (Fin.cons a Y : Fin (n + 1) → Plane) *
            unlabelled (k * s) (cutDensity v (k * s) h m j' A b)
              (Fin.cons (a + z) Y : Fin (n + 1) → Plane)) ^ (1 / 2 : ℝ)
  flags : ∀ A b (V : Finset (Vertex k)), ∑ F with V ⊆ F, w F A b ≤
    armsMean v (k * s) h m j' A b fun P Q => flagBound v k s h r₀ ν α q₁ m K₁ M₁ V P Q b

/-- Cancellation of the factorials and of the area. -/
theorem cancel_bound {e σ : ℝ} (hσ : 0 < σ) {a b : ℝ≥0∞} (ha0 : a ≠ 0) (ha : a ≠ ⊤)
    (hb0 : b ≠ 0) (hb : b ≠ ⊤) {W G O : ℝ≥0∞} (h1 : ENNReal.ofReal e * (b * G) ≤ W)
    (h2 : ENNReal.ofReal (1 / 32) * (a * W) ≤ ENNReal.ofReal σ * (2 * (a * b * O))) :
    ENNReal.ofReal (e / (64 * σ)) * G ≤ O := by
  have h3 : ENNReal.ofReal (1 / 32) * (a * (ENNReal.ofReal e * (b * G))) ≤
      ENNReal.ofReal σ * (2 * (a * b * O)) := le_trans (by gcongr) h2
  have h4 : ENNReal.ofReal (1 / 32) * ENNReal.ofReal e =
      ENNReal.ofReal σ * 2 * ENNReal.ofReal (e / (64 * σ)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hσ.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  have hc0 : ENNReal.ofReal σ * 2 * (a * b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 hσ).ne' (by norm_num)) (mul_ne_zero ha0 hb0)
  have hc : ENNReal.ofReal σ * 2 * (a * b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))
      (ENNReal.mul_ne_top ha hb)
  refine (ENNReal.mul_le_mul_iff_right hc0 hc).1 ?_
  calc ENNReal.ofReal σ * 2 * (a * b) * (ENNReal.ofReal (e / (64 * σ)) * G)
      = ENNReal.ofReal σ * 2 * ENNReal.ofReal (e / (64 * σ)) * (a * b * G) := by ring
    _ = ENNReal.ofReal (1 / 32) * (a * (ENNReal.ofReal e * (b * G))) := by rw [← h4]; ring
    _ ≤ _ := h3
    _ = _ := by ring

variable {v : ℝ → ℝ≥0∞} {k : ℕ} [NeZero k] {s T r₀ ν α q₁ p q c : ℝ} {m n j j' M K₁ M₁ : ℕ}

/-- **Lower bounds at fixed scales.** -/
theorem lower_bounds (hv : IsRepulsive v) (hs : 1 ≤ s) (hT : 0 < T) (hj : 2 * (j' + 1) ≤ j)
    (hfine : 1 / T / (j + 1) * ((n : ℝ) + 1) ^ 2 * m ≤ 1 / 2) (hc : 0 < c)
    (hmix : MixBounds k M p q c)
    {w : Finset (Vertex k) → (Fin (n + 1) → Plane) → (Fin (n + 1) → Plane) → ℝ≥0∞}
    (hw : IsExtraction v k s (1 / T / (j + 1)) r₀ ν α q₁ p m j' n M K₁ M₁ w)
    (hrare : ∀ V : Finset (Vertex k), gridMean v (k * s) T m (fun w : Legs (n + 1) j =>
      flagBound v k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ V (fun i => firstArm hj (w i))
        (fun i => secondArm hj (w i)) fun i => secondAnchor hj (w i)) ≤ ENNReal.ofReal (q ^ V.card)) :
    ENNReal.ofReal c * gridPart v (k * s) T m j (n + 1) ≤ gridSecond v (k * s) T m j (n + 1) ∧
      ∀ x z : Plane, ENNReal.ofReal (c / (128 * s ^ 2) * (1 + torusNorm (k * s) z) ^ (-(1 / 2) : ℝ)) *
        gridPart v (k * s) T m j (n + 1) ≤ gridOpen v (k * s) T m j n x (x + z) := by
  have hs0 : 0 < s := by linarith
  have hL : 0 < (k : ℝ) * s := mul_pos (by exact_mod_cast NeZero.pos k) hs0
  have hn0 : ((n + 1)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hn : ((n + 1)! : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hn0' : (n ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  set W : Finset (Vertex k) → ℝ≥0∞ := fun F => restMean v (k * s) T m j (j' + 1) (w F) with hW
  have htot : ∑ F, W F = ((n + 1)! : ℝ≥0∞) * gridPart v (k * s) T m j (n + 1) :=
    sum_restMean hv hL hT hj Finset.univ hw.measurable hw.total
  have hfin : ∑ F, W F ≠ ⊤ := by
    rw [htot]
    exact gridPart_ne_top hv.measurable hL hT m j (n + 1)
  have hflags : ∀ V : Finset (Vertex k),
      ∑ F with V ⊆ F, W F ≤ ENNReal.ofReal (q ^ V.card) * ∑ F, W F := by
    intro V
    rw [htot]
    exact sum_restMean_le hv hL hT hj _ hw.measurable
      (measurable_flagBound_prod hv.measurable k s (1 / T / (j + 1)) r₀ ν α q₁ m K₁ M₁ V)
      (fun A b => hw.flags A b V) (hrare V)
  obtain ⟨h1, h2, h3⟩ := hmix W hfin hflags
  constructor
  · have h4 := h1.trans (sum_restMean_le_gridSecond hv hL hT hj Finset.univ hw.measurable
      (fun F => worstMean p F (condVariance M)) hw.variance)
    rw [htot, mul_left_comm] at h4
    exact (ENNReal.mul_le_mul_iff_right hn0 hn).1 h4
  · intro x z
    rw [gridOpen_translate hv hL hT m n j x z]
    have h4 : ENNReal.ofReal (c * (1 / 2 * (1 + torusNorm (k * s) z) ^ (-(1 / 2) : ℝ))) * ∑ F, W F ≤
        ∑ F, W F * ENNReal.ofReal (worstMean p F (if (0 : Vertex k) = farVertex k s z then
          eastPresent 0 else fun m => currentAffinity M m 0 (farVertex k s z))) := by
      split_ifs with h
      · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (h3 0)
        have := rpow_torusNorm_le_one (k * s) z
        nlinarith
      · refine le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (h2 0 (farVertex k s z))
        exact mul_le_mul_of_nonneg_left (rpow_torusNorm_le hs z) hc.le
    rw [htot] at h4
    have h5 := sum_restMean_le_gridOpen hv hL hT hj hfine Finset.univ hw.measurable
      (fun F => worstMean p F (if (0 : Vertex k) = farVertex k s z then
          eastPresent 0 else fun m => currentAffinity M m 0 (farVertex k s z)))
      (twoCells k s z) z ENNReal.ofReal_ne_top
      fun A b => hw.overlap A b 0 (farVertex k s z) z (le_volume_twoCells hs0 z)
    have h6 := h5.trans (mul_le_mul_left (volume_twoCells_le hs0 z) _)
    have h7 := cancel_bound (by positivity : 0 < s ^ 2) hn0' (ENNReal.natCast_ne_top _) hn0 hn h4 h6
    refine le_trans (le_of_eq ?_) h7
    congr 2
    field_simp
    ring

end BoseGas2D.Gas.GridLower
