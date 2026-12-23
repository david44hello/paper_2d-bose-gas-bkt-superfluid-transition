-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Gas.RemovalPotential
import BoseGas2D.Gas.RemovalScale
import BoseGas2D.Gas.RemovalStep
import BoseGas2D.Gas.LocalEnergy
import BoseGas2D.Gas.IdealRegion

/-!
# The price of the particles in a set of boxes

The local energy on a grid with boxes of an area of the order `1/(H ρ)`, and its consequence for the
partition function of a small region.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace BoseGas2D.Gas.Removal

open Unfold

/-- **The local energy at the scale `H`.** The price of a particle in a crowded box is `c H u`. -/
theorem exists_scale {v : ℝ → ℝ≥0∞} (hv : IsRepulsive v) : ∃ c : ℝ, 0 < c ∧ ∀ H, 0 < H →
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ, 0 < ρ → ρ < ρ₁ → 0 < energyScale ρ → ∀ (L : ℝ) (k : ℕ) [NeZero k],
      0 < L → 1 ≤ (L / k) ^ 2 * energyScale ρ → ∃ s : ℕ, 0 < s ∧
        (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 2 ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (n : ℕ)
          (f : (Fin n → Plane) → ℝ), ContDiff ℝ 1 f → IsPeriodic L f →
            ∫ X in cells (Fin n) L, c * H * energyScale ρ * crowded L (k * s) X * f X ^ 2 ≤
              ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2) := by
  obtain ⟨c, a₀, hc, ha₀, hlocal⟩ := exists_local_energy hv
  refine ⟨c, hc, fun H hH => ?_⟩
  obtain ⟨ρ₁, hρ₁, hfine⟩ := exists_fine_grid hc ha₀ hH
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρ1 hu L k _ hL hLu => ?_⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  obtain ⟨s, hs4, hs, has, hcs⟩ := hfine ρ hρ hρ1 (L / k) (by positivity) hLu
  have hks : L / (k * s : ℕ) = L / k / s := by push_cast; rw [div_div]
  refine ⟨s, by omega, hs, fun m hm n f hf hfp => ?_⟩
  exact local_energy_mono hL (by positivity) (by rw [hks]; exact hcs) ⟨hf, hfp⟩
    (hlocal L (k * s) hL (by nlinarith [NeZero.pos k]) (by rwa [hks]) m n f hm hf hfp)

/-- **The price of the particles in a region**, with a field `W` of at most `Λ u` for every particle. The
particles pay `a` each, and what is left is an ideal gas. -/
theorem region_le {v : ℝ → ℝ≥0∞} (hv : Measurable v) {L c H Λ u T ρ b q a ν : ℝ} (hL : 0 < L)
    (hT : 0 < T) (hTu : T ≤ u) (hc : 0 < c) (hH : 0 < H) (hcH : 2 * (Λ + b + 1) ≤ c * H)
    (hqa : q + a = b * u) {k s m n : ℕ} (hs : 0 < s)
    (hs2 : (s : ℝ) ^ 2 ≤ 4 * H * ρ * (L / k) ^ 2)
    (hloc : ∀ f : (Fin n → Plane) → ℝ, ContDiff ℝ 1 f → IsPeriodic L f →
      ∫ X in cells (Fin n) L, c * H * u * crowded L (k * s) X * f X ^ 2 ≤
        ∫ X in cells (Fin n) L, (gradSq f X / 2 + energy v L m X / 2 * f X ^ 2))
    {W : (Fin n → Plane) → ℝ} (hW : IsPotential L W) (hWn : ∀ X, W X ≤ Λ * u * n)
    {D : Set Plane} {N : Finset (Fin 2 → ZMod k)}
    (hD : ∀ x ∈ D, boxOf L k x ∈ N) (hν : (N.card : ℝ) * (ρ * (L / k) ^ 2) ≤ ν) :
    boseRegion L n D (fun X => energy v L m X - W X - q * n) (1 / T) ≤
      ENNReal.ofReal (Real.exp (2 * c * H ^ 2 * (u / T * ν))) *
        (ENNReal.ofReal (Real.exp (-(1 / T * a * n))) *
          (ENNReal.ofReal (Real.exp (-n)) * boseRegion L n D 0 (1 / T / 2))) := by
  have hu : 0 < u := hT.trans_le hTu
  have htu : 1 ≤ 1 / T * u := by rw [one_div_mul_eq_div, le_div_iff₀ hT, one_mul]; exact hTu
  have h := inside_le hv (Λ := Λ) (b := b) hL (by positivity : 0 < 1 / T)
    (by positivity : 0 ≤ c * H * u) htu
    (by have := mul_le_mul_of_nonneg_right hcH hu.le; linarith) hs hloc hW hD (fun f hf => by
      obtain ⟨B, hB⟩ := hW.bounded
      have h1 : ∫ X in cells (Fin n) L, W X * f X ^ 2 ≤
          Λ * u * n * ∫ X in cells (Fin n) L, f X ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono (hf.sq.integrableOn_mul hL hW.measurable hB)
          ((hf.sq.integrableOn hL).const_mul _) fun X => ?_
        exact mul_le_mul_of_nonneg_right (hWn X) (sq_nonneg _)
      have h2 := formEnergy_zero_le hv hL m hf
      rw [formEnergy_zero] at h2
      have h3 : 0 ≤ ∫ X in cells (Fin n) L, gradSq f X := integral_nonneg fun X => gradSq_nonneg f X
      linarith) q a hqa
  refine h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl)
  calc 1 / T * (2⁻¹ * (c * H * u) * (N.card * s ^ 2))
      ≤ 1 / T * (2⁻¹ * (c * H * u) * (N.card * (4 * H * ρ * (L / k) ^ 2))) := by gcongr
    _ = 2 * c * H ^ 2 * (u / T * (N.card * (ρ * (L / k) ^ 2))) := by ring
    _ ≤ _ := by gcongr

/-- **The ideal gas** in a set of boxes. -/
theorem exists_ideal : ∃ C : ℝ, 0 < C ∧ ∀ (L T u : ℝ) (k : ℕ) [NeZero k] (D : Set Plane)
    (N : Finset (Fin 2 → ZMod k)), 0 < L → 0 < T → T ≤ u → 1 ≤ (L / k) ^ 2 * u → MeasurableSet D →
      (∀ x (u : Fin 2 → ℤ), x + period L u ∈ D ↔ x ∈ D) → (∀ x ∈ D, boxOf L k x ∈ N) → ∀ n : ℕ,
        ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-i)) * boseRegion L i D 0 (1 / T / 2) ≤
          ENNReal.ofReal (Real.exp (C * (N.card * (L / k) ^ 2 * u))) := by
  obtain ⟨C₂, hC₂, h⟩ := exists_ideal_region_bound
  refine ⟨3 * C₂, by positivity, fun L T u k _ D N hL hT hTu hLu hDm hDp hD n => ?_⟩
  refine (h L (1 / T / 2) D hL (by positivity) hDm hDp n).trans ?_
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hk0 : (0 : ℝ) < k := by linarith
  have hu : 0 < u := hT.trans_le hTu
  have h1 : (volume (D ∩ cell L)).toReal ≤ N.card * (L / k) ^ 2 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    exact (measure_mono (inter_subset_inter_left _ hD)).trans (volume_boxes_le hL N)
  have h2 : 1 / (1 / T / 2) + 1 / L ^ 2 ≤ 3 * u := by
    have h3 : 1 / L ^ 2 ≤ u := by
      rw [div_le_iff₀ (by positivity)]
      refine hLu.trans ?_
      rw [mul_comm]
      gcongr
      exact div_le_self hL.le hk
    have h4 : 1 / (1 / T / 2) = 2 * T := by field_simp
    rw [h4]
    linarith
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  calc _ ≤ C₂ * (N.card * (L / k) ^ 2) * (3 * u) := by gcongr
    _ = _ := by ring

end BoseGas2D.Gas.Removal
