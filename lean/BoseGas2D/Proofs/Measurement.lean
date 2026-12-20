-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Defs.Measurement
public import BoseGas2D.Proofs.SyncCore

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Proof of Proposition 6.1: simultaneous overlap affinity and conditional variance bounds. -/
theorem measurement_current_bounds_proof (M_mod : MeasurementModel) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (μ : MaskLaw (TorusEdge n) p), n₀ ≤ n →
        (∀ a b : TorusVert n,
          c * (1 + (torusSupDist a b : ℝ)) ^ (-ε) ≤ M_mod.affinity n M p μ a b) ∧
        (1 / (4 * Real.pi ^ 2) ≤ M_mod.condVar n M p μ) ∧
        (c ≤ M_mod.condVar n M p μ) := by
  obtain ⟨p_o, hp_o, σ_o, hσ_o, c_o, hc_o, _, _, n_o, hopen⟩ :=
    sync_open_test_proof M_mod.sync ε hε
  obtain ⟨p_w, hp_w, σ_w, hσ_w, n_w, hwind⟩ :=
    sync_winding_test_proof M_mod.sync 1 zero_lt_one
  let p : ℝ := min (1 / 4) (min p_o p_w)
  have hp_pos : 0 < p := lt_min (by norm_num) (lt_min hp_o hp_w)
  have hp_lt : p < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hp_le_o : p ≤ p_o := le_trans (min_le_right _ _) (min_le_left _ _)
  have hp_le_w : p ≤ p_w := le_trans (min_le_right _ _) (min_le_right _ _)
  let σ₀ : ℝ := min σ_o σ_w
  have hσ₀_pos : 0 < σ₀ := lt_min hσ_o hσ_w
  obtain ⟨M₀, hM₀_ge, hM₀⟩ := M_mod.hnoiseStd_vanish σ₀ hσ₀_pos
  have hσ_le_o : M_mod.noiseStd M₀ ≤ σ_o := le_trans (hM₀ M₀ le_rfl) (min_le_left _ _)
  have hσ_le_w : M_mod.noiseStd M₀ ≤ σ_w := le_trans (hM₀ M₀ le_rfl) (min_le_right _ _)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let c : ℝ := min c_o (1 / (4 * Real.pi ^ 2))
  have hc_pos : 0 < c := lt_min hc_o (by positivity)
  refine ⟨M₀, hM₀_ge, p, hp_pos, hp_lt, c, hc_pos, max n_o n_w, ?_⟩
  intro n _ μ hn
  have hno : n_o ≤ n := le_trans (le_max_left _ _) hn
  have hnw : n_w ≤ n := le_trans (le_max_right _ _) hn
  have hvar_ge : 1 / (4 * Real.pi ^ 2) ≤ M_mod.condVar n M₀ p μ := by
    obtain ⟨W, w, _, _, hw_ge, hexp⟩ :=
      hwind n p μ (M_mod.noiseStd M₀) hp_le_w (M_mod.hnoiseStd_nonneg M₀) hσ_le_w hnw
    have hvar := M_mod.hwinding_le_var n M₀ p μ W w hexp
    have habs_w : (1 / 2 : ℝ) ≤ |w| := le_trans hw_ge (le_abs_self w)
    have h1 : 1 ≤ 2 * Real.pi * Real.sqrt (M_mod.condVar n M₀ p μ) := by linarith
    have h2 : 1 / (2 * Real.pi) ≤ Real.sqrt (M_mod.condVar n M₀ p μ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hsq : (1 / (2 * Real.pi)) ^ 2 ≤ (Real.sqrt (M_mod.condVar n M₀ p μ)) ^ 2 := by gcongr
    rw [Real.sq_sqrt (M_mod.hcondVar_nonneg n M₀ p μ)] at hsq
    calc
      1 / (4 * Real.pi ^ 2) = (1 / (2 * Real.pi)) ^ 2 := by ring
      _ ≤ M_mod.condVar n M₀ p μ := hsq
  refine ⟨?_, hvar_ge, le_trans (min_le_right _ _) hvar_ge⟩
  intro a b
  obtain ⟨U, u, _, _, hu_ge, hexp⟩ :=
    hopen n p μ (M_mod.noiseStd M₀) hp_le_o (M_mod.hnoiseStd_nonneg M₀) hσ_le_o hno a b
  have haff := M_mod.hopen_le_affinity n M₀ p μ a b U u hexp
  have hc_le : c * (1 + (torusSupDist a b : ℝ)) ^ (-ε) ≤ c_o * (1 + (torusSupDist a b : ℝ)) ^ (-ε) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)
  exact le_trans hc_le (le_trans hu_ge (le_trans (le_abs_self u) haff))

end BoseGas2D
