-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import BoseGas2D.Defs.GasModel

@[expose] public section
noncomputable section

namespace BoseGas2D

open Filter Topology

/-- Helper: for `0 < ρ < exp(-exp 1)`, we have `exp 1 < ell ρ` and `1 < log(ell ρ)`. -/
lemma ell_gt_exp_one {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_small : ρ < Real.exp (-Real.exp 1)) :
    Real.exp 1 < ell ρ := by
  dsimp only [ell]
  have h1 : Real.exp (Real.exp 1) < 1 / ρ := by
    have hinv : Real.exp (Real.exp 1) = (Real.exp (-Real.exp 1))⁻¹ := by
      rw [Real.exp_neg, inv_inv]
    rw [hinv, one_div]
    exact inv_strictAnti₀ hρ_pos hρ_small
  calc
    Real.exp 1 = Real.log (Real.exp (Real.exp 1)) := (Real.log_exp _).symm
    _ < Real.log (1 / ρ) := Real.log_lt_log (Real.exp_pos _) h1

lemma log_ell_gt_one {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_small : ρ < Real.exp (-Real.exp 1)) :
    1 < Real.log (ell ρ) := by
  have h := ell_gt_exp_one hρ_pos hρ_small
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (ell ρ) := Real.log_lt_log (Real.exp_pos 1) h

lemma lowTempEndpoint_le_energyScale {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_small : ρ < Real.exp (-Real.exp 1)) :
    lowTempEndpoint ρ ≤ energyScale ρ := by
  have hell_gt : Real.exp 1 < ell ρ := ell_gt_exp_one hρ_pos hρ_small
  have hell_pos : 0 < ell ρ := lt_trans (Real.exp_pos 1) hell_gt
  have hlog_gt : 1 < Real.log (ell ρ) := log_ell_gt_one hρ_pos hρ_small
  dsimp only [lowTempEndpoint, energyScale]
  apply div_le_div_of_nonneg_left hρ_pos.le hell_pos
  nlinarith

/-- Proof of `BoseGas2D.gas_energy_bounds` (Proposition 7.1). -/
theorem gas_energy_bounds_proof (E : GasEnergyInput) :
    (∀ (W : ℝ) (j : ℕ) (R : ℝ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * E.ρ * E.V → 0 < R →
      E.F W j - E.F W (j - 1) ≤ E.C_ins * energyScale E.ρ + R + E.T * Real.log (E.C_ins * E.ρ / R)) ∧
    (E.T ≤ lowTempEndpoint E.ρ →
      (∀ (W : ℝ) (j : ℕ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * E.ρ * E.V →
        E.F W j - E.F W (j - 1) ≤ (2 * E.C_ins + 2) * energyScale E.ρ) ∧
      E.c_low * energyScale E.ρ * (E.N : ℝ) ≤ E.F 0 E.N ∧
      (∀ k : ℕ, E.F 0 E.N + E.c_low * energyScale E.ρ * (k : ℝ) ≤ E.F 0 (E.N + k)) ∧
      E.kinEnergy ≤ 2 * (2 * E.C_ins + 2 + 4 * E.C_ent) * energyScale E.ρ * (E.N : ℝ)) := by
  refine ⟨E.hinc, ?_⟩
  intro hT_low
  have hell_gt : Real.exp 1 < ell E.ρ := ell_gt_exp_one E.hρ_pos E.hρ_small
  have hell_pos : 0 < ell E.ρ := lt_trans (Real.exp_pos 1) hell_gt
  have hell_gt_one : 1 < ell E.ρ := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hell_gt
  have hlog_ell_gt_one : 1 < Real.log (ell E.ρ) := log_ell_gt_one E.hρ_pos E.hρ_small
  have hu_pos : 0 < energyScale E.ρ := div_pos E.hρ_pos hell_pos
  have hT_le_u : E.T ≤ energyScale E.ρ :=
    le_trans hT_low (lowTempEndpoint_le_energyScale E.hρ_pos E.hρ_small)
  have hlow_inc : ∀ (W : ℝ) (j : ℕ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * E.ρ * E.V →
      E.F W j - E.F W (j - 1) ≤ (2 * E.C_ins + 2) * energyScale E.ρ := by
    intro W j hW hj1 hjle
    have hstep := E.hinc W j (energyScale E.ρ) hW hj1 hjle hu_pos
    have harg : E.C_ins * E.ρ / energyScale E.ρ = E.C_ins * ell E.ρ := by
      dsimp only [energyScale]
      field_simp [ne_of_gt E.hρ_pos, ne_of_gt hell_pos]
    rw [harg, Real.log_mul (by linarith [E.hC_ins_pos]) (ne_of_gt hell_pos)] at hstep
    have hlogC : Real.log E.C_ins ≤ E.C_ins := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < E.C_ins by linarith [E.hC_ins_pos])]
    have hTlogC : E.T * Real.log E.C_ins ≤ E.C_ins * energyScale E.ρ := by
      have h1 : E.T * Real.log E.C_ins ≤ E.T * E.C_ins :=
        mul_le_mul_of_nonneg_left hlogC E.hT_pos.le
      have h2 : E.T * E.C_ins ≤ energyScale E.ρ * E.C_ins :=
        mul_le_mul_of_nonneg_right hT_le_u (by linarith [E.hC_ins_pos])
      linarith
    have hTlogell : E.T * Real.log (ell E.ρ) ≤ energyScale E.ρ := by
      have h1 : E.T * Real.log (ell E.ρ) ≤ lowTempEndpoint E.ρ * Real.log (ell E.ρ) :=
        mul_le_mul_of_nonneg_right hT_low (by linarith)
      have h2 : lowTempEndpoint E.ρ * Real.log (ell E.ρ) = energyScale E.ρ := by
        dsimp only [lowTempEndpoint, energyScale]
        field_simp [ne_of_gt hell_pos, ne_of_gt (lt_trans zero_lt_one hlog_ell_gt_one)]
      linarith
    calc
      E.F W j - E.F W (j - 1)
          ≤ E.C_ins * energyScale E.ρ + energyScale E.ρ
            + E.T * (Real.log E.C_ins + Real.log (ell E.ρ)) := hstep
      _ = E.C_ins * energyScale E.ρ + energyScale E.ρ
            + E.T * Real.log E.C_ins + E.T * Real.log (ell E.ρ) := by ring
      _ ≤ E.C_ins * energyScale E.ρ + energyScale E.ρ
            + E.C_ins * energyScale E.ρ + energyScale E.ρ := by linarith
      _ = (2 * E.C_ins + 2) * energyScale E.ρ := by ring
  have hFN_lo : E.c_low * energyScale E.ρ * (E.N : ℝ) ≤ E.F 0 E.N := E.hFN_lower hT_low
  have hFN_add : ∀ k : ℕ, E.F 0 E.N + E.c_low * energyScale E.ρ * (k : ℝ) ≤ E.F 0 (E.N + k) := by
    intro k
    have hN_pos_r : (0 : ℝ) < (E.N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one E.hN_pos)
    have hNk_pos : (0 : ℝ) < ((E.N + k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.add_pos_left (lt_of_lt_of_le Nat.zero_lt_one E.hN_pos) k)
    have hmono := E.hF_ratio_mono E.N (E.N + k) E.hN_pos (Nat.le_add_right _ _)
    have hmul : E.F 0 E.N * ((E.N + k : ℕ) : ℝ) ≤ E.F 0 (E.N + k) * (E.N : ℝ) := by
      have h1 := (div_le_div_iff₀ hN_pos_r hNk_pos).mp hmono
      exact h1
    have hcast : ((E.N + k : ℕ) : ℝ) = (E.N : ℝ) + (k : ℝ) := Nat.cast_add E.N k
    rw [hcast] at hmul
    have h2 : E.F 0 E.N * (E.N : ℝ) + (E.c_low * energyScale E.ρ * (E.N : ℝ)) * (k : ℝ) ≤
        E.F 0 (E.N + k) * (E.N : ℝ) := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have h3 : (E.F 0 E.N + E.c_low * energyScale E.ρ * (k : ℝ)) * (E.N : ℝ) ≤
        E.F 0 (E.N + k) * (E.N : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hN_pos_r
  have hFN_hi : E.F 0 E.N ≤ (2 * E.C_ins + 2) * energyScale E.ρ * (E.N : ℝ) := by
    have hNV : (E.N : ℝ) ≤ 2 * E.ρ * E.V := (div_le_iff₀ E.hV_pos).mp E.hN_high
    have hind : ∀ j : ℕ, j ≤ E.N → E.F 0 j ≤ (2 * E.C_ins + 2) * energyScale E.ρ * (j : ℝ) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [E.hF0]
      | succ j ih =>
        intro hj
        have hj' : j ≤ E.N := Nat.le_of_succ_le hj
        have hih := ih hj'
        have hj4 : ((j + 1 : ℕ) : ℝ) ≤ 4 * E.ρ * E.V := by
          have hjN : ((j + 1 : ℕ) : ℝ) ≤ (E.N : ℝ) := Nat.cast_le.mpr hj
          nlinarith [mul_pos E.hρ_pos E.hV_pos]
        have hstep := hlow_inc 0 (j + 1) le_rfl (Nat.succ_le_succ (Nat.zero_le j)) hj4
        have hsub : j + 1 - 1 = j := Nat.add_sub_cancel j 1
        rw [hsub] at hstep
        push_cast
        linarith
    exact hind E.N le_rfl
  have hkin : E.kinEnergy ≤ 2 * (2 * E.C_ins + 2 + 4 * E.C_ent) * energyScale E.ρ * (E.N : ℝ) := by
    have hV_le : E.V ≤ 2 * (E.N : ℝ) / E.ρ := by
      have h1 : E.ρ * E.V / 2 ≤ (E.N : ℝ) := by
        have := (le_div_iff₀ E.hV_pos).mp E.hN_low
        linarith
      rw [le_div_iff₀ E.hρ_pos]
      linarith
    have hN_ge_one : (1 : ℝ) ≤ (E.N : ℝ) := Nat.one_le_cast.mpr E.hN_pos
    have hTVV : E.V * (E.V⁻¹ + E.T) = 1 + E.V * E.T := by
      rw [mul_add, mul_inv_cancel₀ (ne_of_gt E.hV_pos)]
    have hVT_le : E.V * E.T ≤ 2 * (E.N : ℝ) := by
      have hT_le_rho : E.T ≤ E.ρ := by
        have : energyScale E.ρ ≤ E.ρ := div_le_self E.hρ_pos.le hell_gt_one.le
        exact le_trans hT_le_u this
      calc
        E.V * E.T ≤ (2 * (E.N : ℝ) / E.ρ) * E.ρ :=
          mul_le_mul hV_le hT_le_rho E.hT_pos.le
            (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg E.N)) E.hρ_pos.le)
        _ = 2 * (E.N : ℝ) := by field_simp [ne_of_gt E.hρ_pos]
    have hT_term : E.T * ((E.N : ℝ) + E.V * (E.V⁻¹ + E.T)) ≤ 4 * energyScale E.ρ * (E.N : ℝ) := by
      rw [hTVV]
      have hsum_le : (E.N : ℝ) + (1 + E.V * E.T) ≤ 4 * (E.N : ℝ) := by linarith
      calc
        E.T * ((E.N : ℝ) + (1 + E.V * E.T)) ≤ E.T * (4 * (E.N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le E.hT_pos.le
        _ ≤ energyScale E.ρ * (4 * (E.N : ℝ)) :=
          mul_le_mul_of_nonneg_right hT_le_u (mul_nonneg (by norm_num) (Nat.cast_nonneg E.N))
        _ = 4 * energyScale E.ρ * (E.N : ℝ) := by ring
    have hhalf := E.hkin_from_F
    have hcent := mul_le_mul_of_nonneg_left hT_term E.hC_ent_pos.le
    linarith
  exact ⟨hlow_inc, hFN_lo, hFN_add, hkin⟩

/-- Proof of `BoseGas2D.gas_counts_bounds` (Lemma 7.2, with MVT derivations on `[0, 1/2]` and `[0, 1]`). -/
theorem gas_counts_bounds_proof (G : GasCountsInput) :
    (∀ (j : ℕ) (W : ℝ) (l : ℕ), j ≤ G.N → 0 ≤ W → W ≤ energyScale G.ρ → 1 ≤ l →
      G.meanCount j W l ≤ G.C_mean * G.ρ * ((l : ℝ) * G.s ^ 2)) ∧
    (∀ l : ℕ, 1 ≤ l →
      Real.exp (G.logExpMom l (1 / 2)) ≤ Real.exp (G.C_mean * G.ρ * ((l : ℝ) * G.s ^ 2))) ∧
    (∃ b_minus : ℝ, 0 < b_minus ∧ ∃ b_plus : ℝ, 0 < b_plus ∧ ∃ c_tail : ℝ, 0 < c_tail ∧
      ∀ l : ℕ, 1 ≤ l →
        G.lowerTail b_minus l ≤ Real.exp (-c_tail * G.m * (l : ℝ)) ∧
        G.upperTail b_plus l ≤ Real.exp (-c_tail * G.m * (l : ℝ))) ∧
    (∀ ε₀ : ℝ, 0 < ε₀ → ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∃ c_iso : ℝ, 0 < c_iso ∧ ∃ C_iso : ℝ, 0 < C_iso ∧
      ∀ ζ, 0 < ζ → ζ ≤ ζ₀ → ∀ l : ℕ, 1 ≤ l →
        G.nonIsoTail ε₀ ζ l ≤ C_iso * Real.exp (-c_iso * ζ * G.m * (l : ℝ) / Real.sqrt (ell G.ρ))) := by
  have hlogExp_bound : ∀ l : ℕ, 1 ≤ l → G.logExpMom l (1 / 2) ≤ G.C_mean * G.ρ * ((l : ℝ) * G.s ^ 2) := by
    intro l hl
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (G.logExpMom l) (show (0 : ℝ) < 1 / 2 by norm_num)
      (G.hlogExpMom_cont l hl) (G.hlogExpMom_diff l hl)
    have hderiv := G.hlogExpMom_deriv l hl c hc_mem
    rw [G.hlogExpMom_zero l hl, sub_zero, sub_zero] at hc_eq
    rw [hc_eq] at hderiv
    linarith
  have hexp_bound : ∀ l : ℕ, 1 ≤ l →
      Real.exp (G.logExpMom l (1 / 2)) ≤ Real.exp (G.C_mean * G.ρ * ((l : ℝ) * G.s ^ 2)) :=
    fun l hl => Real.exp_le_exp.mpr (hlogExp_bound l hl)
  have hshort_bound : ∀ l : ℕ, 1 ≤ l →
      (G.c_s / (G.C_s + 1)) * G.m * (l : ℝ) ≤ G.shortLog l 1 := by
    intro l hl
    have hell_gt : Real.exp 1 < ell G.ρ := ell_gt_exp_one G.hρ_pos G.hρ_small
    have hell_pos : 0 < ell G.ρ := lt_trans (Real.exp_pos 1) hell_gt
    have hu_pos : 0 < energyScale G.ρ := div_pos G.hρ_pos hell_pos
    have hT_le_u : G.T ≤ energyScale G.ρ :=
      le_trans G.hT_low (lowTempEndpoint_le_energyScale G.hρ_pos G.hρ_small)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (G.shortLog l) zero_lt_one
      (G.hshort_cont l hl) (G.hshort_diff l hl)
    have hineq := G.hshort_diff_ineq l hl c hc_mem
    rw [G.hshort_zero l hl, sub_zero, sub_zero, div_one] at hc_eq
    rw [hc_eq] at hineq
    have hc_le_1 : G.shortLog l c ≤ G.shortLog l 1 :=
      G.hshort_mono l hl (Set.Ioo_subset_Icc_self hc_mem) (by simp) hc_mem.2.le
    have hf1_nonneg : 0 ≤ G.shortLog l 1 := by
      have := G.hshort_mono l hl (by simp) (by simp) (show (0 : ℝ) ≤ 1 by norm_num)
      rwa [G.hshort_zero l hl] at this
    have hT_bound : G.T * G.shortLog l c ≤ energyScale G.ρ * G.shortLog l 1 := by
      calc
        G.T * G.shortLog l c ≤ G.T * G.shortLog l 1 :=
          mul_le_mul_of_nonneg_left hc_le_1 G.hT_pos.le
        _ ≤ energyScale G.ρ * G.shortLog l 1 :=
          mul_le_mul_of_nonneg_right hT_le_u hf1_nonneg
    have hcomb : G.c_s * energyScale G.ρ * G.ρ * ((l : ℝ) * G.s ^ 2) ≤
        energyScale G.ρ * ((G.C_s + 1) * G.shortLog l 1) := by linarith
    have hcancel : G.c_s * (G.ρ * ((l : ℝ) * G.s ^ 2)) ≤ (G.C_s + 1) * G.shortLog l 1 := by
      have : energyScale G.ρ * (G.c_s * (G.ρ * ((l : ℝ) * G.s ^ 2))) ≤
          energyScale G.ρ * ((G.C_s + 1) * G.shortLog l 1) := by linarith
      exact le_of_mul_le_mul_left this hu_pos
    have hm_rew : G.ρ * ((l : ℝ) * G.s ^ 2) = G.m * (l : ℝ) := by rw [G.hm_eq]; ring
    rw [hm_rew] at hcancel
    have hCs1 : 0 < G.C_s + 1 := by linarith [G.hCs_pos]
    calc
      (G.c_s / (G.C_s + 1)) * G.m * (l : ℝ) = (G.c_s * (G.m * (l : ℝ))) / (G.C_s + 1) := by ring
      _ ≤ G.shortLog l 1 := (div_le_iff₀' hCs1).mpr hcancel
  refine ⟨G.hmean_from_cost, hexp_bound, ?_, G.hnonIso_tilt⟩
  let c_sh : ℝ := G.c_s / (G.C_s + 1)
  have hc_sh_pos : 0 < c_sh := div_pos G.hcs_pos (by linarith [G.hCs_pos])
  let b_minus : ℝ := c_sh / 4
  let b_plus : ℝ := G.C_mean + c_sh / 2
  let c_tail : ℝ := c_sh / 2
  have hb_minus_pos : 0 < b_minus := div_pos hc_sh_pos (by norm_num)
  have hb_plus_pos : 0 < b_plus := add_pos G.hC_mean_pos (div_pos hc_sh_pos (by norm_num))
  have hc_tail_pos : 0 < c_tail := div_pos hc_sh_pos (by norm_num)
  refine ⟨b_minus, hb_minus_pos, b_plus, hb_plus_pos, c_tail, hc_tail_pos, ?_⟩
  intro l hl
  constructor
  · have hlow := G.hlower_markov b_minus l hb_minus_pos hl
    have hsh := hshort_bound l hl
    refine le_trans hlow (Real.exp_le_exp.mpr ?_)
    dsimp only [b_minus, c_tail, c_sh] at hsh ⊢
    linarith
  · have hup := G.hupper_markov b_plus l hb_plus_pos hl
    have hlog := hlogExp_bound l hl
    have hm_rew : G.ρ * ((l : ℝ) * G.s ^ 2) = G.m * (l : ℝ) := by rw [G.hm_eq]; ring
    have hlog' : G.logExpMom l (1 / 2) ≤ G.C_mean * G.m * (l : ℝ) := by
      have : G.C_mean * G.ρ * ((l : ℝ) * G.s ^ 2) = G.C_mean * (G.ρ * ((l : ℝ) * G.s ^ 2)) := by ring
      rw [this, hm_rew] at hlog
      linarith
    refine le_trans hup (Real.exp_le_exp.mpr ?_)
    dsimp only [b_plus, c_tail]
    linarith

/-- Proof of `BoseGas2D.gas_visits_bound` (Lemma 7.3). -/
theorem gas_visits_bound_proof (V : GasVisitsInput) :
    ∀ l : ℕ, 1 ≤ l → V.failProb l ≤ V.q ^ l := by
  intro l hl
  have hsplit := V.hfail_split l hl
  have hlong := V.hlong_bound l hl
  have hirreg := V.hirreg_bound l hl
  have ht1 : Real.exp (-(V.a₀ / 4) * V.m * (l : ℝ)) * V.mgfLong l ≤ (V.q / 4) ^ l := by
    calc
      Real.exp (-(V.a₀ / 4) * V.m * (l : ℝ)) * V.mgfLong l
          ≤ Real.exp (-(V.a₀ / 4) * V.m * (l : ℝ)) * Real.exp ((V.a₀ / 8) * V.m * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hlong (Real.exp_pos _).le
      _ = Real.exp ((-(V.a₀ / 8) * V.m) * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.exp (-(V.a₀ / 8) * V.m)) ^ l := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (V.q / 4) ^ l := pow_le_pow_left₀ (Real.exp_pos _).le V.hm_large l
  have ht2 : Real.exp (-V.lam * ((l : ℝ) / 4)) * V.mgfIrreg l ≤ (V.q / 4) ^ l := by
    calc
      Real.exp (-V.lam * ((l : ℝ) / 4)) * V.mgfIrreg l
          ≤ Real.exp (-V.lam * ((l : ℝ) / 4)) * Real.exp (V.η_irr * (l : ℝ)) :=
            mul_le_mul_of_nonneg_left hirreg (Real.exp_pos _).le
      _ = Real.exp ((V.η_irr - V.lam / 4) * (l : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.exp (V.η_irr - V.lam / 4)) ^ l := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (V.q / 4) ^ l := pow_le_pow_left₀ (Real.exp_pos _).le V.hlam_large l
  have hpow4 : (4 : ℝ) * (V.q / 4) ^ l ≤ V.q ^ l := by
    rw [div_pow]
    have h4l : (4 : ℝ) ≤ (4 : ℝ) ^ l := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hl
      simpa using this
    calc
      4 * (V.q ^ l / 4 ^ l) = V.q ^ l * (4 / 4 ^ l) := by ring
      _ ≤ V.q ^ l * 1 := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg V.hq_pos.le l)
          exact (div_le_one (by positivity)).mpr h4l
      _ = V.q ^ l := mul_one _
  linarith

/-- Proof of `BoseGas2D.gas_reserve_pairs` (Lemma 7.4). -/
theorem gas_reserve_pairs_proof (R : GasReserveInput) :
    (∀ l : ℕ, 1 ≤ l → R.badSetProb l ≤ R.q ^ l) ∧
    (R.b_minus / 4) * R.m ≤ R.goodPairCount ∧
    (∀ L₁ L₂ : Finset ℕ, L₁ ⊆ L₂ → R.kernelRatio L₂ ≤ R.kernelRatio L₁) := by
  refine ⟨R.hbad_union, ?_, R.hkernel_antitone⟩
  have hfrac : 1 / 2 ≤ 1 - 2 * R.avgLoss / R.ν := by
    have h1 : 2 * R.avgLoss / R.ν ≤ 1 / 2 := by
      rw [div_le_iff₀ R.hν_pos]
      linarith [R.havgLoss_small]
    linarith
  have hcand_nonneg : 0 ≤ R.candCount :=
    le_trans (by positivity [R.hb_minus_pos, R.hm_pos]) R.hcand_lower
  calc
    (R.b_minus / 4) * R.m = (1 / 2) * (R.b_minus * R.m / 2) := by ring
    _ ≤ (1 / 2) * R.candCount := mul_le_mul_of_nonneg_left R.hcand_lower (by norm_num)
    _ ≤ (1 - 2 * R.avgLoss / R.ν) * R.candCount :=
        mul_le_mul_of_nonneg_right hfrac hcand_nonneg
    _ ≤ R.goodPairCount := R.hgood_markov

/-- Proof of `BoseGas2D.gas_readout` (Proposition 8.1). -/
theorem gas_readout_proof {n : ℕ} [NeZero n] (R : GasReadoutInput n) :
    (∀ k : ℕ, 1 ≤ k → R.missingEdgeProb k ≤ R.p ^ k) ∧
    R.condVarH ≤ R.varW1 ∧
    (∀ z : ℝ × ℝ, (1 / (32 * R.J_star)) * R.ρ * R.affinityAB (0, 0) (R.roundCell z) ≤ R.gamma z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hunion := R.hmissing_union k hk
    have hsum : ∑ i : Fin 4, R.causeProb i k ≤ ∑ _i : Fin 4, (R.p / 4) ^ k :=
      Finset.sum_le_sum (fun i _ => R.hcause_small i k hk)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have h4k : (4 : ℝ) * (R.p / 4) ^ k ≤ R.p ^ k := by
      rw [div_pow]
      have h4le : (4 : ℝ) ≤ (4 : ℝ) ^ k := by
        have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 4 by norm_num) hk
        simpa using this
      calc
        (4 : ℝ) * (R.p ^ k / 4 ^ k) = R.p ^ k * (4 / 4 ^ k) := by ring
        _ ≤ R.p ^ k * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr h4le) (pow_nonneg R.hp_pos.le k)
        _ = R.p ^ k := mul_one _
    have hsum' : ∑ i : Fin 4, R.causeProb i k ≤ (4 : ℝ) * (R.p / 4) ^ k := by
      simpa using hsum
    exact le_trans hunion (le_trans hsum' h4k)
  · rw [R.hvar_step3]
    exact le_trans R.hvar_step2 R.hvar_step1
  · intro z
    have hret : (1 / 4 : ℝ) ≤ R.retentionFactor := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - R.p := by linarith [R.hp_lt]
      have h2 : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-(R.M : ℤ)) := by
        have h2M : (2 : ℝ) ^ (-(R.M : ℤ)) ≤ 1 / 2 := by
          rw [zpow_neg, zpow_natCast]
          have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ R.M := by
            have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) R.hM_pos
            simpa using this
          rw [one_div]
          exact inv_anti₀ (by norm_num) hpow
        linarith
      exact le_trans (by nlinarith) R.hretention_lower
    have hs2_pos : 0 < R.s ^ 2 := sq_pos_of_pos R.hs_pos
    have hprod : (R.ρ / R.J_star) * (R.s ^ 2 / 8) * (1 / 4) ≤
        (1 / (R.α * R.A₀)) * R.overlapArea z * R.retentionFactor := by
      have h1 : (R.ρ / R.J_star) * (R.s ^ 2 / 8) ≤ (1 / (R.α * R.A₀)) * R.overlapArea z :=
        mul_le_mul R.halpha_A0 (R.hoverlap_lower z) (by positivity) (by positivity [R.hα_pos, R.hA₀_pos])
      exact mul_le_mul h1 hret (by norm_num) (le_trans (by positivity [R.hρ_pos, R.hJ_star_pos]) h1)
    have hmul : (R.ρ / R.J_star) * (R.s ^ 2 / 8) * (1 / 4) * R.affinityAB (0, 0) (R.roundCell z) ≤
        R.s ^ 2 * R.gamma z :=
      le_trans (mul_le_mul_of_nonneg_right hprod (R.haffinity_nonneg _ _)) (R.hhellinger_int z)
    have hrew : (R.ρ / R.J_star) * (R.s ^ 2 / 8) * (1 / 4) * R.affinityAB (0, 0) (R.roundCell z) =
        R.s ^ 2 * ((1 / (32 * R.J_star)) * R.ρ * R.affinityAB (0, 0) (R.roundCell z)) := by
      ring
    rw [hrew] at hmul
    exact le_of_mul_le_mul_left hmul hs2_pos

/-- Proof of `BoseGas2D.gas_cutoff_removal` (Lemma 8.2). -/
theorem gas_cutoff_removal_proof (C : GasCutoffInput) :
    0 < C.Z_lim ∧
    (∀ a b : ℝ, (∀ m : ℕ, a ≤ C.fs_trunc m ∧ C.fs_trunc m ≤ b) →
      a ≤ C.fs_lim ∧ C.fs_lim ≤ b) ∧
    (∀ (z : ℝ × ℝ) (a b : ℝ), (∀ m : ℕ, a ≤ C.gamma_trunc m z ∧ C.gamma_trunc m z ≤ b) →
      a ≤ C.gamma_lim z ∧ C.gamma_lim z ≤ b) := by
  refine ⟨?_, ?_, ?_⟩
  · have hge : C.z_floor ≤ C.Z_lim :=
      ge_of_tendsto C.hZ_tendsto (Filter.Eventually.of_forall C.hZ_lower)
    exact lt_of_lt_of_le C.hz_floor_pos hge
  · intro a b hab
    exact ⟨ge_of_tendsto C.hfs_tendsto (Filter.Eventually.of_forall fun m => (hab m).1),
           le_of_tendsto C.hfs_tendsto (Filter.Eventually.of_forall fun m => (hab m).2)⟩
  · intro z a b hab
    exact ⟨ge_of_tendsto (C.hgamma_tendsto z) (Filter.Eventually.of_forall fun m => (hab m).1),
           le_of_tendsto (C.hgamma_tendsto z) (Filter.Eventually.of_forall fun m => (hab m).2)⟩

end BoseGas2D
