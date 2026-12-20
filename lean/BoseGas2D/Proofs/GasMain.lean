-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import BoseGas2D.Defs.GasModel
public import BoseGas2D.Proofs.GasUnconditional
public import BoseGas2D.Proofs.GasBounds

@[expose] public section
noncomputable section

namespace BoseGas2D

open Filter Topology

/-- Elementary inequality `log u ≤ u / 2` for every `u > 0`. -/
lemma log_le_half {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / 2 := by
  have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (ne_of_gt hu) (by norm_num)] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  linarith

/-- Elementary inequality `log u ≤ u / M` for any `M > 0` and `u ≥ M * exp 1`?
More generally, `log u ≤ (1 / M) * u + log M - 1`, and for `M ≥ 1` and `u > 0`:
`log u ≤ 2 * √u`. -/
lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsq : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log u = 2 * Real.log (Real.sqrt u) := by
    conv_lhs => rw [← Real.sq_sqrt hu.le]
    rw [Real.log_pow]
    ring
  linarith

/-- Harmonic sum lower bound `log (K + 1) ≤ ∑_{k=1}^K 1/k`. -/
lemma log_succ_le_harmonic (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
  induction K with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤
        1 / ((n + 1 : ℕ) : ℝ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hcast, ← Real.log_div (by positivity) (ne_of_gt hn1_pos)]
      have hfrac : ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) = 1 + 1 / ((n : ℝ) + 1) := by
        field_simp [ne_of_gt hn1_pos]
      rw [hfrac]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / ((n : ℝ) + 1) by positivity)]
    linarith

/-- Polynomial absorption by exponential: `L^4 * exp(-r * L) ≤ (4 / r)^4` for `L ≥ 0, r > 0`. -/
lemma pow4_mul_exp_neg_le {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) :
    L ^ 4 * Real.exp (-r * L) ≤ (4 / r) ^ 4 := by
  have hy : 0 ≤ r * L / 4 := by positivity
  have h1 : r * L / 4 ≤ Real.exp (r * L / 4) := by
    linarith [Real.add_one_le_exp (r * L / 4)]
  have h4 : (r * L / 4) ^ 4 ≤ (Real.exp (r * L / 4)) ^ 4 :=
    pow_le_pow_left₀ hy h1 4
  have hexp4 : (Real.exp (r * L / 4)) ^ 4 = Real.exp (r * L) := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [hexp4] at h4
  have hmul : (r * L / 4) ^ 4 * Real.exp (-r * L) ≤ 1 := by
    calc
      (r * L / 4) ^ 4 * Real.exp (-r * L) ≤ Real.exp (r * L) * Real.exp (-r * L) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hfactor : L ^ 4 * Real.exp (-r * L) = (4 / r) ^ 4 * ((r * L / 4) ^ 4 * Real.exp (-r * L)) := by
    field_simp [ne_of_gt hr]
  rw [hfactor]
  calc
    (4 / r) ^ 4 * ((r * L / 4) ^ 4 * Real.exp (-r * L))
        ≤ (4 / r) ^ 4 * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = (4 / r) ^ 4 := mul_one _

/-- Proof of `BoseGas2D.gas_high_temp_ratio` (Proposition 9.1). -/
theorem gas_high_temp_ratio_proof (H : GasHotRenewalInput) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → highTempEndpoint C_star ρ ≤ T →
        ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ V₀ : ℝ, 0 < V₀ ∧ ∃ C_rt : ℝ, 0 < C_rt ∧ ∃ c_rt : ℝ, 0 < c_rt ∧
          ∀ (N : ℕ) (V : ℝ), V₀ ≤ V → |(N : ℝ) / V - ρ| ≤ δ_dens →
            ∀ k : ℕ, 1 ≤ k → k ≤ N →
              H.Z ρ T N V (N - k) / H.Z ρ T N V N ≤ C_rt * Real.exp (-c_rt * (k : ℝ)) := by
  let C_star : ℝ := 2 * H.C_loss + 3
  have hCstar_pos : 0 < C_star := by linarith [H.hC_loss_pos]
  let T_req : ℝ := max (Real.exp (2 * (C_star + 2)))
    (max (Real.exp 2) ((4 * (H.C_loss + 1)) ^ 2))
  have hT_req_ge1 : Real.exp (2 * (C_star + 2)) ≤ T_req := le_max_left _ _
  have hT_req_ge2 : Real.exp 2 ≤ T_req := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_req_ge3 : (4 * (H.C_loss + 1)) ^ 2 ≤ T_req := le_trans (le_max_right _ _) (le_max_right _ _)
  let ρ₀ : ℝ := min (H.ρ_dil / 2) (Real.exp (-T_req))
  have hρ₀_pos : 0 < ρ₀ := lt_min (by linarith [H.hρ_dil_pos]) (Real.exp_pos _)
  have hρ₀_lt_dil : ρ₀ < H.ρ_dil := lt_of_le_of_lt (min_le_left _ _) (by linarith [H.hρ_dil_pos])
  have hρ₀_small : ρ₀ < Real.exp (-Real.exp 1) := lt_trans hρ₀_lt_dil H.hρ_dil_small
  have hell_gt_Treq : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → T_req < ell ρ := by
    intro ρ hρ_pos hρ_lt
    have hρ_exp : ρ < Real.exp (-T_req) := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hinv : Real.exp T_req < 1 / ρ := by
      have heq : Real.exp T_req = (Real.exp (-T_req))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [heq, one_div]
      exact inv_strictAnti₀ hρ_pos hρ_exp
    dsimp only [ell]
    calc
      T_req = Real.log (Real.exp T_req) := (Real.log_exp _).symm
      _ < Real.log (1 / ρ) := Real.log_lt_log (Real.exp_pos _) hinv
  have hvalid : ValidDiluteRange C_star ρ₀ := by
    refine ⟨hρ₀_pos, hρ₀_small, ?_⟩
    intro ρ hρ_pos hρ_lt
    have hell_gt : T_req < ell ρ := hell_gt_Treq ρ hρ_pos hρ_lt
    have hlog_ge : 2 * (C_star + 2) < Real.log (ell ρ) := by
      calc
        2 * (C_star + 2) = Real.log (Real.exp (2 * (C_star + 2))) := (Real.log_exp _).symm
        _ < Real.log (ell ρ) := Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt hT_req_ge1 hell_gt)
    have hlog_pos : 0 < Real.log (ell ρ) := by linarith
    have hloglog : Real.log (Real.log (ell ρ)) ≤ Real.log (ell ρ) / 2 := log_le_half hlog_pos
    linarith
  refine ⟨C_star, hCstar_pos, ρ₀, hvalid, ?_⟩
  intro ρ T hρ_pos hρ_lt hT_ge
  have hρ_dil : ρ < H.ρ_dil := lt_trans hρ_lt hρ₀_lt_dil
  have hD_gt : 1 < Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star :=
    hvalid.2.2 ρ hρ_pos hρ_lt
  have hT_pos : 0 < T := by
    have hht_pos : 0 < highTempEndpoint C_star ρ := by
      dsimp only [highTempEndpoint]
      exact div_pos (by positivity [Real.pi_pos]) (by linarith)
    exact lt_of_lt_of_le hht_pos hT_ge
  by_cases hvery : H.C_0 * ρ ≤ T
  · refine ⟨ρ / 2, by linarith, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, ?_⟩
    intro N V hV hdens k hk1 hkN
    have hNV : (N : ℝ) ≤ 2 * ρ * V := by
      have h1 : (N : ℝ) / V - ρ ≤ ρ / 2 := (abs_le.mp hdens).2
      have h2 : (N : ℝ) / V ≤ 2 * ρ := by linarith
      exact (div_le_iff₀ (by linarith)).mp h2
    have hind : ∀ r : ℕ, r ≤ N → H.Z ρ T N V (N - r) ≤ Real.exp (-(r : ℝ)) * H.Z ρ T N V N := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have hih := ih (by omega)
        have hstep := H.hvery_hot ρ T N V (N - r) hρ_pos hρ_dil hvery hV hNV (by omega) (by omega)
        have hsub : N - r - 1 = N - (r + 1) := by omega
        rw [hsub] at hstep
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
        rw [hcast]
        calc
          H.Z ρ T N V (N - (r + 1)) ≤ Real.exp (-1) * H.Z ρ T N V (N - r) := hstep
          _ ≤ Real.exp (-1) * (Real.exp (-(r : ℝ)) * H.Z ρ T N V N) :=
              mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
          _ = Real.exp (-((r : ℝ) + 1)) * H.Z ρ T N V N := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hZN_pos : 0 < H.Z ρ T N V N := H.hZ_pos ρ T N V N hρ_pos hρ_dil hT_pos hV hNV le_rfl
    have hres := hind k hkN
    rw [one_mul, div_le_iff₀ hZN_pos]
    simpa using hres
  · have hT_le_C0 : T ≤ H.C_0 * ρ := le_of_not_ge hvery
    have hell_gt : T_req < ell ρ := hell_gt_Treq ρ hρ_pos hρ_lt
    have hell_pos : 0 < ell ρ := lt_trans (lt_of_lt_of_le (Real.exp_pos 2) hT_req_ge2) hell_gt
    have hlog_ell_gt_two : 2 < Real.log (ell ρ) := by
      calc
        2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ < Real.log (ell ρ) := Real.log_lt_log (Real.exp_pos 2) (lt_of_le_of_lt hT_req_ge2 hell_gt)
    have hlog_ell_pos : 0 < Real.log (ell ρ) := by linarith
    have hloglog_pos : 0 < Real.log (Real.log (ell ρ)) := Real.log_pos (by linarith)
    have hsqrt_ell : 4 * (H.C_loss + 1) < Real.sqrt (ell ρ) := by
      have hsq : (4 * (H.C_loss + 1)) ^ 2 < ell ρ := lt_of_le_of_lt hT_req_ge3 hell_gt
      have h1 : 4 * (H.C_loss + 1) = Real.sqrt ((4 * (H.C_loss + 1)) ^ 2) :=
        (Real.sqrt_sq (by linarith [H.hC_loss_pos])).symm
      rw [h1]
      exact Real.sqrt_lt_sqrt (by positivity) hsq
    have hlog_div_ell : Real.log (ell ρ) / ell ρ ≤ 1 / (2 * (H.C_loss + 1)) := by
      have h1 : Real.log (ell ρ) ≤ 2 * Real.sqrt (ell ρ) := log_le_two_sqrt hell_pos
      have h2 : ell ρ = Real.sqrt (ell ρ) * Real.sqrt (ell ρ) := (Real.mul_self_sqrt hell_pos.le).symm
      have hsq_pos : 0 < Real.sqrt (ell ρ) := Real.sqrt_pos.mpr hell_pos
      calc
        Real.log (ell ρ) / ell ρ ≤ (2 * Real.sqrt (ell ρ)) / (Real.sqrt (ell ρ) * Real.sqrt (ell ρ)) := by
          rw [← h2]; exact div_le_div_of_nonneg_right h1 hell_pos.le
        _ = 2 / Real.sqrt (ell ρ) := by field_simp [ne_of_gt hsq_pos]
        _ ≤ 2 / (4 * (H.C_loss + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith [H.hC_loss_pos]) hsqrt_ell.le
        _ = 1 / (2 * (H.C_loss + 1)) := by
          have hne : H.C_loss + 1 ≠ 0 := by linarith [H.hC_loss_pos]
          field_simp [hne]; ring
    have hCloss_ratio : H.C_loss * Real.log (ell ρ) / ell ρ ≤ 1 / 2 := by
      calc
        H.C_loss * Real.log (ell ρ) / ell ρ = H.C_loss * (Real.log (ell ρ) / ell ρ) := by ring
        _ ≤ H.C_loss * (1 / (2 * (H.C_loss + 1))) :=
          mul_le_mul_of_nonneg_left hlog_div_ell H.hC_loss_pos.le
        _ ≤ 1 / 2 := by
          have hden : 0 < 2 * (H.C_loss + 1) := by linarith [H.hC_loss_pos]
          rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]
          linarith [H.hC_loss_pos]
    let K_star : ℕ := Nat.floor (ell ρ / Real.log (ell ρ))
    have hK_ge_one : 1 ≤ K_star := by
      apply Nat.le_floor
      have hratio : 2 * (H.C_loss + 1) ≤ ell ρ / Real.log (ell ρ) := by
        rw [le_div_iff₀ hlog_ell_pos]
        have h1 : Real.log (ell ρ) * (2 * (H.C_loss + 1)) ≤ ell ρ := by
          have h2 := (div_le_iff₀ hell_pos).mp hlog_div_ell
          have hden : 0 < 2 * (H.C_loss + 1) := by linarith [H.hC_loss_pos]
          have h3 := mul_le_mul_of_nonneg_right h2 hden.le
          have h4 : 1 / (2 * (H.C_loss + 1)) * ell ρ * (2 * (H.C_loss + 1)) = ell ρ := by
            have hne : H.C_loss + 1 ≠ 0 := by linarith [H.hC_loss_pos]
            field_simp [hne]
          linarith
        linarith
      linarith [H.hC_loss_pos]
    let D' : ℝ := Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star
    have hD'_gt : 1 < D' := hD_gt
    have hbeta_rho : (1 / T) * ρ ≤ Real.log (ell ρ) := by
      have h1 : 4 * Real.pi * ρ ≤ T * D' := (div_le_iff₀ (by linarith)).mp hT_ge
      have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
      have h2 : ρ ≤ T * D' := by nlinarith
      have h3 : (1 / T) * ρ ≤ D' := by
        rw [one_div, inv_mul_le_iff₀ hT_pos]
        exact h2
      dsimp only [D'] at h3
      linarith
    let δ_ren : ℝ := 1 / (D' + 1)
    let a1_min : ℝ := 1 / (2 * (D' + 1))
    obtain ⟨C_rt, hC_rt_pos, c_rt, hc_rt_pos, hcanon⟩ :=
      canonical_renewal_decay_proof K_star hK_ge_one δ_ren a1_min (by positivity) (by positivity)
    let δ_dens : ℝ := min (ρ / 2) (ρ / D')
    let V₀ : ℝ := max 1 ((K_star : ℝ) * (1 / T))
    refine ⟨δ_dens, lt_min (by linarith) (div_pos hρ_pos (by linarith)),
      V₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), C_rt, hC_rt_pos, c_rt, hc_rt_pos, ?_⟩
    intro N V hV hdens k hk1 hkN
    have hV_ge1 : 1 ≤ V := le_trans (le_max_left _ _) hV
    have hV_pos : 0 < V := by linarith
    have hV_K : (K_star : ℝ) * (1 / T) ≤ V := le_trans (le_max_right _ _) hV
    have hdens_hi : (N : ℝ) / V ≤ ρ + δ_dens := by
      have := (abs_le.mp hdens).2; linarith
    have hNV_2rho : (N : ℝ) ≤ 2 * ρ * V := by
      have h1 : (N : ℝ) / V ≤ ρ + ρ / 2 := le_trans hdens_hi (add_le_add le_rfl (min_le_left _ _))
      exact (div_le_iff₀ hV_pos).mp (by linarith)
    have hNV_D : (N : ℝ) / V ≤ ρ * (1 + 1 / D') := by
      have h1 : (N : ℝ) / V ≤ ρ + ρ / D' := le_trans hdens_hi (add_le_add le_rfl (min_le_right _ _))
      have h2 : ρ * (1 + 1 / D') = ρ + ρ / D' := by ring
      linarith
    have hN_pos_nat : 1 ≤ N := le_trans hk1 hkN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN_pos_nat)
    let coeff : ℕ → ℝ := fun m =>
      if m = 0 then 0 else
        (V / (4 * Real.pi * (1 / T) * (N : ℝ) * (m : ℝ))) *
          max 0 (1 - H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) / ell ρ)
    have hpref_ge : 1 / (D' + 1) ≤ V / (4 * Real.pi * (1 / T) * (N : ℝ)) := by
      have hT_ge' : 4 * Real.pi * ρ ≤ T * D' := (div_le_iff₀ (by linarith)).mp hT_ge
      have hNV_mul : (N : ℝ) * D' ≤ ρ * (D' + 1) * V := by
        have h1 : (N : ℝ) ≤ ρ * (1 + 1 / D') * V := (div_le_iff₀ hV_pos).mp hNV_D
        have h2 : (1 + 1 / D') * D' = D' + 1 := by field_simp [ne_of_gt (lt_trans zero_lt_one hD'_gt)]
        have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D' by linarith)
        calc
          (N : ℝ) * D' ≤ ρ * (1 + 1 / D') * V * D' := h3
          _ = ρ * ((1 + 1 / D') * D') * V := by ring
          _ = ρ * (D' + 1) * V := by rw [h2]
      have hden_pos : 0 < 4 * Real.pi * (1 / T) * (N : ℝ) := by positivity [Real.pi_pos]
      rw [div_le_div_iff₀ (by linarith) hden_pos]
      have hstep : 4 * Real.pi * (1 / T) * (N : ℝ) * D' ≤ (D' + 1) * V * D' := by
        have hT_inv : 4 * Real.pi * (1 / T) ≤ D' / ρ := by
          rw [le_div_iff₀ hρ_pos]
          have : 4 * Real.pi * (1 / T) * ρ = (4 * Real.pi * ρ) / T := by ring
          rw [this, div_le_iff₀ hT_pos]
          linarith
        calc
          4 * Real.pi * (1 / T) * (N : ℝ) * D'
              = (4 * Real.pi * (1 / T)) * ((N : ℝ) * D') := by ring
          _ ≤ (D' / ρ) * (ρ * (D' + 1) * V) :=
              mul_le_mul hT_inv hNV_mul (by positivity) (by positivity)
          _ = (D' + 1) * V * D' := by field_simp [ne_of_gt hρ_pos]
      have hstep' : (1 * (4 * Real.pi * (1 / T) * (N : ℝ))) * D' ≤ (V * (D' + 1)) * D' := by
        linarith
      exact le_of_mul_le_mul_right hstep' (by linarith)
    have ha1_le : a1_min ≤ coeff 1 := by
      dsimp only [coeff, a1_min]
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, Real.log_one, add_zero]
      have hmax : (1 / 2 : ℝ) ≤ max 0 (1 - H.C_loss * ((1 / T) * ρ) / ell ρ) := by
        refine le_trans ?_ (le_max_right _ _)
        have hle : H.C_loss * ((1 / T) * ρ) / ell ρ ≤ H.C_loss * Real.log (ell ρ) / ell ρ := by
          apply div_le_div_of_nonneg_right _ hell_pos.le
          exact mul_le_mul_of_nonneg_left hbeta_rho H.hC_loss_pos.le
        linarith
      calc
        1 / (2 * (D' + 1)) = (1 / (D' + 1)) * (1 / 2) := by
          have hne : D' + 1 ≠ 0 := by linarith
          field_simp [hne]
        _ ≤ (V / (4 * Real.pi * (1 / T) * (N : ℝ))) *
              max 0 (1 - H.C_loss * ((1 / T) * ρ) / ell ρ) :=
            mul_le_mul hpref_ge hmax (by norm_num) (by positivity [Real.pi_pos])
    have ha_nonneg : ∀ m, 0 ≤ coeff m := by
      intro m
      dsimp only [coeff]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity [Real.pi_pos]) (le_max_left _ _)
    have hsum_ge : 1 + δ_ren ≤ ∑ m ∈ Finset.Icc 1 K_star, coeff m := by
      have hP_pos : 0 < V / (4 * Real.pi * (1 / T) * (N : ℝ)) := by positivity [Real.pi_pos]
      have hterm : ∀ m ∈ Finset.Icc 1 K_star,
          (V / (4 * Real.pi * (1 / T) * (N : ℝ))) *
            (1 / (m : ℝ) - 2 * H.C_loss * Real.log (ell ρ) / ell ρ) ≤ coeff m := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        have hm_ne : m ≠ 0 := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        dsimp only [coeff]
        simp only [hm_ne, ↓reduceIte]
        have hrew : V / (4 * Real.pi * (1 / T) * (N : ℝ) * (m : ℝ)) *
            max 0 (1 - H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) / ell ρ) =
            (V / (4 * Real.pi * (1 / T) * (N : ℝ))) *
              ((1 / (m : ℝ)) * max 0 (1 - H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) / ell ρ)) := by
          ring
        rw [hrew]
        apply mul_le_mul_of_nonneg_left _ hP_pos.le
        have hlogm : Real.log (m : ℝ) ≤ Real.log (ell ρ) := by
          apply Real.log_le_log hm_pos
          have hmK : (m : ℝ) ≤ (K_star : ℝ) := Nat.cast_le.mpr hm.2
          have hK_le : (K_star : ℝ) ≤ ell ρ / Real.log (ell ρ) :=
            Nat.floor_le (div_nonneg hell_pos.le hlog_ell_pos.le)
          have hdiv_le : ell ρ / Real.log (ell ρ) ≤ ell ρ :=
            div_le_self hell_pos.le (by linarith)
          exact le_trans hmK (le_trans hK_le hdiv_le)
        have hloss : H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) / ell ρ ≤
            (m : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) := by
          have h1 : (1 / T) * ρ + Real.log (m : ℝ) ≤ 2 * Real.log (ell ρ) := by linarith
          have h2 : H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) ≤
              H.C_loss * (m : ℝ) * (2 * Real.log (ell ρ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity [H.hC_loss_pos])
          have h3 := div_le_div_of_nonneg_right h2 hell_pos.le
          have h4 : H.C_loss * (m : ℝ) * (2 * Real.log (ell ρ)) / ell ρ =
              (m : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) := by ring
          linarith
        have hstep : 1 - (m : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) ≤
            max 0 (1 - H.C_loss * (m : ℝ) * ((1 / T) * ρ + Real.log (m : ℝ)) / ell ρ) :=
          le_trans (by linarith) (le_max_right _ _)
        have hmul := mul_le_mul_of_nonneg_left hstep (one_div_nonneg.mpr hm_pos.le)
        have hsimp : 1 / (m : ℝ) * (1 - (m : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ)) =
            1 / (m : ℝ) - 2 * H.C_loss * Real.log (ell ρ) / ell ρ := by
          field_simp [ne_of_gt hm_pos]
        linarith
      have hsum1 := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum1
      have hcard : ∑ _m ∈ Finset.Icc 1 K_star, (2 * H.C_loss * Real.log (ell ρ) / ell ρ) =
          (K_star : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) := by
        simp [Nat.card_Icc]
      have hloss_tot : (K_star : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) ≤ 2 * H.C_loss := by
        have hK_le : (K_star : ℝ) ≤ ell ρ / Real.log (ell ρ) :=
          Nat.floor_le (div_nonneg hell_pos.le hlog_ell_pos.le)
        calc
          (K_star : ℝ) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ)
              ≤ (ell ρ / Real.log (ell ρ)) * (2 * H.C_loss * Real.log (ell ρ) / ell ρ) :=
                mul_le_mul_of_nonneg_right hK_le (by positivity [H.hC_loss_pos])
          _ = 2 * H.C_loss := by field_simp [ne_of_gt hell_pos, ne_of_gt hlog_ell_pos]
      have hharm : Real.log (ell ρ) - Real.log (Real.log (ell ρ)) ≤
          ∑ m ∈ Finset.Icc 1 K_star, (1 : ℝ) / (m : ℝ) := by
        have h1 := log_succ_le_harmonic K_star
        have h2 : ell ρ / Real.log (ell ρ) < (K_star : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : Real.log (ell ρ / Real.log (ell ρ)) ≤ Real.log ((K_star : ℝ) + 1) :=
          Real.log_le_log (div_pos hell_pos hlog_ell_pos) h2.le
        rw [Real.log_div (ne_of_gt hell_pos) (ne_of_gt hlog_ell_pos)] at h3
        exact le_trans h3 h1
      have hinner : D' + 3 ≤
          ∑ m ∈ Finset.Icc 1 K_star, (1 : ℝ) / (m : ℝ) -
            ∑ _m ∈ Finset.Icc 1 K_star, (2 * H.C_loss * Real.log (ell ρ) / ell ρ) := by
        rw [hcard]
        dsimp only [D', C_star]
        linarith
      have htot : (1 / (D' + 1)) * (D' + 3) ≤ ∑ m ∈ Finset.Icc 1 K_star, coeff m := by
        calc
          (1 / (D' + 1)) * (D' + 3)
              ≤ (V / (4 * Real.pi * (1 / T) * (N : ℝ))) * (D' + 3) :=
                mul_le_mul_of_nonneg_right hpref_ge (by linarith)
          _ ≤ (V / (4 * Real.pi * (1 / T) * (N : ℝ))) *
                (∑ m ∈ Finset.Icc 1 K_star, (1 : ℝ) / (m : ℝ) -
                  ∑ _m ∈ Finset.Icc 1 K_star, (2 * H.C_loss * Real.log (ell ρ) / ell ρ)) :=
                mul_le_mul_of_nonneg_left hinner hP_pos.le
          _ ≤ ∑ m ∈ Finset.Icc 1 K_star, coeff m := hsum1
      have h1delta : 1 + δ_ren ≤ (1 / (D' + 1)) * (D' + 3) := by
        dsimp only [δ_ren]
        have hpos : 0 < D' + 1 := by linarith
        field_simp [ne_of_gt hpos]
        linarith
      exact le_trans h1delta htot
    have hZ_pos : ∀ j ≤ N, 0 < H.Z ρ T N V j :=
      fun j hj => H.hZ_pos ρ T N V j hρ_pos hρ_dil hT_pos hV_ge1 hNV_2rho hj
    have hren : ∀ j, 1 ≤ j → j ≤ N →
        ∑ m ∈ Finset.Icc 1 (min j K_star), coeff m * H.Z ρ T N V (j - m) ≤ H.Z ρ T N V j := by
      intro j hj1 hjN
      have hraw := H.hrenew ρ T N V hρ_pos hρ_dil hT_pos hT_le_C0 hbeta_rho hV_ge1 hV_K hNV_2rho j hj1 hjN
      refine le_trans ?_ hraw
      apply Finset.sum_le_sum
      intro m hm
      simp only [Finset.mem_Icc] at hm
      have hm_ne : m ≠ 0 := by omega
      dsimp only [coeff]
      simp only [hm_ne, ↓reduceIte, le_rfl]
    have hfinal := hcanon N coeff (H.Z ρ T N V) ha1_le ha_nonneg hsum_ge hZ_pos hren (N - k) k (by omega)
    have hadd : N - k + k = N := Nat.sub_add_cancel hkN
    rw [hadd] at hfinal
    exact hfinal

/-- Proof of `BoseGas2D.gas_low_temp_phase` (Theorem 1.1(a)), hypothesis-parametrized on
Proposition 6.1 (`measurement_current_bounds`) at `ε = 1/2`. -/
theorem gas_low_temp_phase_proof (G : GasMainInput)
    (hmeas_half :
      ∃ M : ℕ, 1 ≤ M ∧ ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
        ∀ (n : ℕ) [NeZero n] (μ : MaskLaw (TorusEdge n) p), n₀ ≤ n →
          (∀ a b : TorusVert n,
            c * (1 + (torusSupDist a b : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ G.meas.affinity n M p μ a b) ∧
          (1 / (4 * Real.pi ^ 2) ≤ G.meas.condVar n M p μ) ∧
          (c ≤ G.meas.condVar n M p μ)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → 0 < T → T ≤ lowTempEndpoint ρ →
        ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ ν : ℝ, 0 < ν ∧
          ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
          ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
            c * T / ρ ≤ G.fs ρ T N L ∧
            ∀ x z, c_lo * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ)) ≤ G.gamma ρ T N L x z ∧
                   G.gamma ρ T N L x z ≤ C_hi * (1 + G.torusDist L z) ^ (-ν) := by
  obtain ⟨M, hM, p, hp_pos, hp_lt, c_aff, hc_aff_pos, n₀, hmeas⟩ := hmeas_half
  obtain ⟨ρ_M, hρM_pos, hρM_le, hbr⟩ := G.hlow_bridge M p hM hp_pos hp_lt n₀
  have hρM_small : ρ_M < Real.exp (-Real.exp 1) := lt_of_le_of_lt hρM_le G.hρ_low_small
  let c : ℝ := 1 / (16 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity [Real.pi_pos]
  refine ⟨ρ_M, hρM_pos, hρM_small, c, hc_pos, ?_⟩
  intro ρ T hρ_pos hρ_lt hT_pos hT_low
  obtain ⟨s, hs_pos, c_read, hc_read_pos, L_br, hLbr_pos, hbridge⟩ :=
    hbr ρ T hρ_pos hρ_lt hT_pos hT_low
  obtain ⟨C_conj, hC_conj_pos, lam_max, hlam_pos, hlam_le, C_lip, hClip_pos, C_sec, hCsec_pos,
    C_bd, hCbd_pos, K₀, hK₀_pos, hconj⟩ :=
    G.hlow_gamma_conj ρ T hρ_pos (lt_of_lt_of_le hρ_lt hρM_le) hT_pos hT_low
  obtain ⟨C_hi, hC_hi_pos, ν, hν_pos, hpt⟩ :=
    cell_avg_to_pointwise_power_proof (C_conj * (ρ / T)) lam_max C_lip C_sec C_bd K₀
      (by positivity) hlam_pos hlam_le hClip_pos hCsec_pos hCbd_pos hK₀_pos
  let S_scale : ℝ := max 2 (1 / s)
  have hS_ge2 : 2 ≤ S_scale := le_max_left _ _
  have hS_pos : 0 < S_scale := by linarith
  let c_lo : ℝ := c_read * ρ * c_aff * S_scale ^ (-(1 / 2 : ℝ))
  have hc_lo_pos : 0 < c_lo := by positivity
  let δ_dens : ℝ := ρ / 2
  let L₀ : ℝ := max (max L_br (G.L_min ρ T)) (max 1 (Real.sqrt (2 / ρ)))
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_right _ _))
  refine ⟨c_lo, hc_lo_pos, C_hi, hC_hi_pos, ν, hν_pos, δ_dens, by dsimp only [δ_dens]; linarith,
    L₀, hL₀_pos, ?_⟩
  intro N L hL hdens
  have hL_ge_br : L_br ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_ge_min : G.L_min ρ T ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_ge1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_ge_sq : Real.sqrt (2 / ρ) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_pos : 0 < L := by linarith
  have hdens_lo : ρ / 2 ≤ (N : ℝ) / L ^ 2 := by
    have := (abs_le.mp hdens).1; dsimp only [δ_dens] at this; linarith
  have hdens_hi : (N : ℝ) / L ^ 2 ≤ 2 * ρ := by
    have := (abs_le.mp hdens).2; dsimp only [δ_dens] at this; linarith
  have hN_ge1 : 1 ≤ N := by
    have hL2 : 2 / ρ ≤ L ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL_ge_sq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by
      have h1 : (ρ / 2) * L ^ 2 ≤ (N : ℝ) := (le_div_iff₀ (sq_pos_of_pos hL_pos)).mp hdens_lo
      have h2 : (ρ / 2) * (2 / ρ) ≤ (ρ / 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      have h3 : (ρ / 2) * (2 / ρ) = 1 := by field_simp [ne_of_gt hρ_pos]
      linarith
    exact Nat.one_le_cast.mp hN_real
  obtain ⟨n, hn_inst, μ, hn_ge, hvar_le, haff_bridge⟩ := hbridge N L hL_ge_br hdens_lo hdens_hi
  obtain ⟨hmeas_aff, hmeas_var, _⟩ := hmeas n μ hn_ge
  constructor
  · rw [G.hfs_pc ρ T N L hL_pos hN_ge1]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN_ge1)
    have hL2_div_N : 1 / (2 * ρ) ≤ L ^ 2 / (N : ℝ) := by
      have h1 : (N : ℝ) ≤ 2 * ρ * L ^ 2 := (div_le_iff₀ (sq_pos_of_pos hL_pos)).mp hdens_hi
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      linarith
    have hvar : 1 / (4 * Real.pi ^ 2) ≤ G.varW1 ρ T N L := le_trans hmeas_var hvar_le
    have hpref : T / (4 * ρ) ≤ L ^ 2 * T / (2 * (N : ℝ)) := by
      calc
        T / (4 * ρ) = (1 / (2 * ρ)) * (T / 2) := by ring
        _ ≤ (L ^ 2 / (N : ℝ)) * (T / 2) := mul_le_mul_of_nonneg_right hL2_div_N (by positivity)
        _ = L ^ 2 * T / (2 * (N : ℝ)) := by ring
    calc
      c * T / ρ = (T / (4 * ρ)) * (1 / (4 * Real.pi ^ 2)) := by dsimp only [c]; ring
      _ ≤ (L ^ 2 * T / (2 * (N : ℝ))) * G.varW1 ρ T N L :=
          mul_le_mul hpref hvar (by positivity [Real.pi_pos]) (by positivity)
  · intro x z
    constructor
    · obtain ⟨b, hb_dist, hb_gamma⟩ := haff_bridge x z
      have haff_b := hmeas_aff (0, 0) b
      have h1b_le : 1 + (torusSupDist (0, 0) b : ℝ) ≤ S_scale * (1 + G.torusDist L z) := by
        have h1 : (2 : ℝ) ≤ S_scale := le_max_left _ _
        have h2 : 1 / s ≤ S_scale := le_max_right _ _
        have hd_nn : 0 ≤ G.torusDist L z := G.htorusDist_nonneg L z
        have hdiv : G.torusDist L z / s = (1 / s) * G.torusDist L z := by ring
        nlinarith
      have h1b_pos : 0 < 1 + (torusSupDist (0, 0) b : ℝ) := by positivity
      have h1d_pos : 0 < 1 + G.torusDist L z := by linarith [G.htorusDist_nonneg L z]
      have hrpow_anti : (S_scale * (1 + G.torusDist L z)) ^ (-(1 / 2 : ℝ)) ≤
          (1 + (torusSupDist (0, 0) b : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg h1b_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos h1b_pos _)
          (Real.rpow_le_rpow h1b_pos.le h1b_le (by norm_num))
      rw [Real.mul_rpow hS_pos.le h1d_pos.le] at hrpow_anti
      have hstep : c_aff * (S_scale ^ (-(1 / 2 : ℝ)) * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ))) ≤
          G.meas.affinity n M p μ (0, 0) b :=
        le_trans (mul_le_mul_of_nonneg_left hrpow_anti hc_aff_pos.le) haff_b
      calc
        c_lo * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ))
            = c_read * ρ * (c_aff * (S_scale ^ (-(1 / 2 : ℝ)) * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ)))) := by
              dsimp only [c_lo]; ring
        _ ≤ c_read * ρ * G.meas.affinity n M p μ (0, 0) b :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ G.gamma ρ T N L x z := hb_gamma
    · obtain ⟨hbd, hlam_bound⟩ := hconj N L hL_ge_min hdens_lo hdens_hi x z
      exact hpt (G.torusDist L z) (G.gamma ρ T N L x z)
        (G.htorusDist_nonneg L z) (G.hgamma_nonneg ρ T N L x z) hbd hlam_bound

/-- Proof of `BoseGas2D.gas_high_temp_phase` (Theorem 1.1(b)). -/
theorem gas_high_temp_phase_proof (G : GasMainInput) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → highTempEndpoint C_star ρ ≤ T →
        ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ c_exp : ℝ, 0 < c_exp ∧
          ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
          ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
            0 ≤ G.fs ρ T N L ∧
            G.fs ρ T N L ≤ C_hi * Real.exp (-c_exp * L) ∧
            ∀ x z, 0 ≤ G.gamma ρ T N L x z ∧
                   G.gamma ρ T N L x z ≤ C_hi * Real.exp (-c_exp * G.torusDist L z) := by
  obtain ⟨C_star, hCstar_pos, ρ₀, hvalid, hrat⟩ := gas_high_temp_ratio_proof G.hotRenewal
  refine ⟨C_star, hCstar_pos, ρ₀, hvalid, ?_⟩
  intro ρ T hρ_pos hρ_lt hT_ge
  have hD_gt : 1 < Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star :=
    hvalid.2.2 ρ hρ_pos hρ_lt
  have hT_pos : 0 < T := by
    have hht : 0 < highTempEndpoint C_star ρ := by
      dsimp only [highTempEndpoint]
      exact div_pos (by positivity [Real.pi_pos]) (by linarith)
    exact lt_of_lt_of_le hht hT_ge
  obtain ⟨δ₁, hδ₁_pos, V₀, hV₀_pos, C_rt, hCrt_pos, μ, hμ_pos, hZrat⟩ :=
    hrat ρ T hρ_pos hρ_lt hT_ge
  obtain ⟨C_g, hCg_pos, hchains⟩ := G.hhigh_chain_sums ρ T C_rt μ hρ_pos hT_pos hCrt_pos hμ_pos
  let r_full : ℝ := Real.sqrt (μ / (2 * (1 / T))) / 2
  have hr_full_pos : 0 < r_full := by positivity
  let c_exp : ℝ := r_full / 2
  have hc_exp_pos : 0 < c_exp := by positivity
  let G_geom : ℝ := 1 / (1 - Real.exp (-μ / 2))
  have hG_geom_pos : 0 < G_geom := by
    have hlt : Real.exp (-μ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    exact div_pos zero_lt_one (by linarith)
  let C_hi : ℝ := C_g * G_geom * max 1 ((4 / c_exp) ^ 4)
  have hC_hi_pos : 0 < C_hi := by
    have hmax_pos : 0 < max (1 : ℝ) ((4 / c_exp) ^ 4) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact mul_pos (mul_pos hCg_pos hG_geom_pos) hmax_pos
  let δ_dens : ℝ := min δ₁ (ρ / 2)
  let L₀ : ℝ := max 1 (Real.sqrt V₀)
  refine ⟨C_hi, hC_hi_pos, c_exp, hc_exp_pos, δ_dens, lt_min hδ₁_pos (by linarith),
    L₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N L hL hdens
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL2_geV : V₀ ≤ L ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_trans (le_max_right _ _) hL) 2
    rwa [Real.sq_sqrt hV₀_pos.le] at this
  have hdens1 : |(N : ℝ) / L ^ 2 - ρ| ≤ δ₁ := le_trans hdens (min_le_left _ _)
  have hdens_half : |(N : ℝ) / L ^ 2 - ρ| ≤ ρ / 2 := le_trans hdens (min_le_right _ _)
  have hdens_lo : ρ / 2 ≤ (N : ℝ) / L ^ 2 := by have := (abs_le.mp hdens_half).1; linarith
  have hdens_hi : (N : ℝ) / L ^ 2 ≤ 2 * ρ := by have := (abs_le.mp hdens_half).2; linarith
  have hZ := hZrat N (L ^ 2) hL2_geV hdens1
  obtain ⟨hfs_sum, hgamma_sum⟩ := hchains N L hL_ge1 hdens_lo hdens_hi hZ
  refine ⟨G.hfs_nonneg ρ T N L, ?_, ?_⟩
  · have hchainL := gaussian_chain_exponential_decay_proof μ (1 / T) (L / 2)
      hμ_pos (one_div_pos.mpr hT_pos) (by positivity) N
    have hpow := pow4_mul_exp_neg_le hL_pos.le hc_exp_pos
    have hexp_split : Real.exp (-(L / 2) * Real.sqrt (μ / (2 * (1 / T)))) =
        Real.exp (-c_exp * L) * Real.exp (-c_exp * L) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [c_exp, r_full]; ring
    have hmax_ge : (4 / c_exp) ^ 4 ≤ max 1 ((4 / c_exp) ^ 4) := le_max_right _ _
    calc
      G.fs ρ T N L ≤ C_g * L ^ 4 * (G_geom * Real.exp (-(L / 2) * Real.sqrt (μ / (2 * (1 / T))))) :=
        le_trans hfs_sum (mul_le_mul_of_nonneg_left hchainL (by positivity))
      _ = C_g * G_geom * (L ^ 4 * Real.exp (-c_exp * L)) * Real.exp (-c_exp * L) := by
          rw [hexp_split]; ring
      _ ≤ C_g * G_geom * (4 / c_exp) ^ 4 * Real.exp (-c_exp * L) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hCg_pos.le hG_geom_pos.le)
      _ ≤ C_hi * Real.exp (-c_exp * L) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          dsimp only [C_hi]
          exact mul_le_mul_of_nonneg_left hmax_ge (mul_nonneg hCg_pos.le hG_geom_pos.le)
  · intro x z
    refine ⟨G.hgamma_nonneg ρ T N L x z, ?_⟩
    have hd_nn : 0 ≤ G.torusDist L z := G.htorusDist_nonneg L z
    have hchainz := gaussian_chain_exponential_decay_proof μ (1 / T) (G.torusDist L z / 2)
      hμ_pos (one_div_pos.mpr hT_pos) (by positivity) N
    have hexp_le : Real.exp (-(G.torusDist L z / 2) * Real.sqrt (μ / (2 * (1 / T)))) ≤
        Real.exp (-c_exp * G.torusDist L z) := by
      apply Real.exp_le_exp.mpr
      have heq : -(G.torusDist L z / 2) * Real.sqrt (μ / (2 * (1 / T))) =
          -r_full * G.torusDist L z := by dsimp only [r_full]; ring
      rw [heq]
      have : c_exp ≤ r_full := by dsimp only [c_exp]; linarith
      nlinarith
    have hC_ge : C_g * G_geom ≤ C_hi := by
      dsimp only [C_hi]
      calc
        C_g * G_geom = C_g * G_geom * 1 := (mul_one _).symm
        _ ≤ C_g * G_geom * max 1 ((4 / c_exp) ^ 4) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hCg_pos.le hG_geom_pos.le)
    calc
      G.gamma ρ T N L x z
          ≤ C_g * (G_geom * Real.exp (-(G.torusDist L z / 2) * Real.sqrt (μ / (2 * (1 / T))))) :=
            le_trans (hgamma_sum x z) (mul_le_mul_of_nonneg_left hchainz hCg_pos.le)
      _ = (C_g * G_geom) * Real.exp (-(G.torusDist L z / 2) * Real.sqrt (μ / (2 * (1 / T)))) := by
            ring
      _ ≤ C_hi * Real.exp (-c_exp * G.torusDist L z) :=
            mul_le_mul hC_ge hexp_le (Real.exp_pos _).le hC_hi_pos.le

/-- Incompatibility of the low-temperature and high-temperature regimes at fixed `ρ > 0, T > 0`. -/
lemma regimes_incompatible (G : GasMainInput) {ρ T : ℝ} (hρ : 0 < ρ)
    (hlo : InLowTempRegime G ρ T) (hhi : InHighTempRegime G ρ T) : False := by
  obtain ⟨hT, c_f, hcf_pos, _, _, _, _, _, _, _, _, δ₁, hδ₁_pos, L₁, hL₁_pos, hlo_bd⟩ := hlo
  obtain ⟨_, C_hi, hChi_pos, c_exp, hcexp_pos, δ₂, hδ₂_pos, L₂, hL₂_pos, hhi_bd⟩ := hhi
  let δ_min : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ_min := lt_min hδ₁_pos hδ₂_pos
  let L_exp : ℝ := (Real.log (C_hi * ρ / (c_f * T) + 1) + 1) / c_exp
  let L : ℝ := max (max L₁ L₂) (max (Real.sqrt (1 / δ_min) + 1) (max L_exp 1))
  have hL_ge1 : 1 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hL_pos : 0 < L := by linarith
  have hL_geL1 : L₁ ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL_geL2 : L₂ ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL_ge_sq : Real.sqrt (1 / δ_min) < L := by
    have : Real.sqrt (1 / δ_min) + 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hL_ge_exp : L_exp ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let N : ℕ := Nat.floor (ρ * L ^ 2)
  have hdens : |(N : ℝ) / L ^ 2 - ρ| ≤ δ_min := by
    have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    have hfl_le : (N : ℝ) ≤ ρ * L ^ 2 := Nat.floor_le (by positivity)
    have hfl_gt : ρ * L ^ 2 - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one (ρ * L ^ 2)]
    have hinv_le : 1 / L ^ 2 ≤ δ_min := by
      have hsq : 1 / δ_min ≤ L ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hL_ge_sq.le 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ hL2_pos]
      have h1 := (div_le_iff₀ hδ_pos).mp hsq
      linarith
    rw [abs_le]
    constructor
    · have h1 : ρ - 1 / L ^ 2 < (N : ℝ) / L ^ 2 := by
        rw [lt_div_iff₀ hL2_pos]
        have : (ρ - 1 / L ^ 2) * L ^ 2 = ρ * L ^ 2 - 1 := by field_simp [ne_of_gt hL2_pos]
        linarith
      linarith
    · have h1 : (N : ℝ) / L ^ 2 ≤ ρ := (div_le_iff₀ hL2_pos).mpr hfl_le
      linarith
  have hfs_lo := (hlo_bd N L hL_geL1 (le_trans hdens (min_le_left _ _))).1
  have hfs_hi := (hhi_bd N L hL_geL2 (le_trans hdens (min_le_right _ _))).1
  have hexp_lt : C_hi * Real.exp (-c_exp * L) < c_f * T / ρ := by
    have h1 : Real.log (C_hi * ρ / (c_f * T) + 1) < c_exp * L := by
      have h2 := mul_le_mul_of_nonneg_left hL_ge_exp hcexp_pos.le
      dsimp only [L_exp] at h2
      have h3 : c_exp * ((Real.log (C_hi * ρ / (c_f * T) + 1) + 1) / c_exp) =
          Real.log (C_hi * ρ / (c_f * T) + 1) + 1 := by field_simp [ne_of_gt hcexp_pos]
      linarith
    have h2 : C_hi * ρ / (c_f * T) + 1 < Real.exp (c_exp * L) := by
      have := Real.exp_lt_exp.mpr h1
      rwa [Real.exp_log (by positivity)] at this
    have h3 : C_hi * ρ / (c_f * T) < Real.exp (c_exp * L) := by linarith
    have h4 : C_hi < (c_f * T / ρ) * Real.exp (c_exp * L) := by
      have hcfT : 0 < c_f * T := mul_pos hcf_pos hT
      have hmul := (div_lt_iff₀ hcfT).mp h3
      have h5 : C_hi * ρ < c_f * T * Real.exp (c_exp * L) := by linarith
      have h6 := (lt_div_iff₀ hρ).mpr h5
      have h7 : c_f * T * Real.exp (c_exp * L) / ρ = (c_f * T / ρ) * Real.exp (c_exp * L) := by ring
      linarith
    calc
      C_hi * Real.exp (-c_exp * L)
          < ((c_f * T / ρ) * Real.exp (c_exp * L)) * Real.exp (-c_exp * L) :=
            mul_lt_mul_of_pos_right h4 (Real.exp_pos _)
      _ = c_f * T / ρ := by
            rw [mul_assoc, ← Real.exp_add]
            have : c_exp * L + -c_exp * L = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
  linarith

/-- Proof of `BoseGas2D.gas_endpoint_bounds` (Theorem 1.1 endpoint inequalities and `limsup ≤ 1`). -/
theorem gas_endpoint_bounds_proof (G : GasMainInput)
    (hlow :
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ ∃ c : ℝ, 0 < c ∧
        ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → 0 < T → T ≤ lowTempEndpoint ρ →
          ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ ν : ℝ, 0 < ν ∧
            ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
            ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
              c * T / ρ ≤ G.fs ρ T N L ∧
              ∀ x z, c_lo * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ)) ≤ G.gamma ρ T N L x z ∧
                     G.gamma ρ T N L x z ≤ C_hi * (1 + G.torusDist L z) ^ (-ν)) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        0 < lowTempEndpoint ρ ∧
        lowTempEndpoint ρ ≤ TMinus G ρ ∧
        TMinus G ρ ≤ TPlus G ρ ∧
        TPlus G ρ ≤ highTempEndpoint C_star ρ) ∧
      Filter.limsup (fun ρ => TPlus G ρ * Real.log (ell ρ) / (4 * Real.pi * ρ))
        (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 := by
  obtain ⟨ρ_lo, hρlo_pos, hρlo_small, c_f, hcf_pos, hlo_thm⟩ := hlow
  obtain ⟨C_star, hCstar_pos, ρ_hi, hvalid_hi, hhi_thm⟩ := gas_high_temp_phase_proof G
  let ρ₀ : ℝ := min ρ_lo ρ_hi
  have hρ₀_pos : 0 < ρ₀ := lt_min hρlo_pos hvalid_hi.1
  have hvalid : ValidDiluteRange C_star ρ₀ :=
    ⟨hρ₀_pos, lt_of_le_of_lt (min_le_right _ _) hvalid_hi.2.1,
      fun ρ h1 h2 => hvalid_hi.2.2 ρ h1 (lt_of_lt_of_le h2 (min_le_right _ _))⟩
  have hmain : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      0 < lowTempEndpoint ρ ∧
      lowTempEndpoint ρ ≤ TMinus G ρ ∧
      TMinus G ρ ≤ TPlus G ρ ∧
      TPlus G ρ ≤ highTempEndpoint C_star ρ := by
    intro ρ hρ_pos hρ_lt
    have hρ_lo : ρ < ρ_lo := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_hi : ρ < ρ_hi := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hell_gt : Real.exp 1 < ell ρ := ell_gt_exp_one hρ_pos (lt_trans hρ_lo hρlo_small)
    have hell_pos : 0 < ell ρ := lt_trans (Real.exp_pos 1) hell_gt
    have hlog_ell_gt : 1 < Real.log (ell ρ) := log_ell_gt_one hρ_pos (lt_trans hρ_lo hρlo_small)
    have hlow_ep_pos : 0 < lowTempEndpoint ρ := by
      dsimp only [lowTempEndpoint]
      exact div_pos hρ_pos (mul_pos hell_pos (lt_trans zero_lt_one hlog_ell_gt))
    have hD_gt : 1 < Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star :=
      hvalid.2.2 ρ hρ_pos hρ_lt
    have hhigh_ep_pos : 0 < highTempEndpoint C_star ρ := by
      dsimp only [highTempEndpoint]
      exact div_pos (by positivity [Real.pi_pos]) (by linarith)
    let LowSet : Set ℝ := { t : ℝ | 0 < t ∧ ∀ T, 0 < T → T < t → InLowTempRegime G ρ T }
    let HighSet : Set ℝ := { t : ℝ | 0 < t ∧ ∀ T, t < T → InHighTempRegime G ρ T }
    have hlow_mem : lowTempEndpoint ρ ∈ LowSet := by
      refine ⟨hlow_ep_pos, ?_⟩
      intro T hT_pos hT_lt
      obtain ⟨c_lo, hc_lo_pos, C_hi, hC_hi_pos, ν, hν_pos, δ_dens, hδ_pos, L₀, hL₀_pos, hbd⟩ :=
        hlo_thm ρ T hρ_pos hρ_lo hT_pos hT_lt.le
      exact ⟨hT_pos, c_f, hcf_pos, c_lo, hc_lo_pos, 1 / 2, by norm_num, C_hi, hC_hi_pos,
        ν, hν_pos, δ_dens, hδ_pos, L₀, hL₀_pos, hbd⟩
    have hhigh_mem : highTempEndpoint C_star ρ ∈ HighSet := by
      refine ⟨hhigh_ep_pos, ?_⟩
      intro T hT_gt
      obtain ⟨C_hi, hC_hi_pos, c_exp, hcexp_pos, δ_dens, hδ_pos, L₀, hL₀_pos, hbd⟩ :=
        hhi_thm ρ T hρ_pos hρ_hi hT_gt.le
      refine ⟨lt_trans hhigh_ep_pos hT_gt, C_hi, hC_hi_pos, c_exp, hcexp_pos, δ_dens, hδ_pos,
        L₀, hL₀_pos, ?_⟩
      intro N L hL hdens
      have hb := hbd N L hL hdens
      exact ⟨hb.2.1, fun x z => (hb.2.2 x z).2⟩
    have hsep : ∀ t₁ ∈ LowSet, ∀ t₂ ∈ HighSet, t₁ ≤ t₂ := by
      intro t₁ ht₁ t₂ ht₂
      by_contra hlt
      push Not at hlt
      let Tmid : ℝ := (t₁ + t₂) / 2
      have hTmid_pos : 0 < Tmid := by dsimp only [Tmid]; linarith [ht₁.1, ht₂.1]
      have hTmid_lt : Tmid < t₁ := by dsimp only [Tmid]; linarith
      have hTmid_gt : t₂ < Tmid := by dsimp only [Tmid]; linarith
      exact regimes_incompatible G hρ_pos (ht₁.2 Tmid hTmid_pos hTmid_lt) (ht₂.2 Tmid hTmid_gt)
    have hLow_bdd : BddAbove LowSet := ⟨highTempEndpoint C_star ρ, fun t ht => hsep t ht _ hhigh_mem⟩
    have hHigh_bdd : BddBelow HighSet := ⟨0, fun t ht => ht.1.le⟩
    refine ⟨hlow_ep_pos, le_csSup hLow_bdd hlow_mem, ?_, csInf_le hHigh_bdd hhigh_mem⟩
    exact csSup_le ⟨lowTempEndpoint ρ, hlow_mem⟩ (fun t₁ ht₁ =>
      le_csInf ⟨highTempEndpoint C_star ρ, hhigh_mem⟩ (fun t₂ ht₂ => hsep t₁ ht₁ t₂ ht₂))
  refine ⟨C_star, hCstar_pos, ρ₀, hvalid, hmain, ?_⟩
  have hTPlus_nonneg : ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → 0 ≤ TPlus G ρ := by
    intro ρ h1 h2
    have hm := hmain ρ h1 h2
    linarith
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0))
      (fun ρ => TPlus G ρ * Real.log (ell ρ) / (4 * Real.pi * ρ)) := by
    refine Filter.isCoboundedUnder_le_of_eventually_le (nhdsWithin 0 (Set.Ioi 0)) (x := 0) ?_
    filter_upwards [Ioo_mem_nhdsGT hρ₀_pos] with ρ ⟨hρ_pos, hρ_lt⟩
    have hTp : 0 ≤ TPlus G ρ := hTPlus_nonneg ρ hρ_pos hρ_lt
    have hlog_ell : 0 ≤ Real.log (ell ρ) :=
      le_trans zero_le_one (log_ell_gt_one hρ_pos (lt_trans hρ_lt hvalid.2.1)).le
    exact div_nonneg (mul_nonneg hTp hlog_ell) (by positivity [Real.pi_pos])
  have hle_y : ∀ y : ℝ, 1 < y →
      Filter.limsup (fun ρ => TPlus G ρ * Real.log (ell ρ) / (4 * Real.pi * ρ))
        (nhdsWithin 0 (Set.Ioi 0)) ≤ y := by
    intro y hy
    let η : ℝ := 1 - 1 / y
    have hη_pos : 0 < η := by
      dsimp only [η]
      have : 1 / y < 1 := (div_lt_one (by linarith)).mpr hy
      linarith
    let M : ℝ := max (2 * C_star / η) ((4 / η) ^ 2)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let ρ_y : ℝ := min ρ₀ (Real.exp (-Real.exp M))
    have hρy_pos : 0 < ρ_y := lt_min hρ₀_pos (Real.exp_pos _)
    refine Filter.limsup_le_of_le hcobdd ?_
    filter_upwards [Ioo_mem_nhdsGT hρy_pos] with ρ ⟨hρ_pos, hρ_lt⟩
    have hρ_lt0 : ρ < ρ₀ := lt_of_lt_of_le hρ_lt (min_le_left _ _)
    have hρ_exp : ρ < Real.exp (-Real.exp M) := lt_of_lt_of_le hρ_lt (min_le_right _ _)
    have hell_gt : Real.exp M < ell ρ := by
      have hinv : Real.exp (Real.exp M) < 1 / ρ := by
        have heq : Real.exp (Real.exp M) = (Real.exp (-Real.exp M))⁻¹ := by
          rw [Real.exp_neg, inv_inv]
        rw [heq, one_div]
        exact inv_strictAnti₀ hρ_pos hρ_exp
      dsimp only [ell]
      calc
        Real.exp M = Real.log (Real.exp (Real.exp M)) := (Real.log_exp _).symm
        _ < Real.log (1 / ρ) := Real.log_lt_log (Real.exp_pos _) hinv
    have hlog_gt : M < Real.log (ell ρ) := by
      calc
        M = Real.log (Real.exp M) := (Real.log_exp M).symm
        _ < Real.log (ell ρ) := Real.log_lt_log (Real.exp_pos M) hell_gt
    have hlog_pos : 0 < Real.log (ell ρ) := lt_trans hM_pos hlog_gt
    have hC_bound : C_star ≤ (η / 2) * Real.log (ell ρ) := by
      have h1 : 2 * C_star / η ≤ Real.log (ell ρ) := le_trans (le_max_left _ _) hlog_gt.le
      have h2 := (div_le_iff₀ hη_pos).mp h1
      linarith
    have hloglog_bound : Real.log (Real.log (ell ρ)) ≤ (η / 2) * Real.log (ell ρ) := by
      have h1 : Real.log (Real.log (ell ρ)) ≤ 2 * Real.sqrt (Real.log (ell ρ)) :=
        log_le_two_sqrt hlog_pos
      have hsq : 4 / η ≤ Real.sqrt (Real.log (ell ρ)) := by
        have h2 : (4 / η) ^ 2 ≤ Real.log (ell ρ) := le_trans (le_max_right _ _) hlog_gt.le
        have h3 : 4 / η = Real.sqrt ((4 / η) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        rw [h3]
        exact Real.sqrt_le_sqrt h2
      have h4 : 2 * Real.sqrt (Real.log (ell ρ)) ≤ (η / 2) * Real.log (ell ρ) := by
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg (Real.log (ell ρ)))
        rw [Real.mul_self_sqrt hlog_pos.le] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ η / 2 by positivity)
        have hsimp : η / 2 * (4 / η * Real.sqrt (Real.log (ell ρ))) =
            2 * Real.sqrt (Real.log (ell ρ)) := by field_simp [ne_of_gt hη_pos]; ring
        linarith
      exact le_trans h1 h4
    have hD_ge : (1 / y) * Real.log (ell ρ) ≤
        Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star := by
      dsimp only [η] at hC_bound hloglog_bound
      linarith
    have hTp_le := (hmain ρ hρ_pos hρ_lt0).2.2.2
    have hD_pos : 0 < Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star :=
      lt_trans zero_lt_one (hvalid.2.2 ρ hρ_pos hρ_lt0)
    have hrew : highTempEndpoint C_star ρ * Real.log (ell ρ) / (4 * Real.pi * ρ) =
        Real.log (ell ρ) / (Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star) := by
      dsimp only [highTempEndpoint]
      field_simp [ne_of_gt hρ_pos, ne_of_gt Real.pi_pos, ne_of_gt hD_pos]
    calc
      TPlus G ρ * Real.log (ell ρ) / (4 * Real.pi * ρ)
          ≤ highTempEndpoint C_star ρ * Real.log (ell ρ) / (4 * Real.pi * ρ) := by
            apply div_le_div_of_nonneg_right _ (by positivity [Real.pi_pos])
            exact mul_le_mul_of_nonneg_right hTp_le hlog_pos.le
      _ = Real.log (ell ρ) / (Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star) := hrew
      _ ≤ y := by
            rw [div_le_iff₀ hD_pos]
            have hmul := mul_le_mul_of_nonneg_left hD_ge (show 0 ≤ y by linarith)
            have hsimp : y * (1 / y * Real.log (ell ρ)) = Real.log (ell ρ) := by
              field_simp [ne_of_gt (lt_trans zero_lt_one hy)]
            linarith
  exact le_of_forall_pos_le_add (fun ε hε => hle_y (1 + ε) (by linarith))

end BoseGas2D
