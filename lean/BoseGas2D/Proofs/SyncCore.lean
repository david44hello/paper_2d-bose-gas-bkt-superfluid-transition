-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import BoseGas2D.Defs.Sync

@[expose] public section
noncomputable section

namespace BoseGas2D

open Finset

/-- Proof of Lemma 3.1: one step of local integer-curl correction. -/
theorem local_correction_step_proof {n : ℕ} [NeZero n] (I : LocalCorrectionInput n) :
    (∀ f : TorusFace n, I.vNext f = curlField I.ENext f - (I.kNext f : ℝ)) ∧
    (∀ z ∈ I.G, I.voteProb z ≤ I.U z 301 / (1 - I.η)) ∧
    (∀ y : TorusFace n, I.A_next y ≤
      ∑ z ∈ I.netBall y 2648,
        ((∑ x ∈ I.netBall z 301, ∑ x' ∈ I.netBall z 301,
            if 10 * I.r < torusSupDist x x' then I.A x * I.A x' else 0)
          + (Real.sqrt I.η / (1 - I.η)) * I.U z 301
          + (2 * (Real.sqrt (I.q1 z) + Real.sqrt (I.q2 z)) / Real.sqrt I.η) * I.U z 5
          + Real.sqrt (I.q3 z) * I.U z 97)) ∧
    (∀ w : TorusFace n, (∀ z ∈ I.G, torusSupDist z w ≤ 600 * I.r → ¬ I.errorAt z) →
      I.kNext w = 0) := by
  have h1mη_pos : 0 < 1 - I.η := by linarith [I.hη_lt]
  have hvote : ∀ z ∈ I.G, I.voteProb z ≤ I.U z 301 / (1 - I.η) := by
    intro z hz
    rw [le_div_iff₀ h1mη_pos]
    have hraw := I.hvote_raw z hz
    unfold LocalCorrectionInput.U LocalCorrectionInput.netBall
    linarith
  refine ⟨?_, hvote, ?_, ?_⟩
  · intro f
    unfold LocalCorrectionInput.vNext LocalCorrectionInput.ENext LocalCorrectionInput.kNext curlField
    have hv := I.hv_eq f
    unfold curlField at hv
    push_cast
    linarith
  · intro y
    refine le_trans (I.hA_next_subadd y) ?_
    unfold LocalCorrectionInput.netBall
    refine Finset.sum_le_sum (fun z hz => ?_)
    have hzG : z ∈ I.G := (Finset.mem_filter.mp hz).1
    have hD := I.haD_bound z hzG
    have hF : I.aFalseVote z ≤ (Real.sqrt I.η / (1 - I.η)) * I.U z 301 := by
      calc
        I.aFalseVote z ≤ Real.sqrt I.η * I.voteProb z := I.haFalseVote_bound z hzG
        _ ≤ Real.sqrt I.η * (I.U z 301 / (1 - I.η)) :=
          mul_le_mul_of_nonneg_left (hvote z hzG) (Real.sqrt_nonneg _)
        _ = (Real.sqrt I.η / (1 - I.η)) * I.U z 301 := by ring
    have hM := I.haMissVote_bound z hzG
    have hW := I.haWrongRound_bound z hzG
    unfold LocalCorrectionInput.U LocalCorrectionInput.netBall at hF ⊢
    linarith
  · intro w hw
    exact I.hclean_cancel w hw

/-- Proof of Lemma 4.1: multiscale iteration in a random environment. -/
theorem scale_iteration_proof (S : ScaleIterationInput) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧
        ∀ p σ : ℝ, 0 ≤ p → p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ →
          ∀ j : ℕ,
            S.Astar η p σ j ≤ ε * ((4 * (2048 : ℝ) ^ j) ^ (-S.H)) ∧
            S.noiseCost η p σ j ≤ S.C_B * S.C_0 * (σ + Real.sqrt p + Real.sqrt ε) := by
  have hCB_pos : 0 < S.C_B := lt_of_lt_of_le zero_lt_one S.hCB_pos
  have hC0_pos : 0 < S.C_0 := lt_of_lt_of_le zero_lt_one S.hC0_pos
  have hH_pos : 0 < S.H := by
    have hP : (0 : ℝ) ≤ (S.P : ℝ) := Nat.cast_nonneg S.P
    linarith [S.hH]
  let Binv : ℝ := (2048 : ℝ) ^ (-S.H)
  have hBinv_pos : 0 < Binv := Real.rpow_pos_of_pos (by norm_num) (-S.H)
  let η : ℝ := min (1 / 4) ((Binv / (3 * S.C_B)) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hCB_sqrt_η : S.C_B * Real.sqrt η ≤ Binv / 3 := by
    have h1 : Real.sqrt η ≤ Binv / (3 * S.C_B) := by
      calc
        Real.sqrt η ≤ Real.sqrt ((Binv / (3 * S.C_B)) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_right _ _)
        _ = Binv / (3 * S.C_B) := Real.sqrt_sq (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCB_pos)
    calc
      S.C_B * Real.sqrt η ≤ S.C_B * (Binv / (3 * S.C_B)) := h2
      _ = Binv / 3 := by field_simp
  let ε₀ : ℝ := min (Binv / (3 * S.C_B)) (η * (Binv / (3 * S.C_B)) ^ 2 / (3 * S.C_B))
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro ε hε hε_le
  let p₀ : ℝ := min ε ((ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0)) ^ 2)
  let σ₀ : ℝ := min (Real.sqrt ε) (ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0))
  have h4inv_pos : 0 < (4 : ℝ) ^ (-S.H) := Real.rpow_pos_of_pos (by norm_num) (-S.H)
  have hp₀_pos : 0 < p₀ := lt_min hε (by positivity)
  have hσ₀_pos : 0 < σ₀ := lt_min (Real.sqrt_pos.mpr hε) (by positivity)
  refine ⟨η, hη_pos, hη_lt, p₀, hp₀_pos, σ₀, hσ₀_pos, ?_⟩
  intro p σ hp0 hp_le hσ0 hσ_le
  have hA_all : ∀ j : ℕ, S.Astar η p σ j ≤ ε * ((4 * (2048 : ℝ) ^ j) ^ (-S.H)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        simp only [pow_zero, mul_one]
        have hσ_bd : σ ≤ ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0) :=
          le_trans hσ_le (min_le_right _ _)
        have hsqrtp_bd : Real.sqrt p ≤ ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0) := by
          calc
            Real.sqrt p ≤ Real.sqrt p₀ := Real.sqrt_le_sqrt hp_le
            _ ≤ Real.sqrt ((ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0)) ^ 2) :=
              Real.sqrt_le_sqrt (min_le_right _ _)
            _ = ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0) := Real.sqrt_sq (by positivity)
        calc
          S.Astar η p σ 0 ≤ S.C_0 * (σ + Real.sqrt p) := S.hA0 η p σ hη_pos hη_lt hp0 hσ0
          _ ≤ S.C_0 * (ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0) + ε * (4 : ℝ) ^ (-S.H) / (2 * S.C_0)) := by
            gcongr
          _ = ε * (4 : ℝ) ^ (-S.H) := by field_simp; ring
      | succ k =>
        have hik : ∀ i ≤ k, S.Astar η p σ i ≤ ε * ((4 * (2048 : ℝ) ^ i) ^ (-S.H)) :=
          fun i hi => ih i (Nat.lt_succ_of_le hi)
        have hstep := S.hA_step η p σ ε k hη_pos hη_lt hp0 hσ0 hε hik
        have hAk_le_ε : S.Astar η p σ k ≤ ε := by
          have hr_ge : (1 : ℝ) ≤ 4 * (2048 : ℝ) ^ k := by
            have h2 : (1 : ℝ) ≤ (2048 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            linarith
          have hrpow_le : (4 * (2048 : ℝ) ^ k) ^ (-S.H) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hr_ge (by linarith)
          calc
            S.Astar η p σ k ≤ ε * ((4 * (2048 : ℝ) ^ k) ^ (-S.H)) := hik k le_rfl
            _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hε)
            _ = ε := mul_one ε
        have hCB_Ak : S.C_B * S.Astar η p σ k ≤ Binv / 3 := by
          calc
            S.C_B * S.Astar η p σ k ≤ S.C_B * ε := mul_le_mul_of_nonneg_left hAk_le_ε (le_of_lt hCB_pos)
            _ ≤ S.C_B * ε₀ := mul_le_mul_of_nonneg_left hε_le (le_of_lt hCB_pos)
            _ ≤ S.C_B * (Binv / (3 * S.C_B)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hCB_pos)
            _ = Binv / 3 := by field_simp
        have hsum_noise : σ ^ 2 + p + ε ≤ 3 * ε₀ := by
          have hσ2 : σ ^ 2 ≤ ε := by
            calc
              σ ^ 2 ≤ (Real.sqrt ε) ^ 2 := by
                gcongr
                exact le_trans hσ_le (min_le_left _ _)
              _ = ε := Real.sq_sqrt (le_of_lt hε)
          have hp1 : p ≤ ε := le_trans hp_le (min_le_left _ _)
          linarith
        have hCB_q : S.C_B * Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η) ≤ Binv / 3 := by
          have harg : S.C_B * (σ ^ 2 + p + ε) / η ≤ (Binv / (3 * S.C_B)) ^ 2 := by
            calc
              S.C_B * (σ ^ 2 + p + ε) / η ≤ S.C_B * (3 * ε₀) / η := by gcongr
              _ ≤ S.C_B * (3 * (η * (Binv / (3 * S.C_B)) ^ 2 / (3 * S.C_B))) / η := by
                gcongr
                exact min_le_right _ _
              _ = (Binv / (3 * S.C_B)) ^ 2 := by field_simp
          have hsq : Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η) ≤ Binv / (3 * S.C_B) := by
            calc
              Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η)
                ≤ Real.sqrt ((Binv / (3 * S.C_B)) ^ 2) := Real.sqrt_le_sqrt harg
              _ = Binv / (3 * S.C_B) := Real.sqrt_sq (by positivity)
          calc
            S.C_B * Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η)
              ≤ S.C_B * (Binv / (3 * S.C_B)) := mul_le_mul_of_nonneg_left hsq (le_of_lt hCB_pos)
            _ = Binv / 3 := by field_simp
        have hfactor : S.C_B * (S.Astar η p σ k + Real.sqrt η +
            Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η)) ≤ Binv := by
          linarith
        have hrpow_succ : (4 * (2048 : ℝ) ^ (k + 1)) ^ (-S.H) =
            (4 * (2048 : ℝ) ^ k) ^ (-S.H) * Binv := by
          have hmul : 4 * (2048 : ℝ) ^ (k + 1) = (4 * (2048 : ℝ) ^ k) * 2048 := by
            rw [pow_succ]; ring
          rw [hmul, Real.mul_rpow (by positivity) (by norm_num)]
        calc
          S.Astar η p σ (k + 1)
            ≤ S.C_B * S.Astar η p σ k *
                (S.Astar η p σ k + Real.sqrt η + Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η)) := hstep
          _ = S.Astar η p σ k *
                (S.C_B * (S.Astar η p σ k + Real.sqrt η +
                  Real.sqrt (S.C_B * (σ ^ 2 + p + ε) / η))) := by ring
          _ ≤ S.Astar η p σ k * Binv :=
              mul_le_mul_of_nonneg_left hfactor (S.hA_nonneg η p σ k)
          _ ≤ (ε * ((4 * (2048 : ℝ) ^ k) ^ (-S.H))) * Binv :=
              mul_le_mul_of_nonneg_right (hik k le_rfl) (le_of_lt hBinv_pos)
          _ = ε * ((4 * (2048 : ℝ) ^ (k + 1)) ^ (-S.H)) := by
              rw [hrpow_succ]; ring
  intro j
  exact ⟨hA_all j, S.hnoise_step η p σ ε j hη_pos hη_lt hp0 hσ0 hε (fun i _ => hA_all i)⟩

private lemma geom_sum_Icc_split (ρ : ℝ) (k : ℕ) :
    ∑ s ∈ Finset.Icc 1 (k + 1), ρ ^ s = ρ + ρ * ∑ s ∈ Finset.Icc 1 k, ρ ^ s := by
  induction k with
  | zero => simp
  | succ m ihm =>
    calc
      ∑ s ∈ Finset.Icc 1 (m + 1 + 1), ρ ^ s
        = (∑ s ∈ Finset.Icc 1 (m + 1), ρ ^ s) + ρ ^ (m + 1 + 1) :=
          Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1) (fun s => ρ ^ s)
      _ = (ρ + ρ * ∑ s ∈ Finset.Icc 1 m, ρ ^ s) + ρ * ρ ^ (m + 1) := by
          rw [ihm, pow_succ']
      _ = ρ + ρ * ((∑ s ∈ Finset.Icc 1 m, ρ ^ s) + ρ ^ (m + 1)) := by ring
      _ = ρ + ρ * ∑ s ∈ Finset.Icc 1 (m + 1), ρ ^ s := by
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun s => ρ ^ s)]

private lemma geom_sum_Icc_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (n : ℕ) :
    ∑ s ∈ Finset.Icc 1 n, ρ ^ s ≤ 2 * ρ := by
  induction n with
  | zero =>
    simp
    linarith
  | succ n ih =>
    rw [geom_sum_Icc_split]
    have hmul : ρ * ∑ s ∈ Finset.Icc 1 n, ρ ^ s ≤ (1 / 2) * (2 * ρ) :=
      mul_le_mul hρ1 ih (Finset.sum_nonneg (fun s _ => pow_nonneg hρ0 s)) (by norm_num)
    linarith

/-- Proof of Lemma 5.1: product estimate across shells with threshold depending only on `K, t₀`. -/
theorem shell_product_bound_proof (K : ℕ) (hK : 2 ≤ K) (t₀ : ℝ) (ht₀_low : 3 / 4 < t₀)
    (ht₀_high : t₀ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (S : ShellProductInput K t₀ δ) (m : ℕ), m ≤ S.m₀ →
        t₀ * S.Z m ≤ S.Z (m + 1) ∧ t₀ ^ (m + 1) ≤ S.Z (m + 1) := by
  have ht₀_pos : 0 < t₀ := lt_trans (by norm_num) ht₀_low
  have h1mt₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀_high
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos_nat
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  let R : ℝ := 3 * (2 / t₀)
  have hR_gt_one : 1 < R := by
    dsimp [R]
    have h2 : 2 < 2 / t₀ := by
      rw [lt_div_iff₀ ht₀_pos]
      linarith
    linarith
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt_one
  let pExp : ℝ := 1 / (2 * (K : ℝ) * ((K + 1 : ℕ) : ℝ))
  have hpExp_pos : 0 < pExp := by positivity
  have hpExp_le_invK : pExp ≤ 1 / (K : ℝ) := by
    dsimp [pExp]
    rw [div_le_div_iff₀ (by positivity) hK_pos]
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le K)
    nlinarith
  let M_const : ℝ := (K : ℝ) * R ^ K + 4 * R
  have hM_pos : 0 < M_const := by positivity
  let η_target : ℝ := min (1 / (2 * R)) ((1 - t₀) / M_const)
  have hη_pos : 0 < η_target := lt_min (by positivity) (by positivity)
  have hη_lt_one : η_target < 1 := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_one (by positivity)]
    linarith
  let δ₀ : ℝ := η_target ^ (1 / pExp)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos hη_pos _
  have hδ₀_le_one : δ₀ ≤ 1 :=
    Real.rpow_le_one (le_of_lt hη_pos) (le_of_lt hη_lt_one) (by positivity)
  refine ⟨δ₀, hδ₀_pos, ?_⟩
  intro δ hδ hδ_le
  have hδ_le_one : δ ≤ 1 := le_trans hδ_le hδ₀_le_one
  have hδp_le : δ ^ pExp ≤ η_target := by
    calc
      δ ^ pExp ≤ δ₀ ^ pExp :=
        Real.rpow_le_rpow (le_of_lt hδ) hδ_le (le_of_lt hpExp_pos)
      _ = η_target ^ ((1 / pExp) * pExp) := by
        dsimp [δ₀]
        rw [← Real.rpow_mul (le_of_lt hη_pos)]
      _ = η_target := by
        have h1 : (1 / pExp) * pExp = 1 := by field_simp
        rw [h1, Real.rpow_one]
  have hρ_le_half : R * δ ^ pExp ≤ 1 / 2 := by
    calc
      R * δ ^ pExp ≤ R * η_target := mul_le_mul_of_nonneg_left hδp_le (le_of_lt hR_pos)
      _ ≤ R * (1 / (2 * R)) := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hR_pos)
      _ = 1 / 2 := by field_simp
  have hδK_le : δ ^ (1 / (K : ℝ)) ≤ δ ^ pExp :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one hpExp_le_invK
  have hdefect_le : ∀ m : ℕ,
      ∑ s ∈ Finset.Icc 1 (m + 1),
        ((3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ))
          + (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ))
              * ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s)) ≤ 1 - t₀ := by
    intro m
    let ρ : ℝ := R * δ ^ pExp
    have hρ0 : 0 ≤ ρ := by positivity
    have hmul_pow : ∀ s : ℕ, (3 : ℝ) ^ s * (2 / t₀) ^ s = R ^ s := fun s => by
      dsimp [R]; rw [mul_pow]
    have hpow_ρ : ∀ s : ℕ, R ^ s * δ ^ ((s : ℝ) * pExp) = ρ ^ s := by
      intro s
      calc
        R ^ s * δ ^ ((s : ℝ) * pExp)
          = R ^ s * (δ ^ pExp) ^ s := by
            congr 1
            rw [← Real.rpow_natCast (δ ^ pExp) s, ← Real.rpow_mul (le_of_lt hδ)]
            congr 1; ring
        _ = (R * δ ^ pExp) ^ s := (mul_pow R (δ ^ pExp) s).symm
        _ = ρ ^ s := rfl
    have hsum1 : ∑ s ∈ Finset.Icc 1 (m + 1),
        (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ)) ≤
        (K : ℝ) * R ^ K * δ ^ pExp + 2 * ρ := by
      have hterm : ∀ s ∈ Finset.Icc 1 (m + 1),
          (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ)) ≤
            (if s ≤ K then R ^ K * δ ^ pExp else 0) + ρ ^ s := by
        intro s _
        rw [hmul_pow s]
        by_cases hsK : s ≤ K
        · simp only [hsK, ↓reduceIte]
          have hRs : R ^ s ≤ R ^ K := pow_le_pow_right₀ (le_of_lt hR_gt_one) hsK
          have hmax_nat : 1 ≤ max 1 (Nat.div s (K + 1)) := le_max_left _ _
          have hmax : (1 : ℝ) ≤ ((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) := by
            exact_mod_cast hmax_nat
          have hexp : 1 / (K : ℝ) ≤ ((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ) :=
            div_le_div_of_nonneg_right hmax (le_of_lt hK_pos)
          have hδ1 : δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ)) ≤ δ ^ pExp :=
            le_trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one hexp) hδK_le
          have h1 : R ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ)) ≤
              R ^ K * δ ^ pExp :=
            mul_le_mul hRs hδ1 (Real.rpow_nonneg (le_of_lt hδ) _) (pow_nonneg (le_of_lt hR_pos) _)
          have h2 : 0 ≤ ρ ^ s := pow_nonneg hρ0 s
          linarith
        · simp only [hsK, ↓reduceIte, zero_add]
          have hK1_le_s : K + 1 ≤ s := by omega
          have hq_pos : 1 ≤ Nat.div s (K + 1) := Nat.div_pos hK1_le_s (Nat.succ_pos K)
          have hs_lt : s < (K + 1) * (Nat.div s (K + 1) + 1) :=
            Nat.lt_mul_div_succ s (Nat.succ_pos K)
          have hq_le : Nat.div s (K + 1) + 1 ≤ 2 * Nat.div s (K + 1) := by omega
          have hs_le_nat : s ≤ (K + 1) * (2 * Nat.div s (K + 1)) :=
            le_trans (Nat.le_of_lt hs_lt) (Nat.mul_le_mul_left (K + 1) hq_le)
          have hs_le_real : (s : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 * ((Nat.div s (K + 1) : ℕ) : ℝ)) := by
            have hcast : (s : ℝ) ≤ (((K + 1) * (2 * Nat.div s (K + 1)) : ℕ) : ℝ) := by
              exact_mod_cast hs_le_nat
            push_cast at hcast ⊢
            linarith
          have hmax_eq : max 1 (Nat.div s (K + 1)) = Nat.div s (K + 1) := max_eq_right hq_pos
          have hexp : (s : ℝ) * pExp ≤ ((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ) := by
            rw [hmax_eq]
            dsimp [pExp]
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hK_pos]
            nlinarith
          calc
            R ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ))
              ≤ R ^ s * δ ^ ((s : ℝ) * pExp) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one hexp)
                  (pow_nonneg (le_of_lt hR_pos) s)
            _ = ρ ^ s := hpow_ρ s
      calc
        ∑ s ∈ Finset.Icc 1 (m + 1),
            (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (((max 1 (Nat.div s (K + 1)) : ℕ) : ℝ) / (K : ℝ))
          ≤ ∑ s ∈ Finset.Icc 1 (m + 1),
              ((if s ≤ K then R ^ K * δ ^ pExp else 0) + ρ ^ s) :=
            Finset.sum_le_sum hterm
        _ = (∑ s ∈ Finset.Icc 1 (m + 1), if s ≤ K then R ^ K * δ ^ pExp else 0) +
              ∑ s ∈ Finset.Icc 1 (m + 1), ρ ^ s := Finset.sum_add_distrib
        _ ≤ (K : ℝ) * R ^ K * δ ^ pExp + 2 * ρ := by
            have hfilt : ∑ s ∈ Finset.Icc 1 (m + 1), (if s ≤ K then R ^ K * δ ^ pExp else 0) ≤
                (K : ℝ) * R ^ K * δ ^ pExp := by
              rw [← Finset.sum_filter]
              have hsub : (Finset.Icc 1 (m + 1)).filter (fun s => s ≤ K) ⊆ Finset.Icc 1 K := by
                intro s hs
                simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢
                exact ⟨hs.1.1, hs.2⟩
              calc
                ∑ _s ∈ (Finset.Icc 1 (m + 1)).filter (fun s => s ≤ K), R ^ K * δ ^ pExp
                  ≤ ∑ _s ∈ Finset.Icc 1 K, R ^ K * δ ^ pExp :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                _ = (K : ℝ) * R ^ K * δ ^ pExp := by
                    simp [Nat.card_Icc]; ring
            linarith [geom_sum_Icc_le hρ0 hρ_le_half (m + 1)]
    have hsum2 : ∑ s ∈ Finset.Icc 1 (m + 1),
        (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ))
          * ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s) ≤ 2 * ρ := by
      have hdecay_le : (2 : ℝ) ^ (-4 : ℤ) / t₀ ≤ 1 := by
        have h24 : (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 := by norm_num
        rw [h24, div_le_one ht₀_pos]
        linarith
      have hdecay_nonneg : 0 ≤ (2 : ℝ) ^ (-4 : ℤ) / t₀ := by positivity
      have hK_ge_one : (1 : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hK)
      have hterm : ∀ s ∈ Finset.Icc 1 (m + 1),
          (3 : ℝ) ^ s * (2 / t₀) ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ))
            * ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s) ≤ ρ ^ s := by
        intro s hs
        rw [hmul_pow s]
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
        have hpow_le_one : ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s) ≤ 1 :=
          pow_le_one₀ hdecay_nonneg hdecay_le
        have hs1_lt : s - 1 < (K + 1) * (Nat.div (s - 1) (K + 1) + 1) :=
          Nat.lt_mul_div_succ (s - 1) (Nat.succ_pos K)
        have hs_le_nat : s ≤ (K + 1) * (Nat.div (s - 1) (K + 1) + 1) := by omega
        have hs_le_real : (s : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) + 1) := by
          have hcast : (s : ℝ) ≤ (((K + 1) * (Nat.div (s - 1) (K + 1) + 1) : ℕ) : ℝ) := by
            exact_mod_cast hs_le_nat
          push_cast at hcast ⊢
          linarith
        have hexp : (s : ℝ) * pExp ≤ 1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ) := by
          have hp_le : pExp ≤ 1 / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) := by
            dsimp [pExp]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h1 : (s : ℝ) * pExp ≤ (s : ℝ) / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg s)
          have h2 : (s : ℝ) / ((K : ℝ) * ((K + 1 : ℕ) : ℝ)) ≤
              (((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) + 1) / (K : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hK_pos]
            nlinarith
          have h3 : (((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) + 1) / (K : ℝ) =
              ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ) + 1 / (K : ℝ) := add_div _ _ _
          have h4 : 1 / (K : ℝ) ≤ 1 := by
            rw [div_le_one hK_pos]
            exact hK_ge_one
          linarith
        calc
          R ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ))
              * ((2 : ℝ) ^ (-4 : ℤ) / t₀) ^ (m + 1 - s)
            ≤ R ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hpow_le_one (by positivity)
          _ = R ^ s * δ ^ (1 + ((Nat.div (s - 1) (K + 1) : ℕ) : ℝ) / (K : ℝ)) := mul_one _
          _ ≤ R ^ s * δ ^ ((s : ℝ) * pExp) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ_le_one hexp)
                (pow_nonneg (le_of_lt hR_pos) s)
          _ = ρ ^ s := hpow_ρ s
      exact le_trans (Finset.sum_le_sum hterm) (geom_sum_Icc_le hρ0 hρ_le_half (m + 1))
    have htotal : (K : ℝ) * R ^ K * δ ^ pExp + 2 * ρ + 2 * ρ ≤ 1 - t₀ := by
      have hrewrite : (K : ℝ) * R ^ K * δ ^ pExp + 2 * ρ + 2 * ρ = M_const * δ ^ pExp := by
        dsimp [M_const, ρ]; ring
      rw [hrewrite]
      calc
        M_const * δ ^ pExp ≤ M_const * η_target :=
          mul_le_mul_of_nonneg_left hδp_le (le_of_lt hM_pos)
        _ ≤ M_const * ((1 - t₀) / M_const) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hM_pos)
        _ = 1 - t₀ := by field_simp
    rw [Finset.sum_add_distrib]
    linarith
  intro S m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hprev_step : ∀ k < m, t₀ * S.Z k ≤ S.Z (k + 1) :=
      fun k hk => (ih k hk (le_trans (le_of_lt hk) hm)).1
    have hZm_ge : t₀ ^ m ≤ S.Z m := by
      cases m with
      | zero => simp [S.hZ0]
      | succ k => exact (ih k (Nat.lt_succ_self k) (le_trans (Nat.le_succ k) hm)).2
    have hZm_pos : 0 < S.Z m := lt_of_lt_of_le (pow_pos ht₀_pos m) hZm_ge
    have hexp_raw := S.hword_expand m hm hprev_step hZm_pos
    have hratio : |S.Z (m + 1) - S.Z m| / S.Z m ≤ 1 - t₀ :=
      le_trans hexp_raw (hdefect_le m)
    have habs : |S.Z (m + 1) - S.Z m| ≤ (1 - t₀) * S.Z m :=
      (div_le_iff₀ hZm_pos).mp hratio
    have hsub : S.Z m - S.Z (m + 1) ≤ (1 - t₀) * S.Z m := by
      have := neg_le_of_abs_le habs
      linarith
    have hstep_m : t₀ * S.Z m ≤ S.Z (m + 1) := by linarith
    have hpow_m : t₀ ^ (m + 1) ≤ S.Z (m + 1) := by
      calc
        t₀ ^ (m + 1) = t₀ * t₀ ^ m := by rw [pow_succ']
        _ ≤ t₀ * S.Z m := mul_le_mul_of_nonneg_left hZm_ge (le_of_lt ht₀_pos)
        _ ≤ S.Z (m + 1) := hstep_m
    exact ⟨hstep_m, hpow_m⟩

/-- Proof of Theorem 2.1(1): two-dimensional synchronization winding test. -/
theorem sync_winding_test_proof (S : SyncModel) (_α : ℝ) (_hα : 0 < _α) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ),
        p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ → n₀ ≤ n →
        ∃ (W : SyncTest n) (w : ℝ),
          (∀ Y φ m, W.eval (fun e => Y e + gradField φ e) m = W.eval Y m) ∧
          (∀ Y t' m, W.eval (fun e => Y e + t' * twistField n e) m = eTurn t' * W.eval Y m) ∧
          (1 / 2 : ℝ) ≤ w ∧
          ∀ θ t, S.expect n p μ σ θ t W = (w : ℂ) * eTurn t := by
  have hCw_pos : 0 < S.C_w := S.hCw_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let ε : ℝ := min (1 / (8 * S.C_w)) (1 / (72 * S.C_w ^ 2 * Real.pi ^ 2))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨p₁, hp₁_pos, σ₁, hσ₁_pos, n₁, hlow⟩ := S.hwinding_lower ε hε_pos
  let p₀ : ℝ := min p₁ ε
  let σ₀ : ℝ := min σ₁ (Real.sqrt ε)
  have hp₀_pos : 0 < p₀ := lt_min hp₁_pos hε_pos
  have hσ₀_pos : 0 < σ₀ := lt_min hσ₁_pos (Real.sqrt_pos.mpr hε_pos)
  refine ⟨p₀, hp₀_pos, σ₀, hσ₀_pos, n₁, ?_⟩
  intro n _ p μ σ hp_le hσ0 hσ_le hn
  have hp1 : p ≤ p₁ := le_trans hp_le (min_le_left _ _)
  have hσ1 : σ ≤ σ₁ := le_trans hσ_le (min_le_left _ _)
  have hsqrtp : Real.sqrt p ≤ Real.sqrt ε :=
    Real.sqrt_le_sqrt (le_trans hp_le (min_le_right _ _))
  have hσ_sqrt : σ ≤ Real.sqrt ε := le_trans hσ_le (min_le_right _ _)
  have hsum_le : σ + Real.sqrt p + Real.sqrt ε ≤ 3 * Real.sqrt ε := by linarith
  have hsum_nonneg : 0 ≤ σ + Real.sqrt p + Real.sqrt ε := by positivity
  have hsq : (S.C_w * (σ + Real.sqrt p + Real.sqrt ε)) ^ 2 ≤ 9 * S.C_w ^ 2 * ε := by
    calc
      (S.C_w * (σ + Real.sqrt p + Real.sqrt ε)) ^ 2
        ≤ (S.C_w * (3 * Real.sqrt ε)) ^ 2 := by gcongr
      _ = 9 * S.C_w ^ 2 * (Real.sqrt ε) ^ 2 := by ring
      _ = 9 * S.C_w ^ 2 * ε := by rw [Real.sq_sqrt (le_of_lt hε_pos)]
  have hterm1 : 2 * Real.pi ^ 2 * (S.C_w * (σ + Real.sqrt p + Real.sqrt ε)) ^ 2 ≤ 1 / 4 := by
    calc
      2 * Real.pi ^ 2 * (S.C_w * (σ + Real.sqrt p + Real.sqrt ε)) ^ 2
        ≤ 2 * Real.pi ^ 2 * (9 * S.C_w ^ 2 * ε) := by gcongr
      _ ≤ 2 * Real.pi ^ 2 * (9 * S.C_w ^ 2 * (1 / (72 * S.C_w ^ 2 * Real.pi ^ 2))) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 4 := by field_simp; ring
  have hterm2 : 2 * S.C_w * ε ≤ 1 / 4 := by
    calc
      2 * S.C_w * ε ≤ 2 * S.C_w * (1 / (8 * S.C_w)) := by
        gcongr
        exact min_le_left _ _
      _ = 1 / 4 := by field_simp; ring
  have hw_ge : 1 / 2 ≤ S.windingWeight n p μ σ := by
    have hl := hlow n p μ σ hp1 hσ0 hσ1 hn
    linarith
  exact ⟨S.windingCandidate n p μ σ, S.windingWeight n p μ σ,
    S.hwinding_grad_inv n p μ σ, S.hwinding_twist_equiv n p μ σ, hw_ge, S.hwinding_expect n p μ σ⟩

private lemma two_rpow_neg_eighth_gt : (3 / 4 : ℝ) < (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : ((3 / 4 : ℝ) : ℝ) ^ (8 : ℕ) < ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 8 (le_of_lt hpos) hpow

/-- Strengthened Theorem 2.1(2) preserving the model's exact locality radius `S.C_loc`. -/
theorem sync_open_test_at_C_loc (S : SyncModel) (α : ℝ) (hα : 0 < α) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ),
        p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ → n₀ ≤ n →
        ∀ a b : TorusVert n,
          ∃ (U : SyncTest n) (u : ℝ),
            (∀ Y φ m, U.eval (fun e => Y e + gradField φ e) m =
              eTurn (φ b - φ a) * U.eval Y m) ∧
            (∀ Y₁ Y₂ m₁ m₂,
              (∀ e, (torusSupDist (edgeSrc e) a : ℝ) ≤ S.C_loc * (1 + (torusSupDist a b : ℝ)) →
                Y₁ e = Y₂ e ∧ m₁ e = m₂ e) →
              U.eval Y₁ m₁ = U.eval Y₂ m₂) ∧
            c * (1 + (torusSupDist a b : ℝ)) ^ (-α) ≤ u ∧
            ∀ θ, S.expect n p μ σ θ 0 U = (u : ℂ) * eTurn (θ b - θ a) := by
  let α' : ℝ := min (1 / 8) (α / 2)
  have hα'_pos : 0 < α' := lt_min (by norm_num) (by linarith)
  have hα'_le_eighth : α' ≤ 1 / 8 := min_le_left _ _
  have hα'_le_α : α' ≤ α := le_trans (min_le_right _ _) (by linarith)
  let t₀ : ℝ := (2 : ℝ) ^ (-α')
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by norm_num) _
  have ht₀_low : 3 / 4 < t₀ := by
    refine lt_of_lt_of_le two_rpow_neg_eighth_gt ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht₀_high : t₀ < 1 := by
    simpa [t₀] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  obtain ⟨C_open, hC_open_pos, H_open, hH_open_gt, hlow⟩ :=
    S.hopen_lower α hα t₀ ht₀_low ht₀_high
  let mC : ℝ := min 1 (C_open ^ (-α'))
  have hmC_pos : 0 < mC := lt_min zero_lt_one (Real.rpow_pos_of_pos hC_open_pos _)
  have hmC_le_one : mC ≤ 1 := min_le_left _ _
  let c₀ : ℝ := (1 / 4 : ℝ) * t₀ ^ 2 * mC
  have hc₀_pos : 0 < c₀ := by positivity
  let ε : ℝ := c₀ / C_open
  have hε_pos : 0 < ε := by positivity
  obtain ⟨p₁, hp₁_pos, σ₁, hσ₁_pos, n₁, hbound⟩ := hlow ε hε_pos
  refine ⟨p₁, hp₁_pos, σ₁, hσ₁_pos, 2 * c₀, by positivity, n₁, ?_⟩
  intro n _ p μ σ hp_le hσ0 hσ_le hn a b
  have hraw := hbound n p μ σ a b hp_le hσ0 hσ_le hn
  let X : ℝ := 1 + (torusSupDist a b : ℝ)
  have hX_ge_one : 1 ≤ X := by
    dsimp [X]
    have : (0 : ℝ) ≤ (torusSupDist a b : ℝ) := Nat.cast_nonneg _
    linarith
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge_one
  let L : ℝ := Real.log (C_open * X) / Real.log 2
  have ht₀_pow : t₀ ^ 2 * mC * X ^ (-α') ≤ t₀ ^ (Nat.ceil L + 1) := by
    by_cases hL : L ≤ 0
    · have hceil : Nat.ceil L = 0 := Nat.ceil_eq_zero.mpr hL
      rw [hceil, zero_add, pow_one]
      have hXpow : X ^ (-α') ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hX_ge_one (by linarith)
      have ht2 : t₀ ^ 2 ≤ t₀ := by nlinarith [ht₀_pos, ht₀_high]
      calc
        t₀ ^ 2 * mC * X ^ (-α') ≤ t₀ ^ 2 * 1 * 1 := by
          have h1 : t₀ ^ 2 * mC ≤ t₀ ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hmC_le_one (sq_nonneg t₀)
          exact mul_le_mul h1 hXpow (Real.rpow_nonneg (le_of_lt hX_pos) _) (by positivity)
        _ = t₀ ^ 2 := by ring
        _ ≤ t₀ := ht2
    · push Not at hL
      have hceil_le : (Nat.ceil L : ℝ) ≤ L + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hL))
      have hexp_le : ((Nat.ceil L + 1 : ℕ) : ℝ) ≤ L + 2 := by
        push_cast
        linarith
      have hpow_ge : t₀ ^ (L + 2) ≤ t₀ ^ (Nat.ceil L + 1) := by
        rw [← Real.rpow_natCast t₀ (Nat.ceil L + 1)]
        exact Real.rpow_le_rpow_of_exponent_ge ht₀_pos (le_of_lt ht₀_high) hexp_le
      have ht₀L : t₀ ^ L = C_open ^ (-α') * X ^ (-α') := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hCX_pos : 0 < C_open * X := mul_pos hC_open_pos hX_pos
        dsimp [t₀, L]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hmul : -α' * (Real.log (C_open * X) / Real.log 2) =
            (Real.log (C_open * X) / Real.log 2) * (-α') := by ring
        rw [hmul, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h2log : (2 : ℝ) ^ (Real.log (C_open * X) / Real.log 2) = C_open * X := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hcancel : Real.log 2 * (Real.log (C_open * X) / Real.log 2) =
              Real.log (C_open * X) := by field_simp
          rw [hcancel, Real.exp_log hCX_pos]
        rw [h2log, Real.mul_rpow (le_of_lt hC_open_pos) (le_of_lt hX_pos)]
      calc
        t₀ ^ 2 * mC * X ^ (-α')
          ≤ t₀ ^ 2 * C_open ^ (-α') * X ^ (-α') := by
            have hmC_le : mC ≤ C_open ^ (-α') := min_le_right _ _
            have h1 : t₀ ^ 2 * mC ≤ t₀ ^ 2 * C_open ^ (-α') :=
              mul_le_mul_of_nonneg_left hmC_le (sq_nonneg t₀)
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hX_pos) _)
        _ = t₀ ^ (L + 2) := by
            rw [Real.rpow_add ht₀_pos, ht₀L, Real.rpow_two]
            ring
        _ ≤ t₀ ^ (Nat.ceil L + 1) := hpow_ge
  have hmain : (3 / 4 : ℝ) * t₀ ^ (Nat.ceil L + 1) ≥ 3 * c₀ * X ^ (-α') := by
    have h1 := mul_le_mul_of_nonneg_left ht₀_pow (by norm_num : (0 : ℝ) ≤ 3 / 4)
    dsimp [c₀]
    linarith
  have herr : C_open * ε * X ^ (-H_open) ≤ c₀ * X ^ (-α') := by
    have hCε : C_open * ε = c₀ := by dsimp [ε]; field_simp
    rw [hCε]
    have hX_le : X ^ (-H_open) ≤ X ^ (-α') :=
      Real.rpow_le_rpow_of_exponent_le hX_ge_one (by linarith)
    exact mul_le_mul_of_nonneg_left hX_le (le_of_lt hc₀_pos)
  have hX_α : X ^ (-α) ≤ X ^ (-α') :=
    Real.rpow_le_rpow_of_exponent_le hX_ge_one (by linarith)
  have hu_ge : 2 * c₀ * X ^ (-α) ≤ S.openWeight n p μ σ α a b := by
    have h1 : 2 * c₀ * X ^ (-α') ≤ S.openWeight n p μ σ α a b := by
      dsimp [X, L] at hmain herr
      linarith
    calc
      2 * c₀ * X ^ (-α) ≤ 2 * c₀ * X ^ (-α') :=
        mul_le_mul_of_nonneg_left hX_α (by positivity)
      _ ≤ S.openWeight n p μ σ α a b := h1
  exact ⟨S.openCandidate n p μ σ α a b, S.openWeight n p μ σ α a b,
    S.hopen_grad_equiv n p μ σ α a b, S.hopen_local n p μ σ α a b,
    hu_ge, fun θ => S.hopen_expect n p μ σ α θ a b hα⟩

/-- Proof of Theorem 2.1(2): local open two-point synchronization test. -/
theorem sync_open_test_proof (S : SyncModel) (α : ℝ) (hα : 0 < α) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ C_loc : ℝ, 0 < C_loc ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ),
        p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ → n₀ ≤ n →
        ∀ a b : TorusVert n,
          ∃ (U : SyncTest n) (u : ℝ),
            (∀ Y φ m, U.eval (fun e => Y e + gradField φ e) m =
              eTurn (φ b - φ a) * U.eval Y m) ∧
            (∀ Y₁ Y₂ m₁ m₂,
              (∀ e, (torusSupDist (edgeSrc e) a : ℝ) ≤ C_loc * (1 + (torusSupDist a b : ℝ)) →
                Y₁ e = Y₂ e ∧ m₁ e = m₂ e) →
              U.eval Y₁ m₁ = U.eval Y₂ m₂) ∧
            c * (1 + (torusSupDist a b : ℝ)) ^ (-α) ≤ u ∧
            ∀ θ, S.expect n p μ σ θ 0 U = (u : ℂ) * eTurn (θ b - θ a) := by
  obtain ⟨p₀, hp₀, σ₀, hσ₀, c, hc, n₀, h⟩ := sync_open_test_at_C_loc S α hα
  exact ⟨p₀, hp₀, σ₀, hσ₀, c, hc, S.C_loc, S.hC_loc_pos, n₀, h⟩

end BoseGas2D
