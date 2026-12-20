-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.MonotoneConvergence
public import BoseGas2D.Defs.Nishimori
public import BoseGas2D.Proofs.SyncCore

@[expose] public section
noncomputable section

namespace BoseGas2D

open Filter Topology

private lemma cosh_sub_one_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x - 1 ≤ (Real.cosh 1 - 1) * x ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.cosh t - 1 - (Real.cosh 1 - 1) * t ^ 2
  let g' : ℝ → ℝ := fun t => Real.sinh t - 2 * (Real.cosh 1 - 1) * t
  let g'' : ℝ → ℝ := fun t => Real.cosh t - 2 * (Real.cosh 1 - 1)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun u => Real.cosh u - 1) (Real.sinh t) t :=
      (Real.hasDerivAt_cosh t).sub_const 1
    have h2 : HasDerivAt (fun u => (Real.cosh 1 - 1) * u ^ 2) (2 * (Real.cosh 1 - 1) * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (Real.cosh 1 - 1)
      convert hp using 1
      ring
    exact h1.sub h2
  have hg'_deriv : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h1 := Real.hasDerivAt_sinh t
    have h2 : HasDerivAt (fun u => 2 * (Real.cosh 1 - 1) * u) (2 * (Real.cosh 1 - 1)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (Real.cosh 1 - 1))
    exact h1.sub h2
  have hg_cont : Continuous g := (fun t => (hg_deriv t).continuousAt) |> continuous_iff_continuousAt.mpr
  have hg'_cont : Continuous g' := (fun t => (hg'_deriv t).continuousAt) |> continuous_iff_continuousAt.mpr
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  suffices h : g x ≤ 0 by
    dsimp [g] at h
    linarith
  by_contra hpos
  push Not at hpos
  obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hg_cont.continuousOn
  have hgc_pos : 0 < g c := lt_of_lt_of_le hpos (hc_max ⟨hx0, hx1⟩)
  have hc0 : 0 < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have hc1 : c < 1 := by
    rcases eq_or_lt_of_le hc_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hlocal_max : IsLocalMax g c :=
    hc_max.isLocalMax (Icc_mem_nhds hc0 hc1)
  have hgc' : g' c = 0 := by
    have h1 := hlocal_max.deriv_eq_zero
    rw [(hg_deriv c).deriv] at h1
    exact h1
  obtain ⟨d₁, hd₁_mem, hd₁_zero⟩ := exists_hasDerivAt_eq_zero hc0 hg'_cont.continuousOn
    (by rw [hg'0, hgc']) (fun t _ => hg'_deriv t)
  obtain ⟨e, he_mem, he_eq⟩ := exists_hasDerivAt_eq_slope g g' hc1 hg_cont.continuousOn
    (fun t _ => hg_deriv t)
  have hge_neg : g' e < 0 := by
    rw [he_eq, hg1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hg''_pos : ∀ t ∈ Set.Ioo c e, 0 < g'' t := by
    intro t ht
    have hd₁_lt_t : d₁ < t := lt_trans hd₁_mem.2 ht.1
    have hd₁_nonneg : 0 ≤ d₁ := le_of_lt hd₁_mem.1
    have hcosh_lt : Real.cosh d₁ < Real.cosh t := by
      have hmono : StrictMonoOn Real.cosh (Set.Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0) Real.continuous_cosh.continuousOn (fun u hu => by
          rw [interior_Ici] at hu
          rw [(Real.hasDerivAt_cosh u).deriv]
          exact Real.sinh_pos_iff.mpr hu)
      exact hmono hd₁_nonneg (le_of_lt (lt_trans hd₁_mem.1 hd₁_lt_t)) hd₁_lt_t
    dsimp [g''] at hd₁_zero ⊢
    linarith
  have hce_lt : c < e := he_mem.1
  have hinc : g' c < g' e := by
    have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc c e) hg'_cont.continuousOn
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hg'_deriv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact hg''_pos t ht)
    exact hmono (Set.left_mem_Icc.mpr (le_of_lt hce_lt))
      (Set.right_mem_Icc.mpr (le_of_lt hce_lt)) hce_lt
  linarith

private lemma harmonic_le_one_add_log (d : ℕ) :
    ∑ j ∈ Finset.range d, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (1 + (d : ℝ)) := by
  have hpos_step : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ]
        have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
        have ihm := ih hk1
        have hstep : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
            Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)) := by
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk2_pos)
          rw [Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk2_pos)] at hlog
          have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 =
              -((1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
            push_cast
            field_simp
            ring
          rw [hsub] at hlog
          linarith
        have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
  cases d with
  | zero => simp
  | succ m =>
    have h1 := hpos_step (m + 1) (Nat.succ_pos m)
    have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (1 + ((m + 1 : ℕ) : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      linarith
    linarith

/-- Proof of Section 10 McBryan–Spencer shell sum bound. -/
theorem mcbryan_spencer_shell_sum_proof (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (d : ℕ) :
    ∑ j ∈ Finset.range d, ((j : ℝ) + 1) * (Real.cosh (lam / ((j : ℝ) + 1)) - 1) ≤
      (Real.cosh 1 - 1) * lam ^ 2 * (1 + Real.log (1 + (d : ℝ))) := by
  have hcosh1 : 0 ≤ Real.cosh 1 - 1 := by
    have h1 : (1 : ℝ) ≤ Real.cosh 1 := Real.one_le_cosh 1
    linarith
  calc
    ∑ j ∈ Finset.range d, ((j : ℝ) + 1) * (Real.cosh (lam / ((j : ℝ) + 1)) - 1)
      ≤ ∑ j ∈ Finset.range d, ((j : ℝ) + 1) * ((Real.cosh 1 - 1) * (lam / ((j : ℝ) + 1)) ^ 2) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have harg0 : 0 ≤ lam / ((j : ℝ) + 1) := by positivity
        have harg1 : lam / ((j : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hj1_pos]
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        exact mul_le_mul_of_nonneg_left (cosh_sub_one_le_quad harg0 harg1) (le_of_lt hj1_pos)
    _ = (Real.cosh 1 - 1) * lam ^ 2 * ∑ j ∈ Finset.range d, (1 : ℝ) / ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
        field_simp
    _ ≤ (Real.cosh 1 - 1) * lam ^ 2 * (1 + Real.log (1 + (d : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log d) (by positivity)

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  nlinarith

/-- Proof of Corollary 10.1(a): nonnegativity, monotonicity in `β ≥ 0`, and free-box limit. -/
theorem nishimori_monotone_and_limit_proof (M : NishimoriModel) :
    (∀ (n : ℕ) [NeZero n] a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.CbarTorus n β₁ a b ∧ M.CbarTorus n β₁ a b ≤ M.CbarTorus n β₂ a b) ∧
    (∀ β : ℝ, 0 ≤ β → ∀ a b,
      Filter.Tendsto (fun L => M.CbarBox L β a b) Filter.atTop (nhds (M.CbarInf β a b))) ∧
    (∀ a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.CbarInf β₁ a b ∧ M.CbarInf β₁ a b ≤ M.CbarInf β₂ a b) ∧
    (∀ (n : ℕ) [NeZero n] β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.I_n n β₁ ∧ M.I_n n β₁ ≤ M.I_n n β₂) := by
  have hCbarBox_le_one : ∀ L β a b, M.CbarBox L β a b ≤ 1 := by
    intro L β a b
    rw [M.hCbarBox_sq]
    have h0 := M.hcorrL2Box_nonneg L β a b
    have h1 := M.hcorrL2Box_le_one L β a b
    nlinarith
  have hbdd : ∀ β a b, BddAbove (Set.range (fun L => M.CbarBox L β a b)) := by
    intro β a b
    refine ⟨1, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact hCbarBox_le_one L β a b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ a b β₁ β₂ hβ₁ hβ
    rw [M.hCbarTorus_sq n β₁ a b, M.hCbarTorus_sq n β₂ a b]
    exact ⟨sq_nonneg _,
      sq_le_sq_of_nonneg (M.hcorrL2Torus_nonneg n β₁ a b)
        (M.hcorrL2Torus_contract n a b β₁ β₂ hβ₁ hβ)⟩
  · intro β hβ a b
    refine tendsto_atTop_ciSup (fun L₁ L₂ hL => ?_) (hbdd β a b)
    rw [M.hCbarBox_sq L₁ β a b, M.hCbarBox_sq L₂ β a b]
    exact sq_le_sq_of_nonneg (M.hcorrL2Box_nonneg L₁ β a b)
      (M.hcorrL2Box_mono_L β a b L₁ L₂ hβ hL)
  · intro a b β₁ β₂ hβ₁ hβ
    refine ⟨?_, ?_⟩
    · refine le_ciSup_of_le (hbdd β₁ a b) 0 ?_
      rw [M.hCbarBox_sq]
      exact sq_nonneg _
    · refine ciSup_mono (hbdd β₂ a b) (fun L => ?_)
      rw [M.hCbarBox_sq L β₁ a b, M.hCbarBox_sq L β₂ a b]
      exact sq_le_sq_of_nonneg (M.hcorrL2Box_nonneg L β₁ a b)
        (M.hcorrL2Box_contract L a b β₁ β₂ hβ₁ hβ)
  · intro n _ β₁ β₂ hβ₁ hβ
    rw [M.hIn_sq n β₁, M.hIn_sq n β₂]
    exact ⟨sq_nonneg _,
      sq_le_sq_of_nonneg (M.hscoreL2_nonneg n β₁)
        (M.hscoreL2_contract n β₁ β₂ hβ₁ hβ)⟩

private lemma circDist_zero_nat {n d : ℕ} [NeZero n] (hd : 2 * d < n) :
    circDist n (0 : ZMod n) (d : ZMod n) = d := by
  unfold circDist
  have hdn : d < n := by omega
  have hval_d : ((d : ZMod n) - 0).val = d := by
    rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hdn]
  rw [hval_d]
  cases d with
  | zero => simp
  | succ k =>
    have hne : ((k + 1 : ℕ) : ZMod n) ≠ 0 := by
      intro h
      have hv : (((k + 1 : ℕ) : ZMod n)).val = 0 := by rw [h]; exact ZMod.val_zero
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdn] at hv
      omega
    have hneg_val : ((0 : ZMod n) - ((k + 1 : ℕ) : ZMod n)).val = n - (k + 1) := by
      rw [zero_sub, ZMod.neg_val]
      simp only [hne, ↓reduceIte, ZMod.val_natCast, Nat.mod_eq_of_lt hdn]
    rw [hneg_val]
    exact min_eq_right (by omega)

private lemma circDist_zero_neg (n : ℕ) (x : ZMod n) :
    circDist n (0 : ZMod n) (-x) = circDist n (0 : ZMod n) x := by
  unfold circDist
  simp only [zero_sub, sub_zero, neg_neg, min_comm]

private lemma circDist_zero_int {n : ℕ} [NeZero n] (z : ℤ) (hz : 2 * z.natAbs < n) :
    circDist n (0 : ZMod n) (z : ZMod n) = z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp only [Int.cast_natCast]
    exact circDist_zero_nat hz
  · conv_lhs => rw [h]
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [circDist_zero_neg]
    exact circDist_zero_nat hz

/-- Proof of Corollary 10.1(b): low-temperature two-sided power bounds and positive twist. -/
theorem nishimori_low_temp_bounds_proof (M : NishimoriModel) (ε : ℝ) (hε : 0 < ε) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ c_ε : ℝ, 0 < c_ε ∧ ∀ β ≥ β₀,
      ∃ C_β : ℝ, 0 < C_β ∧ ∃ c_β : ℝ, 0 < c_β ∧ ∃ n₀ : ℕ,
        (∀ (n : ℕ) [NeZero n], n₀ ≤ n →
          Real.pi ^ 2 ≤ M.I_n n β ∧
          ∀ a b : TorusVert n,
            c_ε * (1 + (torusSupDist a b : ℝ)) ^ (-ε) ≤ M.CbarTorus n β a b ∧
            M.CbarTorus n β a b ≤ C_β * (1 + (torusSupDist a b : ℝ)) ^ (-c_β)) ∧
        (∀ a b : ℤ × ℤ,
          c_ε * (1 + (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ)) ^ (-ε)
            ≤ M.CbarInf β a b ∧
          M.CbarInf β a b ≤
            C_β * (1 + (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ)) ^ (-c_β)) := by
  obtain ⟨p_o, hp_o, σ_o, hσ_o, c_o, hc_o, n_o, hopen⟩ :=
    sync_open_test_at_C_loc M.sync (ε / 2) (by linarith)
  obtain ⟨p_w, hp_w, σ_w, hσ_w, n_w, hwind⟩ :=
    sync_winding_test_proof M.sync 1 zero_lt_one
  let σ₀ : ℝ := min σ_o σ_w
  have hσ₀ : 0 < σ₀ := lt_min hσ_o hσ_w
  obtain ⟨β₀, hβ₀_pos, hβ₀⟩ := M.hnoiseStd_vanish σ₀ hσ₀
  refine ⟨β₀, hβ₀_pos, c_o ^ 2, by positivity, ?_⟩
  intro β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ₀_pos hβ
  have hβ_nonneg : 0 ≤ β := le_of_lt hβ_pos
  have hσ_le_o : M.noiseStd β ≤ σ_o := le_trans (hβ₀ β hβ) (min_le_left _ _)
  have hσ_le_w : M.noiseStd β ≤ σ_w := le_trans (hβ₀ β hβ) (min_le_right _ _)
  let lam : ℝ := min 1 (1 / (2 * M.C_MS * β))
  have hlam_pos : 0 < lam := lt_min zero_lt_one (by have := M.hC_MS_pos; positivity)
  have hlam_le_one : lam ≤ 1 := min_le_left _ _
  have hms_quad : -lam + M.C_MS * β * lam ^ 2 ≤ -(lam / 2) := by
    have h1 : M.C_MS * β * lam ≤ 1 / 2 := by
      calc
        M.C_MS * β * lam ≤ M.C_MS * β * (1 / (2 * M.C_MS * β)) := by
          have := M.hC_MS_pos
          gcongr
          exact min_le_right _ _
        _ = 1 / 2 := by
          have := M.hC_MS_pos
          field_simp
    nlinarith
  have hms_exp : ∀ d : ℕ,
      Real.exp (-lam * Real.log (1 + (d : ℝ)) + M.C_MS * β * lam ^ 2 * Real.log (1 + (d : ℝ))) ≤
        1 * (1 + (d : ℝ)) ^ (-(lam / 2)) := by
    intro d
    have h1d_ge : (1 : ℝ) ≤ 1 + (d : ℝ) := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      linarith
    have h1d_pos : (0 : ℝ) < 1 + (d : ℝ) := lt_of_lt_of_le zero_lt_one h1d_ge
    have hlog_nonneg : 0 ≤ Real.log (1 + (d : ℝ)) := Real.log_nonneg h1d_ge
    rw [one_mul, Real.rpow_def_of_pos h1d_pos]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hms_quad hlog_nonneg
    linarith
  refine ⟨1, zero_lt_one, lam / 2, by positivity, max n_o n_w, ?_, ?_⟩
  · intro n _ hn
    have hno : n_o ≤ n := le_trans (le_max_left _ _) hn
    have hnw : n_w ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨?_, ?_⟩
    · obtain ⟨W, w, _, _, hw_ge, hexp⟩ :=
        hwind n 0 (zeroErasureMaskLaw n) (M.noiseStd β) (le_of_lt hp_w)
          (M.hnoiseStd_nonneg β) hσ_le_w hnw
      have hIn := M.hIn_ge_winding n β W w hβ_nonneg hexp
      have habs : (1 / 2 : ℝ) ≤ |w| := le_trans hw_ge (le_abs_self w)
      have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      have h1 : Real.pi ≤ 2 * Real.pi * |w| := by nlinarith
      have hsq : Real.pi ^ 2 ≤ (2 * Real.pi * |w|) ^ 2 := by nlinarith
      exact le_trans hsq hIn
    · intro a b
      refine ⟨?_, ?_⟩
      · obtain ⟨U, u, _, _, hu_ge, hexp⟩ :=
          hopen n 0 (zeroErasureMaskLaw n) (M.noiseStd β) (le_of_lt hp_o)
            (M.hnoiseStd_nonneg β) hσ_le_o hno a b
        have hC := M.hCbarTorus_ge_sync n β a b U u hβ_nonneg hexp
        have hX_pos : (0 : ℝ) < 1 + (torusSupDist a b : ℝ) := by positivity
        have hsq : (c_o * (1 + (torusSupDist a b : ℝ)) ^ (-(ε / 2))) ^ 2 ≤ u ^ 2 := by
          have hpos : 0 ≤ c_o * (1 + (torusSupDist a b : ℝ)) ^ (-(ε / 2)) := by positivity
          nlinarith
        have hrpow : ((1 + (torusSupDist a b : ℝ)) ^ (-(ε / 2))) ^ 2 =
            (1 + (torusSupDist a b : ℝ)) ^ (-ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hX_pos)]
          congr 1; push_cast; ring
        calc
          c_o ^ 2 * (1 + (torusSupDist a b : ℝ)) ^ (-ε)
            = (c_o * (1 + (torusSupDist a b : ℝ)) ^ (-(ε / 2))) ^ 2 := by
              rw [mul_pow, hrpow]
          _ ≤ u ^ 2 := hsq
          _ ≤ M.CbarTorus n β a b := hC
      · exact le_trans (M.hCbarTorus_ms n β a b lam hβ_pos hlam_pos hlam_le_one)
          (hms_exp (torusSupDist a b))
  · intro a b
    let d : ℕ := max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))
    have hd_cast : (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ) = (d : ℝ) := by
      dsimp [d]
      simp [Nat.cast_max]
    have hbdd : BddAbove (Set.range (fun L => M.CbarBox L β a b)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨L, rfl⟩
      dsimp only
      rw [M.hCbarBox_sq]
      have h0 := M.hcorrL2Box_nonneg L β a b
      have h1 := M.hcorrL2Box_le_one L β a b
      nlinarith
    refine ⟨?_, ?_⟩
    · let Ma : ℕ := max (Int.natAbs a.1) (Int.natAbs a.2)
      let Mb : ℕ := max (Int.natAbs b.1) (Int.natAbs b.2)
      let L : ℕ := max (Nat.floor ((Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2) + 1) (Mb + 1)
      have hL_gt_ball : (Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2 < (L : ℝ) := by
        have h1 : (Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2 <
            ((Nat.floor ((Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2) + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        have hnat_L : Nat.floor ((Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2) + 1 ≤ L :=
          le_max_left _ _
        have h2 : ((Nat.floor ((Ma : ℝ) + M.sync.C_loc * (1 + (d : ℝ)) + 2) + 1 : ℕ) : ℝ) ≤ (L : ℝ) :=
          Nat.cast_le.mpr hnat_L
        linarith
      have hL_gt_b : (Mb : ℝ) < (L : ℝ) := by
        have hnat : Mb < L := lt_of_lt_of_le (Nat.lt_succ_self Mb) (le_max_right _ _)
        exact_mod_cast hnat
      let n : ℕ := max (max n_o (4 * L + 1)) (2 * d + 2)
      have hn_pos : 0 < n := by omega
      have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
      have hn_ge_no : n_o ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
      have hL_lt_n4 : (L : ℝ) < (n : ℝ) / 4 := by
        have hnat : 4 * L < n := by omega
        have hreal : (4 * L : ℝ) < (n : ℝ) := by exact_mod_cast hnat
        linarith
      have h2d_lt_n : 2 * d < n := by omega
      let a' : TorusVert n := (0, 0)
      let b' : TorusVert n := (((b.1 - a.1 : ℤ) : ZMod n), ((b.2 - a.2 : ℤ) : ZMod n))
      have hcong1 : ((b.1 - a.1 : ℤ) : ZMod n) = b'.1 - a'.1 := by simp [a', b']
      have hcong2 : ((b.2 - a.2 : ℤ) : ZMod n) = b'.2 - a'.2 := by simp [a', b']
      have hdist_eq : d = torusSupDist a' b' := by
        have h1_abs : (b.1 - a.1).natAbs = (a.1 - b.1).natAbs := by
          have : b.1 - a.1 = -(a.1 - b.1) := by ring
          rw [this, Int.natAbs_neg]
        have h2_abs : (b.2 - a.2).natAbs = (a.2 - b.2).natAbs := by
          have : b.2 - a.2 = -(a.2 - b.2) := by ring
          rw [this, Int.natAbs_neg]
        have h1_lt : 2 * (b.1 - a.1).natAbs < n := by
          have : (b.1 - a.1).natAbs ≤ d := by
            rw [h1_abs]; exact le_max_left _ _
          omega
        have h2_lt : 2 * (b.2 - a.2).natAbs < n := by
          have : (b.2 - a.2).natAbs ≤ d := by
            rw [h2_abs]; exact le_max_right _ _
          omega
        dsimp [torusSupDist, a', b', d]
        rw [circDist_zero_int (b.1 - a.1) h1_lt, circDist_zero_int (b.2 - a.2) h2_lt,
          h1_abs, h2_abs]
      obtain ⟨U, u, _, hloc, hu_ge, hexp⟩ :=
        hopen n 0 (zeroErasureMaskLaw n) (M.noiseStd β) (le_of_lt hp_o)
          (M.hnoiseStd_nonneg β) hσ_le_o hn_ge_no a' b'
      have hMa_cast : (max (Int.natAbs a.1) (Int.natAbs a.2) : ℝ) = (Ma : ℝ) := by
        dsimp [Ma]; simp [Nat.cast_max]
      have hMb_cast : (max (Int.natAbs b.1) (Int.natAbs b.2) : ℝ) = (Mb : ℝ) := by
        dsimp [Mb]; simp [Nat.cast_max]
      have hL_gt_ball' : (max (Int.natAbs a.1) (Int.natAbs a.2) : ℝ) +
          M.sync.C_loc * (1 + (torusSupDist a' b' : ℝ)) + 2 < (L : ℝ) := by
        rw [hMa_cast, ← hdist_eq]; exact hL_gt_ball
      have hL_gt_b' : (max (Int.natAbs b.1) (Int.natAbs b.2) : ℝ) < (L : ℝ) := by
        rw [hMb_cast]; exact hL_gt_b
      have hbox_ge : u ^ 2 ≤ M.CbarBox L β a b :=
        M.hCbarBox_ge_torus β a b n a' b' L hβ_nonneg hcong1 hcong2 hdist_eq
          hL_gt_ball' hL_gt_b' hL_lt_n4 U u hloc hexp
      have hX_pos : (0 : ℝ) < 1 + (d : ℝ) := by positivity
      have hu_ge' : c_o * (1 + (d : ℝ)) ^ (-(ε / 2)) ≤ u := by
        rw [hdist_eq]; exact hu_ge
      have hsq : c_o ^ 2 * (1 + (d : ℝ)) ^ (-ε) ≤ u ^ 2 := by
        have hpos : 0 ≤ c_o * (1 + (d : ℝ)) ^ (-(ε / 2)) := by positivity
        have hrpow : ((1 + (d : ℝ)) ^ (-(ε / 2))) ^ 2 = (1 + (d : ℝ)) ^ (-ε) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hX_pos)]
          congr 1; push_cast; ring
        calc
          c_o ^ 2 * (1 + (d : ℝ)) ^ (-ε)
            = (c_o * (1 + (d : ℝ)) ^ (-(ε / 2))) ^ 2 := by rw [mul_pow, hrpow]
          _ ≤ u ^ 2 := by nlinarith
      rw [hd_cast]
      exact le_trans hsq (le_trans hbox_ge (le_ciSup hbdd L))
    · rw [hd_cast]
      refine ciSup_le (fun L => ?_)
      have hms := M.hCbarBox_ms L β a b lam hβ_pos hlam_pos hlam_le_one
      rw [hd_cast] at hms
      exact le_trans hms (hms_exp d)

private lemma pow_four_le_exp {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    x ^ 4 ≤ (4 / c) ^ 4 * Real.exp (c * x) := by
  have h1 : c * x / 4 ≤ Real.exp (c * x / 4) := by
    have := Real.add_one_le_exp (c * x / 4)
    linarith
  have h4 : (c * x / 4) ^ 4 ≤ (Real.exp (c * x / 4)) ^ 4 := by gcongr
  rw [← Real.exp_nat_mul] at h4
  have hmul : (4 : ℕ) * (c * x / 4) = c * x := by push_cast; ring
  rw [hmul] at h4
  have hlhs : (c * x / 4) ^ 4 = (c / 4) ^ 4 * x ^ 4 := by ring
  rw [hlhs] at h4
  have hinv := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (4 / c) ^ 4)
  have hcancel : (4 / c) ^ 4 * ((c / 4) ^ 4 * x ^ 4) = x ^ 4 := by field_simp
  rw [hcancel] at hinv
  exact hinv

/-- Proof of Corollary 10.1(c): high-temperature exponential decay on the Nishimori line. -/
theorem nishimori_high_temp_bounds_proof (M : NishimoriModel) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
        (∀ (n : ℕ) [NeZero n],
          M.I_n n β ≤ C * Real.exp (-c * (n : ℝ)) ∧
          ∀ a b : TorusVert n,
            M.CbarTorus n β a b ≤ C * Real.exp (-c * (torusSupDist a b : ℝ))) ∧
        (∀ a b : ℤ × ℤ,
          M.CbarInf β a b ≤
            C * Real.exp (-c * (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ))) := by
  refine ⟨1 / 32, by norm_num, ?_⟩
  intro β hβ_pos hβ_le
  have hr_pos : 0 < 16 * β := by linarith
  have hr_le : 16 * β ≤ 1 / 2 := by linarith
  have hr_lt_one : 16 * β < 1 := by linarith
  have hdenom : (1 / 2 : ℝ) ≤ 1 - 16 * β := by linarith
  have hinv_denom : 1 / (1 - 16 * β) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  let c₁ : ℝ := -Real.log (16 * β)
  have hc₁_pos : 0 < c₁ := by
    dsimp [c₁]
    have hlog : Real.log (16 * β) < 0 := Real.log_neg hr_pos hr_lt_one
    linarith
  let c : ℝ := c₁ / 2
  have hc_pos : 0 < c := by positivity
  let C : ℝ := max 2 (2 * M.C_score * (4 / c) ^ 4)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_pow : ∀ k : ℕ, (16 * β) ^ k = Real.exp (-c₁ * (k : ℝ)) := by
    intro k
    rw [← Real.exp_log hr_pos, ← Real.exp_nat_mul]
    congr 1
    dsimp [c₁]
    ring
  have hexp_mono : ∀ k : ℕ, (16 * β) ^ k / (1 - 16 * β) ≤ C * Real.exp (-c * (k : ℝ)) := by
    intro k
    have hdiv : (16 * β) ^ k / (1 - 16 * β) ≤ 2 * (16 * β) ^ k := by
      rw [div_eq_mul_one_div]
      calc
        (16 * β) ^ k * (1 / (1 - 16 * β)) ≤ (16 * β) ^ k * 2 :=
          mul_le_mul_of_nonneg_left hinv_denom (pow_nonneg (le_of_lt hr_pos) k)
        _ = 2 * (16 * β) ^ k := by ring
    have he : Real.exp (-c₁ * (k : ℝ)) ≤ Real.exp (-c * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [c]
      nlinarith
    calc
      (16 * β) ^ k / (1 - 16 * β) ≤ 2 * Real.exp (-c₁ * (k : ℝ)) := by
        rw [← hr_pow k]; exact hdiv
      _ ≤ 2 * Real.exp (-c * (k : ℝ)) := by gcongr
      _ ≤ C * Real.exp (-c * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _))
  refine ⟨C, hC_pos, c, hc_pos, ?_, ?_⟩
  · intro n _
    refine ⟨?_, ?_⟩
    · have hIn := M.hhigh_In n β hβ_pos hr_lt_one
      have hdiv : (16 * β) ^ n / (1 - 16 * β) ≤ 2 * Real.exp (-c₁ * (n : ℝ)) := by
        rw [← hr_pow n, div_eq_mul_one_div]
        calc
          (16 * β) ^ n * (1 / (1 - 16 * β)) ≤ (16 * β) ^ n * 2 :=
            mul_le_mul_of_nonneg_left hinv_denom (pow_nonneg (le_of_lt hr_pos) n)
          _ = 2 * (16 * β) ^ n := by ring
      have hn4 := pow_four_le_exp hc_pos (Nat.cast_nonneg n)
      calc
        M.I_n n β ≤ M.C_score * (n : ℝ) ^ 4 * ((16 * β) ^ n / (1 - 16 * β)) := hIn
        _ ≤ M.C_score * ((4 / c) ^ 4 * Real.exp (c * (n : ℝ))) *
              (2 * Real.exp (-c₁ * (n : ℝ))) := by
            have hCsc := le_of_lt M.hC_score_pos
            have h1 : M.C_score * (n : ℝ) ^ 4 ≤ M.C_score * ((4 / c) ^ 4 * Real.exp (c * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hn4 hCsc
            exact mul_le_mul h1 hdiv (by positivity) (by positivity)
        _ = (2 * M.C_score * (4 / c) ^ 4) * (Real.exp (c * (n : ℝ)) * Real.exp (-c₁ * (n : ℝ))) := by
            ring
        _ = (2 * M.C_score * (4 / c) ^ 4) * Real.exp (-c * (n : ℝ)) := by
            rw [← Real.exp_add]
            congr 2
            dsimp [c]; ring
        _ ≤ C * Real.exp (-c * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (le_of_lt (Real.exp_pos _))
    · intro a b
      exact le_trans (M.hhigh_CbarTorus n β a b hβ_pos hr_lt_one)
        (hexp_mono (torusSupDist a b))
  · intro a b
    let d : ℕ := max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))
    have hd_cast : (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ) = (d : ℝ) := by
      dsimp [d]
      simp [Nat.cast_max]
    rw [hd_cast]
    refine ciSup_le (fun L => ?_)
    exact le_trans (M.hhigh_CbarBox L β a b hβ_pos hr_lt_one) (hexp_mono d)

end BoseGas2D
