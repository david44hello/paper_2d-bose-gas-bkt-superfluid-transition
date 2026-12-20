-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
public import BoseGas2D.Defs.Sync

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Zero-erasure deterministic mask law (`p = 0`, all edges retained with probability `1`). -/
def zeroErasureMaskLaw (n : ℕ) [NeZero n] : MaskLaw (TorusEdge n) 0 where
  prob m := if m = fun _ => false then 1 else 0
  prob_nonneg m := by split_ifs <;> norm_num
  prob_sum_one := by simp
  p_nonneg := le_rfl
  dominates S := by
    by_cases hS : S = ∅
    · subst hS
      simp [monomialProd]
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hcard : 0 < S.card := Finset.card_pos.mpr ⟨e, he⟩
      have hprod : monomialProd S (fun _ => false) = 0 := by
        unfold monomialProd
        exact Finset.prod_eq_zero he (by simp)
      have hsum : (∑ m : TorusEdge n → Bool,
          (if m = fun _ => false then (1 : ℝ) else 0) * monomialProd S m) = 0 := by
        simp [hprod]
      rw [hsum]
      exact pow_nonneg le_rfl _

/-- Input package for the disordered planar XY model on the Nishimori line (Corollary 10.1).
Nonnegativity and monotonicity in `β` are derived from the squared projection/score
representations and conditional-expectation contraction under Brownian exit-angle convolution. -/
structure NishimoriModel where
  /-- Disorder-averaged two-point correlation `C̄_{ab}` on the torus of side `n`. -/
  CbarTorus : ∀ (n : ℕ) [NeZero n], ℝ → TorusVert n → TorusVert n → ℝ
  /-- Disorder-averaged two-point correlation `C̄_{ab}` on the centered free box `[-L, L]^2 ∩ ℤ²`. -/
  CbarBox : ℕ → ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  /-- Dimensionless averaged twist curvature `I_n(β)` on the torus of side `n`. -/
  I_n : ∀ (n : ℕ) [NeZero n], ℝ → ℝ
  /-- Squared-norm representation (`C̄ = E |C_{ab}(Y)|²`, `I_n = E |score|²`) via L² norms. -/
  corrL2Torus : ∀ (n : ℕ) [NeZero n], ℝ → TorusVert n → TorusVert n → ℝ
  corrL2Box : ℕ → ℝ → (ℤ × ℤ) → (ℤ × ℤ) → ℝ
  scoreL2Torus : ∀ (n : ℕ) [NeZero n], ℝ → ℝ
  hCbarTorus_sq : ∀ (n : ℕ) [NeZero n] β a b, CbarTorus n β a b = (corrL2Torus n β a b) ^ 2
  hCbarBox_sq : ∀ L β a b, CbarBox L β a b = (corrL2Box L β a b) ^ 2
  hIn_sq : ∀ (n : ℕ) [NeZero n] β, I_n n β = (scoreL2Torus n β) ^ 2
  hcorrL2Torus_nonneg : ∀ (n : ℕ) [NeZero n] β a b, 0 ≤ corrL2Torus n β a b
  hcorrL2Torus_le_one : ∀ (n : ℕ) [NeZero n] β a b, corrL2Torus n β a b ≤ 1
  hcorrL2Box_nonneg : ∀ L β a b, 0 ≤ corrL2Box L β a b
  hcorrL2Box_le_one : ∀ L β a b, corrL2Box L β a b ≤ 1
  hscoreL2_nonneg : ∀ (n : ℕ) [NeZero n] β, 0 ≤ scoreL2Torus n β
  /-- Free-box projection monotonicity in box size `L` (adding observations increases `‖E[·|Y]‖₂`). -/
  hcorrL2Box_mono_L : ∀ β a b L₁ L₂, 0 ≤ β → L₁ ≤ L₂ → corrL2Box L₁ β a b ≤ corrL2Box L₂ β a b
  /-- Brownian exit-angle convolution contraction (`w_{β₁} = w_{β₂} * ν`): conditional expectation
  contracts L² norms of both the spin posterior mean and the score for `0 ≤ β₁ ≤ β₂`. -/
  hcorrL2Torus_contract : ∀ (n : ℕ) [NeZero n] a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
    corrL2Torus n β₁ a b ≤ corrL2Torus n β₂ a b
  hcorrL2Box_contract : ∀ L a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
    corrL2Box L β₁ a b ≤ corrL2Box L β₂ a b
  hscoreL2_contract : ∀ (n : ℕ) [NeZero n] β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
    scoreL2Torus n β₁ ≤ scoreL2Torus n β₂
  /-- Underlying synchronization model with zero erasures (`p = 0`) and noise `σ(β) → 0` as `β → ∞`. -/
  sync : SyncModel
  noiseStd : ℝ → ℝ
  hnoiseStd_nonneg : ∀ β, 0 ≤ noiseStd β
  hnoiseStd_vanish : ∀ σ₀ > 0, ∃ β₀ > 0, ∀ β ≥ β₀, noiseStd β ≤ σ₀
  /-- Nishimori projection lower bound: `C̄_{ab} = E|C_{ab}(Y)|² ≥ |E U_{ab} e(-(θ_b-θ_a))|²`. -/
  hCbarTorus_ge_sync : ∀ (n : ℕ) [NeZero n] β (a b : TorusVert n) (U : SyncTest n) (u : ℝ),
    0 ≤ β →
    (∀ θ, sync.expect n 0 (zeroErasureMaskLaw n) (noiseStd β) θ 0 U =
      (u : ℂ) * eTurn (θ b - θ a)) →
    u ^ 2 ≤ CbarTorus n β a b
  /-- Local embedding into large free boxes `[-L, L]^2` containing both `a`, `b`, and the entire
  observation ball `B_{C_loc(1 + D)}(a)` (with edge margin `+ 2`), matching BOTH the exact
  displacement `b - a` modulo `n` AND the exact sup distance `dist(a, b) = torusSupDist a' b'`. -/
  hCbarBox_ge_torus : ∀ β (a b : ℤ × ℤ) (n : ℕ) [NeZero n] (a' b' : TorusVert n) (L : ℕ),
    0 ≤ β →
    ((b.1 - a.1 : ℤ) : ZMod n) = b'.1 - a'.1 →
    ((b.2 - a.2 : ℤ) : ZMod n) = b'.2 - a'.2 →
    max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) = torusSupDist a' b' →
    (max (Int.natAbs a.1) (Int.natAbs a.2) : ℝ) +
      sync.C_loc * (1 + (torusSupDist a' b' : ℝ)) + 2 < (L : ℝ) →
    (max (Int.natAbs b.1) (Int.natAbs b.2) : ℝ) < (L : ℝ) →
    (L : ℝ) < (n : ℝ) / 4 →
    ∀ (U : SyncTest n) (u : ℝ),
      (∀ Y₁ Y₂ m₁ m₂, (∀ e, (torusSupDist (edgeSrc e) a' : ℝ) ≤
        sync.C_loc * (1 + (torusSupDist a' b' : ℝ)) → Y₁ e = Y₂ e ∧ m₁ e = m₂ e) →
        U.eval Y₁ m₁ = U.eval Y₂ m₂) →
      (∀ θ, sync.expect n 0 (zeroErasureMaskLaw n) (noiseStd β) θ 0 U =
        (u : ℂ) * eTurn (θ b' - θ a')) →
      u ^ 2 ≤ CbarBox L β a b
  /-- Disordered McBryan–Spencer contour-shift upper bound proved in Section 10:
  with `f_x = λ log(1 + min(d, dist(a,x)))`, `|C_{ab}(ω)| ≤ exp(-λ log(1+d) + C_MS β λ² log(1+d))`. -/
  C_MS : ℝ
  hC_MS_pos : 0 < C_MS
  hCbarTorus_ms : ∀ (n : ℕ) [NeZero n] β (a b : TorusVert n) (lam : ℝ),
    0 < β → 0 < lam → lam ≤ 1 →
    CbarTorus n β a b ≤
      Real.exp (-lam * Real.log (1 + (torusSupDist a b : ℝ))
        + C_MS * β * lam ^ 2 * Real.log (1 + (torusSupDist a b : ℝ)))
  hCbarBox_ms : ∀ L β (a b : ℤ × ℤ) (lam : ℝ),
    0 < β → 0 < lam → lam ≤ 1 →
    CbarBox L β a b ≤
      Real.exp (-lam * Real.log (1 + (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ))
        + C_MS * β * lam ^ 2 *
          Real.log (1 + (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ)))
  /-- Fisher-information Cauchy–Schwarz bound: `|∂_t E W|_{t=0}| = 2π|w| ≤ √(I_n(β))`. -/
  hIn_ge_winding : ∀ (n : ℕ) [NeZero n] β (W : SyncTest n) (w : ℝ),
    0 ≤ β →
    (∀ θ t, sync.expect n 0 (zeroErasureMaskLaw n) (noiseStd β) θ t W = (w : ℂ) * eTurn t) →
    (2 * Real.pi * |w|) ^ 2 ≤ I_n n β
  /-- Small-`β` active-edge decomposition (`w_β = (1 - 4β) + 4β g_β`):
  path count `∑_{j ≥ d} (16β)^j` and winding cycle count `C_score n⁴ ∑_{j ≥ n} (16β)^j`. -/
  C_score : ℝ
  hC_score_pos : 0 < C_score
  hhigh_CbarTorus : ∀ (n : ℕ) [NeZero n] β (a b : TorusVert n),
    0 < β → 16 * β < 1 →
    CbarTorus n β a b ≤ (16 * β) ^ (torusSupDist a b) / (1 - 16 * β)
  hhigh_CbarBox : ∀ L β (a b : ℤ × ℤ),
    0 < β → 16 * β < 1 →
    CbarBox L β a b ≤
      (16 * β) ^ (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2))) / (1 - 16 * β)
  hhigh_In : ∀ (n : ℕ) [NeZero n] β,
    0 < β → 16 * β < 1 →
    I_n n β ≤ C_score * (n : ℝ) ^ 4 * ((16 * β) ^ n / (1 - 16 * β))

/-- Free-box thermodynamic limit `C̄_∞(β, a, b) = sup_L C̄_L(β, a, b)`. -/
def NishimoriModel.CbarInf (M : NishimoriModel) (β : ℝ) (a b : ℤ × ℤ) : ℝ :=
  ⨆ L : ℕ, M.CbarBox L β a b

end BoseGas2D
