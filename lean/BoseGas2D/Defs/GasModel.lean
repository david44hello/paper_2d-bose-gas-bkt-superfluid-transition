-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
public import BoseGas2D.Defs.Measurement

@[expose] public section
noncomputable section

namespace BoseGas2D

/-- Dilute logarithmic parameter `ℓ = log(1 / ρ)`. -/
def ell (ρ : ℝ) : ℝ := Real.log (1 / ρ)

/-- Dilute energy scale `u = ρ / ℓ`. -/
def energyScale (ρ : ℝ) : ℝ := ρ / ell ρ

/-- Low-temperature upper endpoint `ρ / (ℓ log ℓ)` from Theorem 1.1(a). -/
def lowTempEndpoint (ρ : ℝ) : ℝ := ρ / (ell ρ * Real.log (ell ρ))

/-- High-temperature lower endpoint `4πρ / (log ℓ - log log ℓ - C_*)` from Theorem 1.1(b) and Prop. 9.1. -/
def highTempEndpoint (C_star ρ : ℝ) : ℝ :=
  4 * Real.pi * ρ / (Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star)

/-- Admissible dilute density range: `0 < ρ₀ < e^{-e}` and `log ℓ - log log ℓ - C_* > 1` on `(0, ρ₀)`. -/
def ValidDiluteRange (C_star ρ₀ : ℝ) : Prop :=
  0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      1 < Real.log (ell ρ) - Real.log (Real.log (ell ρ)) - C_star

/-- Repulsive radial finite-range potential metadata (allowing `+∞`, including hard disks). -/
structure RepulsivePotential where
  range : ℝ
  hrange_pos : 0 < range
  /-- Positive-area minorant level and area certifying positive scattering length. -/
  minorantLevel : ℝ
  hminorant_pos : 0 < minorantLevel
  minorantArea : ℝ
  hminorantArea_pos : 0 < minorantArea

/-- Input package for canonical free-energy and kinetic-energy bounds (Proposition 7.1). -/
structure GasEnergyInput where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_small : ρ < Real.exp (-Real.exp 1)
  T : ℝ
  hT_pos : 0 < T
  V : ℝ
  hV_pos : 0 < V
  N : ℕ
  hN_pos : 1 ≤ N
  hN_low : ρ / 2 ≤ (N : ℝ) / V
  hN_high : (N : ℝ) / V ≤ 2 * ρ
  /-- Canonical free energy `F_j^{(-W)}` for `j` particles in bounded nonnegative field `-W`. -/
  F : (W : ℝ) → ℕ → ℝ
  hF0 : ∀ W, F W 0 = 0
  /-- Expected total kinetic energy in the unperturbed `N`-particle Gibbs state. -/
  kinEnergy : ℝ
  hkin_nonneg : 0 ≤ kinEnergy
  /-- Particle-insertion variational upper bound constant `C_ins`. -/
  C_ins : ℝ
  hC_ins_pos : 1 ≤ C_ins
  /-- Variational particle-insertion bound (7.1) for bounded `W ≥ 0`, `1 ≤ j ≤ 4ρV`, `R > 0`. -/
  hinc : ∀ (W : ℝ) (j : ℕ) (R : ℝ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * ρ * V → 0 < R →
    F W j - F W (j - 1) ≤ C_ins * energyScale ρ + R + T * Real.log (C_ins * ρ / R)
  /-- Neumann square lower bound + ideal Bose entropy bound at low temperature (`T ≤ ρ / (ℓ log ℓ)`). -/
  c_low : ℝ
  hc_low_pos : 0 < c_low
  hFN_lower : T ≤ lowTempEndpoint ρ → c_low * energyScale ρ * (N : ℝ) ≤ F 0 N
  /-- Monotonicity of `F_j / j` from strong subadditivity of entropy and variational principle. -/
  hF_ratio_mono : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ j₂ →
    F 0 j₁ / (j₁ : ℝ) ≤ F 0 j₂ / (j₂ : ℝ)
  /-- Entropy-kinetic inequality (7.3) with half kinetic energy reserved. -/
  C_ent : ℝ
  hC_ent_pos : 0 < C_ent
  hkin_from_F : (1 / 2 : ℝ) * kinEnergy ≤ F 0 N + C_ent * T * ((N : ℝ) + V * (V⁻¹ + T))

/-- Input package for simultaneous cell-count and isolation bounds (Lemma 7.2). -/
structure GasCountsInput where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_small : ρ < Real.exp (-Real.exp 1)
  T : ℝ
  hT_pos : 0 < T
  hT_low : T ≤ lowTempEndpoint ρ
  N : ℕ
  /-- Cell side `s` and expected particles per cell `m = ρ s²`. -/
  s : ℝ
  hs_pos : 0 < s
  m : ℝ
  hm_eq : m = ρ * s ^ 2
  hm_pos : 0 < m
  /-- Expected cell count `E_{j,-W} n_U` for `j ≤ N` and `l ≥ 1` cells (area `|U| = l s²`). -/
  meanCount : ℕ → ℝ → ℕ → ℝ
  /-- Log exponential moment `g_l(λ) = log E exp(2 λ n_{φ_U})` and shortage `f_0(λ) = -log E exp(-2 λ n_φ)`. -/
  logExpMom : ℕ → ℝ → ℝ
  shortLog : ℕ → ℝ → ℝ
  /-- Tail probabilities for upper count (`> b_+ m`), lower count (`< b_- m`), and nonisolated count. -/
  upperTail : ℝ → ℕ → ℝ
  lowerTail : ℝ → ℕ → ℝ
  nonIsoTail : ℝ → ℝ → ℕ → ℝ
  /-- Mean bound from the 2D coloring inequality (7.6) (adapted from OpenAI [DU, Lemma 4.1]), for `j ≤ N`. -/
  C_mean : ℝ
  hC_mean_pos : 0 < C_mean
  hmean_from_cost : ∀ (j : ℕ) (W : ℝ) (l : ℕ), j ≤ N → 0 ≤ W → W ≤ energyScale ρ → 1 ≤ l →
    meanCount j W l ≤ C_mean * ρ * ((l : ℝ) * s ^ 2)
  /-- Derivative bound `(log M_G)'(λ) = 2 E_G n_{φ_U} ≤ 2 C_mean ρ |U|` on `[0, 1/2]`. -/
  hlogExpMom_zero : ∀ l : ℕ, 1 ≤ l → logExpMom l 0 = 0
  hlogExpMom_cont : ∀ l : ℕ, 1 ≤ l → ContinuousOn (logExpMom l) (Set.Icc 0 (1 / 2))
  hlogExpMom_diff : ∀ l : ℕ, 1 ≤ l → DifferentiableOn ℝ (logExpMom l) (Set.Ioo 0 (1 / 2))
  hlogExpMom_deriv : ∀ l : ℕ, 1 ≤ l → ∀ lam ∈ Set.Ioo (0 : ℝ) (1 / 2),
    deriv (logExpMom l) lam ≤ 2 * C_mean * ρ * ((l : ℝ) * s ^ 2)
  hupper_markov : ∀ (b_plus : ℝ) (l : ℕ), 0 < b_plus → 1 ≤ l →
    upperTail b_plus l ≤ Real.exp (logExpMom l (1 / 2) - b_plus * m * (l : ℝ))
  /-- Shortage differential inequality `C_s u f_0'(λ) + T f_0(λ) ≥ c_s u ρ |U|` on `[0, 1]`. -/
  C_s : ℝ
  hCs_pos : 0 < C_s
  c_s : ℝ
  hcs_pos : 0 < c_s
  hshort_zero : ∀ l : ℕ, 1 ≤ l → shortLog l 0 = 0
  hshort_mono : ∀ l : ℕ, 1 ≤ l → MonotoneOn (shortLog l) (Set.Icc 0 1)
  hshort_cont : ∀ l : ℕ, 1 ≤ l → ContinuousOn (shortLog l) (Set.Icc 0 1)
  hshort_diff : ∀ l : ℕ, 1 ≤ l → DifferentiableOn ℝ (shortLog l) (Set.Ioo 0 1)
  hshort_diff_ineq : ∀ l : ℕ, 1 ≤ l → ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    c_s * energyScale ρ * ρ * ((l : ℝ) * s ^ 2) ≤
      C_s * energyScale ρ * deriv (shortLog l) lam + T * shortLog l lam
  hlower_markov : ∀ (b_minus : ℝ) (l : ℕ), 0 < b_minus → 1 ≤ l →
    lowerTail b_minus l ≤ Real.exp (2 * b_minus * m * (l : ℝ) - shortLog l 1)
  /-- Isolation tilt differential bound yielding `E_G Q ≤ C ζ² ρ |U|` for `r = ζ / √ρ`. -/
  hnonIso_tilt : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ζ₀ > 0, ∃ c_iso > 0, ∃ C_iso > 0,
    ∀ ζ, 0 < ζ → ζ ≤ ζ₀ → ∀ l : ℕ, 1 ≤ l →
      nonIsoTail ε₀ ζ l ≤ C_iso * Real.exp (-c_iso * ζ * m * (l : ℝ) / Real.sqrt (ell ρ))

/-- Input package for short-arm visit bounds (Lemma 7.3), with fixed `λ ≥ 1` chosen before `B` and `ρ`. -/
structure GasVisitsInput where
  m : ℝ
  hm_pos : 0 < m
  a₀ : ℝ
  ha₀_pos : 0 < a₀
  q : ℝ
  hq_pos : 0 < q
  /-- Fixed exponential tilt parameter `λ ≥ 1` chosen in terms of `q` before `B` and `ρ`. -/
  lam : ℝ
  hlam_ge_one : 1 ≤ lam
  /-- Failure probability of `l` prescribed distinct cells under the visit test. -/
  failProb : ℕ → ℝ
  /-- Exponential moments of long-visitor count `J_1` and irregular-visitor count `J_2`
  from the colored trace comparison adapted from OpenAI [DU, Section 6 & Lemma 6.2]. -/
  mgfLong : ℕ → ℝ
  mgfIrreg : ℕ → ℝ
  η_irr : ℝ
  hlong_bound : ∀ l : ℕ, 1 ≤ l → mgfLong l ≤ Real.exp ((a₀ / 8) * m * (l : ℝ))
  hirreg_bound : ∀ l : ℕ, 1 ≤ l → mgfIrreg l ≤ Real.exp (η_irr * (l : ℝ))
  /-- Union bound split: all `l` cells failing implies `J_1 ≥ a₀ m l / 4` or `J_2 ≥ l / 4` on one of 2 sides. -/
  hfail_split : ∀ l : ℕ, 1 ≤ l →
    failProb l ≤ 2 * Real.exp (-(a₀ / 4) * m * (l : ℝ)) * mgfLong l
      + 2 * Real.exp (-lam * ((l : ℝ) / 4)) * mgfIrreg l
  hm_large : Real.exp (-(a₀ / 8) * m) ≤ q / 4
  hlam_large : Real.exp (η_irr - lam / 4) ≤ q / 4

/-- Input package for survival against a frozen environment (Lemma 7.4). -/
structure GasReserveInput where
  m : ℝ
  hm_pos : 0 < m
  q : ℝ
  hq_pos : 0 < q
  ν : ℝ
  hν_pos : 0 < ν
  b_minus : ℝ
  hb_minus_pos : 0 < b_minus
  /-- Bad-cell probability for `l` specified cells. -/
  badSetProb : ℕ → ℝ
  /-- Number of candidate pairs in a good cell and average survival loss `1 - k / g_δ`. -/
  candCount : ℝ
  hcand_lower : b_minus * m / 2 ≤ candCount
  avgLoss : ℝ
  havgLoss_nonneg : 0 ≤ avgLoss
  havgLoss_small : avgLoss ≤ ν / 4
  /-- Surviving good-pair count and Markov survival bound from `avgLoss`. -/
  goodPairCount : ℝ
  hgood_markov : (1 - 2 * avgLoss / ν) * candCount ≤ goodPairCount
  hbad_union : ∀ l : ℕ, 1 ≤ l → badSetProb l ≤ q ^ l
  /-- Monotonicity of kernel ratio `k / g_δ` when obstacles are removed from `L`. -/
  kernelRatio : Finset ℕ → ℝ
  hkernel_antitone : ∀ L₁ L₂ : Finset ℕ, L₁ ⊆ L₂ → kernelRatio L₂ ≤ kernelRatio L₁

/-- Input package for extraction and readout of independent currents (Proposition 8.1),
preserving the Section 8.5 conditioning order (`F_0`, `F`, `B`, `Ξ`), the integrated
positive expansion [Price, Sec. 9], and the `a = b` retention factor `(1 - p)(1 - 2^{-M}) ≥ 1/4`. -/
structure GasReadoutInput (n : ℕ) [NeZero n] where
  M : ℕ
  hM_pos : 1 ≤ M
  p : ℝ
  hp_pos : 0 < p
  hp_lt : p < 1 / 2
  ρ : ℝ
  hρ_pos : 0 < ρ
  /-- Common extracted edge mask law shared across all displacements `z`. -/
  maskLaw : MaskLaw (TorusEdge n) p
  /-- Marking parameter `α = J_* / m` and common-set area `A_0 = (1 - τ) s²` (`1 / (α A_0) ≥ ρ / J_*`). -/
  J_star : ℝ
  hJ_star_pos : 0 < J_star
  α : ℝ
  hα_pos : 0 < α
  A₀ : ℝ
  hA₀_pos : 0 < A₀
  halpha_A0 : ρ / J_star ≤ 1 / (α * A₀)
  /-- Winding variance `Var(W_1)` and one-particle density matrix `γ(z)`. -/
  varW1 : ℝ
  gamma : (ℝ × ℝ) → ℝ
  /-- Cell side `s` and rounding map from displacement `z` to torus cell index `b`. -/
  s : ℝ
  hs_pos : 0 < s
  roundCell : (ℝ × ℝ) → TorusVert n
  /-- Extracted random mask deletion bound on `k` edges from the four-cause bound. -/
  missingEdgeProb : ℕ → ℝ
  causeProb : Fin 4 → ℕ → ℝ
  hcause_small : ∀ (i : Fin 4) (k : ℕ), 1 ≤ k → causeProb i k ≤ (p / 4) ^ k
  hmissing_union : ∀ k : ℕ, 1 ≤ k → missingEdgeProb k ≤ ∑ i : Fin 4, causeProb i k
  /-- Extracted current statistics `E Var(H | D, M)` and `E ∑_d √(p_d p_{d+s_{ab}})`. -/
  condVarH : ℝ
  affinityAB : TorusVert n → TorusVert n → ℝ
  haffinity_nonneg : ∀ a b, 0 ≤ affinityAB a b
  /-- Conditioning chain (Section 8.5, citing [Three, Lemma 4.1]):
  first fix named positions `F` (leaving both bijections hidden), then reveal `B, D`:
  `Var(W_1) ≥ E Var(X | F) ≥ E Var(X | F, B, D) = E Var(H | D, M)`. -/
  varX_given_F : ℝ
  varX_given_FBD : ℝ
  hvar_step1 : varX_given_F ≤ varW1
  hvar_step2 : varX_given_FBD ≤ varX_given_F
  hvar_step3 : condVarH = varX_given_FBD
  /-- Off-diagonal and same-cell Hellinger overlap (8.5)–(8.6) (adapted from [Price, Sec. 9 & (70)]):
  integrating `x` over cell `a` gives `s² γ(z) ≥ (1 / (α A_0)) * overlapArea(z) * retentionFactor * affinity(0, b)`
  with `overlapArea ≥ s² / 8` and `retentionFactor ≥ (1 - p)(1 - 2^{-M})` (covering `a = b` and `a ≠ b`). -/
  overlapArea : (ℝ × ℝ) → ℝ
  hoverlap_lower : ∀ z : ℝ × ℝ, s ^ 2 / 8 ≤ overlapArea z
  retentionFactor : ℝ
  hretention_lower : (1 - p) * (1 - (2 : ℝ) ^ (-(M : ℤ))) ≤ retentionFactor
  hhellinger_int : ∀ z : ℝ × ℝ,
    (1 / (α * A₀)) * overlapArea z * retentionFactor * affinityAB (0, 0) (roundCell z) ≤
      s ^ 2 * gamma z

/-- Input package for fixed-volume removal of the bounded potential cutoff (Lemma 8.2). -/
structure GasCutoffInput where
  /-- Sequence of bounded-truncation quantities `v_m = min(v, m)`: partition function,
  superfluid fraction, and one-particle density matrix kernel at fixed `(N, L, T)`. -/
  Z_trunc : ℕ → ℝ
  fs_trunc : ℕ → ℝ
  gamma_trunc : ℕ → (ℝ × ℝ) → ℝ
  /-- Limiting quantities for the full nonnegative measurable interaction `v` (allowing `+∞`). -/
  Z_lim : ℝ
  fs_lim : ℝ
  gamma_lim : (ℝ × ℝ) → ℝ
  /-- Disjoint-ball packing lower bound uniform in `m`. -/
  z_floor : ℝ
  hz_floor_pos : 0 < z_floor
  hZ_lower : ∀ m : ℕ, z_floor ≤ Z_trunc m
  hZ_tendsto : Filter.Tendsto Z_trunc Filter.atTop (nhds Z_lim)
  hfs_tendsto : Filter.Tendsto fs_trunc Filter.atTop (nhds fs_lim)
  hgamma_tendsto : ∀ z : ℝ × ℝ,
    Filter.Tendsto (fun m => gamma_trunc m z) Filter.atTop (nhds (gamma_lim z))

/-- Input package for the canonical high-temperature renewal bound (Proposition 9.1),
restricted to the dilute large-volume window `(N : ℝ) ≤ 2 ρ V` so hard-core exclusions hold. -/
structure GasHotRenewalInput where
  /-- Uniform interaction constant `C_loss` in the cycle-insertion loss `Ck(βρ + log k)/ℓ`. -/
  C_loss : ℝ
  hC_loss_pos : 0 < C_loss
  /-- Large-temperature cutoff constant `C_0` from Proposition 7.1 (`T ≥ C_0 ρ`). -/
  C_0 : ℝ
  hC_0_pos : 1 ≤ C_0
  /-- Dilute upper density cap `ρ_dil < e^{-e}` where the hard-core disjoint-ball packing holds. -/
  ρ_dil : ℝ
  hρ_dil_pos : 0 < ρ_dil
  hρ_dil_small : ρ_dil < Real.exp (-Real.exp 1)
  /-- Canonical partition functions `Z(ρ, T, N, V, j)` for `0 ≤ j ≤ N`. -/
  Z : ℝ → ℝ → ℕ → ℝ → ℕ → ℝ
  hZ_pos : ∀ (ρ T : ℝ) (N : ℕ) (V : ℝ) (j : ℕ),
    0 < ρ → ρ < ρ_dil → 0 < T → 1 ≤ V → (N : ℝ) ≤ 2 * ρ * V → j ≤ N → 0 < Z ρ T N V j
  /-- Very-hot branch `T ≥ C_0 ρ`: Proposition 7.1 with `R = T` gives `F_j - F_{j-1} ≤ -T`,
  equivalently `Z_{j-1} / Z_j ≤ exp(-1)` in the dilute window. -/
  hvery_hot : ∀ (ρ T : ℝ) (N : ℕ) (V : ℝ) (j : ℕ),
    0 < ρ → ρ < ρ_dil → C_0 * ρ ≤ T → 1 ≤ V → (N : ℝ) ≤ 2 * ρ * V → 1 ≤ j → j ≤ N →
    Z ρ T N V (j - 1) ≤ Real.exp (-1) * Z ρ T N V j
  /-- Moderate high-temperature branch `T ≤ C_0 ρ` with `βρ ≤ log ℓ`:
  planar canonical cycle-insertion renewal inequality (9.9). -/
  hrenew : ∀ (ρ T : ℝ) (N : ℕ) (V : ℝ),
    0 < ρ → ρ < ρ_dil → 0 < T → T ≤ C_0 * ρ → (1 / T) * ρ ≤ Real.log (ell ρ) →
    1 ≤ V → (Nat.floor (ell ρ / Real.log (ell ρ)) : ℝ) * (1 / T) ≤ V → (N : ℝ) ≤ 2 * ρ * V →
    ∀ j : ℕ, 1 ≤ j → j ≤ N →
      ∑ k ∈ Finset.Icc 1 (min j (Nat.floor (ell ρ / Real.log (ell ρ)))),
        (V / (4 * Real.pi * (1 / T) * (N : ℝ) * (k : ℝ))) *
          max 0 (1 - C_loss * (k : ℝ) * ((1 / T) * ρ + Real.log (k : ℝ)) / ell ρ) *
          Z ρ T N V (j - k)
        ≤ Z ρ T N V j

/-- Full continuum 2D Bose gas model assembling Theorem 1.1(a), 1.1(b), and endpoint bounds
from a common measurement/readout bridge, spatial conjugation, and canonical renewal + chains. -/
structure GasMainInput where
  v : RepulsivePotential
  /-- Sample observables `f_s(ρ, T, N, L)` and `γ(ρ, T, N, L, x, x+z)` indexed by sample `(N, L)`. -/
  fs : ℝ → ℝ → ℕ → ℝ → ℝ
  gamma : ℝ → ℝ → ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ
  /-- Shortest torus Euclidean distance `|z|_L`. -/
  torusDist : ℝ → (ℝ × ℝ) → ℝ
  htorusDist_nonneg : ∀ L z, 0 ≤ torusDist L z
  htorusDist_le : ∀ L z, 0 < L → torusDist L z ≤ L
  /-- Realization of arbitrary distances up to `L / 2` on the torus of side `L`. -/
  htorusDist_attains : ∀ L d : ℝ, 0 < L → 0 ≤ d → d ≤ L / 2 →
    ∃ z : ℝ × ℝ, torusDist L z = d
  hfs_nonneg : ∀ ρ T N L, 0 ≤ fs ρ T N L
  hgamma_nonneg : ∀ ρ T N L x z, 0 ≤ gamma ρ T N L x z
  hgamma_trans_inv : ∀ ρ T N L x₁ x₂ z, gamma ρ T N L x₁ z = gamma ρ T N L x₂ z
  /-- Underlying canonical renewal input for Proposition 9.1. -/
  hotRenewal : GasHotRenewalInput
  /-- Common measurement model supplying simultaneous `(M, p, c)` for Proposition 6.1. -/
  meas : MeasurementModel
  /-- Dilute low-temperature upper density cap `ρ_low < e^{-e}` and sample-size cutoff `L_min(ρ, T)`. -/
  ρ_low : ℝ
  hρ_low_pos : 0 < ρ_low
  hρ_low_small : ρ_low < Real.exp (-Real.exp 1)
  L_min : ℝ → ℝ → ℝ
  hL_min_pos : ∀ ρ T, 0 < ρ → 0 < T → 0 < L_min ρ T
  /-- Winding variance `Var(W_1)` and Pollock–Ceperley identity `f_s = (L² T / (2 N)) Var(W_1)`. -/
  varW1 : ℝ → ℝ → ℕ → ℝ → ℝ
  hfs_pc : ∀ ρ T N L, 0 < L → 1 ≤ N →
    fs ρ T N L = (L ^ 2 * T / (2 * (N : ℝ))) * varW1 ρ T N L
  /-- Common cell grid side `s(ρ, T)` and readout bridge (Propositions 6.1 & 8.1) at low temperature:
  for any fixed `(M, p)` with `1 ≤ M`, `0 < p < 1/2`, sufficiently dilute samples supply a common
  mask law `μ` on a grid of side `n ≥ n₀` with `Var(W_1) ≥ condVar` and `γ(z) ≥ c_read ρ affinity(0, b)`
  where the rounded cell distance satisfies `torusSupDist 0 b ≤ |z|_L / s + 1`. -/
  hlow_bridge : ∀ (M : ℕ) (p : ℝ), 1 ≤ M → 0 < p → p < 1 / 2 → ∀ n₀ : ℕ,
    ∃ ρ_M > 0, ρ_M ≤ ρ_low ∧
      ∀ ρ T, 0 < ρ → ρ < ρ_M → 0 < T → T ≤ lowTempEndpoint ρ →
        ∃ s > 0, ∃ c_read > 0, ∃ L_br > 0,
          ∀ (N : ℕ) (L : ℝ), L_br ≤ L → ρ / 2 ≤ (N : ℝ) / L ^ 2 → (N : ℝ) / L ^ 2 ≤ 2 * ρ →
            ∃ (n : ℕ) (_ : NeZero n) (μ : MaskLaw (TorusEdge n) p),
              n₀ ≤ n ∧
              meas.condVar n M p μ ≤ varW1 ρ T N L ∧
              ∀ x z, ∃ b : TorusVert n,
                (torusSupDist (0, 0) b : ℝ) ≤ torusDist L z / s + 1 ∧
                c_read * ρ * meas.affinity n M p μ (0, 0) b ≤ gamma ρ T N L x z
  /-- Low-temperature spatial-conjugation cell-average upper bound (Section 9.2):
  for small `0 < λ ≤ λ_max`, combining the conjugated trace bound with the `K_0 log(1+d)`
  occupation cutoff and Lipschitz continuity gives
  `γ(z)³ ≤ C_lip (1 + K₀ log(1+d)) (1+d)^{-λ + C_conj (ρ/T) λ²} + C_sec (1+d)^{-K₀/2}`. -/
  hlow_gamma_conj : ∀ ρ T, 0 < ρ → ρ < ρ_low → 0 < T → T ≤ lowTempEndpoint ρ →
    ∃ C_conj > 0, ∃ lam_max : ℝ, 0 < lam_max ∧ lam_max ≤ 1 ∧
      ∃ C_lip > 0, ∃ C_sec > 0, ∃ C_bd > 0, ∃ K₀ : ℝ, 0 < K₀ ∧
      ∀ (N : ℕ) (L : ℝ), L_min ρ T ≤ L → ρ / 2 ≤ (N : ℝ) / L ^ 2 → (N : ℝ) / L ^ 2 ≤ 2 * ρ →
      ∀ x z,
        gamma ρ T N L x z ≤ C_bd ∧
        ∀ lam : ℝ, 0 < lam → lam ≤ lam_max →
          (gamma ρ T N L x z) ^ 3 ≤
            C_lip * (1 + K₀ * Real.log (1 + torusDist L z)) *
              (1 + torusDist L z) ^ (-lam + C_conj * (ρ / T) * lam ^ 2)
            + C_sec * (1 + torusDist L z) ^ (-(K₀ / 2))
  /-- High-temperature permutation-chain raw sum upper bounds (Section 9.4):
  given `Z_{N-k}/Z_N ≤ C_r exp(-μ k)` for `1 ≤ k ≤ N`, after absorbing the periodic image sum
  into half of the Gaussian exponent (`(x/2)² / (4 k β)` -> rate `√(μ T / 2) / 2`), `f_s` and `γ`
  are bounded by the finite chain sums fed directly into `gaussian_chain_exponential_decay`. -/
  hhigh_chain_sums : ∀ ρ T C_r μ,
    0 < ρ → 0 < T → 0 < C_r → 0 < μ →
    ∃ C_g > 0, ∀ (N : ℕ) (L : ℝ), 1 ≤ L → ρ / 2 ≤ (N : ℝ) / L ^ 2 → (N : ℝ) / L ^ 2 ≤ 2 * ρ →
      (∀ k : ℕ, 1 ≤ k → k ≤ N → hotRenewal.Z ρ T N (L ^ 2) (N - k) / hotRenewal.Z ρ T N (L ^ 2) N
        ≤ C_r * Real.exp (-μ * (k : ℝ))) →
      fs ρ T N L ≤ C_g * L ^ 4 *
        ∑ k ∈ Finset.Icc 1 N,
          Real.exp (-μ * (k : ℝ)) * Real.exp (-(L / 2) ^ 2 / (4 * (k : ℝ) * (1 / T))) ∧
      ∀ x z, gamma ρ T N L x z ≤ C_g *
        ∑ k ∈ Finset.Icc 1 N,
          Real.exp (-μ * (k : ℝ)) * Real.exp (-(torusDist L z / 2) ^ 2 / (4 * (k : ℝ) * (1 / T)))

/-- Low-temperature BKT superfluid/algebraic regime predicate at fixed `(ρ, T)` from Section 1,
allowing arbitrary positive lower and upper power-law exponents uniform in large samples. -/
def InLowTempRegime (G : GasMainInput) (ρ T : ℝ) : Prop :=
  0 < T ∧
  ∃ c_f : ℝ, 0 < c_f ∧ ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ α_lo : ℝ, 0 < α_lo ∧
    ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ ν : ℝ, 0 < ν ∧
    ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
    ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
      c_f * T / ρ ≤ G.fs ρ T N L ∧
      ∀ x z, c_lo * (1 + G.torusDist L z) ^ (-α_lo) ≤ G.gamma ρ T N L x z ∧
             G.gamma ρ T N L x z ≤ C_hi * (1 + G.torusDist L z) ^ (-ν)

/-- High-temperature normal/exponential regime predicate at fixed `(ρ, T)` from Section 1. -/
def InHighTempRegime (G : GasMainInput) (ρ T : ℝ) : Prop :=
  0 < T ∧
  ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ c_exp : ℝ, 0 < c_exp ∧ ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
    ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
      G.fs ρ T N L ≤ C_hi * Real.exp (-c_exp * L) ∧
      ∀ x z, G.gamma ρ T N L x z ≤ C_hi * Real.exp (-c_exp * G.torusDist L z)

/-- Lower transition endpoint `T_-(ρ)` defined in Section 1. -/
def TMinus (G : GasMainInput) (ρ : ℝ) : ℝ :=
  sSup { t : ℝ | 0 < t ∧ ∀ T, 0 < T → T < t → InLowTempRegime G ρ T }

/-- Upper transition endpoint `T_+(ρ)` defined in Section 1. -/
def TPlus (G : GasMainInput) (ρ : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ ∀ T, t < T → InHighTempRegime G ρ T }

end BoseGas2D
