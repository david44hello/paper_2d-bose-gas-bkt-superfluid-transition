-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import BoseGas2D.Defs.Discrete
public import BoseGas2D.Defs.Sync
public import BoseGas2D.Defs.Measurement
public import BoseGas2D.Defs.GasModel
public import BoseGas2D.Defs.Nishimori
import BoseGas2D.Proofs.MaskCost
import BoseGas2D.Proofs.SyncCore
import BoseGas2D.Proofs.Measurement
import BoseGas2D.Proofs.Nishimori
import BoseGas2D.Proofs.GasUnconditional
import BoseGas2D.Proofs.GasBounds
import BoseGas2D.Proofs.GasMain

@[expose] public section
noncomputable section

namespace BoseGas2D

open Filter Topology

/-- Theorem 1.1(a): low-temperature superfluid stiffness and pointwise two-sided
inverse-power correlation bounds for each fixed sufficiently small density and
each fixed positive temperature `0 < T ≤ ρ / (ℓ log ℓ)`. -/
theorem gas_low_temp_phase (G : GasMainInput) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < Real.exp (-Real.exp 1) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → 0 < T → T ≤ lowTempEndpoint ρ →
        ∃ c_lo : ℝ, 0 < c_lo ∧ ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ ν : ℝ, 0 < ν ∧
          ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
          ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
            c * T / ρ ≤ G.fs ρ T N L ∧
            ∀ x z, c_lo * (1 + G.torusDist L z) ^ (-(1 / 2 : ℝ)) ≤ G.gamma ρ T N L x z ∧
                   G.gamma ρ T N L x z ≤ C_hi * (1 + G.torusDist L z) ^ (-ν) :=
  gas_low_temp_phase_proof G (measurement_current_bounds_proof G.meas (1 / 2) (by norm_num))

/-- Theorem 1.1(b): high-temperature exponential decay of superfluid stiffness
in system size `L` and of one-particle correlations in torus distance `|z|_L`
for `T ≥ 4πρ / (log ℓ - log log ℓ - C_*)`. -/
theorem gas_high_temp_phase (G : GasMainInput) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → highTempEndpoint C_star ρ ≤ T →
        ∃ C_hi : ℝ, 0 < C_hi ∧ ∃ c_exp : ℝ, 0 < c_exp ∧
          ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
          ∀ (N : ℕ) (L : ℝ), L₀ ≤ L → |(N : ℝ) / L ^ 2 - ρ| ≤ δ_dens →
            0 ≤ G.fs ρ T N L ∧
            G.fs ρ T N L ≤ C_hi * Real.exp (-c_exp * L) ∧
            ∀ x z, 0 ≤ G.gamma ρ T N L x z ∧
                   G.gamma ρ T N L x z ≤ C_hi * Real.exp (-c_exp * G.torusDist L z) :=
  gas_high_temp_phase_proof G

/-- Qualitative transition endpoint bounds following Theorem 1.1:
`0 < ρ/(ℓ log ℓ) ≤ T_-(ρ) ≤ T_+(ρ) ≤ 4πρ/(log ℓ - log log ℓ - C_*) < ∞`
and `limsup_{ρ ↓ 0} T_+(ρ) log ℓ / (4πρ) ≤ 1`. -/
theorem gas_endpoint_bounds (G : GasMainInput) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        0 < lowTempEndpoint ρ ∧
        lowTempEndpoint ρ ≤ TMinus G ρ ∧
        TMinus G ρ ≤ TPlus G ρ ∧
        TPlus G ρ ≤ highTempEndpoint C_star ρ) ∧
      Filter.limsup (fun ρ => TPlus G ρ * Real.log (ell ρ) / (4 * Real.pi * ρ))
        (nhdsWithin 0 (Set.Ioi 0)) ≤ 1 :=
  gas_endpoint_bounds_proof G (gas_low_temp_phase G)

/-- Theorem 2.1(1): two-dimensional synchronization winding test `W` (periodic mod `1`,
modulus `≤ 1`, gradient-invariant, twist-equivariant) with real expectation `w ≥ 1/2`,
uniform over every deletion-dominated mask law `μ : MaskLaw (TorusEdge n) p`. -/
theorem sync_winding_test (S : SyncModel) (α : ℝ) (hα : 0 < α) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (p : ℝ) (μ : MaskLaw (TorusEdge n) p) (σ : ℝ),
        p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ → n₀ ≤ n →
        ∃ (W : SyncTest n) (w : ℝ),
          (∀ Y φ m, W.eval (fun e => Y e + gradField φ e) m = W.eval Y m) ∧
          (∀ Y t' m, W.eval (fun e => Y e + t' * twistField n e) m = eTurn t' * W.eval Y m) ∧
          (1 / 2 : ℝ) ≤ w ∧
          ∀ θ t, S.expect n p μ σ θ t W = (w : ℂ) * eTurn t :=
  sync_winding_test_proof S α hα

/-- Theorem 2.1(2): two-dimensional synchronization local open two-point test `U_{ab}`
(periodic mod `1`, modulus `≤ 1`, gradient-equivariant by `e(φ_b - φ_a)`, depending only
on observations and mask in a ball of radius `C(1 + D)` about `a`) with real expectation
`u ≥ c (1 + D)^{-α}` at `t = 0`, uniform over every admissible mask law `μ`. -/
theorem sync_open_test (S : SyncModel) (α : ℝ) (hα : 0 < α) :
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
            ∀ θ, S.expect n p μ σ θ 0 U = (u : ℂ) * eTurn (θ b - θ a) :=
  sync_open_test_proof S α hα

/-- Lemma 3.1: one step of local integer-curl correction (`dE^+ - k^+ = v^+`,
vote probability bound, next-scale error-cost bound (3.1), and zero residual charge
away from local errors). -/
theorem local_correction_step {n : ℕ} [NeZero n] (I : LocalCorrectionInput n) :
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
      I.kNext w = 0) :=
  local_correction_step_proof I

/-- Lemma 4.1: multiscale iteration in a random environment giving `A_j^* ≤ ε r_j^{-H}`
and uniform averaged noise cost `≤ C_{B, C_0} (σ + √p + √ε)` at every available scale. -/
theorem scale_iteration (S : ScaleIterationInput) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ p₀ : ℝ, 0 < p₀ ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧
        ∀ p σ : ℝ, 0 ≤ p → p ≤ p₀ → 0 ≤ σ → σ ≤ σ₀ →
          ∀ j : ℕ,
            S.Astar η p σ j ≤ ε * ((4 * (2048 : ℝ) ^ j) ^ (-S.H)) ∧
            S.noiseCost η p σ j ≤ S.C_B * S.C_0 * (σ + Real.sqrt p + Real.sqrt ε) :=
  scale_iteration_proof S

/-- Lemma 5.1: product estimate across shells proving `Z_{m+1} ≥ t₀ Z_m` and
`Z_{m+1} ≥ t₀^{m+1}` for sufficiently small `δ > 0` depending ONLY on `K` and `t₀`
(uniformly over every shell horizon `m₀` and every `ShellProductInput K t₀ δ`). -/
theorem shell_product_bound (K : ℕ) (hK : 2 ≤ K) (t₀ : ℝ) (ht₀_low : 3 / 4 < t₀)
    (ht₀_high : t₀ < 1) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ (S : ShellProductInput K t₀ δ) (m : ℕ), m ≤ S.m₀ →
        t₀ * S.Z m ≤ S.Z (m + 1) ∧ t₀ ^ (m + 1) ≤ S.Z (m + 1) :=
  shell_product_bound_proof K hK t₀ ht₀_low ht₀_high

/-- Proposition 6.1: simultaneous choice of `(M, p, c, n₀)` (with `1 ≤ M`, `0 < p < 1/2`, `c > 0`)
such that for all `n ≥ n₀` and every deletion-dominated mask law `μ : MaskLaw (TorusEdge n) p`,
both the overlap affinity lower bound (6.1) and the conditional horizontal-transport variance
bound (6.2) (`≥ 1 / (4π²)`) hold simultaneously. -/
theorem measurement_current_bounds (M_mod : MeasurementModel) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧ ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (n : ℕ) [NeZero n] (μ : MaskLaw (TorusEdge n) p), n₀ ≤ n →
        (∀ a b : TorusVert n,
          c * (1 + (torusSupDist a b : ℝ)) ^ (-ε) ≤ M_mod.affinity n M p μ a b) ∧
        (1 / (4 * Real.pi ^ 2) ≤ M_mod.condVar n M p μ) ∧
        (c ≤ M_mod.condVar n M p μ) :=
  measurement_current_bounds_proof M_mod ε hε

/-- Proposition 7.1: canonical particle-insertion increment (7.1), low-temperature
increment `≤ (2 C_ins + 2) u` (uniform in samples), lower free-energy bounds
`F_N ≥ c u N` and `F_{N+k} ≥ F_N + c u k`, and expected total kinetic energy bound
`≤ 2 (2 C_ins + 2 + 4 C_ent) u N` uniform in `(N, V)`. -/
theorem gas_energy_bounds (E : GasEnergyInput) :
    (∀ (W : ℝ) (j : ℕ) (R : ℝ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * E.ρ * E.V → 0 < R →
      E.F W j - E.F W (j - 1) ≤ E.C_ins * energyScale E.ρ + R + E.T * Real.log (E.C_ins * E.ρ / R)) ∧
    (E.T ≤ lowTempEndpoint E.ρ →
      (∀ (W : ℝ) (j : ℕ), 0 ≤ W → 1 ≤ j → (j : ℝ) ≤ 4 * E.ρ * E.V →
        E.F W j - E.F W (j - 1) ≤ (2 * E.C_ins + 2) * energyScale E.ρ) ∧
      E.c_low * energyScale E.ρ * (E.N : ℝ) ≤ E.F 0 E.N ∧
      (∀ k : ℕ, E.F 0 E.N + E.c_low * energyScale E.ρ * (k : ℝ) ≤ E.F 0 (E.N + k)) ∧
      E.kinEnergy ≤ 2 * (2 * E.C_ins + 2 + 4 * E.C_ent) * energyScale E.ρ * (E.N : ℝ)) :=
  gas_energy_bounds_proof E

/-- Lemma 7.2: simultaneous cell-count mean (`j ≤ N`), exponential moment (derived by
integrating `(log M_G)'` on `[0, 1/2]`), upper/lower count tail bounds (derived from the
shortage differential inequality on `[0, 1]`), and nonisolated-particle tail bound. -/
theorem gas_counts_bounds (G : GasCountsInput) :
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
        G.nonIsoTail ε₀ ζ l ≤ C_iso * Real.exp (-c_iso * ζ * G.m * (l : ℝ) / Real.sqrt (ell G.ρ))) :=
  gas_counts_bounds_proof G

/-- Lemma 7.3: simultaneous failure probability `≤ q^l` for `l` prescribed distinct
cells under the short-arm long-visitor and irregular-visitor tests at a fixed tilt `λ ≥ 1`. -/
theorem gas_visits_bound (V : GasVisitsInput) :
    ∀ l : ℕ, 1 ≤ l → V.failProb l ≤ V.q ^ l :=
  gas_visits_bound_proof V

/-- Lemma 7.4: supply of `≥ (b_- / 4) m` surviving isolated pairs per good cell with
simultaneous bad-cell probability `≤ q^l` and kernel monotonicity under obstacle removal. -/
theorem gas_reserve_pairs (R : GasReserveInput) :
    (∀ l : ℕ, 1 ≤ l → R.badSetProb l ≤ R.q ^ l) ∧
    (R.b_minus / 4) * R.m ≤ R.goodPairCount ∧
    (∀ L₁ L₂ : Finset ℕ, L₁ ⊆ L₂ → R.kernelRatio L₂ ≤ R.kernelRatio L₁) :=
  gas_reserve_pairs_proof R

/-- Proposition 8.1: extraction of an edge mask with deletion bound `p^k`,
winding variance lower bound (8.1), and pointwise density-matrix affinity bound (8.2)
with explicit uniform readout constant `1 / (32 J_*)` covering both `a ≠ b` and `a = b`. -/
theorem gas_readout {n : ℕ} [NeZero n] (R : GasReadoutInput n) :
    (∀ k : ℕ, 1 ≤ k → R.missingEdgeProb k ≤ R.p ^ k) ∧
    R.condVarH ≤ R.varW1 ∧
    (∀ z : ℝ × ℝ, (1 / (32 * R.J_star)) * R.ρ * R.affinityAB (0, 0) (R.roundCell z) ≤ R.gamma z) :=
  gas_readout_proof R

/-- Lemma 8.2: fixed-volume passage of uniform closed-interval bounds on bounded potential
truncations `f_s, γ` to the full nonnegative measurable interaction (including hard disks)
with strictly positive limiting partition function `Z_lim > 0`. -/
theorem gas_cutoff_removal (C : GasCutoffInput) :
    0 < C.Z_lim ∧
    (∀ a b : ℝ, (∀ m : ℕ, a ≤ C.fs_trunc m ∧ C.fs_trunc m ≤ b) →
      a ≤ C.fs_lim ∧ C.fs_lim ≤ b) ∧
    (∀ (z : ℝ × ℝ) (a b : ℝ), (∀ m : ℕ, a ≤ C.gamma_trunc m z ∧ C.gamma_trunc m z ≤ b) →
      a ≤ C.gamma_lim z ∧ C.gamma_lim z ≤ b) :=
  gas_cutoff_removal_proof C

/-- Proposition 9.1: canonical high-temperature partition function ratio bound
`Z_{N-k}/Z_N ≤ C_{ρ,T} exp(-c_{ρ,T} k)` for `1 ≤ k ≤ N` above the leading dilute scale
`4πρ / (log ℓ - log log ℓ - C_*)` (including equality). -/
theorem gas_high_temp_ratio (H : GasHotRenewalInput) :
    ∃ C_star : ℝ, 0 < C_star ∧ ∃ ρ₀ : ℝ, ValidDiluteRange C_star ρ₀ ∧
      ∀ ρ T : ℝ, 0 < ρ → ρ < ρ₀ → highTempEndpoint C_star ρ ≤ T →
        ∃ δ_dens : ℝ, 0 < δ_dens ∧ ∃ V₀ : ℝ, 0 < V₀ ∧ ∃ C_rt : ℝ, 0 < C_rt ∧ ∃ c_rt : ℝ, 0 < c_rt ∧
          ∀ (N : ℕ) (V : ℝ), V₀ ≤ V → |(N : ℝ) / V - ρ| ≤ δ_dens →
            ∀ k : ℕ, 1 ≤ k → k ≤ N →
              H.Z ρ T N V (N - k) / H.Z ρ T N V N ≤ C_rt * Real.exp (-c_rt * (k : ℝ)) :=
  gas_high_temp_ratio_proof H

/-- Corollary 10.1(a): nonnegativity and monotonicity in `β ≥ 0` for `C̄_{ab}` (on tori
and in the centered free-box limit) and for torus twist curvature `I_n(β)`, plus existence
of the centered free-box thermodynamic limit of `C̄_{ab}` for all `β ≥ 0`. -/
theorem nishimori_monotone_and_limit (M : NishimoriModel) :
    (∀ (n : ℕ) [NeZero n] a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.CbarTorus n β₁ a b ∧ M.CbarTorus n β₁ a b ≤ M.CbarTorus n β₂ a b) ∧
    (∀ β : ℝ, 0 ≤ β → ∀ a b,
      Filter.Tendsto (fun L => M.CbarBox L β a b) Filter.atTop (nhds (M.CbarInf β a b))) ∧
    (∀ a b β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.CbarInf β₁ a b ∧ M.CbarInf β₁ a b ≤ M.CbarInf β₂ a b) ∧
    (∀ (n : ℕ) [NeZero n] β₁ β₂, 0 ≤ β₁ → β₁ ≤ β₂ →
      0 ≤ M.I_n n β₁ ∧ M.I_n n β₁ ≤ M.I_n n β₂) :=
  nishimori_monotone_and_limit_proof M

/-- Corollary 10.1(b): low-temperature two-sided inverse-power correlation bounds
on tori and in the free-box limit, and strictly positive twist curvature `I_n(β) ≥ π²`. -/
theorem nishimori_low_temp_bounds (M : NishimoriModel) (ε : ℝ) (hε : 0 < ε) :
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
            C_β * (1 + (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ)) ^ (-c_β)) :=
  nishimori_low_temp_bounds_proof M ε hε

/-- Corollary 10.1(c): high-temperature exponential decay of disorder-averaged
correlations (tori and free-box limit) and torus twist curvature on the Nishimori line
for sufficiently small `β > 0`. -/
theorem nishimori_high_temp_bounds (M : NishimoriModel) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β ≤ β₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
        (∀ (n : ℕ) [NeZero n],
          M.I_n n β ≤ C * Real.exp (-c * (n : ℝ)) ∧
          ∀ a b : TorusVert n,
            M.CbarTorus n β a b ≤ C * Real.exp (-c * (torusSupDist a b : ℝ))) ∧
        (∀ a b : ℤ × ℤ,
          M.CbarInf β a b ≤
            C * Real.exp (-c * (max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) : ℝ))) :=
  nishimori_high_temp_bounds_proof M

/-- Unconditional Section 4.1 monomial mask-cost tail inequality (4.1):
for `0 ≤ b_i ≤ 1` with `maskCost p b_i ≤ a` split into `K` disjoint-support classes,
`P(∑ b_i > z M) ≤ min(a / z, K exp(-z M / (2 K)))`. -/
theorem mask_cost_tail {E : Type*} [Fintype E] [DecidableEq E]
    {p a z : ℝ} {M K : ℕ} (μ : MaskLaw E p)
    (b : Fin M → (E → Bool) → ℝ)
    (supp : Fin M → Finset E)
    (cls : Fin M → Fin K)
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hb_nonneg : ∀ i m, 0 ≤ b i m)
    (hb_le_one : ∀ i m, b i m ≤ 1)
    (hb_dep : ∀ i, DependsOnlyOn (supp i) (b i))
    (hdisj : ∀ i j, i ≠ j → cls i = cls j → Disjoint (supp i) (supp j))
    (hcost : ∀ i, maskCost p (b i) ≤ a)
    (hz_pos : 0 < z) (hz_le : z ≤ 1)
    (ha_nonneg : 0 ≤ a)
    (ha_small : a ≤ z / (2 * (K : ℝ) * (Real.exp 1 - 1))) :
    μ.probEvent (fun m => z * (M : ℝ) < ∑ i : Fin M, b i m) ≤
      min (a / z) ((K : ℝ) * Real.exp (-z * (M : ℝ) / (2 * (K : ℝ)))) :=
  mask_cost_tail_proof μ b supp cls hK hM hb_nonneg hb_le_one hb_dep hdisj hcost hz_pos hz_le
    ha_nonneg ha_small

/-- Unconditional Section 9.3 canonical renewal decay theorem with UNIFORM constants
depending ONLY on `(K_star, δ, a₁_min)` (independent of `N`, `a`, and `Z`). -/
theorem canonical_renewal_decay (K_star : ℕ) (hK : 1 ≤ K_star) (δ a₁_min : ℝ)
    (hδ : 0 < δ) (ha1 : 0 < a₁_min) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (N : ℕ) (a Z : ℕ → ℝ),
        a₁_min ≤ a 1 →
        (∀ k, 0 ≤ a k) →
        1 + δ ≤ ∑ k ∈ Finset.Icc 1 K_star, a k →
        (∀ j ≤ N, 0 < Z j) →
        (∀ j, 1 ≤ j → j ≤ N →
          ∑ k ∈ Finset.Icc 1 (min j K_star), a k * Z (j - k) ≤ Z j) →
        ∀ j₀ i : ℕ, j₀ + i ≤ N →
          Z j₀ / Z (j₀ + i) ≤ C * Real.exp (-c * (i : ℝ)) :=
  canonical_renewal_decay_proof K_star hK δ a₁_min hδ ha1

/-- Unconditional Section 9.4 Gaussian chain exponential decay bound:
for `μ > 0`, `β > 0`, `x ≥ 0`, every `N : ℕ` satisfies
`∑_{k=1}^N exp(-μ k) exp(-x² / (4 k β)) ≤ (1 / (1 - exp(-μ / 2))) exp(-x √(μ / (2 β)))`. -/
theorem gaussian_chain_exponential_decay (μ β x : ℝ) (hμ : 0 < μ) (hβ : 0 < β) (hx : 0 ≤ x)
    (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-μ * (k : ℝ)) * Real.exp (-x ^ 2 / (4 * (k : ℝ) * β)) ≤
      (1 / (1 - Real.exp (-μ / 2))) * Real.exp (-x * Real.sqrt (μ / (2 * β))) :=
  gaussian_chain_exponential_decay_proof μ β x hμ hβ hx N

/-- Unconditional Section 9.2 spatial-conjugation to pointwise inverse-power decay:
if `0 ≤ γ ≤ C_bd` and for all small `0 < λ ≤ λ_max`,
`γ³ ≤ C_lip (1 + K₀ log(1+d)) (1+d)^{-λ + A λ²} + C_sec (1+d)^{-K₀/2}`,
then `γ ≤ C' (1+d)^{-ν}` for explicit positive `C', ν`. -/
theorem cell_avg_to_pointwise_power (A lam_max C_lip C_sec C_bd K₀ : ℝ)
    (hA : 0 < A) (hlam_pos : 0 < lam_max) (hlam_le : lam_max ≤ 1)
    (hClip : 0 < C_lip) (hCsec : 0 < C_sec) (hCbd : 0 < C_bd) (hK₀ : 0 < K₀) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ ν : ℝ, 0 < ν ∧ ∀ (d γ : ℝ), 0 ≤ d → 0 ≤ γ → γ ≤ C_bd →
      (∀ lam : ℝ, 0 < lam → lam ≤ lam_max →
        γ ^ 3 ≤ C_lip * (1 + K₀ * Real.log (1 + d)) * (1 + d) ^ (-lam + A * lam ^ 2)
          + C_sec * (1 + d) ^ (-(K₀ / 2))) →
      γ ≤ C' * (1 + d) ^ (-ν) :=
  cell_avg_to_pointwise_power_proof A lam_max C_lip C_sec C_bd K₀ hA hlam_pos hlam_le
    hClip hCsec hCbd hK₀

/-- Unconditional Section 10 McBryan–Spencer shell sum bound:
for `0 < λ ≤ 1` and `d : ℕ`, `∑_{j=0}^{d-1} (j + 1) (cosh(λ / (j + 1)) - 1) ≤
(cosh 1 - 1) λ² (1 + log(1 + d))`. -/
theorem mcbryan_spencer_shell_sum (lam : ℝ) (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (d : ℕ) :
    ∑ j ∈ Finset.range d, ((j : ℝ) + 1) * (Real.cosh (lam / ((j : ℝ) + 1)) - 1) ≤
      (Real.cosh 1 - 1) * lam ^ 2 * (1 + Real.log (1 + (d : ℝ))) :=
  mcbryan_spencer_shell_sum_proof lam hlam_pos hlam_le d

end BoseGas2D
