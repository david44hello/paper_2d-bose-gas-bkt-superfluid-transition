# What to read in this Lean 4 formalization

This guide explains the structure of the Lean 4 formalization of *Berezinskii–Kosterlitz–Thouless Superfluid Transition Proven for Dilute 2D Continuum Bose Gases*, which five core estimates are proved unconditionally from Mathlib, and which continuum, probabilistic, or cited inputs enter as explicit conditional hypotheses for the 19 paper-numbered targets.

## Scope and qualifications

- **Positive temperature and dilute density:** Theorem 1.1(a) (`BoseGas2D.gas_low_temp_phase`) establishes a strictly positive superfluid fraction lower bound `c T / ρ` (with `c = 1 / (16 π²)` independent of `ρ, T, N, L`) and pointwise two-sided inverse-power correlation bounds for each fixed sufficiently small density `ρ` and each fixed positive temperature `0 < T ≤ ρ / (ℓ log ℓ)`. It makes no claim about the limit `T ↓ 0`.
- **Strengthened high-temperature regime:** Theorem 1.1(b) (`BoseGas2D.gas_high_temp_phase`) and Proposition 9.1 (`BoseGas2D.gas_high_temp_ratio`) establish exponential decay of canonical partition function ratios `Z_{N-k}/Z_N` (`1 ≤ k ≤ N`), superfluid stiffness, and spatial correlations for `T ≥ 4πρ / (log ℓ - log log ℓ - C_*)` (including equality) with `log ℓ - log log ℓ - C_* > 1`.
- **Qualitative transition only:** `BoseGas2D.gas_endpoint_bounds` proves `0 < ρ / (ℓ log ℓ) ≤ T_-(ρ) ≤ T_+(ρ) ≤ 4πρ / (log ℓ - log log ℓ - C_*)` (with arbitrary positive lower and upper exponents allowed in the definition of `T_-(ρ)`) and `limsup_{ρ ↓ 0} T_+(ρ) log ℓ / (4πρ) ≤ 1`. It makes no claim of an exact critical temperature, equality of endpoints, exact decay exponents, or a universal jump. The prose remarks following Theorem 1.1 on `o(N)` constant-orbital occupancy and divergence of the correlation integral are not separately formalized.
- **Disorder average:** Corollary 10.1 (`BoseGas2D.nishimori_monotone_and_limit`, `nishimori_low_temp_bounds`, `nishimori_high_temp_bounds`) treats the disorder average `C̄_{ab}` (on tori and in the centered free-box limit `[-L, L]^2` for `β ≥ 0`) and torus averaged curvature `I_n(β)` of the planar `XY` model on the Nishimori line, motivated by Garban and Spencer (arXiv:2109.01617, Question 2). Comparison with non-centered exhaustions by inclusion sits outside the formal signature.
- **No custom axioms:** Every declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Continuum quantum many-body, Brownian path-integral, measure-theoretic, and cited analytic inputs enter solely as explicit structure hypotheses (`PROVED GIVEN`).

## Unconditional core theorems (5 rows, 3 standard axioms alone)

1. `BoseGas2D.mask_cost_tail` (Section 4.1, eq. (4.1)): monomial mask-cost dominance and disjoint-class exponential tail inequality `P(∑ b_i > z M) ≤ min(a / z, K exp(-z M / (2 K)))`.
2. `BoseGas2D.canonical_renewal_decay` (Section 9.3): exponential decay `Z_{j₀} / Z_{j₀ + i} ≤ C exp(-c i)` with uniform constants `C, c > 0` depending only on `(K_*, δ, a₁_min)`, independent of `N, a, Z`.
3. `BoseGas2D.gaussian_chain_exponential_decay` (Section 9.4): AM–GM and geometric chain sum bound `∑_{k=1}^N exp(-μ k) exp(-x² / (4 k β)) ≤ (1 / (1 - exp(-μ / 2))) exp(-x √(μ / (2 β)))`.
4. `BoseGas2D.cell_avg_to_pointwise_power` (Section 9.2): spatial-conjugation parameter optimization with logarithmic prefactor `(1 + K₀ log(1+d))` and discarded sector cutoff yielding pointwise inverse-power decay.
5. `BoseGas2D.mcbryan_spencer_shell_sum` (Section 10): McBryan–Spencer shell sum bound `∑_{j=0}^{d-1} (j + 1)(cosh(λ / (j + 1)) - 1) ≤ (cosh 1 - 1) λ² (1 + log(1 + d))`.

## Explicit analytic interfaces and residual premises (19 conditional rows)

- `LocalCorrectionInput`, `ScaleIterationInput`, `ShellProductInput`, `SyncModel` (`BoseGas2D/Defs/Sync.lean`):
  - `local_correction_step` (Lemma 3.1) deduces the update identity `v⁺ = dE⁺ - k⁺`, vote probability bound, next-scale error-cost bound (3.1), and clean-region vanishing from its local-error decomposition; construction of `c, J`, oddness, disjoint mask regions, transport support, and conditional-probability measurability remain external.
  - `scale_iteration` (Lemma 4.1) proves the multiscale induction `A_j^* ≤ ε r_j^{-H}` and uniform noise cost bound from the one-step mask-cost and transport variance recursions.
  - `shell_product_bound` (Lemma 5.1) proves the shell-product induction with threshold `δ₀` depending only on `K` and `t₀` (uniform over all horizons `m₀`) from the Section 5.2 word-expansion defect bound (with explicit integer division); the underlying word-expansion probability factorization sits in `ShellProductInput`.
  - `sync_winding_test` and `sync_open_test` (Theorem 2.1) enforce Borel measurability (`SyncTest.measurable_eval`), periodicity modulo `1`, modulus `≤ 1`, and universal quantification over deletion-dominated `MaskLaw` instances; continuous noise laws, conditional independence, and explicit test construction sit in `SyncModel`.
- `MeasurementModel` (`BoseGas2D/Defs/Measurement.lean`):
  - `measurement_current_bounds` (Proposition 6.1) deduces a single simultaneous `(M, p, c, n₀)` (`1 ≤ M`, `0 < p < 1/2`, variance `≥ 1 / (4π²)`) across all `MaskLaw` instances from `SyncModel` and the Section 6 Fourier-character and score bounds.
- `GasEnergyInput`, `GasCountsInput`, `GasVisitsInput`, `GasReserveInput`, `GasReadoutInput`, `GasCutoffInput`, `GasHotRenewalInput`, `GasMainInput` (`BoseGas2D/Defs/GasModel.lean`):
  - `RepulsivePotential` records three positive parameters; the physical potential, torus metric, and canonical observables are interpreted from the paper.
  - `gas_energy_bounds` (Proposition 7.1) proves the uniform low-temperature increment `≤ (2 C_ins + 2) u`, lower increment `F_{N+k} ≥ F_N + c u k`, and uniform kinetic bound `≤ 2(2 C_ins + 2 + 4 C_ent) u N` from the variational insertion bound (7.1), energy floor, monotonicity of `F_j / j`, and entropy bound (7.3).
  - `gas_counts_bounds` (Lemma 7.2) derives the exponential moment by MVT integration on `[0, 1/2]` and the lower/upper cell-count tails from the shortage differential inequality on `[0, 1]`, while taking the `j ≤ N` mean bound and isolation tilt tail as inputs (adapting the 3D coloring/tilt method of OpenAI, *A density-uniform condensate bound for dilute Bose gases*, Sept. 27, 2026, Lemma 4.1).
  - `gas_visits_bound` (Lemma 7.3) deduces the `q^l` simultaneous failure bound at a fixed tilt `λ ≥ 1` chosen before `B` and dilution (adapting the 3D colored trace comparison of OpenAI, Sept. 27, 2026, Section 6 & Lemma 6.2).
  - `gas_reserve_pairs` (Lemma 7.4) deduces the uniform surviving pair fraction `(b_- / 4) m` via Markov while taking the bad-set bound and obstacle-removal monotonicity as inputs; tube-return geometry sits outside the record.
  - `gas_readout` (Proposition 8.1) proves the four-cause `p^k` deletion bound, the Section 8.5 winding conditioning chain (citing D. Goel, Hexagon 2612.04103v1, Lemma 4.1), and the uniform `1 / (32 J_*)` density-matrix readout from the Hellinger overlap (rendered eqs. (8.4)–(8.5); citing L. Price, Hexagon 2612.00856v1, Section 9 & (70)) and the `(1 - p)(1 - 2^{-M}) ≥ 1/4` retention factor covering `a = b` and `a ≠ b`. Inside `GasReadoutInput`, `maskLaw` is carried as a field rather than equationally derived from the scalar thinning probabilities; `GasMainInput.hlow_bridge` separately connects the low-temperature theorem to `MeasurementModel` on a common `MaskLaw`.
  - `gas_cutoff_removal` (Lemma 8.2) proves fixed-volume passage of uniform closed-interval bounds for `f_s` and `γ` and strict positivity `Z_lim > 0` from scalar convergence and the disjoint-ball floor; general Gibbs-operator and winding-moment convergence sit outside `GasCutoffInput`.
  - `gas_high_temp_ratio` (Proposition 9.1) proves the strengthened canonical high-temperature ratio bound (including equality at `4πρ / (log ℓ - log log ℓ - C_*)` and `k = N`) by combining the harmonic-sum/loss cancellation with unconditional `canonical_renewal_decay` from the dilute-window planar cycle-insertion inequality (rendered eq. (9.7); adapted 2D planar renewal distinct from the 3D fixed-margin estimate in L. Price, Hexagon 2612.00856v1, Proposition 3).
  - `gas_low_temp_phase` and `gas_high_temp_phase` (Theorem 1.1(a)–(b)) assemble the low-temperature phase from `measurement_current_bounds`, Pollock–Ceperley (`Phys. Rev. B 36`, 1987), `hlow_bridge`, cell rounding, and `cell_avg_to_pointwise_power`, and assemble the high-temperature phase from `gas_high_temp_ratio` and `gaussian_chain_exponential_decay` (absorbing `L^4` into half the remaining rate after half is spent on torus images).
- `NishimoriModel` (`BoseGas2D/Defs/Nishimori.lean`):
  - `nishimori_monotone_and_limit`, `nishimori_low_temp_bounds`, and `nishimori_high_temp_bounds` (Corollary 10.1) deduce nonnegativity and `β`-monotonicity (`β ≥ 0`) from squared `L²` projection/score norms and Brownian exit-angle contraction, deduce the centered free-box limit and exact-displacement/sup-distance/ball-containment lower power from `sync_open_test`, deduce the upper power from the Section 10 disordered contour-shift inequality (following the contour-shift method of O. A. McBryan and T. Spencer, *Comm. Math. Phys.* 53, 1977), deduce `I_n(β) ≥ π²` from `sync_winding_test` and the Fisher-information identity, and deduce high-temperature exponential decay from the active-edge percolation decomposition.

## Verification summary

All 24 mapped declarations (5 unconditional core estimates and 19 conditional paper-numbered targets) were verified on Lean `v4.35.0` (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with Mathlib `v4.35.0` (`56a005855ea17e0b0958f73ec801ae140b0a1679`):

- **Clean build and axiom audit (`./scripts/check.sh` from empty):** exit `0` in `43.15 s`, peak RSS `2.79 GB` (`2,794,916 KB`), `2,351` Lake jobs, clean working tree. All 24 declarations in `CLAIM_MAP.tsv` and `PrintAxioms.lean` depend only on `propext`, `Classical.choice`, and `Quot.sound` (zero custom axioms, zero `sorry`).
- **Module declaration inventory:** 14/14 library modules built in `module` mode (`isModule = true`, zero missing `.olean`/`.olean.server`/`.olean.private` parts), totaling 821 safe constants and 0 `unsafe`/`partial` helpers.
- **Native kernel replay:** both `leanchecker` and `leanchecker-paranoid` passed on all 14 modules (exit `0`).
- **`lake comparator` (minimal mode against `comparator/Challenge.lean` and `comparator/comparator.json`):**
  - Standard mode (Lean default kernel + bundled `nanoda`): passed (`Your solution is okay!`).
  - `--paranoid` mode (Lean default kernel, Lean paranoid kernel, `lean4lean` over 27,677 declarations, `con-leche --verified` over 27,680 declarations, `con-ron --verified` over 27,680 declarations, and bundled `nanoda`): passed (`Your solution is okay!`).
  - Standalone `nanoda 0.4.32` run (Lean default kernel + standalone `nanoda 0.4.32`): passed (`Your solution is okay!`).
  - Counting modes separately from implementations (bundled `nanoda` and standalone `nanoda 0.4.32` are two runs of one implementation): all seven export-checker runs and both native kernel replay runs passed.
- **Source hygiene:** 15/15 Lean source files passed source-requirement inspection with 0 errors.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
