# What to read in this Lean 4 formalization

The main results of *Berezinskii-Kosterlitz-Thouless Superfluid Transition Proven for Dilute 2D Continuum Bose Gases* are proved here from Mathlib alone. None of the statements below has a hypothesis that stands for a result of the paper or of the literature. Every proof uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## The main results

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1, both parts | `BoseGas2D.Gas.two_phases` | `BoseGas2D/Gas/Transition.lean` |
| the endpoints T₋ and T₊ after Theorem 1.1 | `BoseGas2D.Gas.endpoint_bounds` | `BoseGas2D/Gas/Transition.lean` |
| "o(N) particles in the constant orbital" after Theorem 1.1, for the temperatures of part (a) | `BoseGas2D.Gas.constant_orbital` | `BoseGas2D/Gas/ConstantOrbital.lean` |
| Theorem 2.1 | `BoseGas2D.Planar.planar_synchronization` | `BoseGas2D/Planar/Synchronization.lean` |
| Proposition 6.1 | `BoseGas2D.Planar.exists_current_bounds` | `BoseGas2D/Planar/Currents.lean` |
| Corollary 10.1 | `BoseGas2D.Planar.nishimori_line` | `BoseGas2D/Planar/Nishimori.lean` |

To check what is claimed, read these statements and `BoseGas2D/Definitions.lean`, which contains every definition they use (about 390 lines, Mathlib is the only import), except those of Proposition 6.1. These are at the top of `BoseGas2D/Planar/Currents.lean`. `../comparator/Challenge.lean` has the same definitions and the four statements that are compared, in one file.

## How the gas is defined

- The interaction is a measurable radial function `v` with values in `[0, ∞]`, of finite range and nonzero on a set of positive area. A hard disk is allowed. The Lean function is Borel measurable. A Lebesgue measurable interaction agrees with a Borel function outside a set of area zero, and this gives the same gas.
- For the truncated interaction `min(v, m)` the kernel of `exp(-t H)` on the plane is the sum of its Dyson series. The kernel for `v` is the infimum over `m`. The kernel on the torus sums over the lifts of the end points, and the twist gives a phase.
- That these formulas give the kernel of the operator `exp(-t H_N(θ))` is standard background. Lean takes them as the definition and does not construct the operator.
- The partition function is the trace over the symmetric space, written as a sum over permutations. The superfluid fraction is the second derivative of `-T log Z_N(θ)` at `θ = 0`, times `L²/(2N)`. Lean takes the real part of `Z_N(θ)`, which is real by symmetry. The one-particle density matrix is normalized to trace `N` where the partition function is positive.
- The abstract speaks of temperatures above `4πρ/log log(1/ρ)` by a fixed relative margin. That statement follows from the last part of `endpoint_bounds`.
- The estimates hold for all samples with `L ≥ L₀` and `|N/L² - ρ| ≤ δ`. `L₀` and `δ` may depend on `v`, `ρ` and `T`. This includes every sequence with `N/L² → ρ`, `L → ∞`.

## Series, limits and derivatives

Lean gives a series that does not converge the sum 0, and a function without a derivative the derivative 0. No statement here holds for such a reason. The library proves for `t > 0`:

- `tendsto_gridKernel` (`Gas/Trotter.lean`): for a bounded measurable potential the sum of the Dyson series is the limit of the Trotter products.
- `Limit.tendsto_boundedKernel` and `Limit.isDominated_planeKernel` (`Gas/GasLimitKernels.lean`): the kernels for `min(v, m)` converge to the kernel for `v`, which lies between 0 and the free heat kernel.
- `Limit.partitionFunction_zero` and `Limit.densityMatrix_eq` (`Gas/GasLimitPartition.lean`): the partition function without twist and the density matrix are real, given by sums over the lifts. These converge by `Limit.IsFrame.summable_moments` (`Gas/GasLimitTrace.lean`).
- `Limit.superfluidFraction_eq` (same file): where the partition function is positive, the superfluid fraction is `L² T/(2N)` times the mean square of the horizontal winding number. The proof shows that the second derivative exists.
- `isNoise_vonMises` (`Planar/VonMises.lean`): the weight of the planar model is a positive, twice continuously differentiable probability density.

The two parts of Theorem 1.1 also state that the partition function without twist is positive.

## Differences from the text of the paper

The statements are those of the paper. The Lean proofs take other routes in several places, so that no cited theorem is needed.

- Paths are looked at on a finite time grid, with bounds that do not depend on the grid. There is no Brownian motion.
- The free energy is compared with sums over trial functions (Peierls) and with a chessboard estimate that uses the Cauchy-Schwarz inequality only. There are no entropy inequalities and no exterior powers.
- The lower bound for the free energy of added particles comes from removing a suitable number of particles from one block, not from strong subadditivity. It counts several particles at once.
- In the extraction of the independent choices the arms that survive are a greatest good set. This replaces the freezing rounds.
- The upper power bound uses a gas in which particles can wait in an additional state without interaction.

In Theorem 2.1 an edge belongs to a ball if its starting point does. This changes the constant `C` only. In Corollary 10.1 the infinite-volume limit is taken along all finite parts of `ℤ²`.

## Where the steps of the proof are

The steps of Sections 3 to 5 and 7 to 9 have their own form in Lean. These are the places to look at first.

| Paper | Lean file | What stands there |
|---|---|---|
| Lemma 3.1 | `Planar/Step.lean`, `Planar/StepBound.lean` | one step of local correction and its bound |
| Lemma 4.1 | `Planar/Iteration.lean`, `Planar/Iterate.lean` | iteration over the scales |
| Lemma 5.1 | `Planar/Shells.lean` | product over the shells, in the form that the proof needs |
| Proposition 7.1 | `Gas/Insertion.lean`, `Gas/FieldBound.lean`, `Gas/Removal.lean` | bounds for one more particle, for an attractive field, for the removal of particles |
| Lemma 7.2 | `Gas/Shortage.lean`, `Gas/Counts.lean`, `Gas/Isolation.lean` | too few or too many particles in a set of boxes, close pairs |
| Lemma 7.3 | `Gas/RareArms.lean`, `Gas/Visits.lean`, `Gas/EnvironmentVisits.lean` | rare paths, visits to prescribed boxes |
| Lemma 7.4 | `Gas/Reserve.lean`, `Gas/Environment.lean`, `Gas/FlagProbability.lean` | many good paths near most boxes |
| Proposition 8.1 | `Gas/ArmExpansion.lean`, `Gas/Survive.lean`, `Gas/Choice.lean`, `Gas/Piece.lean`, `Gas/Extraction.lean`, `Gas/Cut.lean`, `Gas/GridLower.lean` | independent choices at a cut and the two lower bounds |
| Lemma 8.2 | `Gas/GasLimitKernels.lean`, `Gas/GasLimitPartition.lean`, `Gas/LimitLower.lean` | from the time grid and the truncated interaction to the gas |
| Section 9, upper power bound | `Gas/WaitLower.lean`, `Gas/WaitUpper.lean`, `Gas/TiltLimit.lean`, `Gas/TiltPrice.lean`, `Gas/GridUpper.lean` | the gas with a waiting state |
| Proposition 9.1 | `Gas/Renewal.lean`, `Gas/LoopBounds.lean`, `Gas/GridGas.lean`, `Gas/HighTemperature.lean` | the high-temperature side |

## How to check

`./scripts/check.sh` builds the library from the sources, scans them, and prints the axioms of the mapped declarations.

Written with the help of AI.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
