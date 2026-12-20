# Berezinskii-Kosterlitz-Thouless Superfluid Transition Proven for Dilute 2D Continuum Bose Gases

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448979](https://doi.org/10.5281/zenodo.25448979) · [Zenodo (`v1`): 10.5281/zenodo.25435167](https://doi.org/10.5281/zenodo.25435167) · [Latest version (Zenodo): 10.5281/zenodo.25435166](https://doi.org/10.5281/zenodo.25435166)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v2) · [`v1`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/main/timestamps)

[Read the v2 paper](paper/2d_bose_gas_bkt_superfluid_transition_v2.pdf) · [v2 LaTeX source](paper/2d_bose_gas_bkt_superfluid_transition_v2.tex)

## Summary

We prove a Berezinskii-Kosterlitz-Thouless transition in the sense of distinct superfluid and normal regimes for the dilute two-dimensional continuum Bose gas on square tori in the canonical ensemble, for any fixed nonnegative measurable radial finite-range repulsion of positive scattering length (including hard disks). At sufficiently small fixed density and at each fixed positive temperature in a low-temperature interval, the thermodynamic lower limit of the superfluid fraction is strictly positive and the one-particle density matrix satisfies pointwise two-sided inverse-power bounds up to the system size. Above the predicted dilute transition scale by any fixed positive relative margin (for sufficiently small density depending on the interaction and that margin), both the superfluid fraction and spatial correlations decay exponentially. The discrete planar synchronization theorem also establishes low-temperature algebraic order and positive twist response, and high-temperature exponential decay, for the disorder average of the planar XY model on the Nishimori line. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/2d_bose_gas_bkt_superfluid_transition_v2.pdf` — Version v2 preprint (31 pages, US Letter)
- `paper/2d_bose_gas_bkt_superfluid_transition_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/2d_bose_gas_bkt_superfluid_transition_v2.pdf` and `paper/2d_bose_gas_bkt_superfluid_transition_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 01:46:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980863** (`2026-12-20 02:14:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (32 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
