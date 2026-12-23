# Berezinskii-Kosterlitz-Thouless Superfluid Transition Proven for Dilute 2D Continuum Bose Gases

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/AYKPQ.QGWNY  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25563869  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25435166

## Abstract

We prove a Berezinskii-Kosterlitz-Thouless transition in the sense of distinct superfluid and normal regimes for the two-dimensional continuum Bose gas. We work in the canonical ensemble on square tori with any fixed nonnegative measurable radial finite-range repulsion of positive scattering length, including hard disks. For each sufficiently small fixed density rho (depending on the interaction) and each fixed positive temperature T in the interval 0 < T <= rho / (ell log ell), where ell = log(1/rho), the thermodynamic lower limit of the superfluid fraction is strictly positive and the one-particle density matrix satisfies pointwise upper and lower inverse-power bounds up to the system size; our lower bound applies at each fixed positive temperature and gives no conclusion as T -> 0. At temperatures exceeding the predicted dilute transition scale 4*pi*rho / log log(1/rho) by any fixed positive relative margin, and for sufficiently small density depending on the interaction and that margin, the superfluid fraction vanishes exponentially in the side length and the correlations decay exponentially in distance. Our canonical upper bound has the predicted leading constant, while the interval on which we prove superfluidity is smaller; the precise transition temperature, equality of the two endpoints, exact decay exponents, and a universal jump remain open. We extract independent choices from interacting Brownian paths and estimate their winding and open correlations by correcting integer errors in observed phase differences at successive scales. The resulting planar synchronization theorem also gives power-law correlations and positive twist response at low temperature for the disorder average of the planar XY model on the Nishimori line, and we prove exponential bounds for both disorder-averaged quantities at high temperature.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/v3/lean (Theorem 1.1 with the endpoint bounds that follow it, Theorem 2.1, and Corollary 10.1 checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000012&version=1). These results, Proposition 6.1, and the o(N) occupation of the constant orbital are proved using only Lean's three standard axioms. No result from the literature and no step of the paper is assumed. The other lemmas and propositions are steps of the proof, and Lean proves what it needs of them in versions of its own. The Gibbs state is defined by its integral kernel. That this is the kernel of exp(-H_N/T) is standard and is not proved in Lean.

## Contents

- `paper/2d_bose_gas_bkt_superfluid_transition_v3.pdf`: the paper (v3, 31 pages).
- `paper/2d_bose_gas_bkt_superfluid_transition_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 01:46:57 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980863** (`2026-12-20 02:14:23 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/blob/main/timestamps/v2/SHA256SUMS.txt) (32 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:52:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980922** (`2026-12-20 12:09:15 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/blob/main/timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:30:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
