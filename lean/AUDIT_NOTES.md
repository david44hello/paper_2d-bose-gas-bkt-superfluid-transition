# Audit notes

- Every mapped declaration in `CLAIM_MAP.tsv` (24 declarations total: 5 unconditional `PROVED` core estimates and 19 conditional `PROVED GIVEN` paper-numbered targets) is checked against the frozen statements in `BoseGas2D/Paper/Statements.lean` and `comparator/Challenge.lean`.
- Zero custom axioms are used; all continuum quantum many-body, Brownian path-integral, continuous noise-law, and cited analytic inputs appear explicitly as structure parameters in `BoseGas2D/Defs/*.lean`.
- Statement numbering and mathematical scope match both the reviewed manuscript and the public `v1` edition (`ee701c52`).
- Rendered equation-number notes for frozen docstrings in `BoseGas2D/Defs/GasModel.lean`: the Hellinger equations (`eq:gasclosed`, `eq:gashell`) render as `(8.4)`–`(8.5)` and the canonical renewal inequality (`eq:gasrenew`) renders as `(9.7)`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
