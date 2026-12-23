# Lean 4 formalization of the two-dimensional continuum Bose gas transition

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition).

This folder proves the main results of the paper in Lean 4 from Mathlib alone:

- Theorem 1.1, both parts, and the bounds for the endpoints T₋ and T₊ of the two phases,
- Theorem 2.1, two-dimensional synchronization,
- Corollary 10.1, the planar XY model on the Nishimori line.

None of these theorems assumes a step of the paper or a result from the literature. The proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

[WHAT_TO_READ.md](WHAT_TO_READ.md) says where the statements and definitions are, how the gas is defined, and where the Lean proof takes another route than the text.

## How to verify

Install [elan](https://github.com/leanprover/elan), which selects the Lean version of `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected last line:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
