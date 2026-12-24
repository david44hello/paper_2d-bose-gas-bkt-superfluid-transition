<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-23-000012](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000012&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 23, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_2d-bose-gas-bkt-superfluid-transition/
<!-- LIVE-LINKS-END -->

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
