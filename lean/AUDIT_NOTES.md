# Audit notes

- `CLAIM_MAP.tsv` lists the results of the paper that are stated in the same form in Lean: Theorem 1.1 with the endpoints and the remark on the constant orbital, Theorem 2.1, Proposition 6.1 and Corollary 10.1. All of them are proved, and none has a hypothesis that stands for a result.
- `AUDIT.md` is Lean's own report on the axioms of these declarations. `scripts/check.sh` makes the report again and compares.
- The lemmas and propositions of Sections 3 to 5 and 7 to 9 are steps of the proof. The Lean proof has its own versions of them. For the gas they are adapted to a finite time grid. `WHAT_TO_READ.md` says where they are.
- `../comparator/Challenge.lean` repeats the definitions of `BoseGas2D/Definitions.lean` and adds the four main statements without proofs.
- The files `Defs`, `Paper` and `Proofs` of version 2, with conditional statements, are replaced by the present files.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
