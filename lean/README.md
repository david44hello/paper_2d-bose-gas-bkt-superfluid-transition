# Lean 4 formalization of the two-dimensional continuum Bose gas transition

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition).

This folder formalizes 5 unconditional core mathematical estimates in Lean 4 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) and 19 conditional theorems, propositions, lemmas, and corollaries of the paper from those three standard axioms together with explicit interfaces for continuum quantum many-body, Brownian path-integral, continuous noise-law, and cited analytic inputs outside Mathlib.

For theorem-by-theorem coverage, assumptions, and proof architecture, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 (`elan`) and run from this folder:

```bash
./scripts/check.sh
```

Expected final output:

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
