# Comparison of the statements

- `Challenge.lean`: the four main statements with all their definitions in one file, without proofs. Its only import is Mathlib.
- `comparator.json`: the names of the four theorems and the three permitted axioms.
- `lakefile.toml`: the package file for the comparison.

`lake comparator` checks that the library in `../lean` proves exactly these statements, with the same definitions and no other axioms.

## How to run

Put these files together in one new folder:

- from `../lean`: `BoseGas2D/`, `BoseGas2D.lean`, `lean-toolchain`, `lake-manifest.json`,
- from this folder: `Challenge.lean`, `comparator.json`, `lakefile.toml`.

Then run there:

```bash
lake exe cache get
lake comparator --config=comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
