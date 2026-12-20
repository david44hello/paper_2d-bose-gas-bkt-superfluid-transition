# Comparator configuration

This folder contains the `lake comparator` challenge file (`Challenge.lean`), package configuration (`lakefile.toml`), and checker manifest (`comparator.json`) matching `../lean/BoseGas2D/Paper/Statements.lean`.

To reproduce the comparison on a build tree with `Challenge.lean` alongside `lean/`:

```bash
lake comparator comparator.json
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
