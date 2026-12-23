# Kernel axiom audit

Lean reported dependencies for 6 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoseGas2D.Gas.constant_orbital` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.Gas.endpoint_bounds` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.Gas.two_phases` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.Planar.exists_current_bounds` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.Planar.nishimori_line` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.Planar.planar_synchronization` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
