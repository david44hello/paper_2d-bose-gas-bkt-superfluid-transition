# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `BoseGas2D.canonical_renewal_decay` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.cell_avg_to_pointwise_power` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_counts_bounds` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_cutoff_removal` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_endpoint_bounds` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_energy_bounds` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_high_temp_phase` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_high_temp_ratio` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_low_temp_phase` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_readout` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_reserve_pairs` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gas_visits_bound` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.gaussian_chain_exponential_decay` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.local_correction_step` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.mask_cost_tail` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.mcbryan_spencer_shell_sum` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.measurement_current_bounds` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.nishimori_high_temp_bounds` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.nishimori_low_temp_bounds` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.nishimori_monotone_and_limit` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.scale_iteration` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.shell_product_bound` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.sync_open_test` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `BoseGas2D.sync_winding_test` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
