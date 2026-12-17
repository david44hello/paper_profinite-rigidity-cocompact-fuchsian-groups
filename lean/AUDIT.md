# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 7.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `FuchsianRigidity.cor_1_2` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.euclidean_groups` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.euclidean_signatures` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.euclidean_splitting` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.lemma_8_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.lemma_8_1_integral` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.lemma_8_1_minkowski` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.lemma_8_3` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.lemma_8_3_fiber` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.prop_8_2_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.prop_8_2_1_diagram` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.prop_8_2_1_surface` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.prop_8_2_2_mod3` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.prop_8_2_2_orientation` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.rotation_conjugate` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.rotation_orders` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.same_finite_quotients_iff` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.spherical_finite` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.surface_group_good` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.thm_1_3` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.thm_1_3_euclidean` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.thm_1_3_finite` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `FuchsianRigidity.thm_1_3_nonneg` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
