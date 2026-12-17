# Lean proofs: absolute profinite rigidity of cocompact Fuchsian groups

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups).

We prove in Lean 4 the second part of the paper (Sections 8 and 9), which passes from surface groups to all closed orientable 2-orbifold groups.

- **Theorem 1.3 for Euler characteristic at least 0** is proved with no assumption, for the standard presentations: the groups of all spherical, bad and Euclidean closed orientable 2-orbifolds are profinitely rigid in the absolute sense.
- **Theorem 1.1, Corollary 1.2 and the rest of Theorem 1.3** are proved given four statements: Corollary 7.1 of the paper (absolute profinite rigidity of surface groups), the existence of a normal surface subgroup with its geometry (Selberg's lemma and hyperbolic geometry), Nielsen realization (Kerckhoff's theorem, with the lifted extension and the Riemann–Hurwitz formula), and the theorem of Bridson, Conder and Reid for two cocompact Fuchsian groups.
- **Lemma 8.3**, Minkowski's theorem in Lemma 8.1, the profinite correspondence of Proposition 8.2, the criterion that two finitely generated groups have the same finite quotients exactly when their profinite completions are isomorphic, and goodness of surface groups in degree two with trivial coefficients `ℤ/3` are proved with no assumption.

Part I of the paper (Sections 2 to 7), which proves Corollary 7.1, is not formalized. Every theorem uses only Lean's three standard axioms; there are no custom axioms.

What is proved, and what is taken as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 24 mapped rows (7 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
