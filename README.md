# Finite Quotients Determine Every Cocompact Fuchsian Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 18, 2026)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25388311](https://doi.org/10.5281/zenodo.25388311) · [Zenodo (`v1`): 10.5281/zenodo.25338564](https://doi.org/10.5281/zenodo.25338564) · [latest version: 10.5281/zenodo.25338563](https://doi.org/10.5281/zenodo.25338563)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v2/lean

This repository contains the frozen manuscript ([`paper/profinite_rigidity_cocompact_fuchsian_groups_v2.pdf`](paper/profinite_rigidity_cocompact_fuchsian_groups_v2.pdf), `v2`; `v1` preserved alongside), public LaTeX source ([`paper/profinite_rigidity_cocompact_fuchsian_groups.tex`](paper/profinite_rigidity_cocompact_fuchsian_groups.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Finite Quotients Determine Every Cocompact Fuchsian Group*.

## Summary

We prove that every cocompact Fuchsian group `Γ ⊂ PSL(2, ℝ)` is determined by its finite quotients: if a finitely generated, residually finite group `Λ` has the same finite quotients as `Γ`, then `Λ ≅ Γ`. In particular, every hyperbolic triangle group `Δ(p, q, r)`, arithmetic or not, is profinitely rigid in this absolute sense. For groups with torsion this was previously known, to our knowledge, only for fourteen arithmetic triangle groups, by work of Bridson, McReynolds, Reid and Spitler; Bridson, Conder and Reid had proved rigidity relative to lattices in connected Lie groups. The torsion-free case, that of surface groups, is also treated in a companion paper. We prove the same conclusion for the fundamental group of every closed orientable `2`-orbifold, whether spherical, Euclidean, hyperbolic or bad. The proof has two parts. The first proves the case of closed orientable surface groups of genus at least two, through a structure theorem at a single prime. The second carries rigidity across finite extensions. A normal surface subgroup of finite index in `Γ` yields one in `Λ` with the same finite quotient `Q`. Homology and cohomology with `ℤ/3ℤ` coefficients show that `Q` acts faithfully by orientation-preserving mapping classes, and Kerckhoff's Nielsen realization theorem then identifies `Λ` with a cocompact Fuchsian group. To the extent permitted by Mathlib, the main results are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_cocompact_fuchsian_groups_v2.pdf` | Frozen `v2` manuscript PDF (15 pages) |
| `paper/profinite_rigidity_cocompact_fuchsian_groups_v1.pdf` | Frozen `v1` manuscript PDF (15 pages, preserved) |
| `paper/profinite_rigidity_cocompact_fuchsian_groups.tex` | Public LaTeX source for `v2` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`24` mapped declarations across `21` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`24` distinct mapped declarations across `24` mapped rows of `31` total rows: `19` unconditional + `5` conditional, `0` custom axioms, `0` cited axioms; Part I — Sections `2–7`, including Theorem `2.1` and Corollary `7.1` — remains outside the formalization):** Sections `8` and `9` of the paper are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), and the proofs were checked with `lake comparator` using `nanoda 0.4.32`. Unconditional (`19` rows, using Lean's three standard axioms with no further hypotheses) formalizations cover Theorem `1.3` for nonnegative orbifold Euler characteristic (all spherical, bad, and five Euclidean closed orientable `2`-orbifold groups for the standard presentations), Lemma `8.3` in full, Minkowski's theorem and the integral step of Lemma `8.1`, the profinite correspondence of Proposition `8.2`, the criterion that finitely generated groups have the same finite quotients if and only if their profinite completions are isomorphic, goodness of surface groups in degree two with trivial `ℤ/3` coefficients, and the Section `9` splitting steps. Conditional (`5` rows, each taking explicit hypotheses) derivations cover Theorem `1.1`, Corollary `1.2`, and the negative-Euler-characteristic case of Theorem `1.3` given four named inputs — the paper's own unformalized surface-group theorem (Corollary `7.1`), the existence of a normal surface subgroup with its geometry (Selberg's lemma and hyperbolic geometry), Kerckhoff's Nielsen realization theorem with its lifted orbifold extension and Riemann–Hurwitz formula, and the Bridson–Conder–Reid theorem for cocompact Fuchsian groups — together with Lemma `8.1` given Nielsen realization and the surface-group identification in Proposition `8.2(1)` given Corollary `7.1`. Part I (`7` rows, Sections `2–7`) is not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
