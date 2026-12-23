# Finite Quotients Determine Every Cocompact Fuchsian Group

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/WBJJU.EGYGK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25566237  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25338563  
**Hexagon:** https://hexagonmath.org/2612.04106  

## Summary

We prove that every cocompact Fuchsian group `Γ ⊂ PSL(2, R)` — and more generally the fundamental group of every closed orientable 2-orbifold, including every hyperbolic triangle group `Δ(p, q, r)` — is profinitely rigid in the absolute sense among finitely generated, residually finite groups.

## Repository Contents

- `paper/profinite_rigidity_cocompact_fuchsian_groups_v3.pdf` — Frozen `v3` manuscript PDF (15 pages).
- `paper/profinite_rigidity_cocompact_fuchsian_groups_v3.tex` — Public LaTeX source for `v3`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v1`](https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v1), [`v2`](https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_profinite-rigidity-cocompact-fuchsian-groups/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 19 of 24 checked statements are proved unconditionally (the profinite-completion equivalence of Section 1, Minkowski's theorem and the integral homology step of Lemma 8.1, five Proposition 8.2 pullback, diagram, mod-3 transfer, goodness, and orientation steps, both uniqueness and fiber-product parts of Lemma 8.3, and all nine Section 9 statements proving Theorem 1.3 for nonnegative orbifold Euler characteristic), and 5 (Lemma 8.1, Proposition 8.2 part 1 surface-subgroup isomorphism, Theorem 1.1, Corollary 1.2, and Theorem 1.3 for all signatures) are proved from unformalized inputs (Nielsen realization of Kerckhoff 1983 with Dehn–Nielsen–Baer, lifted orbifold extension, and the Riemann–Hurwitz identity for Lemma 8.1, Corollary 7.1 of this paper for Proposition 8.2 part 1, and those two together with Selberg's normal surface subgroup of Proposition 8.2 with trivial centralizer and trivial mod-3 degree-two cohomology action and relative Fuchsian rigidity of Bridson–Conder–Reid 2016 for Theorem 1.1, Corollary 1.2, and Theorem 1.3), passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Part I including Sections 2–7, Theorem 2.1, Corollary 7.1, the Betti-number, division-ring, and approximation arguments, and the geometric identification of closed orientable 2-orbifold presentations are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 12:40:55 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
