# What to read

We prove in Lean 4 the second part of the paper (Sections 8 and 9), which passes from surface groups to all closed orientable 2-orbifold groups. The first part (Sections 2 to 7), which proves Theorem 2.1 and Corollary 7.1, is not formalized.

- **With no assumption:** Theorem 1.3 for Euler characteristic `χ ≥ 0`, that is, for the groups of all spherical, bad and Euclidean closed orientable 2-orbifolds.
- **Given four statements:** Theorem 1.1, Corollary 1.2, and Theorem 1.3 for `χ < 0`. One of the four is Corollary 7.1 of the paper itself.

Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. There are no custom axioms. What is taken as given is an explicit hypothesis of the theorems that use it. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says that a claim is not formalized.

## What is taken as given

The four statements are in `Defs/Inputs.lean`.

1. **`SurfaceGroupRigidity`** is Corollary 7.1 of the paper: for `g ≥ 2`, the group `π_1(Σ_g)` is profinitely rigid in the absolute sense. The paper proves it in Part I. Lean does not check that proof.
2. **`SurfaceSubgroup`**: every cocompact Fuchsian group `Γ` has a normal subgroup `S ≅ π_1(Σ_g)` of finite index, `g ≥ 2`, with trivial centralizer, such that conjugation by `Γ` acts trivially on `H²(S, ℤ/3)`. Sources: Selberg's lemma [Sel60] for a torsion-free subgroup of finite index, and the hyperbolic geometry in the proof of Proposition 8.2(2) for the other properties.
3. **`NielsenRealization`**: let a finite group `Q` act on `π_1(Σ_g)`, `g ≥ 2`, by an injective homomorphism `Q → Out(π_1(Σ_g))` that acts trivially on `H²(π_1(Σ_g), ℤ/3)`. Then some cocompact Fuchsian group is an extension of `Q` by `π_1(Σ_g)` with this outer action, and its Euler characteristic is `(2 - 2g)/|Q|`. Sources: Kerckhoff [Ker83, Theorem 5] for the isometries, the Dehn–Nielsen–Baer theorem [FM12, Theorem 8.1], the standard presentation of a cocompact Fuchsian group, and the Riemann–Hurwitz formula.
4. **`FuchsianRelativeRigidity`**: two cocompact Fuchsian groups with the same finite quotients are isomorphic. This is a special case of [BCR16, Theorem 1.1].

## The definitions

`Defs/Basic.lean`: `SameFiniteQuotients Λ Γ` is `C(Λ) = C(Γ)`. `AbsolutelyProfinitelyRigid Γ` says that every finitely generated, residually finite group `Λ` with `C(Λ) = C(Γ)` is isomorphic to `Γ`. `Completion G` is Mathlib's profinite completion `Ĝ`. For an isomorphism `φ : Λ̂ ≅ Γ̂` and a subgroup `S` of `Γ`, `pullback φ S` is the subgroup `H = Λ ∩ φ⁻¹(S̄)` of Proposition 8.2.

`Defs/Orbifold.lean`: a `Signature` is a genus `g` with a list of cone orders. `OrbifoldGroup σ` is the group with the standard presentation printed in Section 1. `SurfaceGroup g` has no cone points, `TriangleGroup p q r` is `Δ(p, q, r)`, and `WallpaperGroup A` is `ℤ² ⋊ ⟨A⟩`. In Lean, a cocompact Fuchsian group is an `OrbifoldGroup σ` with all cone orders at least 2 and `χ < 0`, and a closed orientable 2-orbifold group is an `OrbifoldGroup σ` with all cone orders at least 2. That these groups are exactly the groups of the geometric objects is classical, and it is not formalized.

`Defs/Outer.lean`: `OuterAut G` is `Out(G)`, and `InducesOuterAction S ρ` says that the extension `S` induces the outer action `ρ`. `TrivialOnH1`, `TrivialOnH1Mod3` and `TrivialOnH2Mod3` say that an automorphism acts trivially on `H_1(G, ℤ)`, `H_1(G, ℤ/3)` and `H²(G, ℤ/3)`; the last one is written with 2-cocycles. For `π_1(Σ_g)` with `g ≥ 2` it is the condition that the mapping class preserves the orientation. `GoodInDegreeTwo G` is goodness in the sense of Serre, in degree two with trivial coefficients `ℤ/3`.

## The results

**Main theorems.** `thm_1_1` and `cor_1_2` are given the four statements. `thm_1_3` is Theorem 1.3 for every signature, given the same four. `thm_1_3_nonneg` is the case `χ ≥ 0`, with no hypothesis beyond the signature.

**Section 1.** `same_finite_quotients_iff`: for finitely generated groups, `C(Λ) = C(Γ)` if and only if `Λ̂ ≅ Γ̂` as topological groups. This is [BCR16, Theorem 2.5], proved here.

**Section 8.**

- Lemma 8.1: Minkowski's theorem (`lemma_8_1_minkowski`), the step from `H_1(Σ_g, ℤ/3)` to `H_1(Σ_g, ℤ)` (`lemma_8_1_integral`), and the lemma itself (`lemma_8_1`), given `NielsenRealization`.
- Proposition 8.2(1): the index, the quotient and the completions (`prop_8_2_1`) and the isomorphism of short exact sequences (`prop_8_2_1_diagram`), with no assumption; `H ≅ S` (`prop_8_2_1_surface`), given `SurfaceGroupRigidity`.
- Proposition 8.2(2): the transfer of the action on `H_1` (`prop_8_2_2_mod3`) and of the orientation (`prop_8_2_2_orientation`). Goodness of surface groups in degree two (`surface_group_good`) is proved here; the paper cites [BCR16, Theorem 2.13].
- Lemma 8.3: uniqueness (`lemma_8_3`) and the fiber product (`lemma_8_3_fiber`).

**Section 9.** Finite groups are rigid (`thm_1_3_finite`), and the groups with `χ > 0` are finite (`spherical_finite`). The signatures with `χ = 0` are the five printed ones (`euclidean_signatures`), their groups are `ℤ² ⋊ ⟨A⟩` for a matrix `A` of finite order in `SL_2(ℤ)` (`euclidean_groups`), and these groups are rigid (`thm_1_3_euclidean`). The steps are `rotation_orders`, `rotation_conjugate` and `euclidean_splitting`.

## Where a Lean proof takes another route

- **Lemma 8.1:** the paper realizes the mapping class by an isometry and applies the Lefschetz formula. Lean takes the quotient orbifold of the cyclic group generated by the class, of order `m > 1` in `Out(π_1(Σ_g))`. Since this group acts trivially on `H_1(Σ_g, ℚ)`, a transfer argument over `ℚ` shows that the quotient has genus at least `g`, and this contradicts its Euler characteristic `(2 - 2g)/m`.
- **Goodness** (with trivial coefficients `ℤ/3`): Lean writes the class in `H²(π_1(Σ_g), ℤ/3)` as a multiple of a cup product that comes from `(ℤ/3)²`. That the map from the cohomology of the completion is injective in degree two is proved for every group.
- **Finite groups:** a finite-index normal subgroup of largest index lies in every other one, so residual finiteness makes it trivial. The profinite completion is not used.
- **Euclidean groups:** conjugacy of the matrices is proved by reduction of binary quadratic forms, in place of class number one. The splitting is proved directly, in place of the cohomology of cyclic groups.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

The proof library was built from a clean checkout, starting with no build products of its own, using Lean 4.35.0 and the pinned dependencies. For all 24 theorems, `#print axioms` reported exactly `propext`, `Classical.choice` and `Quot.sound`.

`leanchecker` replayed the declarations of all 19 modules that define constants. The root module introduces no constants. No declaration of the library was left out of the replay or of the export. All seven checks of the full library export passed, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and standalone NanoDa 0.4.32.

`lake comparator` accepted all 24 theorems against the statements in `Challenge.lean` in both standard and `--paranoid` modes, with NanoDa 0.4.32. The comparison checks the Lean statements. The correspondence with the paper was reviewed separately.
