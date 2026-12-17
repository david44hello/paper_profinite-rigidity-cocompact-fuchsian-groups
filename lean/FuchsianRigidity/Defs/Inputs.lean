-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import FuchsianRigidity.Defs.Basic
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer

/-!
# The four statements taken as given in the proof of Theorem 1.1

Each is a proposition. A theorem that uses one of them has it as an explicit hypothesis.

* `SurfaceGroupRigidity`: Corollary 7.1 of the paper, absolute profinite rigidity of the closed
  orientable surface groups of genus at least `2`. It is proved in Part I of the paper. That proof
  is not formalized here.
* `SurfaceSubgroup`: a cocompact Fuchsian group has a normal surface subgroup of finite index, with
  the facts of hyperbolic geometry that the paper uses for it. This is more than Selberg's lemma.
* `NielsenRealization`: Nielsen realization for finite groups of orientation-preserving mapping
  classes, with the lifted extension and the Riemann-Hurwitz formula. This is more than Kerckhoff's
  theorem alone.
* `FuchsianRelativeRigidity`: the theorem of Bridson, Conder and Reid, for two cocompact Fuchsian
  groups.
-/

@[expose] public section

namespace FuchsianRigidity

/-- Corollary 7.1: for `g ≥ 2` the group `π_1(Σ_g)` is profinitely rigid in the absolute sense. -/
def SurfaceGroupRigidity : Prop :=
  ∀ g : ℕ, 2 ≤ g → AbsolutelyProfinitelyRigid (SurfaceGroup g)

/-- Every cocompact Fuchsian group `Γ` has a normal subgroup `S` of finite index with
`S ≅ π_1(Σ_g)`, `g ≥ 2`: Selberg's lemma [Sel60] gives a torsion-free subgroup of finite index, its
normal core `S` is again torsion-free, and `ℍ² / S` is a closed orientable hyperbolic surface. Two
facts of hyperbolic geometry are part of the statement (Proposition 8.2, proof of (2)): the
centralizer of `S` in `Γ` is trivial, because the endpoints of the axes of `S` are dense in the
boundary circle; and conjugation by every element of `Γ` acts trivially on `H²(S, ℤ/3)`, because
`Γ / S` acts on `ℍ² / S` by orientation-preserving isometries. -/
def SurfaceSubgroup : Prop :=
  ∀ σ : Signature, σ.Valid → σ.chi < 0 →
    ∃ (S : Subgroup (OrbifoldGroup σ)) (_ : S.Normal), S.FiniteIndex ∧
      (∃ g : ℕ, 2 ≤ g ∧ Nonempty (S ≃* SurfaceGroup g)) ∧
      Subgroup.centralizer (S : Set (OrbifoldGroup σ)) = ⊥ ∧
      ∀ γ : OrbifoldGroup σ, TrivialOnH2Mod3 (MulAut.conjNormal γ : MulAut S)

/-- Nielsen realization with the lifted extension and the Riemann-Hurwitz formula. It combines
Kerckhoff's theorem [Ker83, Theorem 5], which gives the isometries; `Out(π_1(Σ_g)) ≅ Mod^±(Σ_g)`
[FM12, Theorem 8.1], where the orientation-preserving classes are those that act trivially on
`H²(π_1(Σ_g), ℤ/3)`; the standard presentation of a cocompact Fuchsian group; and the
Riemann-Hurwitz formula for the quotient orbifold. Let `Q` be a finite group and let
`ρ : Q → Out(π_1(Σ_g))` be injective, with every `ρ(q)` acting trivially on `H²(π_1(Σ_g), ℤ/3)`.
Then `Q` acts on `Σ_g`, for some hyperbolic metric, by orientation-preserving isometries that induce
`ρ`, and the lifts of these isometries to `ℍ²` form a cocompact Fuchsian group `Γ'`: an extension of
`Q` by `π_1(Σ_g)` that induces `ρ`. The orbifold `ℍ² / Γ'` is the quotient of `Σ_g` by `Q`, so its
Euler characteristic is `(2 - 2g) / |Q|`. -/
def NielsenRealization : Prop :=
  ∀ (g : ℕ) (Q : Type) [Group Q] [Finite Q] (ρ : Q →* OuterAut (SurfaceGroup g)), 2 ≤ g →
    Function.Injective ρ →
    (∀ (q : Q) (α : MulAut (SurfaceGroup g)), QuotientGroup.mk α = ρ q → TrivialOnH2Mod3 α) →
    ∃ σ : Signature, σ.Valid ∧ σ.chi < 0 ∧ (Nat.card Q : ℚ) * σ.chi = 2 - 2 * (g : ℚ) ∧
      ∃ S : GroupExtension (SurfaceGroup g) (OrbifoldGroup σ) Q, InducesOuterAction S ρ

/-- [BCR16, Theorem 1.1], for two cocompact Fuchsian groups: if they have the same finite quotients,
then they are isomorphic. -/
def FuchsianRelativeRigidity : Prop :=
  ∀ σ τ : Signature, σ.Valid → σ.chi < 0 → τ.Valid → τ.chi < 0 →
    SameFiniteQuotients (OrbifoldGroup σ) (OrbifoldGroup τ) →
    Nonempty (OrbifoldGroup σ ≃* OrbifoldGroup τ)

end FuchsianRigidity
