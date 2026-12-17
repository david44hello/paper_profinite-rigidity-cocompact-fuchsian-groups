-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Finite quotients, profinite completions and absolute profinite rigidity

* `IsQuotientOf Q G`: some homomorphism `G →* Q` is surjective.
* `SameFiniteQuotients Λ Γ`: `C(Λ) = C(Γ)`, the two groups have the same finite quotients up to
  isomorphism.
* `AbsolutelyProfinitelyRigid Γ`: every finitely generated, residually finite group `Λ` with
  `C(Λ) = C(Γ)` is isomorphic to `Γ`.
* `Completion G`: the profinite completion `Ĝ`, the limit of the finite quotients of `G`.
* `toCompletion G`: the canonical homomorphism `G → Ĝ`.
* `closureIn S`: the closure `S̄` in `Ĝ` of the image of a subgroup `S` of `G`.
* `pullback φ S`: for `φ : Λ̂ ≅ Γ̂` and `S ≤ Γ`, the subgroup `H = Λ ∩ φ⁻¹(S̄)` of `Λ`.
-/

@[expose] public section

namespace FuchsianRigidity

/-- `Q` is a quotient of `G`: some homomorphism `G →* Q` is surjective. -/
def IsQuotientOf (Q G : Type) [Group Q] [Group G] : Prop :=
  ∃ f : G →* Q, Function.Surjective f

/-- `C(Λ) = C(Γ)`: a finite group is a quotient of `Λ` if and only if it is a quotient of `Γ`. -/
def SameFiniteQuotients (Λ Γ : Type) [Group Λ] [Group Γ] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], IsQuotientOf Q Λ ↔ IsQuotientOf Q Γ

/-- Absolute profinite rigidity (Section 1): every finitely generated, residually finite group
`Λ` with `C(Λ) = C(Γ)` is isomorphic to `Γ`. The paper uses the term for groups `Γ` that are
themselves finitely generated and residually finite. These two properties of `Γ` are not part of
this statement. -/
def AbsolutelyProfinitelyRigid (Γ : Type) [Group Γ] : Prop :=
  ∀ (Λ : Type) [Group Λ], Group.FG Λ → Group.ResiduallyFinite Λ →
    SameFiniteQuotients Λ Γ → Nonempty (Λ ≃* Γ)

/-- The profinite completion `Ĝ`. -/
abbrev Completion (G : Type) [Group G] : Type :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

/-- The canonical homomorphism `G → Ĝ`. -/
def toCompletion (G : Type) [Group G] : G →* Completion G :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom

/-- The closure `S̄` in `Ĝ` of the image of a subgroup `S` of `G`. -/
def closureIn {G : Type} [Group G] (S : Subgroup G) : Subgroup (Completion G) :=
  (S.map (toCompletion G)).topologicalClosure

/-- For an isomorphism `φ : Λ̂ ≅ Γ̂` and a subgroup `S` of `Γ`, the subgroup `H = Λ ∩ φ⁻¹(S̄)` of
`Λ`: the elements `x` of `Λ` with `φ(x) ∈ S̄`. -/
def pullback {Λ Γ : Type} [Group Λ] [Group Γ] (φ : Completion Λ ≃ₜ* Completion Γ)
    (S : Subgroup Γ) : Subgroup Λ :=
  (closureIn S).comap (φ.toMulEquiv.toMonoidHom.comp (toCompletion Λ))

end FuchsianRigidity
