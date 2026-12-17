-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Outer automorphisms and their action on homology and cohomology

* `OuterAut G`: `Out(G) = Aut(G) / Inn(G)`.
* `InducesOuterAction S ρ`: the extension `1 → N → E → Q → 1` induces `ρ : Q → Out(N)`.
* `TrivialOnH1 α`: `α` acts trivially on `H_1(G, ℤ) = G / [G, G]`.
* `TrivialOnH1Mod3 α`: `α` acts trivially on `H_1(G, ℤ/3) = G / [G, G] G³`.
* `IsCocycle`, `IsCoboundary`: inhomogeneous 2-cocycles and 2-coboundaries with values in the
  trivial module `ℤ/3`.
* `TrivialOnH2Mod3 α`: `α` acts trivially on `H²(G, ℤ/3)`.
* `GoodInDegreeTwo G`: the map from `H²(Ĝ, ℤ/3)`, the direct limit of the groups `H²(G/N, ℤ/3)`
  over the finite-index normal subgroups `N`, to `H²(G, ℤ/3)` is bijective.
-/

@[expose] public section

namespace FuchsianRigidity

/-- The inner automorphisms form a normal subgroup of `Aut(G)`. -/
instance innerNormal (G : Type) [Group G] : (MulAut.conj : G →* MulAut G).range.Normal where
  conj_mem := by
    rintro _ ⟨g, rfl⟩ α
    exact ⟨α g, by ext x; simp [MulAut.conj_apply, MulAut.mul_apply]⟩

/-- `Out(G) = Aut(G) / Inn(G)`. -/
abbrev OuterAut (G : Type) [Group G] : Type := MulAut G ⧸ (MulAut.conj : G →* MulAut G).range

/-- The extension `1 → N → E → Q → 1` induces the outer action `ρ : Q → Out(N)`: the image of `e`
in `Q` acts by the class of the conjugation by `e`. -/
def InducesOuterAction {N E Q : Type} [Group N] [Group E] [Group Q] (S : GroupExtension N E Q)
    (ρ : Q →* OuterAut N) : Prop :=
  ∀ e : E, ρ (S.rightHom e) = QuotientGroup.mk (S.conjAct e)

/-- `α` acts trivially on `H_1(G, ℤ) = G / [G, G]`. -/
def TrivialOnH1 {G : Type} [Group G] (α : MulAut G) : Prop :=
  ∀ x : G, x⁻¹ * α x ∈ commutator G

/-- `α` acts trivially on `H_1(G, ℤ/3) = G / [G, G] G³`. -/
def TrivialOnH1Mod3 {G : Type} [Group G] (α : MulAut G) : Prop :=
  ∀ x : G, x⁻¹ * α x ∈ commutator G ⊔ Subgroup.closure (Set.range fun y : G => y ^ 3)

/-- The 2-cocycle condition for a function `G × G → ℤ/3`, with trivial action on `ℤ/3`. -/
def IsCocycle {G : Type} [Group G] (f : G → G → ZMod 3) : Prop :=
  ∀ x y z : G, f (x * y) z + f x y = f y z + f x (y * z)

/-- The 2-coboundary condition for a function `G × G → ℤ/3`, with trivial action on `ℤ/3`. -/
def IsCoboundary {G : Type} [Group G] (f : G → G → ZMod 3) : Prop :=
  ∃ c : G → ZMod 3, ∀ x y : G, c y - c (x * y) + c x = f x y

/-- `α` acts trivially on `H²(G, ℤ/3)`: for every 2-cocycle `f`, the cocycle `α^* f - f` is a
coboundary. -/
def TrivialOnH2Mod3 {G : Type} [Group G] (α : MulAut G) : Prop :=
  ∀ f : G → G → ZMod 3, IsCocycle f → IsCoboundary fun x y => f (α x) (α y) - f x y

/-- The 2-cochain on `G` given by a 2-cochain on the quotient `G / N`. -/
def inflate {G : Type} [Group G] (N : Subgroup G) [N.Normal] (f : G ⧸ N → G ⧸ N → ZMod 3) :
    G → G → ZMod 3 :=
  fun x y => f (QuotientGroup.mk x) (QuotientGroup.mk y)

/-- The part of Serre's goodness used in Proposition 8.2: `H²(Ĝ, ℤ/3) → H²(G, ℤ/3)` is surjective
and injective. Here `H²(Ĝ, ℤ/3)` is the direct limit of the groups `H²(G/N, ℤ/3)`, so a class is
given by a cocycle on a finite quotient, and it is trivial if it becomes a coboundary on a larger
finite quotient. -/
def GoodInDegreeTwo (G : Type) [Group G] : Prop :=
  (∀ f : G → G → ZMod 3, IsCocycle f →
    ∃ (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex) (f' : G ⧸ N → G ⧸ N → ZMod 3),
      IsCocycle f' ∧ IsCoboundary fun x y => f x y - inflate N f' x y) ∧
  (∀ (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex) (f' : G ⧸ N → G ⧸ N → ZMod 3),
    IsCocycle f' → IsCoboundary (inflate N f') →
    ∃ (M : Subgroup G) (_ : M.Normal) (_ : M.FiniteIndex) (hMN : M ≤ N),
      IsCoboundary fun x y : G ⧸ M =>
        f' (QuotientGroup.map M N (MonoidHom.id G) hMN x)
          (QuotientGroup.map M N (MonoidHom.id G) hMN y))

end FuchsianRigidity
