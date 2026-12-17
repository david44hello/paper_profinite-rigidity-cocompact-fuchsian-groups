-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import FuchsianRigidity.Defs.Basic
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer
public import FuchsianRigidity.Defs.Inputs
public import FuchsianRigidity.Proofs.EuclideanRigidity
public import FuchsianRigidity.Proofs.Extension
public import FuchsianRigidity.Proofs.Finite
public import FuchsianRigidity.Proofs.Goodness
public import FuchsianRigidity.Proofs.Homology
public import FuchsianRigidity.Proofs.Main
public import FuchsianRigidity.Proofs.Profinite
public import FuchsianRigidity.Proofs.Realization
public import FuchsianRigidity.Proofs.Rotation
public import FuchsianRigidity.Proofs.Spherical
public import FuchsianRigidity.Proofs.Transfer

/-!
# The formalized results

Each theorem states one result or one step of the paper, named by its number there.
`C(Λ) = C(Γ)` is `SameFiniteQuotients Λ Γ`, and `Ĝ` is `Completion G`. The four propositions
`SurfaceGroupRigidity`, `SurfaceSubgroup`, `NielsenRealization` and `FuchsianRelativeRigidity` of
`Defs/Inputs.lean` appear as hypotheses exactly where they are used.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## Section 1: finite quotients and the profinite completion -/

/-- Section 1 ([BCR16, Theorem 2.5]): finitely generated groups `Λ` and `Γ` satisfy `C(Λ) = C(Γ)` if
and only if `Λ̂ ≅ Γ̂` as topological groups. -/
theorem same_finite_quotients_iff (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) :
    SameFiniteQuotients Λ Γ ↔ Nonempty (Completion Λ ≃ₜ* Completion Γ) :=
  same_finite_quotients_iff_proof Λ Γ hΛ hΓ

/-! ## Section 8: finite extensions -/

/-- Lemma 8.1, proof (Minkowski): the kernel of `GL_d(ℤ) → GL_d(ℤ/3)` is torsion-free. -/
theorem lemma_8_1_minkowski (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (m : ℕ) (hm : 0 < m)
    (hA : A ^ m = 1) (h3 : A.map (Int.cast : ℤ → ZMod 3) = 1) : A = 1 :=
  lemma_8_1_minkowski_proof d A m hm hA h3

/-- Lemma 8.1, proof: if an automorphism of `π_1(Σ_g)` has a positive power that is inner and acts
trivially on `H_1(Σ_g, ℤ/3)`, then it acts trivially on `H_1(Σ_g, ℤ)`. -/
theorem lemma_8_1_integral (g : ℕ) (α : MulAut (SurfaceGroup g)) (m : ℕ) (hm : 0 < m)
    (hα : α ^ m ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range)
    (h3 : TrivialOnH1Mod3 α) : TrivialOnH1 α :=
  lemma_8_1_integral_proof g α m hm hα h3

/-- Lemma 8.1: for `g ≥ 2`, a finite-order element of `Out(π_1(Σ_g))` that preserves orientation
(acts trivially on `H²(Σ_g, ℤ/3)`) and acts trivially on `H_1(Σ_g, ℤ/3)` is trivial. Given Nielsen
realization with the lifted extension and the Riemann-Hurwitz formula (`NielsenRealization`). -/
theorem lemma_8_1 (hNR : NielsenRealization) (g : ℕ) (hg : 2 ≤ g) (α : MulAut (SurfaceGroup g))
    (m : ℕ) (hm : 0 < m)
    (hα : α ^ m ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range)
    (hor : TrivialOnH2Mod3 α) (h3 : TrivialOnH1Mod3 α) :
    α ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range :=
  lemma_8_1_proof hNR g hg α m hm hα hor h3

/-- Proposition 8.2(1), the index, the quotient and the completions, for an arbitrary finite-index
normal subgroup `S` of a finitely generated group `Γ`: `H = Λ ∩ φ⁻¹(S̄)` is normal in `Λ`,
`[Λ : H] = [Γ : S]`, `φ` induces an isomorphism `Λ / H ≅ Γ / S`, and `Ĥ ≅ Ŝ`. The compatible form is
`prop_8_2_1_diagram`. -/
theorem prop_8_2_1 (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex] :
    (pullback φ S).index = S.index ∧ Nonempty (Completion (pullback φ S) ≃ₜ* Completion S) ∧
    ∃ (_ : (pullback φ S).Normal) (ψ : Λ ⧸ pullback φ S ≃* Γ ⧸ S), ∀ (x : Λ) (γ : Γ),
      ψ (QuotientGroup.mk x) = QuotientGroup.mk γ ↔
        (toCompletion Γ γ)⁻¹ * φ (toCompletion Λ x) ∈ closureIn S :=
  prop_8_2_1_proof Λ Γ hΛ hΓ φ S

/-- Proposition 8.2(1), the isomorphism of short exact sequences. The inclusions of `H` in `Λ` and
of `S` in `Γ` extend to injective continuous homomorphisms `i : Ĥ → Λ̂` and `j : Ŝ → Γ̂`. Their images
are the open kernels of surjections `p : Λ̂ → Γ / S` and `q : Γ̂ → Γ / S`, where `q` extends
`Γ → Γ / S`. There is an isomorphism `e : Ĥ ≅ Ŝ` with `j ∘ e = φ ∘ i`, and `q ∘ φ = p`. -/
theorem prop_8_2_1_diagram (Λ Γ : Type) [Group Λ] [Group Γ]
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex] :
    ∃ (e : Completion (pullback φ S) ≃ₜ* Completion S)
      (i : Completion (pullback φ S) →ₜ* Completion Λ) (j : Completion S →ₜ* Completion Γ)
      (p : Completion Λ →* Γ ⧸ S) (q : Completion Γ →* Γ ⧸ S),
      (∀ h : pullback φ S, i (toCompletion _ h) = toCompletion Λ h) ∧
      (∀ s : S, j (toCompletion _ s) = toCompletion Γ s) ∧
      (∀ γ, q (toCompletion Γ γ) = QuotientGroup.mk γ) ∧
      Function.Injective i ∧ Function.Injective j ∧
      Function.Surjective p ∧ Function.Surjective q ∧
      i.toMonoidHom.range = p.ker ∧ j.toMonoidHom.range = q.ker ∧
      IsOpen (p.ker : Set (Completion Λ)) ∧ IsOpen (q.ker : Set (Completion Γ)) ∧
      (∀ u, j (e u) = φ (i u)) ∧ ∀ v, q (φ v) = p v :=
  prop_8_2_1_diagram_proof Λ Γ φ S

/-- Proposition 8.2(1): if moreover `S ≅ π_1(Σ_g)` with `g ≥ 2` and `Λ` is residually finite, then
`H ≅ S`. Given Corollary 7.1. -/
theorem prop_8_2_1_surface (h71 : SurfaceGroupRigidity) (Λ Γ : Type) [Group Λ] [Group Γ]
    (hΛ : Group.FG Λ) (hΛrf : Group.ResiduallyFinite Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex] (g : ℕ)
    (hg : 2 ≤ g) (hS : Nonempty (S ≃* SurfaceGroup g)) :
    Nonempty (pullback φ S ≃* S) :=
  prop_8_2_1_surface_proof h71 Λ Γ hΛ hΛrf hΓ φ S g hg hS

/-- Proposition 8.2(2), the transfer of the mod-3 action: if only the elements of `S` act trivially
on `H_1(S, ℤ/3)`, then only the elements of `H` act trivially on `H_1(H, ℤ/3)`. -/
theorem prop_8_2_2_mod3 (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex]
    [(pullback φ S).Normal]
    (hfaith : ∀ γ : Γ, TrivialOnH1Mod3 (MulAut.conjNormal γ : MulAut S) → γ ∈ S) (x : Λ)
    (hx : TrivialOnH1Mod3 (MulAut.conjNormal x : MulAut (pullback φ S))) : x ∈ pullback φ S :=
  prop_8_2_2_mod3_proof Λ Γ hΛ hΓ φ S hfaith x hx

/-- Proposition 8.2, proof of (2): for the group `π_1(Σ_g)` the map `H²(Ĝ, ℤ/3) → H²(G, ℤ/3)` is
bijective, with trivial action on `ℤ/3`. For `g ≥ 2` this is the part of [BCR16, Theorem 2.13]
(goodness in the sense of Serre) that the paper uses; `g = 0, 1` are included. -/
theorem surface_group_good (g : ℕ) : GoodInDegreeTwo (SurfaceGroup g) :=
  surface_group_good_proof g

/-- Proposition 8.2(2), the transfer of the orientation: if `H` is good in degree two and every
element of `Γ` acts trivially on `H²(S, ℤ/3)`, then every element of `Λ` acts trivially on
`H²(H, ℤ/3)`. -/
theorem prop_8_2_2_orientation (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex]
    [(pullback φ S).Normal] (hH : GoodInDegreeTwo (pullback φ S))
    (hor : ∀ γ : Γ, TrivialOnH2Mod3 (MulAut.conjNormal γ : MulAut S)) (x : Λ) :
    TrivialOnH2Mod3 (MulAut.conjNormal x : MulAut (pullback φ S)) :=
  prop_8_2_2_orientation_proof Λ Γ hΛ hΓ φ S hH hor x

/-- Lemma 8.3: if `Z(N) = 1`, two extensions of `Q` by `N` that induce the same outer action
`ρ : Q → Out(N)` are isomorphic as extensions. -/
theorem lemma_8_3 (N Q E₁ E₂ : Type) [Group N] [Group Q] [Group E₁] [Group E₂]
    (hN : Subgroup.center N = ⊥) (ρ : Q →* OuterAut N) (S₁ : GroupExtension N E₁ Q)
    (S₂ : GroupExtension N E₂ Q) (h₁ : InducesOuterAction S₁ ρ) (h₂ : InducesOuterAction S₂ ρ) :
    Nonempty (S₁.Equiv S₂) :=
  lemma_8_3_proof N Q E₁ E₂ hN ρ S₁ S₂ h₁ h₂

/-- Lemma 8.3: if `Z(N) = 1`, the map `e ↦ (conj_e, π(e))` is an isomorphism of `E` onto the fiber
product `Aut(N) ×_{Out(N)} Q`. -/
theorem lemma_8_3_fiber (N Q E : Type) [Group N] [Group Q] [Group E]
    (hN : Subgroup.center N = ⊥) (ρ : Q →* OuterAut N) (S : GroupExtension N E Q)
    (h : InducesOuterAction S ρ) :
    Function.Injective (S.conjAct.prod S.rightHom) ∧
    ∀ (α : MulAut N) (q : Q),
      (α, q) ∈ (S.conjAct.prod S.rightHom).range ↔ QuotientGroup.mk α = ρ q :=
  lemma_8_3_fiber_proof N Q E hN ρ S h

/-! ## Theorem 1.1 and Corollary 1.2 -/

/-- Theorem 1.1: every cocompact Fuchsian group is profinitely rigid in the absolute sense. Given
Corollary 7.1 of the paper (`SurfaceGroupRigidity`), a normal surface subgroup with its geometry
(`SurfaceSubgroup`), Nielsen realization with the lifted extension and the Riemann-Hurwitz formula
(`NielsenRealization`), and the theorem of Bridson, Conder and Reid for two cocompact Fuchsian
groups (`FuchsianRelativeRigidity`). -/
theorem thm_1_1 (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup) (hNR : NielsenRealization)
    (hBCR : FuchsianRelativeRigidity) (σ : Signature) (hσ : σ.Valid) (hχ : σ.chi < 0) :
    AbsolutelyProfinitelyRigid (OrbifoldGroup σ) :=
  thm_1_1_proof h71 hSel hNR hBCR σ hσ hχ

/-- Corollary 1.2: every hyperbolic triangle group `Δ(p, q, r)` is profinitely rigid in the absolute
sense. Given the same four statements as Theorem 1.1. -/
theorem cor_1_2 (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup) (hNR : NielsenRealization)
    (hBCR : FuchsianRelativeRigidity) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    AbsolutelyProfinitelyRigid (TriangleGroup p q r) :=
  cor_1_2_proof h71 hSel hNR hBCR p q r hp hq hr h

/-! ## Section 9: Theorem 1.3 -/

/-- Section 9, case 2: a finite group is profinitely rigid in the absolute sense. -/
theorem thm_1_3_finite (Γ : Type) [Group Γ] [Finite Γ] : AbsolutelyProfinitelyRigid Γ :=
  thm_1_3_finite_proof Γ

/-- Section 9, case 2: if `χ > 0` (a spherical or bad orbifold), the group is finite. -/
theorem spherical_finite (σ : Signature) (hσ : σ.Valid) (hχ : 0 < σ.chi) :
    Finite (OrbifoldGroup σ) :=
  spherical_finite_proof σ hσ hχ

/-- Section 9, case 3: `χ = 0` holds exactly for the torus and for the cone orders `(2, 2, 2, 2)`,
`(3, 3, 3)`, `(2, 4, 4)`, `(2, 3, 6)` on the sphere, in any order. -/
theorem euclidean_signatures (σ : Signature) (hσ : σ.Valid) :
    σ.chi = 0 ↔ (σ.genus = 1 ∧ σ.periods = []) ∨
      (σ.genus = 0 ∧ (σ.periods.Perm [2, 2, 2, 2] ∨ σ.periods.Perm [3, 3, 3] ∨
        σ.periods.Perm [2, 4, 4] ∨ σ.periods.Perm [2, 3, 6])) :=
  euclidean_signatures_proof σ hσ

/-- Section 9, case 3: a Euclidean orbifold group is `ℤ² ⋊ C_m`, where `C_m` is generated by a
matrix of finite order in `SL_2(ℤ)`. -/
theorem euclidean_groups (σ : Signature) (hσ : σ.Valid) (hχ : σ.chi = 0) :
    ∃ A : GL (Fin 2) ℤ, IsOfFinOrder A ∧ A.val.det = 1 ∧
      Nonempty (OrbifoldGroup σ ≃* WallpaperGroup A) :=
  euclidean_groups_proof σ hσ hχ

/-- Section 9, case 3: a matrix of finite order `m` in `SL_2(ℤ)` has `m ∈ {1, 2, 3, 4, 6}`, with
trace `2, -2, -1, 0, 1` respectively. -/
theorem rotation_orders (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1) :
    (orderOf A = 1 ∧ A.val.trace = 2) ∨ (orderOf A = 2 ∧ A.val.trace = -2) ∨
    (orderOf A = 3 ∧ A.val.trace = -1) ∨ (orderOf A = 4 ∧ A.val.trace = 0) ∨
    (orderOf A = 6 ∧ A.val.trace = 1) :=
  rotation_orders_proof A hA hdet

/-- Section 9, case 3 (class number one): two matrices in `SL_2(ℤ)` with the same trace
`τ ∈ {-1, 0, 1}` are conjugate in `GL_2(ℤ)`. -/
theorem rotation_conjugate (A B : GL (Fin 2) ℤ) (hA : A.val.det = 1) (hB : B.val.det = 1)
    (hτ : A.val.trace = B.val.trace) (hA' : A.val.trace = -1 ∨ A.val.trace = 0 ∨ A.val.trace = 1) :
    ∃ P : GL (Fin 2) ℤ, P * A * P⁻¹ = B :=
  rotation_conjugate_proof A B hA hB hτ hA'

/-- Section 9, case 3: for a matrix `A ≠ 1` of finite order in `SL_2(ℤ)`, every extension of `⟨A⟩`
by `ℤ²` with the matrix action splits, and its group is `ℤ² ⋊ ⟨A⟩`. -/
theorem euclidean_splitting (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) (E : Type) [Group E]
    (S : GroupExtension (Multiplicative (Fin 2 → ℤ)) E (Subgroup.zpowers A))
    (hS : ∀ e : E, S.conjAct e = matrixAction (S.rightHom e).val) :
    Nonempty S.Splitting ∧ Nonempty (E ≃* WallpaperGroup A) :=
  euclidean_splitting_proof A hA hdet hA1 E S hS

/-- Theorem 1.3, the Euclidean case: `ℤ² ⋊ ⟨A⟩`, for a matrix `A` of finite order in `SL_2(ℤ)`, is
profinitely rigid in the absolute sense. -/
theorem thm_1_3_euclidean (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1) :
    AbsolutelyProfinitelyRigid (WallpaperGroup A) :=
  thm_1_3_euclidean_proof A hA hdet

/-- Theorem 1.3 for `χ ≥ 0`: the group of every spherical, bad or Euclidean closed orientable
2-orbifold is profinitely rigid in the absolute sense. -/
theorem thm_1_3_nonneg (σ : Signature) (hσ : σ.Valid) (hχ : 0 ≤ σ.chi) :
    AbsolutelyProfinitelyRigid (OrbifoldGroup σ) :=
  thm_1_3_nonneg_proof σ hσ hχ

/-- Theorem 1.3: the group of every closed orientable 2-orbifold is profinitely rigid in the
absolute sense. Given the same four statements as Theorem 1.1, which only the case `χ < 0` uses. -/
theorem thm_1_3 (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup) (hNR : NielsenRealization)
    (hBCR : FuchsianRelativeRigidity) (σ : Signature) (hσ : σ.Valid) :
    AbsolutelyProfinitelyRigid (OrbifoldGroup σ) :=
  thm_1_3_proof h71 hSel hNR hBCR σ hσ

end FuchsianRigidity
