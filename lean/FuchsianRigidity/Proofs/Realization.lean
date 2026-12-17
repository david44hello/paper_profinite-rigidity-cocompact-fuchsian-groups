-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Module.Hom
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Transfer
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer
public import FuchsianRigidity.Defs.Inputs
public import FuchsianRigidity.Proofs.Homology

/-!
# Finite-order outer automorphisms that act trivially on homology

`lemma_8_1_proof`: for `g ≥ 2`, a finite-order class in `Out(π_1(Σ_g))` that acts trivially on
`H²(Σ_g, ℤ/3)` and on `H_1(Σ_g, ℤ/3)` is trivial, given Kerckhoff's theorem.

The class acts trivially on `H_1(Σ_g, ℤ)`. If it is not trivial, it generates a finite cyclic
group `Q` of order at least `2`, and Kerckhoff's theorem gives a cocompact Fuchsian extension `E` of
`Q` by `π_1(Σ_g)`. By transfer every homomorphism `π_1(Σ_g) → ℚ` extends to `E`, so the genus of
`E` is at least `g`. This contradicts `χ(E) = (2 - 2g) / |Q|`.
-/

@[expose] public section

namespace FuchsianRigidity

open scoped commutatorElement

/-! ## Automorphisms that act trivially on homology and cohomology -/

/-- Inner automorphisms act trivially on `H²(G, ℤ/3)`. -/
theorem realization_conj_h2 {G : Type} [Group G] (g : G) : TrivialOnH2Mod3 (MulAut.conj g) := by
  intro f hf
  refine ⟨fun x => f (g * x * g⁻¹) g - f g x, fun x y => ?_⟩
  have h1 := hf (g * x * g⁻¹) (g * y * g⁻¹) g
  have h2 := hf (g * x * g⁻¹) g y
  have h3 := hf g x y
  have e1 : g * x * g⁻¹ * (g * y * g⁻¹) = g * (x * y) * g⁻¹ := by group
  have e2 : g * y * g⁻¹ * g = g * y := by group
  have e3 : g * x * g⁻¹ * g = g * x := by group
  rw [e1, e2] at h1
  rw [e3] at h2
  simp only [MulAut.conj_apply]
  linear_combination -h1 + h2 - h3

/-- The automorphisms that act trivially on `H²(G, ℤ/3)` form a subgroup. -/
def realization_h2Subgroup (G : Type) [Group G] : Subgroup (MulAut G) where
  carrier := {α | TrivialOnH2Mod3 α}
  one_mem' := fun f _ => ⟨0, fun x y => by simp⟩
  mul_mem' := by
    intro α β hα hβ f hf
    obtain ⟨c, hc⟩ := hα f hf
    obtain ⟨d, hd⟩ := hβ f hf
    refine ⟨fun x => c (β x) + d x, fun x y => ?_⟩
    have h1 := hc (β x) (β y)
    have h2 := hd x y
    simp only [MulAut.mul_apply, map_mul] at *
    linear_combination h1 + h2
  inv_mem' := by
    intro α hα f hf
    obtain ⟨c, hc⟩ := hα f hf
    refine ⟨fun x => -c (α⁻¹ x), fun x y => ?_⟩
    have h1 := hc (α⁻¹ x) (α⁻¹ y)
    simp only [MulAut.apply_inv_self, map_mul] at *
    linear_combination -h1

/-- The automorphisms that act trivially on `H_1(G, ℤ)` form a subgroup. -/
def realization_h1Subgroup (G : Type) [Group G] : Subgroup (MulAut G) where
  carrier := {α | TrivialOnH1 α}
  one_mem' := fun x => by simp
  mul_mem' := by
    intro α β hα hβ x
    have h := mul_mem (hβ x) (hα (β x))
    have e : x⁻¹ * β x * ((β x)⁻¹ * α (β x)) = x⁻¹ * (α * β) x := by
      rw [MulAut.mul_apply]; group
    rwa [e] at h
  inv_mem' := by
    intro α hα x
    have h := inv_mem (hα (α⁻¹ x))
    rwa [MulAut.apply_inv_self, mul_inv_rev, inv_inv] at h

/-- Inner automorphisms act trivially on `H_1(G, ℤ)`. -/
theorem realization_conj_h1 {G : Type} [Group G] (g : G) : TrivialOnH1 (MulAut.conj g) := by
  intro x
  have h : ⁅x⁻¹, g⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have e : ⁅x⁻¹, g⁆ = x⁻¹ * MulAut.conj g x := by
    rw [commutatorElement_def, MulAut.conj_apply]; group
  rwa [e] at h

/-- If a subgroup `K` of `Aut(G)` contains `Inn(G)` and `α`, then it contains every representative
of every power of the class of `α`. -/
theorem realization_mem_of_class {G : Type} [Group G] (K : Subgroup (MulAut G))
    (hK : (MulAut.conj : G →* MulAut G).range ≤ K) {α β : MulAut G} (hα : α ∈ K)
    (hβ : (QuotientGroup.mk β : OuterAut G) ∈ Subgroup.zpowers (QuotientGroup.mk α : OuterAut G)) :
    β ∈ K := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hβ
  rw [← QuotientGroup.mk_zpow] at hn
  have h := mul_mem (zpow_mem hα n) (hK (QuotientGroup.eq.mp hn))
  rwa [mul_inv_cancel_left] at h

/-- An automorphism that acts trivially on `H_1(G, ℤ)` fixes every homomorphism to `ℚ`. -/
theorem realization_hom_invariant {G : Type} [Group G] {α : MulAut G} (hα : TrivialOnH1 α)
    (f : G →* Multiplicative ℚ) (x : G) : f (α x) = f x := by
  have h := Abelianization.commutator_subset_ker f (hα x)
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

/-! ## Transfer -/

/-- The transfer of an invariant homomorphism, on the normal subgroup itself, is its power with
exponent the index. -/
theorem realization_transfer {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [H.Normal]
    [H.FiniteIndex] (φ : H →* A) (hφ : ∀ (g : G) (h k : H), (k : G) = g⁻¹ * h * g → φ k = φ h)
    (h : H) : φ.transfer (h : G) = φ h ^ H.index := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_def φ default (h : G), Subgroup.leftTransversals.diff]
  rw [Finset.prod_congr rfl (g := fun _ => φ h), Finset.prod_const, Finset.card_univ,
    Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  intro q _
  refine hφ ((default : H.LeftTransversal).2.leftQuotientEquiv q : G) h _ ?_
  have hq : (h : G)⁻¹ • q = q := by
    induction q using QuotientGroup.induction_on with
    | H y =>
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      have := (inferInstance : H.Normal).conj_mem _ h.2 y⁻¹
      simpa [mul_assoc] using this
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, hq, smul_eq_mul, mul_assoc]

/-- For an extension of a finite group `Q` by `N`, every homomorphism `N → ℚ` that is invariant
under the conjugations extends to the whole group. -/
theorem realization_extend {N E Q : Type} [Group N] [Group E] [Group Q] [Finite Q]
    (T : GroupExtension N E Q) (f : N →* Multiplicative ℚ)
    (hf : ∀ (e : E) (n : N), f (T.conjAct e n) = f n) :
    ∃ F : Additive E →+ ℚ, ∀ n : N, F (Additive.ofMul (T.inl n)) = (f n).toAdd := by
  have hfin : T.inl.range.FiniteIndex := by
    rw [T.range_inl_eq_ker_rightHom]
    infer_instance
  let ι := MonoidHom.ofInjective T.inl_injective
  let φ : T.inl.range →* Multiplicative ℚ := f.comp ι.symm.toMonoidHom
  have hι : ∀ n : N, φ ⟨T.inl n, n, rfl⟩ = f n := fun n => by
    change f (ι.symm ⟨T.inl n, n, rfl⟩) = f n
    congr 1
    rw [MulEquiv.symm_apply_eq]
    rfl
  have hφ : ∀ (g : E) (h k : T.inl.range), (k : E) = g⁻¹ * h * g → φ k = φ h := by
    rintro g ⟨_, n, rfl⟩ ⟨_, k, rfl⟩ hk
    have e : k = T.conjAct g⁻¹ n := T.inl_injective (by
      rw [T.inl_conjAct_comm, inv_inv]; exact hk)
    rw [hι, hι, e, hf]
  have hne : (T.inl.range.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hfin.index_ne_zero
  refine ⟨{ toFun := fun e => (T.inl.range.index : ℚ)⁻¹ * (φ.transfer e.toMul).toAdd
            map_zero' := by simp
            map_add' := fun x y => by simp [mul_add] }, fun n => ?_⟩
  have h := realization_transfer T.inl.range φ hφ ⟨T.inl n, n, rfl⟩
  rw [hι] at h
  change (T.inl.range.index : ℚ)⁻¹ * (φ.transfer (T.inl n)).toAdd = _
  rw [h, toAdd_pow, nsmul_eq_mul, inv_mul_cancel_left₀ hne]

/-! ## Homomorphisms to `ℚ` -/

/-- The generators `a_i` and `b_i`. -/
def realization_gen (g k : ℕ) : Fin g ⊕ Fin g → OrbifoldGen g k :=
  Sum.elim OrbifoldGen.a OrbifoldGen.b

/-- A homomorphism `π_1(Σ_g) → ℚ` can take arbitrary values on the generators. -/
theorem realization_surface_hom (g : ℕ) (v : Fin g ⊕ Fin g → ℚ) :
    ∃ f : SurfaceGroup g →* Multiplicative ℚ,
      ∀ s, f (PresentedGroup.of (realization_gen g 0 s)) = Multiplicative.ofAdd (v s) := by
  let w : OrbifoldGen g 0 → Multiplicative ℚ
    | .a i => Multiplicative.ofAdd (v (Sum.inl i))
    | .b i => Multiplicative.ofAdd (v (Sum.inr i))
    | .x _ => 1
  have hw : ∀ r ∈ orbifoldRels ⟨g, []⟩, FreeGroup.lift w r = 1 := by
    rintro r (rfl | ⟨j, rfl⟩)
    · simp only [orbifoldWord, map_mul, map_list_prod, List.map_ofFn]
      have h1 : (List.ofFn (⇑(FreeGroup.lift w) ∘ fun i : Fin g =>
          FreeGroup.of (OrbifoldGen.a i) * FreeGroup.of (OrbifoldGen.b i) *
            (FreeGroup.of (OrbifoldGen.a i))⁻¹ * (FreeGroup.of (OrbifoldGen.b i))⁻¹)).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hy
        simp only [Function.comp_apply, map_mul, map_inv]
        rw [mul_comm (FreeGroup.lift w (FreeGroup.of (OrbifoldGen.a i)))]
        simp
      refine (congrArg₂ (· * ·) h1 ?_).trans (one_mul 1)
      simp
    · exact j.elim0
  refine ⟨PresentedGroup.toGroup hw, ?_⟩
  rintro (i | i)
  · exact PresentedGroup.toGroup.of hw
  · exact PresentedGroup.toGroup.of hw

/-- A homomorphism from a Fuchsian group to `ℚ` that is zero on all `a_i` and `b_i` is zero. -/
theorem realization_orbifold_hom (σ : Signature) (hσ : σ.Valid)
    (f : Additive (OrbifoldGroup σ) →+ ℚ)
    (hf : ∀ s, f (Additive.ofMul (PresentedGroup.of (realization_gen _ _ s))) = 0) : f = 0 := by
  have hmul : AddMonoidHom.toMultiplicativeRight f = 1 := by
    refine PresentedGroup.ext fun y => ?_
    rw [MonoidHom.one_apply]
    refine Multiplicative.toAdd.injective ?_
    change f (Additive.ofMul (PresentedGroup.of y)) = 0
    cases y with
    | a i => exact hf (Sum.inl i)
    | b i => exact hf (Sum.inr i)
    | x j =>
      have hr : (PresentedGroup.of (OrbifoldGen.x j) : OrbifoldGroup σ) ^ σ.periods.get j = 1 :=
        PresentedGroup.one_of_mem (rels := orbifoldRels σ) (Or.inr ⟨j, rfl⟩)
      have hm : σ.periods.get j ≠ 0 := by
        have := hσ _ (List.get_mem σ.periods j)
        omega
      have h := congrArg (fun z => f (Additive.ofMul z)) hr
      simp only [ofMul_pow, map_nsmul, ofMul_one, map_zero, nsmul_eq_mul, mul_eq_zero,
        Nat.cast_eq_zero] at h
      exact h.resolve_left hm
  exact AddMonoidHom.toMultiplicativeRight.injective hmul

/-- If every homomorphism `π_1(Σ_g) → ℚ` extends to the group of `σ`, then the genus of `σ` is at
least `g`. -/
theorem realization_genus_le (g : ℕ) (σ : Signature) (hσ : σ.Valid)
    (j : SurfaceGroup g →* OrbifoldGroup σ)
    (hj : ∀ f : SurfaceGroup g →* Multiplicative ℚ, ∃ F : Additive (OrbifoldGroup σ) →+ ℚ,
      ∀ n, F (Additive.ofMul (j n)) = (f n).toAdd) : g ≤ σ.genus := by
  let evalE : (Additive (OrbifoldGroup σ) →+ ℚ) →ₗ[ℚ] (Fin σ.genus ⊕ Fin σ.genus → ℚ) :=
    { toFun := fun F s => F (Additive.ofMul (PresentedGroup.of (realization_gen _ _ s)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let evalS : (Additive (OrbifoldGroup σ) →+ ℚ) →ₗ[ℚ] (Fin g ⊕ Fin g → ℚ) :=
    { toFun := fun F s => F (Additive.ofMul (j (PresentedGroup.of (realization_gen g 0 s))))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : Function.Injective evalE := by
    refine (injective_iff_map_eq_zero evalE).mpr fun F hF => ?_
    exact realization_orbifold_hom σ hσ F fun s => congrFun hF s
  have hS : Function.Surjective evalS := by
    intro v
    obtain ⟨f, hf⟩ := realization_surface_hom g v
    obtain ⟨F, hF⟩ := hj f
    refine ⟨F, funext fun s => ?_⟩
    change F (Additive.ofMul (j (PresentedGroup.of (realization_gen g 0 s)))) = v s
    rw [hF, hf, toAdd_ofAdd]
  have := FiniteDimensional.of_injective evalE hE
  have h1 := LinearMap.finrank_le_finrank_of_injective hE
  have h2 := LinearMap.finrank_le_finrank_of_surjective hS
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1 h2
  omega

/-- The Euler characteristic is at most `2 - 2h`, where `h` is the genus. -/
theorem realization_chi_le (σ : Signature) : σ.chi ≤ 2 - 2 * (σ.genus : ℚ) := by
  rw [Signature.chi, sub_le_self_iff]
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hy
  rw [sub_nonneg, one_div]
  exact Nat.cast_inv_le_one m

/-! ## The lemma -/

/-- For `g ≥ 2`, an automorphism of `π_1(Σ_g)` that has a positive inner power and acts trivially on
`H²(Σ_g, ℤ/3)` and on `H_1(Σ_g, ℤ/3)` is inner. Given Kerckhoff's theorem. -/
theorem lemma_8_1_proof (hNR : NielsenRealization) (g : ℕ) (hg : 2 ≤ g)
    (α : MulAut (SurfaceGroup g)) (m : ℕ) (hm : 0 < m)
    (hα : α ^ m ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range)
    (hor : TrivialOnH2Mod3 α) (h3 : TrivialOnH1Mod3 α) :
    α ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range := by
  have h1 : TrivialOnH1 α := lemma_8_1_integral_proof g α m hm hα h3
  by_contra hne
  let cc : OuterAut (SurfaceGroup g) := QuotientGroup.mk α
  have hcc : cc ≠ 1 := fun h => hne ((QuotientGroup.eq_one_iff α).mp h)
  have hpow : cc ^ m = 1 := (QuotientGroup.eq_one_iff (α ^ m)).mpr hα
  have hfin : Finite (Subgroup.zpowers cc) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).finite_zpowers
  have hnt : Nontrivial (Subgroup.zpowers cc) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr fun h => hcc (Subgroup.zpowers_eq_bot.mp h)
  have hcard : 2 ≤ Nat.card (Subgroup.zpowers cc) := Finite.one_lt_card
  obtain ⟨σ, hσ, hχ, hmul, T, hT⟩ := hNR g (Subgroup.zpowers cc) (Subgroup.zpowers cc).subtype hg
    (Subgroup.subtype_injective _) fun q β hβ =>
      realization_mem_of_class (realization_h2Subgroup _)
        (by rintro _ ⟨y, rfl⟩; exact realization_conj_h2 y) hor (hβ ▸ q.2)
  have hgenus : g ≤ σ.genus := by
    refine realization_genus_le g σ hσ T.inl fun f => realization_extend T f fun e n => ?_
    refine realization_hom_invariant (realization_mem_of_class (realization_h1Subgroup _)
      (by rintro _ ⟨y, rfl⟩; exact realization_conj_h1 y) h1 ?_) f n
    exact hT e ▸ (T.rightHom e).2
  have hle := realization_chi_le σ
  have hgenus' : (g : ℚ) ≤ σ.genus := Nat.cast_le.mpr hgenus
  have hcard' : (2 : ℚ) ≤ Nat.card (Subgroup.zpowers cc) := by exact_mod_cast hcard
  have hprod := mul_le_mul_of_nonpos_right hcard' hχ.le
  linarith

end FuchsianRigidity
