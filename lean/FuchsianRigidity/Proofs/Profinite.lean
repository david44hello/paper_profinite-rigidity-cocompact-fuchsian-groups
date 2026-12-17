-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import FuchsianRigidity.Defs.Basic
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Finite quotients and profinite completion

A compatible family of epimorphisms onto the finite quotients gives a
surjection of completions. Mutual surjections give an isomorphism since the
sets of continuous homomorphisms to each finite group are finite.
-/

noncomputable section
open CategoryTheory ProfiniteGrp.ProfiniteCompletion

namespace FuchsianRigidity
namespace CompletionTools

variable {G L Q : Type} [Group G] [Group L] [Group Q]

theorem dense (G : Type) [Group G] : DenseRange (toCompletion G) :=
  denseRange (GrpCat.of G)

/-- The unique continuous extension to the completion. -/
def extend {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (f : G →* P) : Completion G →ₜ* P :=
  (lift (G := GrpCat.of G) (P := ProfiniteGrp.of P) (GrpCat.ofHom f)).hom

@[simp]
theorem extend_eta {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (f : G →* P) (x : G) :
    extend f (toCompletion G x) = f x :=
  CategoryTheory.congr_fun
    (lift_eta (G := GrpCat.of G) (P := ProfiniteGrp.of P) (GrpCat.ofHom f)) x

/-- The coordinate belonging to a given finite-index normal subgroup. -/
def coord (N : FiniteIndexNormalSubgroup G) : Completion G →* G ⧸ N.toSubgroup :=
  ((ProfiniteGrp.limitCone (diagram (GrpCat.of G))).π.app N).hom.toMonoidHom

theorem coord_continuous (N : FiniteIndexNormalSubgroup G)
    [TopologicalSpace (G ⧸ N.toSubgroup)] [DiscreteTopology (G ⧸ N.toSubgroup)] :
    Continuous (coord N) := by
  let H := ((ProfiniteGrp.limitCone (diagram (GrpCat.of G))).π.app N).hom
  rw [DiscreteTopology.eq_bot (α := G ⧸ N.toSubgroup)]
  exact H.continuous

theorem coord_ext {a b : Completion G}
    (h : ∀ N : FiniteIndexNormalSubgroup G, coord N a = coord N b) : a = b :=
  ProfiniteGrp.limit_ext (diagram (GrpCat.of G)) a b h

@[simp]
theorem coord_eta (N : FiniteIndexNormalSubgroup G) (x : G) :
    coord N (toCompletion G x) = QuotientGroup.mk x := rfl

theorem coord_compat {M N : FiniteIndexNormalSubgroup G} (h : M ≤ N) (x : Completion G) :
    QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) h (coord M x) = coord N x :=
  x.property h.hom

theorem finite_hom [Group.FG G] [Finite Q] : Finite (G →* Q) := by
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let := hfin.to_subtype
  refine Finite.of_injective (fun f : G →* Q => fun x : S => f x) ?_
  intro f g h
  exact MonoidHom.eq_of_eqOn_dense hS (fun x hx => congrFun h ⟨x,hx⟩)

/-- A continuous bijection between compact Hausdorff groups has continuous inverse. -/
def compactEquiv {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] (f : X →ₜ* Y) (hf : Function.Bijective f) : X ≃ₜ* Y :=
  let e := MulEquiv.ofBijective f hf
  let h : Continuous e.toEquiv := f.continuous
  ⟨e, h, h.homeoOfEquivCompactToT2.continuous_invFun⟩

theorem hit [TopologicalSpace Q] [DiscreteTopology Q]
    (f : Completion G →ₜ* Q) (x : Completion G) :
    ∃ g, f (toCompletion G g) = f x :=
  (dense G).exists_mem_open ((isOpen_discrete {f x}).preimage f.continuous) ⟨x, rfl⟩

/-- Epimorphisms to finite quotients, with transition maps given by composition. -/
def epiDiagram (L G : Type) [Group L] [Group G] :
    FiniteIndexNormalSubgroup G ⥤ Type where
  obj N := {f : L →* G ⧸ N.toSubgroup // Function.Surjective f}
  map {M N} h := ↾fun f => ⟨(QuotientGroup.map M.toSubgroup N.toSubgroup
    (MonoidHom.id _) h.le).comp f.val,
    (QuotientGroup.map_surjective_of_surjective _ _ (MonoidHom.id _)
      (QuotientGroup.mk'_surjective _) h.le).comp f.property⟩
  map_id M := by
    ext f x
    change QuotientGroup.map M.toSubgroup M.toSubgroup (MonoidHom.id _) (le_refl M)
      (f.val x) = f.val x
    obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective M.toSubgroup (f.val x)
    rw [← hz]
    rfl
  map_comp {M N K} f g := by
    ext p x
    change QuotientGroup.map M.toSubgroup K.toSubgroup (MonoidHom.id _) (f.le.trans g.le)
      (p.val x) = QuotientGroup.map N.toSubgroup K.toSubgroup (MonoidHom.id _) g.le
        (QuotientGroup.map M.toSubgroup N.toSubgroup (MonoidHom.id _) f.le (p.val x))
    obtain ⟨z,hz⟩ := QuotientGroup.mk'_surjective M.toSubgroup (p.val x)
    rw [← hz]
    rfl

theorem exists_dense_coordinates [Group.FG L] (h : SameFiniteQuotients L G) :
    ∃ f : L →* Completion G, ∀ N : FiniteIndexNormalSubgroup G,
      Function.Surjective ((coord N).comp f) := by
  have : ∀ N, Finite ((epiDiagram L G).obj N) := fun N => by
    have := finite_hom (G := L) (Q := G ⧸ N.toSubgroup)
    exact inferInstanceAs (Finite {f : L →* G ⧸ N.toSubgroup // Function.Surjective f})
  have : ∀ N, Nonempty ((epiDiagram L G).obj N) := fun N => by
    obtain ⟨f,hf⟩ := (h (G ⧸ N.toSubgroup)).mpr
      ⟨QuotientGroup.mk' _, QuotientGroup.mk'_surjective _⟩
    exact ⟨⟨f, hf⟩⟩
  obtain ⟨t, ht⟩ := nonempty_sections_of_finite_cofiltered_system (epiDiagram L G)
  let p : ∀ N : FiniteIndexNormalSubgroup G, L →* G ⧸ N.toSubgroup := fun N => (t N).val
  let f : L →* Completion G :=
    { toFun := fun x => ⟨fun N => p N x, fun _ _ u =>
        congrArg (fun v => v.val x) (ht u)⟩
      map_one' := coord_ext fun N => map_one (p N)
      map_mul' := fun x y => coord_ext fun N => map_mul (p N) x y }
  exact ⟨f, fun N => (t N).property⟩

theorem exists_epimorphism [Group.FG L] (h : SameFiniteQuotients L G) :
    ∃ f : Completion L →ₜ* Completion G, Function.Surjective f := by
  obtain ⟨p,hp⟩ := exists_dense_coordinates h
  refine ⟨extend p, fun y => ?_⟩
  let F := fun N : FiniteIndexNormalSubgroup G =>
    {x : Completion L | coord N (extend p x) = coord N y}
  have hc (N) : IsClosed (F N) := by
    let : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
    have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
    exact isClosed_eq ((coord_continuous N).comp (extend p).continuous) continuous_const
  have hn (N) : (F N).Nonempty := by
    obtain ⟨a,ha⟩ := hp N (coord N y)
    exact ⟨toCompletion L a, show coord N (extend p (toCompletion L a)) = _ by
      rw [extend_eta]; exact ha⟩
  have hd {M N} (hm : M ≤ N) : F M ⊆ F N := by
    intro x hx
    change coord M (extend p x) = coord M y at hx
    change coord N (extend p x) = coord N y
    rw [← coord_compat hm, hx, coord_compat]
  have : Nonempty (FiniteIndexNormalSubgroup G) :=
    ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    (fun M N => ⟨M ⊓ N, hd inf_le_left, hd inf_le_right⟩) hn (fun N => (hc N).isCompact) hc
  exact ⟨x, coord_ext (Set.mem_iInter.mp hx)⟩

theorem finite_continuous_hom [Group.FG G] [Finite Q] [TopologicalSpace Q] [T2Space Q] :
    Finite (Completion G →ₜ* Q) := by
  have := finite_hom (G := G) (Q := Q)
  refine Finite.of_injective
    (fun f : Completion G →ₜ* Q => f.toMonoidHom.comp (toCompletion G)) ?_
  intro f g he
  apply ContinuousMonoidHom.ext
  exact congrFun ((dense G).equalizer f.continuous g.continuous
    (funext fun x => DFunLike.congr_fun he x))

/-- A continuous surjective endomorphism is injective. Precomposition permutes the
finite set of continuous homomorphisms to each finite quotient. -/
theorem hopfian [Group.FG G] (f : Completion G →ₜ* Completion G)
    (hf : Function.Surjective f) : Function.Injective f := by
  intro x y hxy
  apply coord_ext
  intro N
  let : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
  have := finite_continuous_hom (G := G) (Q := G ⧸ N.toSubgroup)
  let pre := fun g : Completion G →ₜ* G ⧸ N.toSubgroup => g.comp f
  have hpre : Function.Injective pre := by
    intro g k h
    apply ContinuousMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := hf z
    exact DFunLike.congr_fun h w
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective hpre ⟨coord N, coord_continuous N⟩
  exact (DFunLike.congr_fun hg x).symm.trans
    ((congrArg g hxy).trans (DFunLike.congr_fun hg y))

theorem quotient_transport (φ : Completion L ≃ₜ* Completion G) [Finite Q]
    (h : IsQuotientOf Q G) : IsQuotientOf Q L := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨f,hf⟩ := h
  let g := (extend f).comp (⟨φ.toMulEquiv.toMonoidHom, φ.continuous⟩ :
    Completion L →ₜ* Completion G)
  refine ⟨g.toMonoidHom.comp (toCompletion L), fun q => ?_⟩
  obtain ⟨x,rfl⟩ := hf q
  obtain ⟨y,hy⟩ := hit g (φ.symm (toCompletion G x))
  refine ⟨y, hy.trans ?_⟩
  change extend f (φ (φ.symm _)) = _
  rw [φ.apply_symm_apply, extend_eta]

end CompletionTools

open CompletionTools

/-- Finite quotients determine the profinite completion of a finitely generated group. -/
public theorem same_finite_quotients_iff_proof (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) :
    SameFiniteQuotients Λ Γ ↔ Nonempty (Completion Λ ≃ₜ* Completion Γ) := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_epimorphism h
    obtain ⟨g, hg⟩ := exists_epimorphism (L := Γ) (G := Λ) (fun Q _ _ => (h Q).symm)
    have hi := hopfian (g.comp f) (hg.comp hf)
    exact ⟨compactEquiv f ⟨fun _ _ he => hi (congrArg g he), hf⟩⟩
  · rintro ⟨φ⟩ Q _ _
    exact ⟨quotient_transport φ.symm, quotient_transport φ⟩

namespace CompletionTools
variable {G L : Type} [Group G] [Group L]

/-- Restrict a continuous homomorphism to the original group. Its original kernel is
the closure of the discrete kernel because the target is discrete. -/
theorem closure_kernel {D : Type} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (f : Completion G →ₜ* D) (N : Subgroup G) (hn : ∀ g, g ∈ N ↔ f (toCompletion G g) = 1) :
    closureIn N = f.toMonoidHom.ker := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨g,hg,rfl⟩
      exact (hn g).mp hg
    · exact isClosed_eq f.continuous continuous_const
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    have ho : IsOpen {z | f z = 1} :=
      (isOpen_discrete {(1 : D)}).preimage f.continuous
    obtain ⟨g,hgU,hg⟩ := (dense G).exists_mem_open (hU.inter ho) ⟨x,hxU,hx⟩
    exact ⟨toCompletion G g, hgU, g, (hn g).mpr hg, rfl⟩

theorem closure_eq (S : Subgroup G) [S.Normal] [S.FiniteIndex] :
    closureIn S = (coord (FiniteIndexNormalSubgroup.ofSubgroup S)).ker := by
  let N := FiniteIndexNormalSubgroup.ofSubgroup S
  let : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
  exact closure_kernel ⟨coord N, coord_continuous N⟩ S
    (fun g => (QuotientGroup.eq_one_iff (N := S) g).symm)

def transport (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] : Completion L →* G ⧸ S :=
  (coord (FiniteIndexNormalSubgroup.ofSubgroup S)).comp φ.toMulEquiv.toMonoidHom

theorem transport_cont (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] [t : TopologicalSpace (G ⧸ S)] [d : DiscreteTopology (G ⧸ S)] :
    Continuous (transport φ S) := by
  let N := FiniteIndexNormalSubgroup.ofSubgroup S
  let : TopologicalSpace (G ⧸ N.toSubgroup) := t
  have : DiscreteTopology (G ⧸ N.toSubgroup) := d
  exact (coord_continuous N).comp φ.continuous

theorem mem_pullback (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] (x : L) :
    x ∈ pullback φ S ↔ transport φ S (toCompletion L x) = 1 := by
  unfold pullback
  rw [closure_eq]
  rfl

theorem closure_pullback (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] : closureIn (pullback φ S) = (transport φ S).ker := by
  let : TopologicalSpace (G ⧸ S) := ⊥
  have : DiscreteTopology (G ⧸ S) := ⟨rfl⟩
  exact closure_kernel ⟨transport φ S, transport_cont φ S⟩ _ (mem_pullback φ S)

end CompletionTools

/-- Inclusion of finite-index subgroups transfers across an isomorphism of completions. -/
public theorem pullback_mono {Λ Γ : Type} [Group Λ] [Group Γ] (φ : Completion Λ ≃ₜ* Completion Γ)
    {S T : Subgroup Γ} (h : S ≤ T) : pullback φ S ≤ pullback φ T := by
  exact Subgroup.comap_mono (Subgroup.topologicalClosure_mono (Subgroup.map_mono h))

/-- Pullback for the inverse isomorphism reverses the subgroup correspondence. -/
public theorem pullback_pullback_symm {Λ Γ : Type} [Group Λ] [Group Γ]
    (φ : Completion Λ ≃ₜ* Completion Γ) (N : Subgroup Λ) [N.Normal] [N.FiniteIndex] :
    pullback φ (pullback φ.symm N) = N := by
  ext x
  change φ (toCompletion Λ x) ∈ closureIn (pullback φ.symm N) ↔ _
  rw [closure_pullback]
  change coord (FiniteIndexNormalSubgroup.ofSubgroup N) (φ.symm (φ _)) = 1 ↔ _
  rw [φ.symm_apply_apply, coord_eta]
  exact QuotientGroup.eq_one_iff x

namespace CompletionTools

variable {G L : Type} [Group G] [Group L]

def includeCompletion (S : Subgroup G) : Completion S →ₜ* Completion G :=
  extend ((toCompletion G).comp S.subtype)

@[simp] theorem include_eta (S : Subgroup G) (x : S) :
    includeCompletion S (toCompletion S x) = toCompletion G x :=
  extend_eta _ x

theorem include_range (S : Subgroup G) :
    (includeCompletion S).toMonoidHom.range = closureIn S := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change includeCompletion S x ∈ closureIn S
    refine (dense S).induction_on (p := fun z => includeCompletion S z ∈ closureIn S)
      x (isClosed_closure.preimage (includeCompletion S).continuous) ?_
    intro s
    rw [include_eta]
    exact Subgroup.le_topologicalClosure _ ⟨s, s.property, rfl⟩
  · apply Subgroup.topologicalClosure_minimal
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨toCompletion S ⟨s,hs⟩, include_eta S ⟨s,hs⟩⟩
    · exact (isCompact_range (includeCompletion S).continuous).isClosed

/-- Every finite-index normal subgroup of `S` contains the intersection with
`S` of some finite-index normal subgroup of `G`. -/
theorem smaller_normal (S : Subgroup G) [S.FiniteIndex] (K : FiniteIndexNormalSubgroup S) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ x : S, x.val ∈ N.toSubgroup → x ∈ K.toSubgroup := by
  let M := K.toSubgroup.map S.subtype
  have : M.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.finiteIndex_iff.mp inferInstance)
      (Subgroup.finiteIndex_iff.mp inferInstance)
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup M.normalCore, fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := M.normalCore_le hx
  exact S.subtype_injective he ▸ hy

theorem include_injective (S : Subgroup G) [S.FiniteIndex] :
    Function.Injective (includeCompletion S) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  apply coord_ext
  intro K
  obtain ⟨N,hN⟩ := smaller_normal S K
  let : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
  have : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
  let : TopologicalSpace (S ⧸ K.toSubgroup) := ⊥
  have : DiscreteTopology (S ⧸ K.toSubgroup) := ⟨rfl⟩
  let U := {z | coord N (includeCompletion S z) = 1}
  have ho : IsOpen U :=
    (isOpen_discrete {(1 : G ⧸ N.toSubgroup)}).preimage
      ((coord_continuous N).comp (includeCompletion S).continuous)
  have hu : x ∈ U := by
    change coord N (includeCompletion S x) = 1
    rw [hx, map_one]
  obtain ⟨s, hs, hk⟩ := (dense S).exists_mem_open
    (ho.inter ((isOpen_discrete {coord K x}).preimage (coord_continuous K))) ⟨x,hu,rfl⟩
  change coord N (includeCompletion S (toCompletion S s)) = 1 at hs
  rw [include_eta, coord_eta] at hs
  change coord K (toCompletion S s) = coord K x at hk
  rw [← hk, coord_eta, map_one]
  exact (QuotientGroup.eq_one_iff _).mpr (hN s ((QuotientGroup.eq_one_iff _).mp hs))

/-- The completion of a finite-index subgroup maps homeomorphically onto its closure. -/
def subgroupEquiv (S : Subgroup G) [S.FiniteIndex] : Completion S ≃ₜ* closureIn S := by
  have hm (x : Completion S) : includeCompletion S x ∈ closureIn S := by
    rw [← include_range]
    exact ⟨x, rfl⟩
  let f : Completion S →ₜ* closureIn S :=
    ⟨(includeCompletion S).toMonoidHom.codRestrict _ hm,
     (includeCompletion S).continuous.subtype_mk hm⟩
  refine compactEquiv f ⟨fun _ _ he => include_injective S (congrArg Subtype.val he), ?_⟩
  rintro ⟨y,hy⟩
  rw [← include_range] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x, Subtype.ext hx⟩

/-- The given isomorphism identifies the two closures, by the kernel description. -/
def closureTransport (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] : closureIn (pullback φ S) ≃ₜ* closureIn S := by
  have hm (x : Completion L) : x ∈ closureIn (pullback φ S) ↔ φ x ∈ closureIn S := by
    rw [closure_pullback, closure_eq S]
    rfl
  exact
    { toFun := fun x => ⟨φ x, (hm x).mp x.property⟩
      invFun := fun y => ⟨φ.symm y, (hm _).mpr (by rw [φ.apply_symm_apply]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.val y.val)
      continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _ }

theorem transport_surjective (φ : Completion L ≃ₜ* Completion G) (S : Subgroup G)
    [S.Normal] [S.FiniteIndex] : Function.Surjective ((transport φ S).comp (toCompletion L)) := by
  let : TopologicalSpace (G ⧸ S) := ⊥
  have : DiscreteTopology (G ⧸ S) := ⟨rfl⟩
  let f : Completion L →ₜ* G ⧸ S := ⟨transport φ S, transport_cont φ S⟩
  intro q
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective S q
  obtain ⟨y,hy⟩ := hit f (φ.symm (toCompletion G x))
  refine ⟨y, hy.trans ?_⟩
  change coord (FiniteIndexNormalSubgroup.ofSubgroup S) (φ (φ.symm _)) = _
  rw [φ.apply_symm_apply, coord_eta]
  rfl

end CompletionTools

/-- The finite-index correspondence, with the induced map on quotients. -/
public theorem prop_8_2_1_proof (Λ Γ : Type) [Group Λ] [Group Γ] (_hΛ : Group.FG Λ)
    (_hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex] :
    (pullback φ S).index = S.index ∧ Nonempty (Completion (pullback φ S) ≃ₜ* Completion S) ∧
    ∃ (_ : (pullback φ S).Normal) (ψ : Λ ⧸ pullback φ S ≃* Γ ⧸ S), ∀ (x : Λ) (γ : Γ),
      ψ (QuotientGroup.mk x) = QuotientGroup.mk γ ↔
        (toCompletion Γ γ)⁻¹ * φ (toCompletion Λ x) ∈ closureIn S := by
  -- The correspondence itself does not require finite generation.
  let f := (transport φ S).comp (toCompletion Λ)
  have hk : pullback φ S = f.ker := Subgroup.ext (mem_pullback φ S)
  have hn : (pullback φ S).Normal := hk.symm ▸ f.normal_ker
  have hi : (pullback φ S).FiniteIndex := by
    rw [hk]
    exact Subgroup.finiteIndex_ker f
  let ψ : Λ ⧸ pullback φ S ≃* Γ ⧸ S := (QuotientGroup.quotientMulEquivOfEq hk).trans
    (QuotientGroup.quotientKerEquivOfSurjective f (transport_surjective φ S))
  refine ⟨Nat.card_congr ψ.toEquiv, ⟨(subgroupEquiv (pullback φ S)).trans
    ((closureTransport φ S).trans (subgroupEquiv S).symm)⟩, hn, ψ, ?_⟩
  intro x γ
  rw [closure_eq, MonoidHom.mem_ker, map_mul, map_inv, coord_eta, inv_mul_eq_one]
  exact eq_comm

/-- Proposition 8.2(1), the diagram of short exact sequences. The maps on the left
extend the subgroup inclusions. Both rows have the same finite quotient, with
open kernels, and both squares commute with the original isomorphism. -/
public theorem prop_8_2_1_diagram_proof (Λ Γ : Type) [Group Λ] [Group Γ]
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
      (∀ u, j (e u) = φ (i u)) ∧ ∀ v, q (φ v) = p v := by
  let H := pullback φ S
  let N := FiniteIndexNormalSubgroup.ofSubgroup S
  let p := transport φ S
  let q := coord N
  have hk : H = (p.comp (toCompletion Λ)).ker := Subgroup.ext (mem_pullback φ S)
  have hi : H.FiniteIndex := by
    rw [hk]
    exact Subgroup.finiteIndex_ker _
  have hqs : Function.Surjective q := by
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup z
    exact ⟨toCompletion Γ x, rfl⟩
  have hps : Function.Surjective p := hqs.comp φ.surjective
  let : TopologicalSpace (Γ ⧸ N.toSubgroup) := ⊥
  have : DiscreteTopology (Γ ⧸ N.toSubgroup) := ⟨rfl⟩
  have ho : IsOpen (q.ker : Set (Completion Γ)) :=
    (isOpen_discrete {(1 : Γ ⧸ N.toSubgroup)}).preimage (coord_continuous N)
  let a := subgroupEquiv H
  let b := subgroupEquiv S
  let c := closureTransport φ S
  let e := a.trans (c.trans b.symm)
  refine ⟨e, includeCompletion H, includeCompletion S, p, q, include_eta H,
    include_eta S, fun _ => rfl, include_injective H, include_injective S, hps, hqs,
    (include_range H).trans (closure_pullback φ S), (include_range S).trans (closure_eq S),
    ho.preimage φ.continuous, ho, ?_, fun _ => rfl⟩
  intro u
  exact congrArg Subtype.val (b.apply_symm_apply (c (a u)))

end FuchsianRigidity
