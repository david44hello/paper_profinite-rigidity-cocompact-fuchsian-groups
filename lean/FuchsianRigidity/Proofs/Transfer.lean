-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Tactic.LinearCombination
public import FuchsianRigidity.Defs.Basic
public import FuchsianRigidity.Defs.Outer
public import FuchsianRigidity.Proofs.Goodness
public import FuchsianRigidity.Proofs.Profinite

/-!
# Transfer of the action on mod-3 homology and cohomology

Let `φ : Λ̂ ≅ Γ̂`, let `S` be a normal subgroup of finite index in `Γ` and `H = Λ ∩ φ⁻¹(S̄)`. For
every normal subgroup `T ≤ S` of finite index in `Γ`, with `M = Λ ∩ φ⁻¹(T̄)`, the isomorphism
`Λ / M ≅ Γ / T` induced by `φ` restricts to an isomorphism `H / M ≅ S / T`, and these isomorphisms
are compatible as `T` varies. The relation `transfer_rel φ T x γ` says that `x M` corresponds to
`γ T`.

* `prop_8_2_2_mod3_proof`: the level `T = [S, S] S³` transfers the action on `H_1(-, ℤ/3)`.
* `prop_8_2_2_orientation_proof`: goodness in degree two reduces the action on `H²(-, ℤ/3)` to
  finite levels, where it is transferred.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## The correspondence at a finite level -/

/-- `x ∈ Λ` and `γ ∈ Γ` correspond at the level `T`: `φ(x) ∈ γ T̄`. -/
def transfer_rel {Λ Γ : Type} [Group Λ] [Group Γ] (φ : Completion Λ ≃ₜ* Completion Γ)
    (T : Subgroup Γ) (x : Λ) (γ : Γ) : Prop :=
  (toCompletion Γ γ)⁻¹ * φ (toCompletion Λ x) ∈ closureIn T

theorem transfer_rel_mono {Λ Γ : Type} [Group Λ] [Group Γ] (φ : Completion Λ ≃ₜ* Completion Γ)
    {T T' : Subgroup Γ} (h : T ≤ T') {x : Λ} {γ : Γ} (hx : transfer_rel φ T x γ) :
    transfer_rel φ T' x γ :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono h) hx

theorem transfer_pullback_normal {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] : (pullback φ T).Normal :=
  (prop_8_2_1_proof Λ Γ hΛ hΓ φ T).2.2.1

theorem transfer_pullback_finiteIndex {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] : (pullback φ T).FiniteIndex :=
  ⟨by rw [(prop_8_2_1_proof Λ Γ hΛ hΓ φ T).1]; exact Subgroup.FiniteIndex.index_ne_zero⟩

/-- The isomorphism `Λ / M ≅ Γ / T` whose graph is the correspondence at the level `T`. -/
theorem transfer_theta {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] [(pullback φ T).Normal] :
    ∃ θ : Λ ⧸ pullback φ T ≃* Γ ⧸ T, ∀ (x : Λ) (γ : Γ),
      θ (QuotientGroup.mk x) = QuotientGroup.mk γ ↔ transfer_rel φ T x γ := by
  obtain ⟨_, ψ, hψ⟩ := (prop_8_2_1_proof Λ Γ hΛ hΓ φ T).2.2
  exact ⟨ψ, hψ⟩

theorem transfer_rel_mem {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] {x : Λ} {γ : Γ} (h : transfer_rel φ T x γ) : x ∈ pullback φ T ↔ γ ∈ T := by
  have := transfer_pullback_normal hΛ hΓ φ T
  obtain ⟨θ, hθ⟩ := transfer_theta hΛ hΓ φ T
  rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff, ← (hθ x γ).2 h,
    EmbeddingLike.map_eq_one_iff]

theorem transfer_rel_mul {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] {x y : Λ} {γ δ : Γ} (hx : transfer_rel φ T x γ) (hy : transfer_rel φ T y δ) :
    transfer_rel φ T (x * y) (γ * δ) := by
  have := transfer_pullback_normal hΛ hΓ φ T
  obtain ⟨θ, hθ⟩ := transfer_theta hΛ hΓ φ T
  rw [← hθ] at hx hy ⊢
  rw [QuotientGroup.mk_mul, map_mul, hx, hy, QuotientGroup.mk_mul]

theorem transfer_rel_inv {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] {x : Λ} {γ : Γ} (hx : transfer_rel φ T x γ) : transfer_rel φ T x⁻¹ γ⁻¹ := by
  have := transfer_pullback_normal hΛ hΓ φ T
  obtain ⟨θ, hθ⟩ := transfer_theta hΛ hΓ φ T
  rw [← hθ] at hx ⊢
  rw [QuotientGroup.mk_inv, map_inv, hx, QuotientGroup.mk_inv]

theorem transfer_rel_left {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] (x : Λ) : ∃ γ : Γ, transfer_rel φ T x γ := by
  have := transfer_pullback_normal hΛ hΓ φ T
  obtain ⟨θ, hθ⟩ := transfer_theta hΛ hΓ φ T
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (θ (QuotientGroup.mk x))
  exact ⟨γ, (hθ x γ).1 hγ.symm⟩

theorem transfer_rel_right {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (T : Subgroup Γ) [T.Normal]
    [T.FiniteIndex] (γ : Γ) : ∃ x : Λ, transfer_rel φ T x γ := by
  have := transfer_pullback_normal hΛ hΓ φ T
  obtain ⟨θ, hθ⟩ := transfer_theta hΛ hΓ φ T
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (θ.symm (QuotientGroup.mk γ))
  exact ⟨x, (hθ x γ).1 (by rw [hx, MulEquiv.apply_symm_apply])⟩

/-- Two groups with a multiplicative correspondence that matches the normal subgroups `M` and `T`
have isomorphic quotients `A / M ≅ B / T`. -/
theorem transfer_quotient_equiv {A B : Type} [Group A] [Group B] (M : Subgroup A) (T : Subgroup B)
    [M.Normal] [T.Normal] (R : A → B → Prop)
    (hmul : ∀ {a a' b b'}, R a b → R a' b' → R (a * a') (b * b'))
    (hinv : ∀ {a b}, R a b → R a⁻¹ b⁻¹) (hl : ∀ a, ∃ b, R a b) (hr : ∀ b, ∃ a, R a b)
    (hm : ∀ {a b}, R a b → (a ∈ M ↔ b ∈ T)) :
    ∃ Θ : A ⧸ M ≃* B ⧸ T, ∀ a b, R a b → Θ (QuotientGroup.mk a) = QuotientGroup.mk b := by
  choose β hβ using hl
  have key : ∀ {a b b'}, R a b → R a b' → (QuotientGroup.mk b : B ⧸ T) = QuotientGroup.mk b' := by
    intro a b b' h h'
    rw [QuotientGroup.eq, ← hm (a := a⁻¹ * a) (hmul (hinv h) h'), inv_mul_cancel]
    exact M.one_mem
  let F : A →* B ⧸ T := MonoidHom.mk' (fun a => QuotientGroup.mk (β a)) fun a a' => by
    rw [← QuotientGroup.mk_mul]
    exact key (hβ _) (hmul (hβ a) (hβ a'))
  have hF : ∀ a b, R a b → F a = QuotientGroup.mk b := fun a b h => key (hβ a) h
  have hker : M = F.ker := by
    ext a
    rw [MonoidHom.mem_ker, hF a _ (hβ a), QuotientGroup.eq_one_iff, hm (hβ a)]
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, ha⟩ := hr b
    exact ⟨a, hF a b ha⟩
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective F hsurj), fun a b h => ?_⟩
  exact hF a b h

/-- For `T ≤ S` the correspondence at the level `T` induces an isomorphism `H / M ≅ S / T`. -/
theorem transfer_level {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (S T : Subgroup Γ) [S.Normal]
    [S.FiniteIndex] [T.Normal] [T.FiniteIndex] [(pullback φ T).Normal] (hTS : T ≤ S) :
    ∃ Θ : pullback φ S ⧸ (pullback φ T).subgroupOf (pullback φ S) ≃* S ⧸ T.subgroupOf S,
      ∀ (a : pullback φ S) (s : S), transfer_rel φ T a s →
        Θ (QuotientGroup.mk a) = QuotientGroup.mk s := by
  refine transfer_quotient_equiv ((pullback φ T).subgroupOf (pullback φ S)) (T.subgroupOf S)
    (fun a s => transfer_rel φ T (a : Λ) (s : Γ)) (fun h h' => transfer_rel_mul hΛ hΓ φ T h h')
    (fun h => transfer_rel_inv hΛ hΓ φ T h)
    (fun a => ?_) (fun s => ?_) (fun h => ?_)
  · obtain ⟨γ, hγ⟩ := transfer_rel_left hΛ hΓ φ T (a : Λ)
    exact ⟨⟨γ, (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hTS hγ)).1 a.2⟩, hγ⟩
  · obtain ⟨x, hx⟩ := transfer_rel_right hΛ hΓ φ T (s : Γ)
    exact ⟨⟨x, (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hTS hx)).2 s.2⟩, hx⟩
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact transfer_rel_mem hΛ hΓ φ T h

/-! ## The action on `H_1(-, ℤ/3)` -/

/-- The subgroup `[G, G] G³`. -/
def transfer_verbal (G : Type) [Group G] : Subgroup G :=
  commutator G ⊔ Subgroup.closure (Set.range fun y : G => y ^ 3)

instance transfer_verbal_characteristic (G : Type) [Group G] :
    (transfer_verbal G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  intro α
  rw [transfer_verbal, Subgroup.map_sup]
  refine sup_le_sup (Subgroup.characteristic_iff_map_le.1 inferInstance α) ?_
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  exact Subgroup.subset_closure ⟨α y, by simp⟩

theorem transfer_verbal_le {G : Type} [Group G] {K : Subgroup G}
    (hc : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ K) (h3 : ∀ a : G, a ^ 3 ∈ K) : transfer_verbal G ≤ K := by
  refine sup_le ?_ ?_
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    exact hc a b
  · rw [Subgroup.closure_le]
    rintro _ ⟨a, rfl⟩
    exact h3 a

theorem transfer_commutator_mem (G : Type) [Group G] (a b : G) :
    a * b * a⁻¹ * b⁻¹ ∈ transfer_verbal G :=
  Subgroup.mem_sup_left
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))

theorem transfer_cube_mem (G : Type) [Group G] (a : G) : a ^ 3 ∈ transfer_verbal G :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨a, rfl⟩)

/-- If `G` is finitely generated, then `G / [G, G] G³` is finite. -/
theorem transfer_verbal_finiteIndex (G : Type) [Group G] (hG : Group.FG G) :
    (transfer_verbal G).FiniteIndex := by
  let : CommGroup (G ⧸ transfer_verbal G) :=
    { (inferInstance : Group (G ⧸ transfer_verbal G)) with
      mul_comm := by
        intro p q
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have h := transfer_commutator_mem G b⁻¹ a⁻¹
        simpa [mul_assoc] using h }
  have : Group.FG (G ⧸ transfer_verbal G) := QuotientGroup.fg _
  have htors : IsMulTorsion (G ⧸ transfer_verbal G) := by
    intro p
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨3, by norm_num, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact transfer_cube_mem G a
  have : Finite (G ⧸ transfer_verbal G) := CommGroup.finite_of_fg_isMulTorsion _ htors
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A subgroup of finite index in a subgroup of finite index has finite index. -/
theorem transfer_map_finiteIndex {G : Type} [Group G] (S : Subgroup G) [S.FiniteIndex]
    (K : Subgroup S) [K.FiniteIndex] : (K.map S.subtype).FiniteIndex := by
  refine ⟨?_⟩
  rw [Subgroup.index_map_subtype]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

theorem prop_8_2_2_mod3_proof (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex]
    [(pullback φ S).Normal]
    (hfaith : ∀ γ : Γ, TrivialOnH1Mod3 (MulAut.conjNormal γ : MulAut S) → γ ∈ S) (x : Λ)
    (hx : TrivialOnH1Mod3 (MulAut.conjNormal x : MulAut (pullback φ S))) : x ∈ pullback φ S := by
  have := hΓ
  have hSfg : Group.FG S := inferInstance
  have := transfer_verbal_finiteIndex S hSfg
  let T : Subgroup Γ := (transfer_verbal S).map S.subtype
  have : T.Normal := ConjAct.normal_of_characteristic_of_normal
  have : T.FiniteIndex := transfer_map_finiteIndex S _
  have hTS : T ≤ S := Subgroup.map_subtype_le _
  have hT : ∀ s : S, (s : Γ) ∈ T ↔ s ∈ transfer_verbal S := fun s =>
    Subgroup.mem_map_iff_mem S.subtype_injective
  -- the correspondence at the level `T` restricts to `H` and `S`
  have hl : ∀ a : pullback φ S, ∃ s : S, transfer_rel φ T a s := fun a => by
    obtain ⟨γ, hγ⟩ := transfer_rel_left hΛ hΓ φ T (a : Λ)
    exact ⟨⟨γ, (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hTS hγ)).1 a.2⟩, hγ⟩
  -- `[H, H] H³ ≤ M`
  have hle : transfer_verbal (pullback φ S) ≤ (pullback φ T).subgroupOf (pullback φ S) := by
    refine transfer_verbal_le (fun a b => ?_) (fun a => ?_)
    · obtain ⟨s, hs⟩ := hl a
      obtain ⟨t, ht⟩ := hl b
      have h := transfer_rel_mul hΛ hΓ φ T (transfer_rel_mul hΛ hΓ φ T
        (transfer_rel_mul hΛ hΓ φ T hs ht) (transfer_rel_inv hΛ hΓ φ T hs))
        (transfer_rel_inv hΛ hΓ φ T ht)
      exact (transfer_rel_mem hΛ hΓ φ T h).2 ((hT _).2 (transfer_commutator_mem S s t))
    · obtain ⟨s, hs⟩ := hl a
      have h := transfer_rel_mul hΛ hΓ φ T (transfer_rel_mul hΛ hΓ φ T hs hs) hs
      have h3 := (hT _).2 (transfer_cube_mem S s)
      rw [Subgroup.mem_subgroupOf]
      simp only [pow_succ, pow_zero, one_mul] at h3 ⊢
      exact (transfer_rel_mem hΛ hΓ φ T h).2 h3
  obtain ⟨γ, hγ⟩ := transfer_rel_left hΛ hΓ φ T x
  refine (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hTS hγ)).2 (hfaith γ fun s => ?_)
  obtain ⟨y, hy⟩ := transfer_rel_right hΛ hΓ φ T (s : Γ)
  have hyH : y ∈ pullback φ S :=
    (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hTS hy)).2 s.2
  have h := transfer_rel_mul hΛ hΓ φ T (transfer_rel_inv hΛ hΓ φ T hy)
    (transfer_rel_mul hΛ hΓ φ T (transfer_rel_mul hΛ hΓ φ T hγ hy) (transfer_rel_inv hΛ hΓ φ T hγ))
  exact (hT _).1 ((transfer_rel_mem hΛ hΓ φ T h).1 (hle (hx ⟨y, hyH⟩)))

/-! ## The action on `H²(-, ℤ/3)` -/

theorem transfer_cocycle_comp {A B : Type} [Group A] [Group B] (ρ : A →* B) {f : B → B → ZMod 3}
    (hf : IsCocycle f) : IsCocycle fun a b => f (ρ a) (ρ b) := by
  intro a b c
  simpa only [map_mul] using hf (ρ a) (ρ b) (ρ c)

theorem transfer_cocycle_sub {A : Type} [Group A] {f g : A → A → ZMod 3} (hf : IsCocycle f)
    (hg : IsCocycle g) : IsCocycle fun a b => f a b - g a b := by
  intro a b c
  have h₁ := hf a b c
  have h₂ := hg a b c
  linear_combination h₁ - h₂

theorem transfer_coboundary_comp {A B : Type} [Group A] [Group B] (ρ : A →* B)
    {f : B → B → ZMod 3} (hf : IsCoboundary f) : IsCoboundary fun a b => f (ρ a) (ρ b) := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨fun a => c (ρ a), fun a b => by simpa only [map_mul] using hc (ρ a) (ρ b)⟩

/-- If `f` and `F` are cohomologous, then `α^* f - f` is a coboundary as soon as `α^* F - F` is. -/
theorem transfer_coboundary_change {A : Type} [Group A] (α : MulAut A) {f F : A → A → ZMod 3}
    (hfF : IsCoboundary fun a b => f a b - F a b)
    (hF : IsCoboundary fun a b => F (α a) (α b) - F a b) :
    IsCoboundary fun a b => f (α a) (α b) - f a b := by
  obtain ⟨c, hc⟩ := hfF
  obtain ⟨d, hd⟩ := hF
  refine ⟨fun a => c (α a) - c a + d a, fun a b => ?_⟩
  have h₁ := hc (α a) (α b)
  have h₂ := hc a b
  have h₃ := hd a b
  simp only [map_mul] at h₁ ⊢
  linear_combination h₁ - h₂ + h₃

/-- A finite-index subgroup `K` of a finite-index normal subgroup `S` of `G` contains a finite-index
normal subgroup of `G`. -/
theorem transfer_core {G : Type} [Group G] (S : Subgroup G) [S.FiniteIndex] (K : Subgroup S)
    [K.FiniteIndex] : ∃ T : Subgroup G, T.Normal ∧ T.FiniteIndex ∧ T ≤ S ∧ T.subgroupOf S ≤ K := by
  have := transfer_map_finiteIndex S K
  refine ⟨(K.map S.subtype).normalCore, inferInstance, inferInstance,
    (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le _), fun s hs => ?_⟩
  exact (Subgroup.mem_map_iff_mem S.subtype_injective).1 (Subgroup.normalCore_le _ hs)

/-- The finite-level form: a cocycle `F` on `H / M`, for `M = Λ ∩ φ⁻¹(T̄)`, has an inflation to `H`
whose class is fixed by `x`. -/
theorem transfer_orientation_level {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (φ : Completion Λ ≃ₜ* Completion Γ) (S T : Subgroup Γ) [S.Normal]
    [S.FiniteIndex] [T.Normal] [T.FiniteIndex] (hTS : T ≤ S) [(pullback φ S).Normal]
    [(pullback φ T).Normal]
    (hor : ∀ γ : Γ, TrivialOnH2Mod3 (MulAut.conjNormal γ : MulAut S)) (x : Λ)
    (F : pullback φ S ⧸ (pullback φ T).subgroupOf (pullback φ S) →
      pullback φ S ⧸ (pullback φ T).subgroupOf (pullback φ S) → ZMod 3) (hF : IsCocycle F) :
    IsCoboundary fun a b : pullback φ S =>
      inflate _ F ((MulAut.conjNormal x : MulAut (pullback φ S)) a)
        ((MulAut.conjNormal x : MulAut (pullback φ S)) b) - inflate _ F a b := by
  obtain ⟨Θ, hΘ⟩ := transfer_level hΛ hΓ φ S T hTS
  obtain ⟨γ, hγ⟩ := transfer_rel_left hΛ hΓ φ T x
  -- the transported cocycle on `S / T` and the action of `γ` on `S / T`
  let h : S ⧸ T.subgroupOf S → S ⧸ T.subgroupOf S → ZMod 3 := fun p q => F (Θ.symm p) (Θ.symm q)
  have hh : IsCocycle h := transfer_cocycle_comp Θ.symm.toMonoidHom hF
  have hconj : T.subgroupOf S ≤
      (T.subgroupOf S).comap (MulAut.conjNormal γ : MulAut S).toMonoidHom := fun s hs =>
    (inferInstance : T.Normal).conj_mem s hs γ
  let κ : S ⧸ T.subgroupOf S →* S ⧸ T.subgroupOf S := QuotientGroup.map _ _ _ hconj
  have hk : IsCocycle fun p q => h (κ p) (κ q) - h p q :=
    transfer_cocycle_sub (transfer_cocycle_comp κ hh) hh
  -- goodness of `S`: the difference is a coboundary on a finite quotient `S / K`
  obtain ⟨K, _, _, hKT, hcob⟩ := good_injective S (T.subgroupOf S) inferInstance inferInstance _ hk
    (hor γ (inflate (T.subgroupOf S) h) (transfer_cocycle_comp (QuotientGroup.mk' _) hh))
  obtain ⟨T₁, _, _, hT₁S, hT₁K⟩ := transfer_core S K
  have hT₁T : T₁ ≤ T := fun t ht =>
    hKT (hT₁K (Subgroup.mem_subgroupOf.2 ht : (⟨t, hT₁S ht⟩ : S) ∈ T₁.subgroupOf S))
  have := transfer_pullback_normal hΛ hΓ φ T₁
  obtain ⟨Θ₁, hΘ₁⟩ := transfer_level hΛ hΓ φ S T₁ hT₁S
  let ρ : pullback φ S →* S ⧸ K :=
    (QuotientGroup.map (T₁.subgroupOf S) K (MonoidHom.id S) hT₁K).comp
      (Θ₁.toMonoidHom.comp (QuotientGroup.mk' _))
  have hl : ∀ a : pullback φ S, ∃ s : S, transfer_rel φ T₁ a s := fun a => by
    obtain ⟨δ, hδ⟩ := transfer_rel_left hΛ hΓ φ T₁ (a : Λ)
    exact ⟨⟨δ, (transfer_rel_mem hΛ hΓ φ S (transfer_rel_mono φ hT₁S hδ)).1 a.2⟩, hδ⟩
  -- the levels `K` and `T` are compatible
  have hρ : ∀ a : pullback φ S,
      QuotientGroup.map K (T.subgroupOf S) (MonoidHom.id S) hKT (ρ a) =
        Θ (QuotientGroup.mk a) := by
    intro a
    obtain ⟨s, hs⟩ := hl a
    have h₁ : ρ a = QuotientGroup.mk s := by
      change QuotientGroup.map (T₁.subgroupOf S) K (MonoidHom.id S) hT₁K
        (Θ₁ (QuotientGroup.mk a)) = _
      rw [hΘ₁ a s hs]
      rfl
    rw [h₁, hΘ a s (transfer_rel_mono φ hT₁T hs)]
    rfl
  -- `κ` corresponds to the conjugation by `x`
  have hκ : ∀ a : pullback φ S, κ (Θ (QuotientGroup.mk a)) =
      Θ (QuotientGroup.mk ((MulAut.conjNormal x : MulAut (pullback φ S)) a)) := by
    intro a
    obtain ⟨s, hs⟩ := hl a
    have hs' := transfer_rel_mono φ hT₁T hs
    rw [hΘ a s hs', hΘ _ ((MulAut.conjNormal γ : MulAut S) s)]
    · rfl
    · exact transfer_rel_mul hΛ hΓ φ T (transfer_rel_mul hΛ hΓ φ T hγ hs')
        (transfer_rel_inv hΛ hΓ φ T hγ)
  have hfin := transfer_coboundary_comp ρ hcob
  simp only [hρ, hκ, h, MulEquiv.symm_apply_apply] at hfin
  exact hfin

theorem prop_8_2_2_orientation_proof (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex]
    [(pullback φ S).Normal] (hH : GoodInDegreeTwo (pullback φ S))
    (hor : ∀ γ : Γ, TrivialOnH2Mod3 (MulAut.conjNormal γ : MulAut S)) (x : Λ) :
    TrivialOnH2Mod3 (MulAut.conjNormal x : MulAut (pullback φ S)) := by
  intro f hf
  have := transfer_pullback_finiteIndex hΛ hΓ φ S
  obtain ⟨N, _, _, f', hf', hff'⟩ := hH.1 f hf
  -- a level `M ≤ N` that is normal in `Λ`, and the corresponding level `T` in `Γ`
  obtain ⟨M, _, _, hMH, hMN⟩ := transfer_core (pullback φ S) N
  obtain ⟨T, hTn, hTf, hTM⟩ : ∃ T : Subgroup Γ, T.Normal ∧ T.FiniteIndex ∧ pullback φ T = M :=
    ⟨pullback φ.symm M, transfer_pullback_normal hΓ hΛ φ.symm M,
      transfer_pullback_finiteIndex hΓ hΛ φ.symm M, pullback_pullback_symm φ M⟩
  subst hTM
  have hTS : T ≤ S := by
    have h := pullback_mono φ.symm hMH
    have h₁ : pullback φ.symm (pullback φ T) = T := pullback_pullback_symm φ.symm T
    have h₂ : pullback φ.symm (pullback φ S) = S := pullback_pullback_symm φ.symm S
    rwa [h₁, h₂] at h
  refine transfer_coboundary_change _ hff' ?_
  exact transfer_orientation_level hΛ hΓ φ S T hTS hor x
    (fun p q => f' (QuotientGroup.map _ N (MonoidHom.id _) hMN p)
      (QuotientGroup.map _ N (MonoidHom.id _) hMN q))
    (transfer_cocycle_comp (QuotientGroup.map _ N (MonoidHom.id _) hMN) hf')

end FuchsianRigidity
