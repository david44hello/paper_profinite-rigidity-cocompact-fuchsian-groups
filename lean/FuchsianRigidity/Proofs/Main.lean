-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Schreier
public import FuchsianRigidity.Proofs.EuclideanGroups
public import FuchsianRigidity.Proofs.EuclideanRigidity
public import FuchsianRigidity.Proofs.Finite
public import FuchsianRigidity.Proofs.OuterAction
public import FuchsianRigidity.Proofs.Goodness
public import FuchsianRigidity.Proofs.Profinite
public import FuchsianRigidity.Proofs.Realization
public import FuchsianRigidity.Proofs.Spherical
public import FuchsianRigidity.Proofs.Transfer

/-!
# Cocompact Fuchsian groups and closed orientable 2-orbifold groups

The proofs of Proposition 8.2(1) for surface groups, Theorem 1.1, Corollary 1.2 and Theorem 1.3 from
the results of the other files.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ### Finite generation -/

instance main_finite_orbifoldGen (g k : ℕ) : Finite (OrbifoldGen g k) := by
  let f : OrbifoldGen g k → Fin g ⊕ Fin g ⊕ Fin k
    | .a i => .inl i
    | .b i => .inr (.inl i)
    | .x j => .inr (.inr j)
  refine Finite.of_injective f ?_
  rintro (i | i | i) (j | j | j) h <;> simp_all [f]

theorem main_orbifoldGroup_fg (σ : Signature) : Group.FG (OrbifoldGroup σ) := by
  have : Group.FG (FreeGroup (OrbifoldGen σ.genus σ.periods.length)) := inferInstance
  exact Group.fg_of_surjective (f := PresentedGroup.mk (orbifoldRels σ))
    (PresentedGroup.mk_surjective _)

/-! ### Proposition 8.2(1) for surface groups -/

theorem prop_8_2_1_surface_proof (h71 : SurfaceGroupRigidity) (Λ Γ : Type) [Group Λ] [Group Γ]
    (hΛ : Group.FG Λ) (hΛrf : Group.ResiduallyFinite Λ) (hΓ : Group.FG Γ)
    (φ : Completion Λ ≃ₜ* Completion Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex] (g : ℕ)
    (hg : 2 ≤ g) (hS : Nonempty (S ≃* SurfaceGroup g)) :
    Nonempty (pullback φ S ≃* S) := by
  obtain ⟨hidx, hcomp, -, -⟩ := prop_8_2_1_proof Λ Γ hΛ hΓ φ S
  obtain ⟨e⟩ := hS
  have hf : (pullback φ S).FiniteIndex := ⟨by rw [hidx]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hHfg : Group.FG (pullback φ S) := inferInstance
  have hSfg : Group.FG S := inferInstance
  have hsame : SameFiniteQuotients (pullback φ S) S :=
    (same_finite_quotients_iff_proof _ _ hHfg hSfg).mpr hcomp
  have hsame' : SameFiniteQuotients (pullback φ S) (SurfaceGroup g) := fun Q _ _ =>
    (hsame Q).trans (finite_isQuotientOf_congr e Q).symm
  obtain ⟨f⟩ := h71 g hg (pullback φ S) hHfg inferInstance hsame'
  exact ⟨f.trans e.symm⟩

/-! ### The extension given by a normal subgroup -/

section Extension

variable {E N : Type} [Group E] [Group N] (H : Subgroup E) [H.Normal] (e : H ≃* N)

omit [H.Normal] in
/-- An isomorphism carries the conjugation by `h` to the conjugation by `e h`. -/
theorem main_congr_conj (h : H) : MulAut.congr e (MulAut.conj h) = MulAut.conj (e h) := by
  ext n
  simp [MulAut.congr, MulAut.conj_apply]

/-- A normal subgroup `H` of `E` with an isomorphism `H ≅ N` gives an extension of `E / H` by
`N`. -/
def mainExtension : GroupExtension N E (E ⧸ H) where
  inl := H.subtype.comp e.symm.toMonoidHom
  rightHom := QuotientGroup.mk' H
  inl_injective := H.subtype_injective.comp e.symm.injective
  range_inl_eq_ker_rightHom := by
    rw [QuotientGroup.ker_mk', MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rightHom_surjective := QuotientGroup.mk'_surjective H

/-- Conjugation by `x` in the extension is the conjugation on `H`, carried to `N`. -/
theorem main_conjAct (x : E) :
    (mainExtension H e).conjAct x = MulAut.congr e (MulAut.conjNormal x) := by
  ext n
  apply (mainExtension H e).inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  simp [mainExtension, MulAut.congr, MulAut.conjNormal_apply]

/-- The outer action of `E / H` on `N`. -/
noncomputable def mainOuterAction : E ⧸ H →* OuterAut N :=
  QuotientGroup.lift H ((QuotientGroup.mk' _).comp (mainExtension H e).conjAct) (by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨e ⟨x, hx⟩, ?_⟩
    rw [main_conjAct, ← main_congr_conj]
    exact congrArg (MulAut.congr e) (MulAut.conjNormal_val (h := ⟨x, hx⟩)).symm)

theorem main_induces : InducesOuterAction (mainExtension H e) (mainOuterAction H e) :=
  fun _ => rfl

end Extension

/-! ### Theorem 1.1 -/

/-- In the situation of Selberg's lemma, only the elements of `S` act trivially on
`H_1(S, ℤ/3)`. -/
theorem main_faithful (hNR : NielsenRealization) {Γ : Type} [Group Γ] (S : Subgroup Γ) [S.Normal]
    [S.FiniteIndex] (g : ℕ) (hg : 2 ≤ g) (e : S ≃* SurfaceGroup g)
    (hcent : Subgroup.centralizer (S : Set Γ) = ⊥)
    (hor : ∀ γ : Γ, TrivialOnH2Mod3 (MulAut.conjNormal γ : MulAut S)) (γ : Γ)
    (hγ : TrivialOnH1Mod3 (MulAut.conjNormal γ : MulAut S)) : γ ∈ S := by
  have hpow : γ ^ S.index ∈ S := S.pow_index_mem γ
  have hα : (MulAut.congr e (MulAut.conjNormal γ)) ^ S.index ∈
      (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range := by
    refine ⟨e ⟨γ ^ S.index, hpow⟩, ?_⟩
    rw [← map_pow, ← map_pow]
    ext x
    have h : (MulAut.conjNormal (γ ^ S.index) : MulAut S) = MulAut.conj ⟨γ ^ S.index, hpow⟩ :=
      MulAut.conjNormal_val (h := ⟨γ ^ S.index, hpow⟩)
    rw [h]
    simp [MulAut.congr, MulAut.conj_apply]
  obtain ⟨s, hs⟩ := lemma_8_1_proof hNR g hg (MulAut.congr e (MulAut.conjNormal γ)) S.index
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hα (outer_trivialOnH2_congr e (hor γ))
    (outer_trivialOnH1Mod3_congr e hγ)
  have hconj : ∀ x : S, γ * x * γ⁻¹ = (e.symm s : Γ) * x * (e.symm s : Γ)⁻¹ := by
    intro x
    have h := congrArg (fun α : MulAut (SurfaceGroup g) => ((e.symm (α (e x)) : S) : Γ)) hs
    simpa [MulAut.congr, MulAut.conj_apply] using h.symm
  have hmem : (e.symm s : Γ)⁻¹ * γ ∈ Subgroup.centralizer (S : Set Γ) := by
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h := hconj ⟨x, hx⟩
    simp only at h
    calc x * ((e.symm s : Γ)⁻¹ * γ)
        = (e.symm s : Γ)⁻¹ * ((e.symm s : Γ) * x * (e.symm s : Γ)⁻¹) * γ := by group
      _ = (e.symm s : Γ)⁻¹ * (γ * x * γ⁻¹) * γ := by rw [h]
      _ = (e.symm s : Γ)⁻¹ * γ * x := by group
  rw [hcent, Subgroup.mem_bot, inv_mul_eq_one] at hmem
  rw [← hmem]
  exact (e.symm s).2

theorem thm_1_1_proof (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup)
    (hNR : NielsenRealization) (hBCR : FuchsianRelativeRigidity) (σ : Signature) (hσ : σ.Valid)
    (hχ : σ.chi < 0) : AbsolutelyProfinitelyRigid (OrbifoldGroup σ) := by
  intro Λ _ hΛ hΛrf hsame
  obtain ⟨S, hSn, hSf, ⟨g, hg, ⟨eS⟩⟩, hcent, hor⟩ := hSel σ hσ hχ
  have hΓ := main_orbifoldGroup_fg σ
  obtain ⟨φ⟩ := (same_finite_quotients_iff_proof Λ (OrbifoldGroup σ) hΛ hΓ).mp hsame
  obtain ⟨hidx, -, hHn, -⟩ := prop_8_2_1_proof Λ (OrbifoldGroup σ) hΛ hΓ φ S
  obtain ⟨eH⟩ := prop_8_2_1_surface_proof h71 Λ (OrbifoldGroup σ) hΛ hΛrf hΓ φ S g hg ⟨eS⟩
  let e : pullback φ S ≃* SurfaceGroup g := eH.trans eS
  have hHf : (pullback φ S).FiniteIndex := ⟨by rw [hidx]; exact hSf.index_ne_zero⟩
  have hQ : Finite (Λ ⧸ pullback φ S) := Subgroup.finite_quotient_of_finiteIndex
  have hgoodH : GoodInDegreeTwo (pullback φ S) :=
    outer_good_congr e.symm (surface_group_good_proof g)
  have hfaith := main_faithful hNR S g hg eS hcent hor
  have hH1 := prop_8_2_2_mod3_proof Λ (OrbifoldGroup σ) hΛ hΓ φ S hfaith
  have hH2 := prop_8_2_2_orientation_proof Λ (OrbifoldGroup σ) hΛ hΓ φ S hgoodH hor
  let T := mainExtension (pullback φ S) e
  let ρ := mainOuterAction (pullback φ S) e
  have hT : InducesOuterAction T ρ := main_induces _ _
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨x⟩ hx
    have hx' : T.conjAct x ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range :=
      (QuotientGroup.eq_one_iff _).mp ((hT x).symm.trans hx)
    obtain ⟨s, hs⟩ := hx'
    have h1 : TrivialOnH1Mod3 (T.conjAct x) := hs ▸ outer_trivialOnH1Mod3_conj s
    rw [main_conjAct] at h1
    have h2 := outer_trivialOnH1Mod3_congr e.symm h1
    have h3 : MulAut.congr e.symm (MulAut.congr e (MulAut.conjNormal x)) =
        (MulAut.conjNormal x : MulAut (pullback φ S)) := by
      ext y
      simp [MulAut.congr]
    rw [h3] at h2
    exact (QuotientGroup.eq_one_iff x).mpr (hH1 x h2)
  have hρor : ∀ (q : Λ ⧸ pullback φ S) (α : MulAut (SurfaceGroup g)),
      QuotientGroup.mk α = ρ q → TrivialOnH2Mod3 α := by
    rintro ⟨x⟩ α hα
    have h : (QuotientGroup.mk (T.conjAct x) : OuterAut (SurfaceGroup g)) = QuotientGroup.mk α :=
      (hT x).symm.trans hα.symm
    obtain ⟨s, hs⟩ := QuotientGroup.eq.mp h
    have hα' : α = T.conjAct x * MulAut.conj s := by rw [hs, mul_inv_cancel_left]
    rw [hα', main_conjAct]
    exact outer_trivialOnH2_mul (outer_trivialOnH2_congr e (hH2 x)) (outer_trivialOnH2_conj s)
  obtain ⟨τ, hτ, hτχ, -, T', hT'⟩ := hNR g _ ρ hg hρ hρor
  have hcenter : Subgroup.center (SurfaceGroup g) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    have hmem : ((eS.symm z : S) : OrbifoldGroup σ) ∈
        Subgroup.centralizer (S : Set (OrbifoldGroup σ)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have h := Subgroup.mem_center_iff.mp hz (eS ⟨x, hx⟩)
      have h' := congrArg (fun w => ((eS.symm w : S) : OrbifoldGroup σ)) h
      simpa using h'
    rw [hcent, Subgroup.mem_bot] at hmem
    have h1 : eS.symm z = 1 := Subtype.ext hmem
    simpa using h1
  obtain ⟨i⟩ := lemma_8_3_proof _ _ _ _ hcenter ρ T T' hT hT'
  have hsame' : SameFiniteQuotients (OrbifoldGroup τ) (OrbifoldGroup σ) := fun Q _ _ =>
    (finite_isQuotientOf_congr i.toMulEquiv Q).trans (hsame Q)
  obtain ⟨j⟩ := hBCR τ σ hτ hτχ hσ hχ hsame'
  exact ⟨i.toMulEquiv.trans j⟩

/-! ### Corollary 1.2 -/

/-- The relations of the orbifold group with cone orders `p, q, r` on the sphere. -/
theorem main_triangle_rels (p q r : ℕ) :
    let y : Fin 3 → OrbifoldGroup ⟨0, [p, q, r]⟩ := fun i => PresentedGroup.of (OrbifoldGen.x i)
    y 0 ^ p = 1 ∧ y 1 ^ q = 1 ∧ y 2 ^ r = 1 ∧ y 0 * y 1 * y 2 = 1 := by
  intro y
  have hx : ∀ j : Fin 3, y j ^ [p, q, r].get j = 1 := fun j =>
    (PresentedGroup.one_of_mem (rels := orbifoldRels ⟨0, [p, q, r]⟩) (Or.inr ⟨j, rfl⟩) :)
  have hw : PresentedGroup.mk (orbifoldRels ⟨0, [p, q, r]⟩) (orbifoldWord 0 3) = 1 :=
    PresentedGroup.one_of_mem (Or.inl rfl)
  have hw' : PresentedGroup.mk (orbifoldRels ⟨0, [p, q, r]⟩) (FreeGroup.of (OrbifoldGen.x 0)) *
      (PresentedGroup.mk (orbifoldRels ⟨0, [p, q, r]⟩) (FreeGroup.of (OrbifoldGen.x 1)) *
        PresentedGroup.mk (orbifoldRels ⟨0, [p, q, r]⟩) (FreeGroup.of (OrbifoldGen.x 2))) = 1 := by
    simpa [orbifoldWord, List.ofFn_succ, mul_assoc] using hw
  exact ⟨hx 0, hx 1, hx 2, (mul_assoc _ _ _).trans hw'⟩

/-- `Δ(p, q, r)` is the orbifold group with cone orders `p, q, r` on the sphere. -/
theorem main_triangle (p q r : ℕ) :
    Nonempty (OrbifoldGroup ⟨0, [p, q, r]⟩ ≃* TriangleGroup p q r) := by
  obtain ⟨h0, h1, h2, h3⟩ := main_triangle_rels p q r
  let t : Fin 3 → TriangleGroup p q r := PresentedGroup.of
  have t0 : t 0 ^ p = 1 := PresentedGroup.one_of_mem (by simp)
  have t1 : t 1 ^ q = 1 := PresentedGroup.one_of_mem (by simp)
  have t2 : t 2 ^ r = 1 := PresentedGroup.one_of_mem (by simp)
  have t3 : t 0 * t 1 * t 2 = 1 := PresentedGroup.one_of_mem (by simp)
  let f : OrbifoldGen 0 3 → TriangleGroup p q r
    | .a i => i.elim0
    | .b i => i.elim0
    | .x j => t j
  have hf : ∀ w ∈ orbifoldRels ⟨0, [p, q, r]⟩, FreeGroup.lift f w = 1 := by
    rintro w (rfl | ⟨j, rfl⟩)
    · simpa [orbifoldWord, List.ofFn_succ, mul_assoc, f] using t3
    · fin_cases j
      · simpa [f] using t0
      · simpa [f] using t1
      · simpa [f] using t2
  let y : Fin 3 → OrbifoldGroup ⟨0, [p, q, r]⟩ := fun i => PresentedGroup.of (OrbifoldGen.x i)
  have hy : ∀ w ∈ ({FreeGroup.of (0 : Fin 3) ^ p, FreeGroup.of 1 ^ q, FreeGroup.of 2 ^ r,
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2} : Set (FreeGroup (Fin 3))),
      FreeGroup.lift y w = 1 := by
    rintro w (rfl | rfl | rfl | rfl)
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) (PresentedGroup.toGroup hy) ?_ ?_⟩
  · refine PresentedGroup.ext fun z => ?_
    rcases z with i | i | j
    · exact i.elim0
    · exact i.elim0
    · simp [f, t, y]
  · refine PresentedGroup.ext fun i => ?_
    simp [f, t, y]

theorem cor_1_2_proof (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup)
    (hNR : NielsenRealization) (hBCR : FuchsianRelativeRigidity) (p q r : ℕ) (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hr : 2 ≤ r) (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    AbsolutelyProfinitelyRigid (TriangleGroup p q r) := by
  obtain ⟨e⟩ := main_triangle p q r
  refine rigid_of_mulEquiv e (thm_1_1_proof h71 hSel hNR hBCR ⟨0, [p, q, r]⟩ ?_ ?_)
  · intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  · simp only [Signature.chi, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.cast_zero]
    linarith

/-! ### Theorem 1.3 -/

theorem euclidean_groups_proof (σ : Signature) (hσ : σ.Valid) (hχ : σ.chi = 0) :
    ∃ A : GL (Fin 2) ℤ, IsOfFinOrder A ∧ A.val.det = 1 ∧
      Nonempty (OrbifoldGroup σ ≃* WallpaperGroup A) :=
  euclid_groups_of euclidean_signatures_proof σ hσ hχ

theorem thm_1_3_nonneg_proof (σ : Signature) (hσ : σ.Valid) (hχ : 0 ≤ σ.chi) :
    AbsolutelyProfinitelyRigid (OrbifoldGroup σ) := by
  rcases hχ.lt_or_eq with h | h
  · have := spherical_finite_proof σ hσ h
    exact thm_1_3_finite_proof _
  · obtain ⟨A, hA, hdet, ⟨e⟩⟩ := euclidean_groups_proof σ hσ h.symm
    exact rigid_of_mulEquiv e.symm (thm_1_3_euclidean_proof A hA hdet)

theorem thm_1_3_proof (h71 : SurfaceGroupRigidity) (hSel : SurfaceSubgroup)
    (hNR : NielsenRealization) (hBCR : FuchsianRelativeRigidity) (σ : Signature) (hσ : σ.Valid) :
    AbsolutelyProfinitelyRigid (OrbifoldGroup σ) := by
  rcases lt_or_ge σ.chi 0 with h | h
  · exact thm_1_1_proof h71 hSel hNR hBCR σ hσ h
  · exact thm_1_3_nonneg_proof σ hσ h

end FuchsianRigidity
