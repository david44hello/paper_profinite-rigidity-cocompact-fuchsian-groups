-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import FuchsianRigidity.Defs.Basic

/-!
# Rigidity along isomorphisms, and rigidity of finite groups
-/

@[expose] public section

namespace FuchsianRigidity

/-- Being a quotient of a group depends only on its isomorphism class. -/
theorem finite_isQuotientOf_congr {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (Q : Type)
    [Group Q] : IsQuotientOf Q Γ' ↔ IsQuotientOf Q Γ := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩

/-- Absolute profinite rigidity passes along group isomorphisms. -/
theorem rigid_of_mulEquiv {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ')
    (h : AbsolutelyProfinitelyRigid Γ) : AbsolutelyProfinitelyRigid Γ' := by
  intro Λ _ hfg hrf hsame
  have hsame' : SameFiniteQuotients Λ Γ := fun Q _ _ =>
    (hsame Q).trans (finite_isQuotientOf_congr e Q)
  obtain ⟨f⟩ := h Λ hfg hrf hsame'
  exact ⟨f.trans e⟩

/-- If `C(Λ) = C(Γ)` with `Γ` finite, every finite-index normal subgroup of `Λ` has index at most
`|Γ|`. -/
theorem finite_index_le_card {Λ Γ : Type} [Group Λ] [Group Γ] [Finite Γ]
    (hsame : SameFiniteQuotients Λ Γ) (H : FiniteIndexNormalSubgroup Λ) :
    H.toSubgroup.index ≤ Nat.card Γ := by
  have hQ : IsQuotientOf (Λ ⧸ H.toSubgroup) Λ :=
    ⟨QuotientGroup.mk' H.toSubgroup, QuotientGroup.mk'_surjective _⟩
  obtain ⟨f, hf⟩ := (hsame (Λ ⧸ H.toSubgroup)).mp hQ
  exact Nat.card_le_card_of_surjective f hf

/-- A residually finite group whose finite-index normal subgroups have index at most `B` is finite,
of order at most `B`. -/
theorem finite_of_index_bounded {Λ : Type} [Group Λ] [Group.ResiduallyFinite Λ] (B : ℕ)
    (hB : ∀ H : FiniteIndexNormalSubgroup Λ, H.toSubgroup.index ≤ B) :
    Nat.card Λ ≠ 0 ∧ Nat.card Λ ≤ B := by
  let s : Set ℕ := Set.range fun H : FiniteIndexNormalSubgroup Λ => H.toSubgroup.index
  have hne : s.Nonempty := ⟨_, ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤, rfl⟩⟩
  have hbdd : BddAbove s := ⟨B, by rintro _ ⟨H, rfl⟩; exact hB H⟩
  obtain ⟨H₀, hH₀⟩ := Nat.sSup_mem hne hbdd
  have hH₀' : H₀.toSubgroup.index = sSup s := hH₀
  have hmax : ∀ H : FiniteIndexNormalSubgroup Λ,
      H.toSubgroup.index ≤ H₀.toSubgroup.index := by
    intro H
    rw [hH₀']
    exact le_csSup hbdd ⟨H, rfl⟩
  have hle : ∀ H : FiniteIndexNormalSubgroup Λ, H₀.toSubgroup ≤ H.toSubgroup := by
    intro H
    have hK : (H ⊓ H₀).toSubgroup = H.toSubgroup ⊓ H₀.toSubgroup := rfl
    have hKle : (H ⊓ H₀).toSubgroup ≤ H₀.toSubgroup := by
      rw [hK]
      exact inf_le_right
    have heq : (H ⊓ H₀).toSubgroup = H₀.toSubgroup :=
      Subgroup.eq_of_index_dvd_index hKle
        (dvd_of_eq (le_antisymm (hmax _) (Subgroup.index_antitone hKle)))
    rw [← heq, hK]
    exact inf_le_left
  have hbot : H₀.toSubgroup = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    exact Group.eq_one_of_forall_finiteIndexNormalSubgroup x fun H =>
      FiniteIndexNormalSubgroup.mem_toSubgroup_iff.mp (hle H hx)
  have hcard : Nat.card Λ = H₀.toSubgroup.index := by
    rw [hbot, Subgroup.index_bot]
  rw [hcard]
  exact ⟨Subgroup.FiniteIndex.index_ne_zero, hB H₀⟩

/-- A finite group is profinitely rigid in the absolute sense. -/
theorem thm_1_3_finite_proof (Γ : Type) [Group Γ] [Finite Γ] : AbsolutelyProfinitelyRigid Γ := by
  intro Λ _ _ hrf hsame
  have := hrf
  obtain ⟨hne, hle⟩ := finite_of_index_bounded (Nat.card Γ) (finite_index_le_card hsame)
  have : Finite Λ := Nat.finite_of_card_ne_zero hne
  obtain ⟨f, hf⟩ := (hsame Γ).mpr ⟨MonoidHom.id Γ, Function.surjective_id⟩
  exact ⟨MulEquiv.ofBijective f (hf.bijective_of_nat_card_le hle)⟩

end FuchsianRigidity
