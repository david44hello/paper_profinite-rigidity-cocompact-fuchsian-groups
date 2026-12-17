-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer

/-!
# Extensions with a given outer action

* An extension `E` of `Q` by a group `N` with trivial center is the fiber product
  `Aut(N) ×_{Out(N)} Q`, so it is determined by its outer action `Q → Out(N)`.
* For a matrix `A ≠ 1` of finite order in `SL_2(ℤ)`, every extension of `⟨A⟩` by `ℤ²` with the
  matrix action splits: `A` has no nonzero fixed vector, so a lift of `A` to the extension has the
  same order as `A`.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## Extensions of a group with trivial center -/

section Centerless

variable {N Q E : Type} [Group N] [Group Q] [Group E]

/-- The element `inl n` acts on `N` by the conjugation by `n`. -/
theorem ext_conjAct_inl (S : GroupExtension N E Q) (n : N) :
    S.conjAct (S.inl n) = MulAut.conj n := by
  ext x
  apply S.inl_injective
  rw [S.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- If `Z(N) = 1`, then `n ↦ conj_n` is injective. -/
theorem ext_eq_one_of_conj (hN : Subgroup.center N = ⊥) {n : N} (h : MulAut.conj n = 1) :
    n = 1 := by
  rw [← Subgroup.mem_bot, ← hN, Subgroup.mem_center_iff]
  intro x
  have hx : n * x * n⁻¹ = x := by
    rw [← MulAut.conj_apply, h, MulAut.one_apply]
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm

theorem lemma_8_3_fiber_proof (N Q E : Type) [Group N] [Group Q] [Group E]
    (hN : Subgroup.center N = ⊥) (ρ : Q →* OuterAut N) (S : GroupExtension N E Q)
    (h : InducesOuterAction S ρ) :
    Function.Injective (S.conjAct.prod S.rightHom) ∧
    ∀ (α : MulAut N) (q : Q),
      (α, q) ∈ (S.conjAct.prod S.rightHom).range ↔ QuotientGroup.mk α = ρ q := by
  refine ⟨?_, fun α q => ⟨?_, fun hα => ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro e he
    rw [MonoidHom.prod_apply, Prod.mk_eq_one] at he
    obtain ⟨n, rfl⟩ : e ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom]
      exact he.2
    rw [ext_eq_one_of_conj hN ((ext_conjAct_inl S n).symm.trans he.1), map_one]
  · rintro ⟨e, he⟩
    rw [MonoidHom.prod_apply, Prod.mk.injEq] at he
    rw [← he.1, ← he.2, h e]
  · obtain ⟨e, rfl⟩ := S.rightHom_surjective q
    rw [h e, eq_comm, QuotientGroup.eq] at hα
    obtain ⟨n, hn⟩ := hα
    refine ⟨e * S.inl n, ?_⟩
    rw [MonoidHom.prod_apply, map_mul, map_mul, ext_conjAct_inl, hn, mul_inv_cancel_left,
      S.rightHom_inl, mul_one]

theorem lemma_8_3_proof (N Q E₁ E₂ : Type) [Group N] [Group Q] [Group E₁] [Group E₂]
    (hN : Subgroup.center N = ⊥) (ρ : Q →* OuterAut N) (S₁ : GroupExtension N E₁ Q)
    (S₂ : GroupExtension N E₂ Q) (h₁ : InducesOuterAction S₁ ρ) (h₂ : InducesOuterAction S₂ ρ) :
    Nonempty (S₁.Equiv S₂) := by
  obtain ⟨hinj₁, hran₁⟩ := lemma_8_3_fiber_proof N Q E₁ hN ρ S₁ h₁
  obtain ⟨hinj₂, hran₂⟩ := lemma_8_3_fiber_proof N Q E₂ hN ρ S₂ h₂
  have hran : (S₁.conjAct.prod S₁.rightHom).range = (S₂.conjAct.prod S₂.rightHom).range := by
    ext ⟨α, q⟩
    rw [hran₁, hran₂]
  let f : E₁ ≃* E₂ := (MonoidHom.ofInjective hinj₁).trans
    ((MulEquiv.subgroupCongr hran).trans (MonoidHom.ofInjective hinj₂).symm)
  have hf : ∀ e : E₁, (S₂.conjAct.prod S₂.rightHom) (f e) = (S₁.conjAct.prod S₁.rightHom) e :=
    fun e => MonoidHom.apply_ofInjective_symm hinj₂ _
  refine ⟨{ f with inl_comm := ?_, rightHom_comm := ?_ }⟩
  · funext n
    apply hinj₂
    refine (hf (S₁.inl n)).trans ?_
    rw [MonoidHom.prod_apply, MonoidHom.prod_apply, ext_conjAct_inl, ext_conjAct_inl,
      S₁.rightHom_inl, S₂.rightHom_inl]
  · funext e
    exact congrArg Prod.snd (hf e)

end Centerless

/-! ## Extensions of a finite group of rotations by `ℤ²` -/

/-- A matrix in `SL_2(ℤ)` with a nonzero fixed vector has trace `2`. -/
theorem ext_trace_eq_two (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (v : Fin 2 → ℤ)
    (hv : v ≠ 0) (hM : M.mulVec v = v) : M.trace = 2 := by
  have h0 : (M - 1).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, hM, Matrix.one_mulVec, sub_self]
  rw [Matrix.det_fin_two] at hdet h0
  rw [Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne, sub_zero] at h0
  linear_combination hdet - h0

/-- A matrix of finite order in `SL_2(ℤ)` with trace `2` is the identity. -/
theorem ext_eq_one_of_trace (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (htr : M.trace = 2) (m : ℕ) (hm : 0 < m) (hMm : M ^ m = 1) : M = 1 := by
  have hsq : M * (M - 1) = M - 1 := by
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination M 0 0 * htr - hdet
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination M 1 1 * htr - hdet
  have hpow : ∀ k : ℕ, M ^ k = 1 + k • (M - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, mul_add, mul_smul_comm, hsq, mul_one, succ_nsmul]
      abel
  have h0 : m • (M - 1) = 0 := by
    have h := hpow m
    rw [hMm] at h
    exact left_eq_add.mp h
  ext i j
  have hij := congrFun (congrFun h0 i) j
  rw [Matrix.smul_apply, Matrix.zero_apply, Matrix.sub_apply] at hij
  exact sub_eq_zero.mp ((smul_eq_zero.mp hij).resolve_left hm.ne')

/-- A matrix `A ≠ 1` of finite order in `SL_2(ℤ)` has no nonzero fixed vector. -/
theorem ext_fixed_eq_one (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) (v : Multiplicative (Fin 2 → ℤ)) (hv : matrixAction A v = v) : v = 1 := by
  by_contra hne
  refine hA1 (Units.ext ?_)
  refine ext_eq_one_of_trace A.val hdet
    (ext_trace_eq_two A.val hdet v.toAdd (fun h => hne (toAdd_eq_zero.mp h))
      (congrArg Multiplicative.toAdd hv)) (orderOf A) hA.orderOf_pos ?_
  rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]

theorem euclidean_splitting_proof (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) (E : Type) [Group E]
    (S : GroupExtension (Multiplicative (Fin 2 → ℤ)) E (Subgroup.zpowers A))
    (hS : ∀ e : E, S.conjAct e = matrixAction (S.rightHom e).val) :
    Nonempty S.Splitting ∧ Nonempty (E ≃* WallpaperGroup A) := by
  let a : Subgroup.zpowers A := ⟨A, Subgroup.mem_zpowers A⟩
  have ha : ∀ x : Subgroup.zpowers A, x ∈ Subgroup.zpowers a := by
    rintro ⟨_, k, rfl⟩
    exact ⟨k, Subtype.ext rfl⟩
  obtain ⟨e, he⟩ := S.rightHom_surjective a
  -- The power `e ^ m`, with `m` the order of `A`, is a vector fixed by `A`, so it is trivial.
  have hem : e ^ orderOf a = 1 := by
    obtain ⟨v, hv⟩ : e ^ orderOf a ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, he, pow_orderOf_eq_one]
    have hfix : matrixAction A v = v := by
      apply S.inl_injective
      have h := S.inl_conjAct_comm (e := e) (n := v)
      rw [hS e, he] at h
      refine h.trans ?_
      rw [hv, ← pow_succ', pow_succ, mul_inv_cancel_right]
    rw [← hv, ext_fixed_eq_one A hA hdet hA1 v hfix, map_one]
  -- So `A ^ k ↦ e ^ k` is a splitting.
  let s : Subgroup.zpowers A →* E :=
    monoidHomOfForallMemZpowers ha (orderOf_dvd_of_pow_eq_one hem)
  have hs : s a = e := monoidHomOfForallMemZpowers_apply_gen ha (orderOf_dvd_of_pow_eq_one hem)
  have hright : Function.RightInverse s S.rightHom := by
    intro x
    obtain ⟨k, rfl⟩ := ha x
    change S.rightHom (s (a ^ k)) = a ^ k
    rw [map_zpow, map_zpow, hs, he]
  let t : S.Splitting := ⟨s, hright⟩
  have hact : t.conjAct = matrixAction.comp (Subgroup.zpowers A).subtype := by
    refine MonoidHom.ext fun x => ?_
    refine (hS (s x)).trans ?_
    rw [hright x]
    rfl
  have f := t.semidirectProductMulEquiv
  rw [hact] at f
  exact ⟨⟨t⟩, ⟨f.symm⟩⟩

end FuchsianRigidity
