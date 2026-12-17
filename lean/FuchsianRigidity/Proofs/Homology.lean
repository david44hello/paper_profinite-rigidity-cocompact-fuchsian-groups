-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer

/-!
# Minkowski's lemma and the action on the integral homology of a surface group

* `homology_minkowski`: let `H` be an abelian group without `3`-torsion in which only `0` is
  divisible by every power of `3`. An endomorphism `T` of finite order with `T ≡ 1` modulo `3` is
  the identity.
* `lemma_8_1_minkowski_proof`: the case of an integer matrix.
* `homology_surface_ker`: the exponent sums of the generators define a homomorphism from the surface
  group to a free abelian group, and its kernel is the commutator subgroup.
* `lemma_8_1_integral_proof`: an automorphism of a surface group that has an inner positive power
  and acts trivially on the homology modulo `3` acts trivially on the integral homology.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## Minkowski's lemma -/

section Minkowski

variable {H : Type*} [AddCommGroup H]

theorem homology_mul_apply (S T : AddMonoid.End H) (h : H) : (S * T) h = S (T h) := rfl

/-- `(1 + X) ^ n = 1 + n X + X² Q` for some `Q`. -/
theorem homology_one_add_pow {R : Type*} [Ring R] (X : R) (n : ℕ) :
    ∃ Q : R, (1 + X) ^ n = 1 + n * X + X * X * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨n + Q * (1 + X), ?_⟩
    have hc : X * X * (n : R) = n * X * X := by
      rw [mul_assoc, ← Nat.cast_comm, ← mul_assoc, ← Nat.cast_comm, mul_assoc, ← mul_assoc]
    rw [pow_succ, hQ, mul_add (X * X), hc]
    push_cast
    noncomm_ring

/-- The step of Minkowski's argument for a prime exponent: the divisibility of `X = T - 1` by
`3 ^ (j + 1)` improves to divisibility by `3 ^ (j + 2)`. -/
theorem homology_step (h3 : ∀ h : H, (3 : ℤ) • h = 0 → h = 0) (X : AddMonoid.End H) (l : ℕ)
    (hl : l.Prime) (hX : (1 + X) ^ l = 1) (j : ℕ)
    (hk : ∀ h : H, ∃ y : H, X h = (3 ^ (j + 1) : ℤ) • y) (h : H) :
    ∃ y : H, X h = (3 ^ (j + 2) : ℤ) • y := by
  by_cases hl3 : l = 3
  · subst hl3
    have key : (3 : ℤ) • X h + (3 : ℤ) • X (X h) + X (X (X h)) = 0 := by
      have e : (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * (X * X) = 0 := by
        have : (3 : ℤ) • X + (3 : ℤ) • (X * X) + X * (X * X) = (1 + X) ^ 3 - 1 := by
          noncomm_ring
        rw [this, hX, sub_self]
      exact DFunLike.congr_fun e h
    obtain ⟨y, hy⟩ := hk h
    obtain ⟨y', hy'⟩ := hk y
    obtain ⟨y'', hy''⟩ := hk y'
    rw [hy, map_zsmul, hy', map_zsmul, map_zsmul, hy''] at key
    rw [hy]
    refine ⟨-((3 ^ j : ℤ) • y' + (3 ^ (2 * j) : ℤ) • y''), ?_⟩
    rw [← sub_eq_zero]
    apply h3
    rw [← key]
    module
  · obtain ⟨Q, hQ⟩ := homology_one_add_pow X l
    have key : (l : ℤ) • X h = -X (X (Q h)) := by
      have e : (l : ℤ) • X + X * (X * Q) = 0 := by
        have : (1 : AddMonoid.End H) + ((l : ℤ) • X + X * (X * Q)) = 1 + 0 := by
          rw [add_zero, zsmul_eq_mul, Int.cast_natCast, ← mul_assoc X X Q, ← add_assoc, ← hQ, hX]
        exact add_left_cancel this
      rw [eq_neg_iff_add_eq_zero]
      exact DFunLike.congr_fun e h
    obtain ⟨y, hy⟩ := hk (Q h)
    obtain ⟨y', hy'⟩ := hk y
    rw [hy, map_zsmul, hy'] at key
    have hcop : IsCoprime (l : ℤ) (3 ^ (j + 2) : ℤ) := by
      apply IsCoprime.pow_right
      exact_mod_cast (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl Nat.prime_three).2 hl3))
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨v • X h - (u * 3 ^ j) • y', ?_⟩
    calc X h = (u * l + v * 3 ^ (j + 2)) • X h := by rw [huv, one_smul]
      _ = u • ((l : ℤ) • X h) + (v * 3 ^ (j + 2)) • X h := by rw [add_smul, mul_smul]
      _ = _ := by rw [key]; module

/-- Minkowski's lemma for a prime exponent. -/
theorem homology_minkowski_prime (h3 : ∀ h : H, (3 : ℤ) • h = 0 → h = 0)
    (hsep : ∀ h : H, (∀ k : ℕ, ∃ y : H, h = (3 ^ k : ℤ) • y) → h = 0) (X : AddMonoid.End H)
    (l : ℕ) (hl : l.Prime) (hX : (1 + X) ^ l = 1) (h1 : ∀ h : H, ∃ y : H, X h = (3 : ℤ) • y) :
    X = 0 := by
  have hall : ∀ (j : ℕ) (h : H), ∃ y : H, X h = (3 ^ (j + 1) : ℤ) • y := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih => exact homology_step h3 X l hl hX j ih
  ext h
  refine hsep _ fun k => ?_
  obtain ⟨y, hy⟩ := hall k h
  exact ⟨(3 : ℤ) • y, by rw [hy, pow_succ, mul_smul]⟩

/-- If `T ≡ 1` modulo `3`, then `T ^ n ≡ 1` modulo `3`. -/
theorem homology_pow_mod (T : AddMonoid.End H) (h1 : ∀ h : H, ∃ y : H, T h - h = (3 : ℤ) • y)
    (n : ℕ) (h : H) : ∃ y : H, (T ^ n) h - h = (3 : ℤ) • y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h1 ((T ^ n) h)
    refine ⟨z + y, ?_⟩
    rw [smul_add, ← hy, ← hz, pow_succ', homology_mul_apply]
    abel

/-- Minkowski's lemma: in an abelian group without `3`-torsion in which only `0` is divisible by
every power of `3`, an endomorphism of finite order that is the identity modulo `3` is the
identity. -/
theorem homology_minkowski (h3 : ∀ h : H, (3 : ℤ) • h = 0 → h = 0)
    (hsep : ∀ h : H, (∀ k : ℕ, ∃ y : H, h = (3 ^ k : ℤ) • y) → h = 0) (m : ℕ) (hm : 0 < m)
    (T : AddMonoid.End H) (hT : T ^ m = 1) (h1 : ∀ h : H, ∃ y : H, T h - h = (3 : ℤ) • y) :
    T = 1 := by
  induction m using Nat.recOnMul generalizing T with
  | zero => exact absurd hm (lt_irrefl 0)
  | one => simpa using hT
  | prime l hl =>
    have hX : (1 + (T - 1)) ^ l = 1 := by rwa [add_sub_cancel]
    exact sub_eq_zero.1 (homology_minkowski_prime h3 hsep (T - 1) l hl hX fun h => h1 h)
  | mul a b iha ihb =>
    have ha : 0 < a := Nat.pos_of_mul_pos_right hm
    have hb : 0 < b := Nat.pos_of_mul_pos_left hm
    have hTa : T ^ a = 1 := ihb hb (T ^ a) (by rw [← pow_mul, hT]) (homology_pow_mod T h1 a)
    exact iha ha T hTa h1

end Minkowski

/-- The kernel of the reduction `GL_d(ℤ) → GL_d(ℤ/3)` is torsion-free. -/
theorem lemma_8_1_minkowski_proof (d : ℕ) (A : Matrix (Fin d) (Fin d) ℤ) (m : ℕ) (hm : 0 < m)
    (hA : A ^ m = 1) (h3 : A.map (Int.cast : ℤ → ZMod 3) = 1) : A = 1 := by
  have hdvd : ∀ i j, ∃ b : ℤ, A i j = (1 : Matrix (Fin d) (Fin d) ℤ) i j + 3 * b := by
    intro i j
    have hij : ((A i j : ℤ) : ZMod 3) = (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ZMod 3) := by
      have := congrFun (congrFun h3 i) j
      rw [Matrix.map_apply] at this
      rw [this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 hij.symm
    exact ⟨b, by push_cast at hb; linarith⟩
  choose B hB using hdvd
  have hAB : A = 1 + (3 : ℤ) • Matrix.of B := by
    ext i j
    simp [hB i j]
  let T : AddMonoid.End (Fin d → ℤ) := (Matrix.toLin' A).toAddMonoidHom
  have hTpow : ∀ (n : ℕ) (v : Fin d → ℤ), (T ^ n) v = (A ^ n).mulVec v := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      rw [pow_succ', homology_mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
      rfl
  have hT1 : T = 1 := by
    refine homology_minkowski ?_ ?_ m hm T ?_ ?_
    · intro v hv
      ext i
      have := congrFun hv i
      simpa using this
    · intro v hv
      ext i
      refine Int.eq_zero_of_abs_lt_dvd (m := 3 ^ (v i).natAbs) ?_ ?_
      · obtain ⟨y, hy⟩ := hv (v i).natAbs
        exact ⟨y i, by simpa using congrFun hy i⟩
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast Nat.lt_pow_self (by norm_num)
    · ext1 v
      rw [hTpow, hA, Matrix.one_mulVec]
      rfl
    · intro v
      refine ⟨(Matrix.of B).mulVec v, ?_⟩
      change A.mulVec v - v = _
      rw [hAB, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left, Matrix.smul_mulVec]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  exact LinearMap.ext fun v => DFunLike.congr_fun hT1 v

/-! ## The homology of the surface group -/

/-- The generators of the surface group of genus `g`. -/
abbrev homology_Gen (g : ℕ) : Type :=
  OrbifoldGen (Signature.mk g []).genus (Signature.mk g []).periods.length

/-- The exponent sums of the generators: a homomorphism from the surface group to the free abelian
group on the generators. -/
noncomputable def homology_expSum (g : ℕ) :
    SurfaceGroup g →* Multiplicative (homology_Gen g →₀ ℤ) :=
  PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (Finsupp.single i 1)) <| by
    rintro r (rfl | ⟨j, rfl⟩)
    · rw [orbifoldWord, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      have h1 : (List.ofFn (n := (Signature.mk g []).periods.length)
          ((FreeGroup.lift fun i : homology_Gen g =>
            Multiplicative.ofAdd (Finsupp.single i (1 : ℤ))) ∘
              fun j => FreeGroup.of (OrbifoldGen.x j))) = [] := List.ofFn_zero
      rw [h1, List.prod_nil, mul_one]
      apply List.prod_eq_one
      intro z hz
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      simp only [Function.comp_apply, map_mul, map_inv]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul, mul_comm]
    · exact j.elim0

/-- The inverse direction: a vector `v` goes to the product of the generators to the powers `v`, in
the abelianization. -/
noncomputable def homology_section (g : ℕ) :
    (homology_Gen g →₀ ℤ) →+ Additive (Abelianization (SurfaceGroup g)) :=
  Finsupp.liftAddHom fun i =>
    zmultiplesHom _ (Additive.ofMul (Abelianization.of (PresentedGroup.of i)))

theorem homology_section_expSum (g : ℕ) (x : SurfaceGroup g) :
    homology_section g (homology_expSum g x).toAdd = Additive.ofMul (Abelianization.of x) := by
  have h : (AddMonoidHom.toMultiplicativeLeft (homology_section g)).comp (homology_expSum g) =
      Abelianization.of := by
    apply PresentedGroup.ext
    intro i
    simp [homology_expSum, homology_section]
  exact congrArg Additive.ofMul (DFunLike.congr_fun h x)

/-- The kernel of the homomorphism given by the exponent sums is the commutator subgroup. -/
theorem homology_surface_ker (g : ℕ) : (homology_expSum g).ker = commutator (SurfaceGroup g) := by
  apply le_antisymm
  · intro x hx
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    have h := homology_section_expSum g x
    rw [MonoidHom.mem_ker.1 hx, toAdd_one, map_zero] at h
    exact (Additive.ofMul.injective h).symm
  · exact Abelianization.commutator_subset_ker _

/-- The homology of the surface group embeds in a free abelian group. -/
theorem homology_embedding (g : ℕ) :
    ∃ θ : Additive (Abelianization (SurfaceGroup g)) →+ (homology_Gen g →₀ ℤ),
      Function.Injective θ := by
  refine ⟨MonoidHom.toAdditiveLeft (Abelianization.lift (homology_expSum g)), ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  obtain rfl : a = Additive.ofMul (Abelianization.of x) := congrArg Additive.ofMul hx.symm
  rw [← homology_section_expSum]
  have : (homology_expSum g x).toAdd = 0 := by simpa using ha
  rw [this, map_zero]

/-- If an automorphism of a surface group has a positive power that is inner and acts trivially on
the homology modulo `3`, then it acts trivially on the integral homology. -/
theorem lemma_8_1_integral_proof (g : ℕ) (α : MulAut (SurfaceGroup g)) (m : ℕ) (hm : 0 < m)
    (hα : α ^ m ∈ (MulAut.conj : SurfaceGroup g →* MulAut (SurfaceGroup g)).range)
    (h3 : TrivialOnH1Mod3 α) : TrivialOnH1 α := by
  obtain ⟨θ, hθ⟩ := homology_embedding g
  let T : AddMonoid.End (Additive (Abelianization (SurfaceGroup g))) :=
    MonoidHom.toAdditive (Abelianization.map α.toMonoidHom)
  have hTof : ∀ x : SurfaceGroup g, T (Additive.ofMul (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of (α x)) := fun x => rfl
  have hTpow : ∀ (n : ℕ) (x : SurfaceGroup g), (T ^ n) (Additive.ofMul (Abelianization.of x)) =
      Additive.ofMul (Abelianization.of ((α ^ n) x)) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', homology_mul_apply, ih, hTof, pow_succ', MulAut.mul_apply]
  have hsurj : ∀ a : Additive (Abelianization (SurfaceGroup g)),
      ∃ x, a = Additive.ofMul (Abelianization.of x) := fun a => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    exact ⟨x, congrArg Additive.ofMul hx.symm⟩
  have hT1 : T = 1 := by
    refine homology_minkowski ?_ ?_ m hm T ?_ ?_
    · intro a ha
      apply hθ
      rw [map_zero]
      ext i
      have := DFunLike.congr_fun (congrArg θ ha) i
      simpa using this
    · intro a ha
      apply hθ
      rw [map_zero]
      ext i
      refine Int.eq_zero_of_abs_lt_dvd (m := 3 ^ (θ a i).natAbs) ?_ ?_
      · obtain ⟨y, hy⟩ := ha (θ a i).natAbs
        refine ⟨θ y i, ?_⟩
        have := DFunLike.congr_fun (congrArg θ hy) i
        rwa [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at this
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast Nat.lt_pow_self (by norm_num)
    · ext1 a
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨c, hc⟩ := hα
      have hcx : Abelianization.of (c * x * c⁻¹) = Abelianization.of x := by
        rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
      rw [hTpow, ← hc, MulAut.conj_apply, hcx]
      rfl
    · intro a
      obtain ⟨x, rfl⟩ := hsurj a
      have hle : commutator (SurfaceGroup g) ⊔
          Subgroup.closure (Set.range fun y : SurfaceGroup g => y ^ 3) ≤
          (powMonoidHom 3 : Abelianization (SurfaceGroup g) →* _).range.comap
            Abelianization.of := by
        refine sup_le ?_ ?_
        · intro z hz
          rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hz
          rw [Subgroup.mem_comap, hz]
          exact one_mem _
        · rw [Subgroup.closure_le]
          rintro _ ⟨y, rfl⟩
          exact ⟨Abelianization.of y, (map_pow _ _ _).symm⟩
      obtain ⟨y, hy⟩ := hle (h3 x)
      refine ⟨Additive.ofMul y, ?_⟩
      rw [hTof, sub_eq_neg_add, ← ofMul_inv, ← ofMul_mul, ← map_inv, ← map_mul, ← hy]
      rfl
  intro x
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  have := DFunLike.congr_fun hT1 (Additive.ofMul (Abelianization.of x))
  rw [hTof] at this
  exact (Additive.ofMul.injective this).symm

end FuchsianRigidity
