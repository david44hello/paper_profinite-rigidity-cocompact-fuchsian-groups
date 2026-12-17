-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith
public import FuchsianRigidity.Defs.Basic
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer
public import FuchsianRigidity.Proofs.Extension
public import FuchsianRigidity.Proofs.Profinite
public import FuchsianRigidity.Proofs.Rotation

/-!
# Profinite rigidity of the groups `ℤ² ⋊ ⟨A⟩`

* `erigid_free`: a finitely generated, residually finite group with the finite quotients of `ℤ²` is
  isomorphic to `ℤ²`.
* `erigid_trace_mod`, `erigid_trace`: the conjugation action on the normal subgroup `ℤ²` has the
  same trace and determinant as `A`, because the two actions are conjugate modulo every `n`.
* `erigid_assemble`: an extension of `⟨A⟩` by `ℤ²` with the right trace is `ℤ² ⋊ ⟨A⟩`.
* `thm_1_3_euclidean_proof`: `ℤ² ⋊ ⟨A⟩` is profinitely rigid in the absolute sense.
-/

@[expose] public section

namespace FuchsianRigidity

open Function Multiplicative

/-! ### Groups with the finite quotients of `ℤ²` -/

theorem erigid_sameFiniteQuotients_congr {G G' K : Type} [Group G] [Group G'] [Group K]
    (e : G ≃* G') (h : SameFiniteQuotients K G) : SameFiniteQuotients K G' := by
  intro Q _ _
  rw [h Q]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

/-- A quotient of `ℤ^r` of exponent dividing `N` has at most `N ^ r` elements. -/
theorem erigid_card_le {r N : ℕ} (hN : 0 < N) {Q : Type} [Group Q]
    (f : Multiplicative (Fin r → ℤ) →* Q) (hf : Surjective f) (hQ : ∀ q : Q, q ^ N = 1) :
    Nat.card Q ≤ N ^ r := by
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  let g : (Fin r → Fin N) → Q := fun c => f (ofAdd fun i => ((c i : ℕ) : ℤ))
  have hg : Surjective g := by
    intro q
    obtain ⟨v, rfl⟩ := hf q
    refine ⟨fun i => ⟨(v.toAdd i % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (v.toAdd i) hNZ.ne'
      have h2 := Int.emod_lt_of_pos (v.toAdd i) hNZ
      omega
    · have hv : v = (ofAdd fun i => v.toAdd i % N) * (ofAdd fun i => v.toAdd i / N) ^ N := by
        apply toAdd.injective
        funext i
        simp [Int.emod_add_mul_ediv]
      conv_rhs => rw [hv, map_mul, map_pow, hQ, mul_one]
      show f _ = f _
      congr 2
      funext i
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ.ne')
  calc Nat.card Q ≤ Nat.card (Fin r → Fin N) := Nat.card_le_card_of_surjective g hg
    _ = N ^ r := by simp

/-- Reduction modulo `n` on `ℤ^r`. -/
def erigid_red (r n : ℕ) : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ZMod n) :=
  AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod n)).compLeft (Fin r))

theorem erigid_red_apply (r n : ℕ) (v : Multiplicative (Fin r → ℤ)) (i : Fin r) :
    (erigid_red r n v).toAdd i = ((v.toAdd i : ℤ) : ZMod n) := rfl

theorem erigid_red_surjective (r n : ℕ) : Surjective (erigid_red r n) := by
  intro w
  refine ⟨ofAdd fun i => (ZMod.intCast_surjective (w.toAdd i)).choose, ?_⟩
  apply toAdd.injective
  funext i
  rw [erigid_red_apply]
  exact (ZMod.intCast_surjective (w.toAdd i)).choose_spec

theorem erigid_pow_zmod (r n : ℕ) (w : Multiplicative (Fin r → ZMod n)) : w ^ n = 1 := by
  apply toAdd.injective
  funext i
  simp

/-- A group `ℤ^r × T` with `T` finite and with the finite quotients of `ℤ²` is `ℤ²`. -/
theorem erigid_free_aux {r : ℕ} {T : Type} [CommGroup T] [Finite T] {H : Type} [Group H]
    (E : H ≃* Multiplicative (Fin r → ℤ) × T)
    (h : SameFiniteQuotients H (Multiplicative (Fin 2 → ℤ))) :
    Nonempty (H ≃* Multiplicative (Fin 2 → ℤ)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = Nat.card T := ⟨_, rfl⟩
  have hN0 : 0 < N := hN ▸ Nat.card_pos
  have hT : ∀ t : T, t ^ N = 1 := fun t => hN ▸ pow_card_eq_one'
  have : NeZero N := ⟨hN0.ne'⟩
  -- the quotient `(ℤ/N)^r × T`
  have h1 : N ^ r * N ≤ N ^ 2 := by
    obtain ⟨f, hf⟩ := (h (Multiplicative (Fin r → ZMod N) × T)).1
      ⟨((erigid_red r N).prodMap (MonoidHom.id T)).comp E.toMonoidHom,
        ((erigid_red_surjective r N).prodMap surjective_id).comp E.surjective⟩
    have := erigid_card_le hN0 f hf fun q => Prod.ext (erigid_pow_zmod r N q.1) (hT q.2)
    rwa [Nat.card_prod, ← hN, Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      at this
  -- the quotient `(ℤ/2)^r`
  have h2 : r ≤ 2 := by
    obtain ⟨f, hf⟩ := (h (Multiplicative (Fin r → ZMod 2))).1
      ⟨((erigid_red r 2).comp (MonoidHom.fst _ T)).comp E.toMonoidHom,
        ((erigid_red_surjective r 2).comp Prod.fst_surjective).comp E.surjective⟩
    have := erigid_card_le two_pos f hf (erigid_pow_zmod r 2)
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at this
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 this
  -- the quotient `(ℤ/p)²` for a prime `p` that does not divide the order of `T`
  have h3 : 2 ≤ r := by
    obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
    have : NeZero p := ⟨hp.ne_zero⟩
    have hcop : Nat.Coprime p N :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd => by
        have := Nat.le_of_dvd hN0 hd
        omega
    obtain ⟨f, hf⟩ := (h (Multiplicative (Fin 2 → ZMod p))).2
      ⟨erigid_red 2 p, erigid_red_surjective 2 p⟩
    let f' := (f.comp E.symm.toMonoidHom).comp (MonoidHom.inl (Multiplicative (Fin r → ℤ)) T)
    have hf' : Surjective f' := by
      intro q
      obtain ⟨x, rfl⟩ := hf q
      refine ⟨(E x).1, ?_⟩
      have hx : x = E.symm ((E x).1, 1) * E.symm (1, (E x).2) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, E.symm_apply_apply]
      have ht : f (E.symm (1, (E x).2)) = 1 := by
        refine orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop
          (orderOf_dvd_of_pow_eq_one (erigid_pow_zmod 2 p _)) (orderOf_dvd_of_pow_eq_one ?_))
        rw [← map_pow, ← map_pow, Prod.pow_mk, hT, one_pow, ← Prod.one_eq_mk, map_one, map_one]
      conv_rhs => rw [hx, map_mul, ht, mul_one]
      rfl
    have := erigid_card_le hp.pos f' hf' (erigid_pow_zmod 2 p)
    rw [Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at this
    exact (Nat.pow_le_pow_iff_right hp.one_lt).1 this
  obtain rfl : r = 2 := le_antisymm h2 h3
  have hN1 : N ≤ 1 := by
    have : N ^ 2 * N ≤ N ^ 2 * 1 := by simpa using h1
    exact Nat.le_of_mul_le_mul_left this (by positivity)
  have : Subsingleton T := (Nat.card_eq_one_iff_unique.1 (by omega)).1
  have : Unique T := ⟨⟨1⟩, fun t => Subsingleton.elim _ _⟩
  exact ⟨E.trans MulEquiv.prodUnique⟩

/-- A residually finite group with the finite quotients of `ℤ²` is commutative. -/
theorem erigid_comm {H : Type} [Group H] [Group.ResiduallyFinite H]
    (h : SameFiniteQuotients H (Multiplicative (Fin 2 → ℤ))) (x y : H) : x * y = y * x := by
  by_contra hne
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite (x * y) (y * x) hne
  obtain ⟨f, hf⟩ := (h (H ⧸ N.toSubgroup)).1
    ⟨QuotientGroup.mk' _, QuotientGroup.mk'_surjective _⟩
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hf y
  apply hN
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← ha, ← hb, ← map_mul, ← map_mul, mul_comm]

/-- A finitely generated, residually finite group with the finite quotients of `ℤ²` is isomorphic
to `ℤ²`. -/
theorem erigid_free {H : Type} [Group H] (hfg : Group.FG H) (hrf : Group.ResiduallyFinite H)
    (h : SameFiniteQuotients H (Multiplicative (Fin 2 → ℤ))) :
    Nonempty (H ≃* Multiplicative (Fin 2 → ℤ)) := by
  let : CommGroup H := { ‹Group H› with mul_comm := erigid_comm h }
  obtain ⟨r, ι, _, p, hp, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive H)
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Finite (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let E₁ : Additive H ≃+ (Fin r → ℤ) × DirectSum ι fun i => ZMod (p i ^ e i) :=
    E.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv.prodCongr (AddEquiv.refl _))
  let E₂ : H ≃* Multiplicative (Fin r → ℤ) ×
      Multiplicative (DirectSum ι fun i => ZMod (p i ^ e i)) :=
    { toFun := fun x => (ofAdd (E₁ (Additive.ofMul x)).1, ofAdd (E₁ (Additive.ofMul x)).2)
      invFun := fun v => (E₁.symm (v.1.toAdd, v.2.toAdd)).toMul
      left_inv := fun x => by simp
      right_inv := fun v => by simp
      map_mul' := fun x y => by simp }
  exact erigid_free_aux E₂ h

/-! ### Matrices and automorphisms of `ℤ²` -/

theorem erigid_matrixAction_apply (A : GL (Fin 2) ℤ) (v : Multiplicative (Fin 2 → ℤ)) :
    matrixAction A v = ofAdd (A.val.mulVec v.toAdd) := rfl

theorem erigid_matrixAction_injective : Injective matrixAction := by
  intro A B h
  apply Units.ext
  have hv : ∀ i : Fin 2, A.val.mulVec (Pi.single i 1) = B.val.mulVec (Pi.single i 1) := fun i =>
    congrArg toAdd (DFunLike.congr_fun h (ofAdd (Pi.single i 1)))
  exact Matrix.ext_of_mulVec_single hv

theorem erigid_matrixAction_surjective : Surjective matrixAction := by
  intro β
  let L : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) :=
    { toFun := fun v => (β (ofAdd v)).toAdd
      invFun := fun v => (β.symm (ofAdd v)).toAdd
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun v w => by simp [ofAdd_add] }
  let M := LinearMap.toMatrix' L.toIntLinearEquiv.toLinearMap
  let M' := LinearMap.toMatrix' L.toIntLinearEquiv.symm.toLinearMap
  have h1 : M * M' = 1 := by
    simp only [M, M']
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have h2 : M' * M = 1 := by
    simp only [M, M']
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  refine ⟨⟨M, M', h1, h2⟩, ?_⟩
  ext1 v
  apply toAdd.injective
  exact LinearMap.toMatrix'_mulVec L.toIntLinearEquiv.toLinearMap v.toAdd

/-! ### Comparison of the two actions modulo `n` -/

/-- Two homomorphisms `u, p : ℤ² → Q` with the same image, such that the kernel of `p` lies in
`n ℤ²`, carry `B` and `A` to the same map. Then `A` and `B` are conjugate modulo `n`, so they have
the same trace and determinant modulo `n`. -/
theorem erigid_trace_mod (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) {Q : Type} [Group Q]
    (u p : Multiplicative (Fin 2 → ℤ) →* Q) (h1 : ∀ c, ∃ v, u c = p v) (h2 : ∀ v, ∃ c, u c = p v)
    (h3 : ∀ v, p v = 1 → erigid_red 2 n v = 1)
    (h4 : ∀ c v, u c = p v → u (ofAdd (B.mulVec c.toAdd)) = p (ofAdd (A.mulVec v.toAdd))) :
    ((B.trace : ℤ) : ZMod n) = (A.trace : ℤ) ∧ ((B.det : ℤ) : ZMod n) = (A.det : ℤ) := by
  choose v hv using h1
  choose c hc using h2
  -- `u` is `p` after the matrix `M`
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (v (ofAdd (Pi.single j 1))).toAdd i
  let C : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => (c (ofAdd (Pi.single j 1))).toAdd i
  have hM : ∀ w : Fin 2 → ℤ, u (ofAdd w) = p (ofAdd (M.mulVec w)) := by
    intro w
    have hw : ofAdd w = ofAdd (Pi.single 0 1) ^ w 0 * ofAdd (Pi.single 1 1) ^ w 1 := by
      apply toAdd.injective
      funext i
      fin_cases i <;> simp
    have hMw : ofAdd (M.mulVec w) =
        v (ofAdd (Pi.single 0 1)) ^ w 0 * v (ofAdd (Pi.single 1 1)) ^ w 1 := by
      apply toAdd.injective
      funext i
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hMw, hw, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, hv, hv]
  have hred : ∀ w w' : Fin 2 → ℤ, p (ofAdd w) = p (ofAdd w') →
      ∀ i, ((w i : ℤ) : ZMod n) = (w' i : ℤ) := by
    intro w w' hw i
    have := h3 (ofAdd w / ofAdd w') (by rw [map_div, hw, div_self'])
    have := congrFun (congrArg toAdd this) i
    rw [erigid_red_apply] at this
    simpa [sub_eq_zero] using this
  let r : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod n) :=
    (Int.castRingHom (ZMod n)).mapMatrix
  have hMC : r M * r C = 1 := by
    rw [← map_mul, ← map_one r]
    ext i j
    have := hred ((M * C).mulVec (Pi.single j 1)) (Pi.single j 1) (by
      rw [← Matrix.mulVec_mulVec, ← hM, ← hc]
      congr 1
      apply toAdd.injective
      funext k
      simp [C]) i
    rw [Matrix.mulVec_single_one] at this
    simpa [r, Matrix.one_apply, Pi.single_apply, Matrix.col_apply] using this
  have hMB : r M * r B = r A * r M := by
    rw [← map_mul, ← map_mul]
    ext i j
    have := hred ((M * B).mulVec (Pi.single j 1)) ((A * M).mulVec (Pi.single j 1)) (by
      rw [← Matrix.mulVec_mulVec, ← hM, ← Matrix.mulVec_mulVec]
      exact h4 (ofAdd (Pi.single j 1)) (ofAdd (M.mulVec (Pi.single j 1))) (hM _)) i
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
    exact this
  have hCM : r C * r M = 1 := mul_eq_one_comm.1 hMC
  have hB : r B = r C * (r A * r M) := by rw [← hMB, ← mul_assoc, hCM, one_mul]
  constructor
  · have : (r B).trace = (r A).trace := by
      rw [hB, Matrix.trace_mul_comm, mul_assoc, hMC, mul_one]
    have hr : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ((X.trace : ℤ) : ZMod n) = (r X).trace :=
      fun X => AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) X
    rw [hr, hr, this]
  · have : (r B).det = (r A).det := by
      rw [hB, Matrix.det_mul, Matrix.det_mul, mul_left_comm, ← Matrix.det_mul, hCM, Matrix.det_one,
        mul_one]
    have hr : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ((X.det : ℤ) : ZMod n) = (r X).det :=
      fun X => RingHom.map_det (Int.castRingHom (ZMod n)) X
    rw [hr, hr, this]

theorem erigid_eq_of_mod (x y : ℤ) (h : ∀ n : ℕ, 0 < n → (x : ZMod n) = (y : ZMod n)) : x = y := by
  have h1 := h ((x - y).natAbs + 1) (Nat.succ_pos _)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have h2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by omega)
  omega

/-! ### From the trace to the splitting -/

/-- An integer matrix with trace `-2`, determinant `1` and square `1` is `-1`. -/
theorem erigid_order_two (B : Matrix (Fin 2) (Fin 2) ℤ) (ht : B.trace = -2) (hd : B.det = 1)
    (h2 : B * B = 1) : B = -1 := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  have h00 := congrFun (congrFun h2 0) 0
  have h01 := congrFun (congrFun h2 0) 1
  have h10 := congrFun (congrFun h2 1) 0
  have h11 := congrFun (congrFun h2 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.neg_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, neg_zero]
  · linarith [congrArg (B 0 0 * ·) ht]
  · linarith [congrArg (B 0 1 * ·) ht]
  · linarith [congrArg (B 1 0 * ·) ht]
  · linarith [congrArg (B 1 1 * ·) ht]

/-- If `A ≠ 1` has finite order and determinant `1`, then every `B` with the same trace and
determinant, whose order divides that of `A`, is conjugate to `A`. -/
theorem erigid_conjugate (A B : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) (ht : B.val.trace = A.val.trace) (hd : B.val.det = A.val.det)
    (hB : B ^ orderOf A = 1) : ∃ P : GL (Fin 2) ℤ, P * B * P⁻¹ = A := by
  have key : A.val.trace = -1 ∨ A.val.trace = 0 ∨ A.val.trace = 1 →
      ∃ P : GL (Fin 2) ℤ, P * B * P⁻¹ = A := fun h =>
    rotation_conjugate_proof B A (hd.trans hdet) hdet ht (by rwa [ht])
  rcases rotation_orders_proof A hA hdet with h | ⟨h, ht'⟩ | h | h | h
  · exact absurd (orderOf_eq_one_iff.1 h.1) hA1
  · refine ⟨1, ?_⟩
    have hA2 := pow_orderOf_eq_one A
    rw [h] at hA2 hB
    rw [one_mul, inv_one, mul_one]
    apply Units.ext
    rw [erigid_order_two B.val (ht.trans ht') (hd.trans hdet)
        (by simpa [pow_two] using congrArg Units.val hB),
      erigid_order_two A.val ht' hdet (by simpa [pow_two] using congrArg Units.val hA2)]
  · exact key (Or.inl h.2)
  · exact key (Or.inr (Or.inl h.2))
  · exact key (Or.inr (Or.inr h.2))

/-- Let `L` be an extension of `⟨A⟩` by `ℤ²`, and let `y` be an element over `A`. If the matrix of
the conjugation by `y` has the trace and the determinant of `A`, then `L` is `ℤ² ⋊ ⟨A⟩`. -/
theorem erigid_assemble (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) {L : Type} [Group L] (ρ : L →* Subgroup.zpowers A)
    (j : Multiplicative (Fin 2 → ℤ) →* L) (hj : Injective j) (hjr : j.range = ρ.ker) (y : L)
    (hy : ρ y = ⟨A, Subgroup.mem_zpowers A⟩)
    (htr : ∀ B : GL (Fin 2) ℤ, (∀ c, j (matrixAction B c) = y * j c * y⁻¹) →
      B.val.trace = A.val.trace ∧ B.val.det = A.val.det) :
    Nonempty (L ≃* WallpaperGroup A) := by
  have hρ : Surjective ρ := by
    rintro ⟨_, k, rfl⟩
    exact ⟨y ^ k, by rw [map_zpow, hy]; rfl⟩
  let S₀ : GroupExtension (Multiplicative (Fin 2 → ℤ)) L (Subgroup.zpowers A) :=
    ⟨j, ρ, hj, hjr, hρ⟩
  obtain ⟨B, hB⟩ := erigid_matrixAction_surjective (S₀.conjAct y)
  have hBc : ∀ c, j (matrixAction B c) = y * j c * y⁻¹ := fun c => by
    rw [hB]
    exact S₀.inl_conjAct_comm
  obtain ⟨ht, hd⟩ := htr B hBc
  -- the order of `B` divides the order of `A`
  have hBm : B ^ orderOf A = 1 := by
    apply erigid_matrixAction_injective
    rw [map_pow, hB, ← map_pow, map_one]
    have hmem : y ^ orderOf A ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_pow, hy]
      exact Subtype.ext (pow_orderOf_eq_one A)
    rw [← hjr] at hmem
    obtain ⟨c, hc⟩ := hmem
    ext1 v
    apply hj
    refine (S₀.inl_conjAct_comm).trans ?_
    change y ^ orderOf A * j v * (y ^ orderOf A)⁻¹ = j v
    rw [← hc, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  obtain ⟨P, hP⟩ := erigid_conjugate A B hA hdet hA1 ht hd hBm
  -- change the identification of the kernel with `ℤ²` by `P`
  let j' : Multiplicative (Fin 2 → ℤ) →* L := j.comp (matrixAction P⁻¹).toMonoidHom
  have hj' : Injective j' := hj.comp (matrixAction P⁻¹).injective
  have hjr' : j'.range = ρ.ker := by
    rw [← hjr]
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨(matrixAction P⁻¹).symm c, congrArg j ((matrixAction P⁻¹).apply_symm_apply c)⟩
  let S : GroupExtension (Multiplicative (Fin 2 → ℤ)) L (Subgroup.zpowers A) :=
    ⟨j', ρ, hj', hjr', hρ⟩
  refine (euclidean_splitting_proof A hA hdet hA1 L S ?_).2
  -- the two actions agree on `y` and on the kernel of `ρ`
  let F : L →* MulAut (Multiplicative (Fin 2 → ℤ)) :=
    matrixAction.comp ((Subgroup.zpowers A).subtype.comp ρ)
  have hFy : S.conjAct y = F y := by
    ext1 v
    apply hj'
    refine (S.inl_conjAct_comm).trans ?_
    change y * j (matrixAction P⁻¹ v) * y⁻¹ = j (matrixAction P⁻¹ (matrixAction (ρ y).val v))
    rw [← hBc, hy, ← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, ← hP]
    congr 3
    group
  have hFk : ∀ x ∈ ρ.ker, S.conjAct x = F x := by
    intro x hx
    have hFx : F x = 1 := by
      change matrixAction (ρ x).val = 1
      rw [MonoidHom.mem_ker.1 hx]
      exact map_one matrixAction
    rw [hFx]
    rw [← hjr'] at hx
    obtain ⟨c, rfl⟩ := hx
    ext1 v
    apply hj'
    refine (S.inl_conjAct_comm).trans ?_
    change j' c * j' v * (j' c)⁻¹ = j' v
    rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  intro x
  change S.conjAct x = F x
  obtain ⟨k, hk⟩ := (ρ x).2
  have hxk : y ^ (-k) * x ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_zpow, hy]
    apply Subtype.ext
    change A ^ (-k) * (ρ x).val = 1
    rw [← hk]
    simp
  have hx : x = y ^ k * (y ^ (-k) * x) := by group
  calc S.conjAct x = S.conjAct (y ^ k * (y ^ (-k) * x)) := congrArg _ hx
    _ = F (y ^ k * (y ^ (-k) * x)) := by
      rw [map_mul, map_mul F, map_zpow, map_zpow F, hFy, hFk _ hxk]
    _ = F x := congrArg _ hx.symm

/-! ### The congruence subgroups `n ℤ²` of `ℤ² ⋊ ⟨A⟩` -/

theorem erigid_conj (A : GL (Fin 2) ℤ) (γ : WallpaperGroup A) (v : Multiplicative (Fin 2 → ℤ)) :
    γ * SemidirectProduct.inl v * γ⁻¹ =
      SemidirectProduct.inl (matrixAction (SemidirectProduct.rightHom γ).val v) := by
  ext1
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.inv_left, mul_one, map_inv]
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, mul_comm, inv_mul_cancel_left]
    rfl
  · simp

/-- The subgroup `n ℤ²` of `ℤ² ⋊ ⟨A⟩`. -/
def erigid_level (A : GL (Fin 2) ℤ) (n : ℕ) : Subgroup (WallpaperGroup A) :=
  (erigid_red 2 n).ker.map SemidirectProduct.inl

theorem erigid_level_normal (A : GL (Fin 2) ℤ) (n : ℕ) : (erigid_level A n).Normal := by
  constructor
  rintro _ ⟨v, hv, rfl⟩ γ
  refine ⟨matrixAction (SemidirectProduct.rightHom γ).val v, ?_, (erigid_conj A γ v).symm⟩
  have hv' : ∀ i, ((v.toAdd i : ℤ) : ZMod n) = 0 := fun i =>
    congrFun (congrArg toAdd (MonoidHom.mem_ker.1 hv)) i
  apply toAdd.injective
  funext i
  rw [erigid_red_apply, erigid_matrixAction_apply, toAdd_ofAdd]
  simp [Matrix.mulVec, dotProduct, hv']

theorem erigid_level_finiteIndex (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (n : ℕ) [NeZero n] :
    (erigid_level A n).FiniteIndex := by
  have : Finite (Subgroup.zpowers A) := hA.finite_zpowers
  constructor
  rw [erigid_level, Subgroup.index_map_of_injective _ SemidirectProduct.inl_injective,
    SemidirectProduct.range_inl_eq_ker_rightHom]
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

theorem erigid_level_le (A : GL (Fin 2) ℤ) (n : ℕ) :
    erigid_level A n ≤ (SemidirectProduct.rightHom : WallpaperGroup A →* _).ker := by
  rw [← SemidirectProduct.range_inl_eq_ker_rightHom]
  exact Subgroup.map_le_range _ _

theorem erigid_fg (A : GL (Fin 2) ℤ) : Group.FG (WallpaperGroup A) := by
  have : Group.FG (Subgroup.zpowers A) := by
    rw [Subgroup.zpowers_eq_closure]
    infer_instance
  have htop : (⊤ : Subgroup (WallpaperGroup A)) =
      (SemidirectProduct.inl : _ →* WallpaperGroup A).range ⊔ SemidirectProduct.inr.range := by
    refine (eq_top_iff.2 fun γ _ => ?_).symm
    rw [← SemidirectProduct.inl_left_mul_inr_right γ]
    exact Subgroup.mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [Group.fg_def, htop]
  exact Subgroup.FG.sup inferInstance inferInstance

/-! ### The theorem -/

theorem erigid_closure_mono {G : Type} [Group G] {S T : Subgroup G} (h : S ≤ T) :
    closureIn S ≤ closureIn T :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono h)

/-- The case `A ≠ 1`. -/
theorem erigid_main (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1)
    (hA1 : A ≠ 1) {L : Type} [Group L] (hfg : Group.FG L) (hrf : Group.ResiduallyFinite L)
    (h : SameFiniteQuotients L (WallpaperGroup A)) : Nonempty (L ≃* WallpaperGroup A) := by
  have hΓ := erigid_fg A
  obtain ⟨φ⟩ := (same_finite_quotients_iff_proof L (WallpaperGroup A) hfg hΓ).1 h
  have : Finite (Subgroup.zpowers A) := hA.finite_zpowers
  let π : WallpaperGroup A →* Subgroup.zpowers A := SemidirectProduct.rightHom
  have hπ : Surjective π := SemidirectProduct.rightHom_surjective
  have hπr : (SemidirectProduct.inl : _ →* WallpaperGroup A).range = π.ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  obtain ⟨hidx, ⟨ψ'⟩, hnorm, ψ, hψ⟩ := prop_8_2_1_proof L (WallpaperGroup A) hfg hΓ φ π.ker
  have hfi : (pullback φ π.ker).FiniteIndex := ⟨hidx ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  -- the homomorphism from `L` to `⟨A⟩`
  let ρ : L →* Subgroup.zpowers A :=
    ((QuotientGroup.kerLift π).comp ψ.toMonoidHom).comp (QuotientGroup.mk' (pullback φ π.ker))
  have hρ : ∀ x γ, (toCompletion _ γ)⁻¹ * φ (toCompletion L x) ∈ closureIn π.ker → ρ x = π γ := by
    intro x γ hx
    change QuotientGroup.kerLift π (ψ (QuotientGroup.mk x)) = π γ
    rw [(hψ x γ).2 hx, QuotientGroup.kerLift_mk]
  have hρk : ρ.ker = pullback φ π.ker := by
    ext x
    rw [MonoidHom.mem_ker]
    change QuotientGroup.kerLift π (ψ (QuotientGroup.mk x)) = 1 ↔ _
    rw [map_eq_one_iff _ (QuotientGroup.kerLift_injective π), map_eq_one_iff _ ψ.injective,
      QuotientGroup.eq_one_iff]
  -- the kernel is `ℤ²`
  have hHfg : Group.FG (pullback φ π.ker) := inferInstance
  have eS : Multiplicative (Fin 2 → ℤ) ≃* π.ker :=
    (MonoidHom.ofInjective (SemidirectProduct.inl_injective (φ :=
      matrixAction.comp (Subgroup.zpowers A).subtype))).trans (MulEquiv.subgroupCongr hπr)
  have hSfg : Group.FG π.ker := inferInstance
  have hHS := (same_finite_quotients_iff_proof (pullback φ π.ker) π.ker hHfg hSfg).2 ⟨ψ'⟩
  obtain ⟨e⟩ := erigid_free hHfg inferInstance (erigid_sameFiniteQuotients_congr eS.symm hHS)
  let j : Multiplicative (Fin 2 → ℤ) →* L :=
    (pullback φ π.ker).subtype.comp e.symm.toMonoidHom
  have hj : Injective j := Subtype.val_injective.comp e.symm.injective
  have hjr : j.range = ρ.ker := by
    rw [hρk]
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact (e.symm c).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hρs : Surjective ρ := by
    intro a
    obtain ⟨γ, rfl⟩ := hπ a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (ψ.symm (QuotientGroup.mk γ))
    exact ⟨x, hρ x γ ((hψ x γ).1 (by rw [hx, ψ.apply_symm_apply]))⟩
  obtain ⟨y, hy⟩ := hρs ⟨A, Subgroup.mem_zpowers A⟩
  refine erigid_assemble A hA hdet hA1 ρ j hj hjr y hy fun B hB => ?_
  -- the comparison modulo `n`
  have hmod : ∀ n : ℕ, 0 < n → ((B.val.trace : ℤ) : ZMod n) = (A.val.trace : ℤ) ∧
      ((B.val.det : ℤ) : ZMod n) = (A.val.det : ℤ) := by
    intro n hn
    have : NeZero n := ⟨hn.ne'⟩
    have := erigid_level_normal A n
    have := erigid_level_finiteIndex A hA n
    obtain ⟨-, -, hnorm', θ, hθ⟩ :=
      prop_8_2_1_proof L (WallpaperGroup A) hfg hΓ φ (erigid_level A n)
    let q : L →* WallpaperGroup A ⧸ erigid_level A n :=
      θ.toMonoidHom.comp (QuotientGroup.mk' (pullback φ (erigid_level A n)))
    let p₀ : WallpaperGroup A →* WallpaperGroup A ⧸ erigid_level A n := QuotientGroup.mk' _
    have hqρ : ∀ x γ, q x = p₀ γ → ρ x = π γ := fun x γ hx =>
      hρ x γ (erigid_closure_mono (erigid_level_le A n) ((hθ x γ).1 hx))
    have hqs : Surjective q := θ.surjective.comp (QuotientGroup.mk'_surjective _)
    have hjρ : ∀ c, ρ (j c) = 1 := fun c => by
      rw [← MonoidHom.mem_ker, ← hjr]
      exact ⟨c, rfl⟩
    refine erigid_trace_mod n A.val B.val (q.comp j) (p₀.comp SemidirectProduct.inl) ?_ ?_ ?_ ?_
    · intro c
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective (erigid_level A n) (q (j c))
      have hγ1 : γ ∈ π.ker := by rw [MonoidHom.mem_ker, ← hqρ _ γ hγ.symm, hjρ]
      rw [← hπr] at hγ1
      obtain ⟨v, rfl⟩ := hγ1
      exact ⟨v, hγ.symm⟩
    · intro v
      obtain ⟨x, hx⟩ := hqs (p₀ (SemidirectProduct.inl v))
      have hx1 : x ∈ ρ.ker := by
        rw [MonoidHom.mem_ker, hqρ _ _ hx]
        exact SemidirectProduct.rightHom_inl v
      rw [← hjr] at hx1
      obtain ⟨c, rfl⟩ := hx1
      exact ⟨c, hx⟩
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := (QuotientGroup.eq_one_iff _).1 hv
      rw [← SemidirectProduct.inl_injective hwv]
      exact hw
    · intro c v hcv
      obtain ⟨γ, hγ⟩ := QuotientGroup.mk'_surjective (erigid_level A n) (q y)
      have hγA : π γ = ⟨A, Subgroup.mem_zpowers A⟩ := by rw [← hqρ _ γ hγ.symm, hy]
      have hcv' : q (j c) = p₀ (SemidirectProduct.inl v) := hcv
      change q (j (matrixAction B c)) = p₀ (SemidirectProduct.inl (matrixAction A v))
      have hconj := erigid_conj A γ v
      rw [show (SemidirectProduct.rightHom γ).val = A from congrArg Subtype.val hγA] at hconj
      rw [hB, ← hconj, map_mul, map_mul, map_inv, hcv', ← hγ, map_mul, map_mul, map_inv]
  exact ⟨erigid_eq_of_mod _ _ fun n hn => (hmod n hn).1,
    erigid_eq_of_mod _ _ fun n hn => (hmod n hn).2⟩

/-- The Euclidean case: `ℤ² ⋊ ⟨A⟩`, for a matrix `A` of finite order in `SL_2(ℤ)`, is
profinitely rigid in the absolute sense. -/
theorem thm_1_3_euclidean_proof (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1) :
    AbsolutelyProfinitelyRigid (WallpaperGroup A) := by
  intro L _ hfg hrf h
  by_cases hA1 : A = 1
  · have hbij : Bijective (SemidirectProduct.inl : _ →* WallpaperGroup A) := by
      refine ⟨SemidirectProduct.inl_injective, ?_⟩
      rw [← MonoidHom.range_eq_top, SemidirectProduct.range_inl_eq_ker_rightHom, eq_top_iff]
      intro γ _
      rw [MonoidHom.mem_ker]
      apply Subtype.ext
      obtain ⟨k, hk⟩ := (SemidirectProduct.rightHom γ).2
      rw [← hk]
      change A ^ k = 1
      rw [hA1, one_zpow]
    let e := MulEquiv.ofBijective _ hbij
    obtain ⟨e'⟩ := erigid_free hfg hrf (erigid_sameFiniteQuotients_congr e.symm h)
    exact ⟨e'.trans e⟩
  · exact erigid_main A hA hdet hA1 hfg hrf h

end FuchsianRigidity
