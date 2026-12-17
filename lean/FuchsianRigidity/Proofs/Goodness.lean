-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import FuchsianRigidity.Defs.Orbifold
public import FuchsianRigidity.Defs.Outer

/-!
# Surface groups are good in degree two, with coefficients `ℤ/3`

* `good_injective`: for every group `G`, a class of a finite quotient that dies in `H²(G, ℤ/3)` dies
  in a larger finite quotient.
* `good_isCoboundary_of_rels`: a cocycle on a presented group is a coboundary if its central
  extension, pulled back to the free group, has a section that is trivial on the relators.
* `good_exists_heisenberg`: for genus at least `1`, the mod-3 Heisenberg cocycle pulled back along
  `a_0 ↦ (1, 0)`, `b_0 ↦ (0, 1)` takes a nonzero value on the surface relator.
* `surface_group_good_proof`: the surface groups are good in degree two.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## Values of a cocycle at the identity -/

theorem good_cocycle_one_left {G : Type} [Group G] {f : G → G → ZMod 3} (hf : IsCocycle f)
    (x : G) : f 1 x = f 1 1 := by
  have h := hf 1 1 x
  simp only [one_mul] at h
  linear_combination -h

theorem good_cocycle_one_right {G : Type} [Group G] {f : G → G → ZMod 3} (hf : IsCocycle f)
    (x : G) : f x 1 = f 1 1 := by
  have h := hf x 1 1
  simp only [mul_one] at h
  linear_combination h

/-! ## Injectivity -/

/-- If `c` is a cochain on `G` whose coboundary is inflated from `G / N`, then `c`, shifted by a
constant, is a homomorphism on `N`. -/
def good_char {G : Type} [Group G] (N : Subgroup G) [N.Normal] (f' : G ⧸ N → G ⧸ N → ZMod 3)
    (c : G → ZMod 3) (hc : ∀ x y : G, c y - c (x * y) + c x = inflate N f' x y) :
    N →* Multiplicative (ZMod 3) :=
  MonoidHom.mk' (fun n => Multiplicative.ofAdd (c n - f' 1 1)) fun m n => by
    have h := hc m n
    have hm : (QuotientGroup.mk (m : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 m.2
    have hn : (QuotientGroup.mk (n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
    rw [inflate, hm, hn] at h
    rw [← ofAdd_add, Subgroup.coe_mul]
    congr 1
    linear_combination -h

theorem good_injective (G : Type) [Group G] (N : Subgroup G) (_ : N.Normal) (_ : N.FiniteIndex)
    (f' : G ⧸ N → G ⧸ N → ZMod 3) (hf : IsCocycle f') (hb : IsCoboundary (inflate N f')) :
    ∃ (M : Subgroup G) (_ : M.Normal) (_ : M.FiniteIndex) (hMN : M ≤ N),
      IsCoboundary fun x y : G ⧸ M =>
        f' (QuotientGroup.map M N (MonoidHom.id G) hMN x)
          (QuotientGroup.map M N (MonoidHom.id G) hMN y) := by
  obtain ⟨c, hc⟩ := hb
  let K : Subgroup G := (good_char N f' c hc).ker.map N.subtype
  have hK : K.FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hKN : K ≤ N := Subgroup.map_subtype_le _
  have hMN : K.normalCore ≤ N := (Subgroup.normalCore_le K).trans hKN
  have hval : ∀ n ∈ K.normalCore, c n = f' 1 1 := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le K hn)
    have h : Multiplicative.ofAdd (c m - f' 1 1) = 1 := hm
    exact sub_eq_zero.1 (ofAdd_eq_one.1 h)
  have hconst : ∀ x y : G, (QuotientGroup.mk x : G ⧸ K.normalCore) = QuotientGroup.mk y →
      c x = c y := by
    intro x y hxy
    have hmem : x⁻¹ * y ∈ K.normalCore := QuotientGroup.eq.1 hxy
    have h := hc x (x⁻¹ * y)
    have h1 : (QuotientGroup.mk (x⁻¹ * y) : G ⧸ N) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (hMN hmem)
    rw [inflate, h1, good_cocycle_one_right hf, hval _ hmem, mul_inv_cancel_left] at h
    linear_combination h
  refine ⟨K.normalCore, inferInstance, inferInstance, hMN, fun q => c q.out, fun x y => ?_⟩
  have hx : (QuotientGroup.mk x.out : G ⧸ K.normalCore) = x := QuotientGroup.out_eq' x
  have hy : (QuotientGroup.mk y.out : G ⧸ K.normalCore) = y := QuotientGroup.out_eq' y
  have hxy : c (x * y).out = c (x.out * y.out) := by
    apply hconst
    rw [QuotientGroup.mk_mul, hx, hy]
    exact QuotientGroup.out_eq' _
  have h := hc x.out y.out
  have key : f' (QuotientGroup.map _ N (MonoidHom.id G) hMN (QuotientGroup.mk x.out))
      (QuotientGroup.map _ N (MonoidHom.id G) hMN (QuotientGroup.mk y.out)) =
      inflate N f' x.out y.out := rfl
  rw [hx, hy] at key
  beta_reduce
  rw [key, ← h, hxy]

/-! ## The central extension of a cocycle -/

/-- The set `ℤ/3 × G`, which carries the central extension of `G` given by the cocycle `f`. -/
@[ext] structure good_Ext {G : Type} [Group G] (f : G → G → ZMod 3) (hf : IsCocycle f) : Type where
  /-- The central coordinate. -/
  s : ZMod 3
  /-- The image in `G`. -/
  x : G

namespace good_Ext

variable {G : Type} [Group G] {f : G → G → ZMod 3} {hf : IsCocycle f}

instance good_instMul : Mul (good_Ext f hf) := ⟨fun u v => ⟨u.s + v.s + f u.x v.x, u.x * v.x⟩⟩

instance good_instOne : One (good_Ext f hf) := ⟨⟨-f 1 1, 1⟩⟩

instance good_instInv : Inv (good_Ext f hf) := ⟨fun u => ⟨-u.s - f u.x⁻¹ u.x - f 1 1, u.x⁻¹⟩⟩

theorem good_mul_s (u v : good_Ext f hf) : (u * v).s = u.s + v.s + f u.x v.x := rfl

theorem good_mul_x (u v : good_Ext f hf) : (u * v).x = u.x * v.x := rfl

theorem good_one_s : (1 : good_Ext f hf).s = -f 1 1 := rfl

theorem good_one_x : (1 : good_Ext f hf).x = 1 := rfl

theorem good_inv_s (u : good_Ext f hf) : (u⁻¹).s = -u.s - f u.x⁻¹ u.x - f 1 1 := rfl

theorem good_inv_x (u : good_Ext f hf) : (u⁻¹).x = u.x⁻¹ := rfl

instance good_instGroup : Group (good_Ext f hf) where
  mul_assoc u v w := by
    ext
    · simp only [good_mul_s, good_mul_x]
      linear_combination hf u.x v.x w.x
    · simp only [good_mul_x, mul_assoc]
  one_mul u := by
    ext
    · simp only [good_mul_s, good_one_s, good_one_x, good_cocycle_one_left hf u.x]
      ring
    · simp only [good_mul_x, good_one_x, one_mul]
  mul_one u := by
    ext
    · simp only [good_mul_s, good_one_s, good_one_x, good_cocycle_one_right hf u.x]
      ring
    · simp only [good_mul_x, good_one_x, mul_one]
  inv_mul_cancel u := by
    ext
    · simp only [good_mul_s, good_inv_s, good_inv_x, good_one_s]
      ring
    · simp only [good_mul_x, good_inv_x, good_one_x, inv_mul_cancel]

/-- The projection of the central extension onto `G`. -/
def good_proj (f : G → G → ZMod 3) (hf : IsCocycle f) : good_Ext f hf →* G where
  toFun := good_Ext.x
  map_one' := rfl
  map_mul' _ _ := rfl

end good_Ext

/-- The homomorphism from a free group to the central extension that lifts `v` with central
coordinates `0` on the generators. -/
def good_lift {G α : Type} [Group G] (f : G → G → ZMod 3) (hf : IsCocycle f) (v : α → G) :
    FreeGroup α →* good_Ext f hf :=
  FreeGroup.lift fun i => ⟨0, v i⟩

theorem good_lift_x {G α : Type} [Group G] (f : G → G → ZMod 3) (hf : IsCocycle f) (v : α → G)
    (w : FreeGroup α) : (good_lift f hf v w).x = FreeGroup.lift v w := by
  have h : (good_Ext.good_proj f hf).comp (good_lift f hf v) = FreeGroup.lift v := by
    ext i
    simp [good_lift, good_Ext.good_proj]
  exact DFunLike.congr_fun h w

/-- The central coordinate of the lift trivializes the pullback of `f` to the free group. -/
theorem good_lift_s_mul {G α : Type} [Group G] (f : G → G → ZMod 3) (hf : IsCocycle f) (v : α → G)
    (w z : FreeGroup α) : (good_lift f hf v (w * z)).s =
      (good_lift f hf v w).s + (good_lift f hf v z).s +
        f (FreeGroup.lift v w) (FreeGroup.lift v z) := by
  rw [map_mul, good_Ext.good_mul_s, good_lift_x, good_lift_x]

/-! ## Cocycles on presented groups -/

/-- Let `t` trivialize the pullback to the free group of a cocycle `f` on a presented group. If
`t` has the value `t(1) = -f(1, 1)` on every relator, then `t` descends and `f` is a coboundary. -/
theorem good_isCoboundary_of_rels {α : Type} (rels : Set (FreeGroup α))
    (f : PresentedGroup rels → PresentedGroup rels → ZMod 3) (hf : IsCocycle f)
    (t : FreeGroup α → ZMod 3)
    (ht : ∀ w z, t (w * z) = t w + t z + f (PresentedGroup.mk rels w) (PresentedGroup.mk rels z))
    (hr : ∀ r ∈ rels, t r = -f 1 1) : IsCoboundary f := by
  have h1 : t 1 = -f 1 1 := by
    have h := ht 1 1
    rw [mul_one, map_one] at h
    linear_combination -h
  have hinv : ∀ w, t w + t w⁻¹ + f (PresentedGroup.mk rels w) (PresentedGroup.mk rels w⁻¹) =
      -f 1 1 := fun w => by rw [← ht, mul_inv_cancel, h1]
  have hker : ∀ w z, PresentedGroup.mk rels z = 1 → t (w * z) = t w + t z + f 1 1 := by
    intro w z hz
    rw [ht, hz, good_cocycle_one_right hf]
  let K : Subgroup (FreeGroup α) :=
    { carrier := {w | PresentedGroup.mk rels w = 1 ∧ t w = -f 1 1}
      one_mem' := ⟨map_one _, h1⟩
      mul_mem' := by
        rintro w z ⟨hw, hw'⟩ ⟨hz, hz'⟩
        refine ⟨by rw [map_mul, hw, hz, one_mul], ?_⟩
        rw [hker w z hz, hw', hz']
        ring
      inv_mem' := by
        rintro w ⟨hw, hw'⟩
        have hwi : PresentedGroup.mk rels w⁻¹ = 1 := by rw [map_inv, hw, inv_one]
        refine ⟨hwi, ?_⟩
        have h := hinv w
        rw [hw, hwi, hw'] at h
        linear_combination h }
  have hK : K.Normal := by
    refine ⟨?_⟩
    rintro n ⟨hn, hn'⟩ w
    refine ⟨by rw [map_mul, map_mul, hn, mul_one, ← map_mul, mul_inv_cancel, map_one], ?_⟩
    have h := hinv w
    rw [ht (w * n) w⁻¹, hker w n hn, hn', map_mul, hn, mul_one]
    linear_combination h
  have hle : Subgroup.normalClosure rels ≤ K := by
    refine Subgroup.normalClosure_le_normal fun r hrr => ⟨?_, hr r hrr⟩
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure hrr)
  have hconst : ∀ w z, PresentedGroup.mk rels w = PresentedGroup.mk rels z → t w = t z := by
    intro w z hwz
    have hmem : w⁻¹ * z ∈ K := hle (QuotientGroup.eq.1 hwz)
    have h := hker w (w⁻¹ * z) hmem.1
    rw [mul_inv_cancel_left, hmem.2] at h
    linear_combination -h
  choose s hs using PresentedGroup.mk_surjective rels
  refine ⟨fun x => -t (s x), fun x y => ?_⟩
  have hxy : t (s (x * y)) = t (s x * s y) := hconst _ _ (by rw [map_mul, hs, hs, hs])
  beta_reduce
  rw [hxy, ht, hs, hs]
  ring

/-! ## The Heisenberg cocycle -/

/-- The group `(ℤ/3)²`, written multiplicatively. -/
abbrev good_V : Type := Multiplicative (ZMod 3 × ZMod 3)

/-- The cocycle `((x, y), (x', y')) ↦ x y'` on `(ℤ/3)²`. -/
def good_heis (u v : good_V) : ZMod 3 := u.toAdd.1 * v.toAdd.2

theorem good_heis_cocycle : IsCocycle good_heis := fun x y z => by
  simp only [good_heis, toAdd_mul, Prod.fst_add, Prod.snd_add]
  ring

/-- The images `a_0 ↦ (1, 0)`, `b_0 ↦ (0, 1)`, and `(0, 0)` for all other generators. -/
def good_gens (n : ℕ) : OrbifoldGen (n + 1) 0 → good_V
  | .a i => if i = 0 then Multiplicative.ofAdd (1, 0) else 1
  | .b i => if i = 0 then Multiplicative.ofAdd (0, 1) else 1
  | .x _ => 1

theorem good_heis_relator (n : ℕ) :
    good_lift good_heis good_heis_cocycle (good_gens n) (orbifoldWord (n + 1) 0) = ⟨1, 1⟩ := by
  have hone : (⟨0, 1⟩ : good_Ext good_heis good_heis_cocycle) = 1 := by
    ext <;> rfl
  have hcomm : (⟨0, Multiplicative.ofAdd (1, 0)⟩ : good_Ext good_heis good_heis_cocycle) *
      ⟨0, Multiplicative.ofAdd (0, 1)⟩ * ⟨0, Multiplicative.ofAdd (1, 0)⟩⁻¹ *
      ⟨0, Multiplicative.ofAdd (0, 1)⟩⁻¹ = ⟨1, 1⟩ := by
    ext1 <;> decide
  simp [orbifoldWord, good_lift, good_gens, List.ofFn_succ, hone, hcomm, Fin.succ_ne_zero,
    map_list_prod, List.map_ofFn, Function.comp_def]

/-! ## Surface groups -/

/-- The only relator of the surface group is the surface word. -/
theorem good_mem_rels {g : ℕ} {r : FreeGroup (OrbifoldGen g 0)}
    (hr : r ∈ orbifoldRels ⟨g, []⟩) : r = orbifoldWord g 0 := by
  rcases hr with hr | ⟨j, _⟩
  · exact hr
  · exact j.elim0

theorem good_lift_of {α : Type} (rels : Set (FreeGroup α)) :
    FreeGroup.lift (fun i => PresentedGroup.mk rels (FreeGroup.of i)) = PresentedGroup.mk rels := by
  ext i
  simp

theorem good_surjective_zero (f : SurfaceGroup 0 → SurfaceGroup 0 → ZMod 3) (hf : IsCocycle f) :
    IsCoboundary f := by
  refine good_isCoboundary_of_rels _ f hf
    (fun w => (good_lift f hf (fun i => PresentedGroup.mk _ (FreeGroup.of i)) w).s) ?_ ?_
  · intro w z
    rw [good_lift_s_mul, good_lift_of]
  · intro r hr
    have h : r = 1 := by
      rw [good_mem_rels hr]
      simp [orbifoldWord]
    rw [h, map_one, good_Ext.good_one_s]

theorem good_surjective_succ (n : ℕ) (f : SurfaceGroup (n + 1) → SurfaceGroup (n + 1) → ZMod 3)
    (hf : IsCocycle f) : ∃ (p : SurfaceGroup (n + 1) →* good_V) (k : ZMod 3),
      IsCoboundary fun x y => f x y - k * good_heis (p x) (p y) := by
  have hrel : ∀ r ∈ orbifoldRels ⟨n + 1, []⟩, FreeGroup.lift (good_gens n) r = 1 := by
    intro r hr
    rw [good_mem_rels hr, ← good_lift_x good_heis good_heis_cocycle, good_heis_relator]
  let p : SurfaceGroup (n + 1) →* good_V := PresentedGroup.toGroup hrel
  have hp : ∀ w, p (PresentedGroup.mk _ w) = FreeGroup.lift (good_gens n) w := fun _ => rfl
  let t : FreeGroup (OrbifoldGen (n + 1) 0) → ZMod 3 := fun w =>
    (good_lift f hf (fun i => PresentedGroup.mk _ (FreeGroup.of i)) w).s
  let t₁ : FreeGroup (OrbifoldGen (n + 1) 0) → ZMod 3 := fun w =>
    (good_lift good_heis good_heis_cocycle (good_gens n) w).s
  have ht : ∀ w z, t (w * z) = t w + t z + f (PresentedGroup.mk _ w) (PresentedGroup.mk _ z) := by
    intro w z
    simp only [t]
    rw [good_lift_s_mul, good_lift_of]
  have ht₁ : ∀ w z, t₁ (w * z) = t₁ w + t₁ z +
      good_heis (FreeGroup.lift (good_gens n) w) (FreeGroup.lift (good_gens n) z) := by
    intro w z
    simp only [t₁]
    rw [good_lift_s_mul]
  have hr₁ : t₁ (orbifoldWord (n + 1) 0) = 1 := by
    simp only [t₁]
    rw [good_heis_relator]
  have hh1 : good_heis (p 1) (p 1) = 0 := by
    rw [map_one]
    rfl
  let k : ZMod 3 := t (orbifoldWord (n + 1) 0) + f 1 1
  refine ⟨p, k, good_isCoboundary_of_rels _ _ ?_ (fun w => t w - k * t₁ w) ?_ ?_⟩
  · intro x y z
    have h := hf x y z
    have h₁ := good_heis_cocycle (p x) (p y) (p z)
    rw [← map_mul, ← map_mul] at h₁
    linear_combination h - k * h₁
  · intro w z
    rw [ht, ht₁, hp, hp]
    ring
  · intro r hr
    rw [good_mem_rels hr, hr₁, hh1]
    ring

theorem good_surjective (g : ℕ) (f : SurfaceGroup g → SurfaceGroup g → ZMod 3) (hf : IsCocycle f) :
    ∃ (N : Subgroup (SurfaceGroup g)) (_ : N.Normal) (_ : N.FiniteIndex)
      (f' : SurfaceGroup g ⧸ N → SurfaceGroup g ⧸ N → ZMod 3),
      IsCocycle f' ∧ IsCoboundary fun x y => f x y - inflate N f' x y := by
  cases g with
  | zero =>
    refine ⟨⊤, inferInstance, inferInstance, fun _ _ => 0, fun _ _ _ => rfl, ?_⟩
    simpa only [inflate, sub_zero] using good_surjective_zero f hf
  | succ n =>
    obtain ⟨p, k, h⟩ := good_surjective_succ n f hf
    refine ⟨p.ker, inferInstance, inferInstance,
      fun x y => k * good_heis (QuotientGroup.kerLift p x) (QuotientGroup.kerLift p y), ?_, h⟩
    intro x y z
    have h₁ := good_heis_cocycle (QuotientGroup.kerLift p x) (QuotientGroup.kerLift p y)
      (QuotientGroup.kerLift p z)
    rw [← map_mul, ← map_mul] at h₁
    linear_combination k * h₁

/-- The group `π_1(Σ_g)` is good in degree two with coefficients `ℤ/3`, for every `g`. -/
theorem surface_group_good_proof (g : ℕ) : GoodInDegreeTwo (SurfaceGroup g) :=
  ⟨good_surjective g, good_injective (SurfaceGroup g)⟩

end FuchsianRigidity
