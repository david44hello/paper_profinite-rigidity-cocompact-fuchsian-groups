-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.OfFn
public import FuchsianRigidity.Defs.Orbifold

/-!
# The group of a signature does not depend on the order of the cone points

* `perm_lift`: the universal property of `OrbifoldGroup ⟨g, l⟩`. A homomorphism to `G` is a choice
  of `a_i`, `b_i` and of a list of elements `x_j` with `x_j ^ m_j = 1` and
  `∏ [a_i, b_i] ∏ x_j = 1`.
* `perm_Transform l l'`: a natural bijection between the lists of group elements with orders `l`
  and those with orders `l'` that keeps the product. The exchange of two neighbours is
  `(x, y) ↦ (x y x⁻¹, x)`.
* `orbifoldGroup_perm`: signatures that differ by the order of the cone points have isomorphic
  groups.
-/

@[expose] public section

namespace FuchsianRigidity

/-- The elements of the list `xs` satisfy `x_j ^ m_j = 1` for the orders `m_j` in the list `l`. -/
def perm_Orders {G : Type} [Group G] (xs : List G) (l : List ℕ) : Prop :=
  List.Forall₂ (fun x m => x ^ m = 1) xs l

/-- The list of the cone generators `x_1, …, x_k` of `OrbifoldGroup ⟨g, l⟩`. -/
def perm_cones (g : ℕ) (l : List ℕ) : List (OrbifoldGroup ⟨g, l⟩) :=
  List.ofFn fun j : Fin l.length => PresentedGroup.of (rels := orbifoldRels ⟨g, l⟩) (.x j)

/-- The generator `a_i` of `OrbifoldGroup ⟨g, l⟩`. -/
def perm_a (g : ℕ) (l : List ℕ) (i : Fin g) : OrbifoldGroup ⟨g, l⟩ :=
  PresentedGroup.of (rels := orbifoldRels ⟨g, l⟩) (.a i)

/-- The generator `b_i` of `OrbifoldGroup ⟨g, l⟩`. -/
def perm_b (g : ℕ) (l : List ℕ) (i : Fin g) : OrbifoldGroup ⟨g, l⟩ :=
  PresentedGroup.of (rels := orbifoldRels ⟨g, l⟩) (.b i)

/-- The product of commutators `[a_1, b_1] ⋯ [a_g, b_g]`. -/
def perm_comm {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) : G :=
  (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod

theorem perm_map_comm {G H : Type} [Group G] [Group H] (f : G →* H) {g : ℕ} (a b : Fin g → G) :
    f (perm_comm a b) = perm_comm (fun i => f (a i)) fun i => f (b i) := by
  simp [perm_comm, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The cone generators satisfy `x_j ^ m_j = 1`. -/
theorem perm_cones_orders (g : ℕ) (l : List ℕ) : perm_Orders (perm_cones g l) l := by
  refine List.forall₂_iff_get.2 ⟨by simp [perm_cones], fun j h₁ h₂ => ?_⟩
  have h := PresentedGroup.one_of_mem (rels := orbifoldRels ⟨g, l⟩)
    (Or.inr ⟨⟨j, h₂⟩, rfl⟩)
  simpa [perm_cones, PresentedGroup.of] using h

/-- The long relation `∏ [a_i, b_i] ∏ x_j = 1`. -/
theorem perm_cones_prod (g : ℕ) (l : List ℕ) :
    perm_comm (perm_a g l) (perm_b g l) * (perm_cones g l).prod = 1 := by
  have h := PresentedGroup.one_of_mem (rels := orbifoldRels ⟨g, l⟩) (Or.inl rfl)
  simpa [orbifoldWord, perm_comm, perm_a, perm_b, perm_cones, map_list_prod, List.map_ofFn,
    Function.comp_def, PresentedGroup.of] using h

/-- The universal property of `OrbifoldGroup ⟨g, l⟩`: existence. -/
theorem perm_lift {G : Type} [Group G] {g : ℕ} {l : List ℕ} (a b : Fin g → G) (xs : List G)
    (hx : perm_Orders xs l) (hp : perm_comm a b * xs.prod = 1) :
    ∃ f : OrbifoldGroup ⟨g, l⟩ →* G, (∀ i, f (perm_a g l i) = a i) ∧
      (∀ i, f (perm_b g l i) = b i) ∧ (perm_cones g l).map f = xs := by
  have hlen : xs.length = l.length := hx.length_eq
  let F : OrbifoldGen g l.length → G
    | .a i => a i
    | .b i => b i
    | .x j => xs.get (j.cast hlen.symm)
  have hofn : (List.ofFn fun j : Fin l.length => xs.get (j.cast hlen.symm)) = xs := by
    refine List.ext_get (by simp [hlen]) fun n h₁ h₂ => by simp
  have hF : ∀ r ∈ orbifoldRels ⟨g, l⟩, FreeGroup.lift F r = 1 := by
    rintro r (rfl | ⟨j, rfl⟩)
    · have h : (List.ofFn fun j : Fin l.length => F (.x j)) = xs := hofn
      simp only [orbifoldWord, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv,
        FreeGroup.lift_apply_of]
      rw [h]
      exact hp
    · have h := (List.forall₂_iff_get.1 hx).2 j.1 (by rw [hlen]; exact j.2) j.2
      simpa [F] using h
  refine ⟨PresentedGroup.toGroup hF, fun i => ?_, fun i => ?_, ?_⟩
  · exact PresentedGroup.toGroup.of hF
  · exact PresentedGroup.toGroup.of hF
  · rw [perm_cones, List.map_ofFn]
    refine Eq.trans (congrArg List.ofFn (funext fun j => ?_)) hofn
    exact PresentedGroup.toGroup.of hF

/-- The universal property of `OrbifoldGroup ⟨g, l⟩`: uniqueness. -/
theorem perm_hom_ext {G : Type} [Group G] {g : ℕ} {l : List ℕ} {f f' : OrbifoldGroup ⟨g, l⟩ →* G}
    (ha : ∀ i, f (perm_a g l i) = f' (perm_a g l i))
    (hb : ∀ i, f (perm_b g l i) = f' (perm_b g l i))
    (hx : (perm_cones g l).map f = (perm_cones g l).map f') : f = f' := by
  refine PresentedGroup.ext fun s => ?_
  match s with
  | .a i => exact ha i
  | .b i => exact hb i
  | .x j =>
    rw [perm_cones, List.map_ofFn, List.map_ofFn] at hx
    exact congrFun (List.ofFn_injective hx) j

/-- A map, natural in the group, from lists of group elements with orders `l` to lists with orders
`l'`, with a natural inverse. Both maps keep the product of the list. -/
structure perm_Transform (l l' : List ℕ) where
  /-- The map from lists with orders `l` to lists with orders `l'`. -/
  fwd : ∀ {G : Type} [Group G], List G → List G
  /-- The inverse map. -/
  back : ∀ {G : Type} [Group G], List G → List G
  map_fwd : ∀ {G H : Type} [Group G] [Group H] (f : G →* H) (xs : List G),
    (fwd xs).map f = fwd (xs.map f)
  map_back : ∀ {G H : Type} [Group G] [Group H] (f : G →* H) (xs : List G),
    (back xs).map f = back (xs.map f)
  fwd_spec : ∀ {G : Type} [Group G] (xs : List G), perm_Orders xs l →
    perm_Orders (fwd xs) l' ∧ (fwd xs).prod = xs.prod ∧ back (fwd xs) = xs
  back_spec : ∀ {G : Type} [Group G] (xs : List G), perm_Orders xs l' →
    perm_Orders (back xs) l ∧ (back xs).prod = xs.prod ∧ fwd (back xs) = xs

/-- The identity transformation. -/
def perm_Transform.refl (l : List ℕ) : perm_Transform l l where
  fwd xs := xs
  back xs := xs
  map_fwd _ _ := rfl
  map_back _ _ := rfl
  fwd_spec _ h := ⟨h, rfl, rfl⟩
  back_spec _ h := ⟨h, rfl, rfl⟩

/-- Composition of transformations. -/
def perm_Transform.trans {l₁ l₂ l₃ : List ℕ} (S : perm_Transform l₁ l₂)
    (T : perm_Transform l₂ l₃) : perm_Transform l₁ l₃ where
  fwd xs := T.fwd (S.fwd xs)
  back xs := S.back (T.back xs)
  map_fwd f xs := by rw [T.map_fwd, S.map_fwd]
  map_back f xs := by rw [S.map_back, T.map_back]
  fwd_spec xs h := by
    obtain ⟨h₁, h₂, h₃⟩ := S.fwd_spec xs h
    obtain ⟨k₁, k₂, k₃⟩ := T.fwd_spec _ h₁
    exact ⟨k₁, k₂.trans h₂, by rw [k₃, h₃]⟩
  back_spec xs h := by
    obtain ⟨h₁, h₂, h₃⟩ := T.back_spec xs h
    obtain ⟨k₁, k₂, k₃⟩ := S.back_spec _ h₁
    exact ⟨k₁, k₂.trans h₂, by rw [k₃, h₃]⟩

/-- Apply a map of lists to the tail. -/
def perm_onTail {G : Type} (F : List G → List G) : List G → List G
  | [] => []
  | x :: xs => x :: F xs

/-- A transformation that keeps the first element. -/
def perm_Transform.cons {l l' : List ℕ} (m : ℕ) (T : perm_Transform l l') :
    perm_Transform (m :: l) (m :: l') where
  fwd xs := perm_onTail T.fwd xs
  back xs := perm_onTail T.back xs
  map_fwd f xs := by cases xs <;> simp [perm_onTail, T.map_fwd]
  map_back f xs := by cases xs <;> simp [perm_onTail, T.map_back]
  fwd_spec xs h := by
    cases h with
    | cons hx h =>
      obtain ⟨h₁, h₂, h₃⟩ := T.fwd_spec _ h
      exact ⟨.cons hx h₁, by simp [perm_onTail, h₂], by simp [perm_onTail, h₃]⟩
  back_spec xs h := by
    cases h with
    | cons hx h =>
      obtain ⟨h₁, h₂, h₃⟩ := T.back_spec _ h
      exact ⟨.cons hx h₁, by simp [perm_onTail, h₂], by simp [perm_onTail, h₃]⟩

/-- The exchange `(x, y) ↦ (x y x⁻¹, x)` at the start of a list. -/
def perm_swapTo {G : Type} [Group G] : List G → List G
  | x :: y :: xs => (x * y * x⁻¹) :: x :: xs
  | xs => xs

/-- The exchange `(x, y) ↦ (y, y⁻¹ x y)` at the start of a list. -/
def perm_swapBack {G : Type} [Group G] : List G → List G
  | x :: y :: xs => y :: (y⁻¹ * x * y) :: xs
  | xs => xs

theorem perm_conj_pow {G : Type} [Group G] {x y : G} {m : ℕ} (h : x ^ m = 1) :
    (y⁻¹ * x * y) ^ m = 1 := by
  have h' := conj_pow (i := m) (a := y⁻¹) (b := x)
  rwa [inv_inv, h, mul_one, inv_mul_cancel] at h'

/-- The exchange of the first two cone points. -/
def perm_Transform.swap (m n : ℕ) (l : List ℕ) : perm_Transform (m :: n :: l) (n :: m :: l) where
  fwd xs := perm_swapTo xs
  back xs := perm_swapBack xs
  map_fwd f xs := by rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [perm_swapTo]
  map_back f xs := by rcases xs with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;> simp [perm_swapBack]
  fwd_spec xs h := by
    cases h with
    | cons hx h =>
      cases h with
      | cons hy h =>
        refine ⟨.cons ?_ (.cons hx h), by simp [perm_swapTo, mul_assoc],
          by simp [perm_swapTo, perm_swapBack, mul_assoc]⟩
        rw [conj_pow, hy, mul_one, mul_inv_cancel]
  back_spec xs h := by
    cases h with
    | cons hx h =>
      cases h with
      | @cons y _ _ _ hy h =>
        refine ⟨.cons hy (.cons ?_ h), by simp [perm_swapBack, mul_assoc],
          by simp [perm_swapTo, perm_swapBack, mul_assoc]⟩
        exact perm_conj_pow hx

/-- Permuted lists of orders have a transformation between them. -/
theorem perm_transform {l l' : List ℕ} (h : l.Perm l') : Nonempty (perm_Transform l l') := by
  induction h with
  | nil => exact ⟨.refl _⟩
  | cons m _ ih => exact ih.map (.cons m)
  | swap m n l => exact ⟨.swap n m l⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.elim fun S => ih₂.map S.trans

/-- The group of a signature does not depend on the order of the cone points. -/
theorem orbifoldGroup_perm (g : ℕ) {l l' : List ℕ} (h : l.Perm l') :
    Nonempty (OrbifoldGroup ⟨g, l⟩ ≃* OrbifoldGroup ⟨g, l'⟩) := by
  obtain ⟨T⟩ := perm_transform h
  obtain ⟨h₁, h₂, h₃⟩ := T.back_spec _ (perm_cones_orders g l')
  obtain ⟨k₁, k₂, k₃⟩ := T.fwd_spec _ (perm_cones_orders g l)
  obtain ⟨f, fa, fb, fx⟩ := perm_lift (perm_a g l') (perm_b g l') _ h₁
    (by rw [h₂, perm_cones_prod])
  obtain ⟨f', fa', fb', fx'⟩ := perm_lift (perm_a g l) (perm_b g l) _ k₁
    (by rw [k₂, perm_cones_prod])
  refine ⟨MonoidHom.toMulEquiv f f' ?_ ?_⟩
  · refine perm_hom_ext (fun i => by simp [fa, fa']) (fun i => by simp [fb, fb']) ?_
    rw [MonoidHom.coe_comp, ← List.map_map, fx, T.map_back, fx', k₃]
    simp
  · refine perm_hom_ext (fun i => by simp [fa, fa']) (fun i => by simp [fb, fb']) ?_
    rw [MonoidHom.coe_comp, ← List.map_map, fx', T.map_fwd, fx, h₃]
    simp

end FuchsianRigidity
