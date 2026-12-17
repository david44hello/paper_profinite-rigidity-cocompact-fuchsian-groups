-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import FuchsianRigidity.Defs.Outer

/-!
# The action on homology and cohomology: inner automorphisms, products and transport

* Inner automorphisms act trivially on `H_1(G, ℤ/3)` and on `H²(G, ℤ/3)`.
* Automorphisms that act trivially on `H²(G, ℤ/3)` are closed under products.
* The conditions `TrivialOnH1Mod3`, `TrivialOnH2Mod3` and `GoodInDegreeTwo` pass along group
  isomorphisms.
-/

@[expose] public section

namespace FuchsianRigidity

variable {G H : Type} [Group G] [Group H]

/-! ### Cochains -/

theorem outer_isCoboundary_add {f₁ f₂ : G → G → ZMod 3} (h₁ : IsCoboundary f₁)
    (h₂ : IsCoboundary f₂) : IsCoboundary fun x y => f₁ x y + f₂ x y := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  refine ⟨fun x => c₁ x + c₂ x, fun x y => ?_⟩
  linear_combination hc₁ x y + hc₂ x y

theorem outer_isCocycle_comp {f : G → G → ZMod 3} (hf : IsCocycle f) (α : H →* G) :
    IsCocycle fun x y => f (α x) (α y) := by
  intro x y z
  simpa only [map_mul] using hf (α x) (α y) (α z)

theorem outer_isCoboundary_comp {f : G → G → ZMod 3} (hf : IsCoboundary f) (α : H →* G) :
    IsCoboundary fun x y => f (α x) (α y) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun x => c (α x), fun x y => ?_⟩
  simpa only [map_mul] using hc (α x) (α y)

/-! ### Inner automorphisms and products -/

/-- Conjugation by `g` acts trivially on `H²(G, ℤ/3)`. -/
theorem outer_trivialOnH2_conj (g : G) : TrivialOnH2Mod3 (MulAut.conj g) := by
  intro f hf
  refine ⟨fun x => f (g * x * g⁻¹) g - f g x, fun x y => ?_⟩
  have h₁ := hf g x y
  have h₂ := hf (g * x * g⁻¹) g y
  have h₃ := hf (g * x * g⁻¹) (g * y * g⁻¹) g
  have e₁ : g * x * g⁻¹ * g = g * x := by group
  have e₂ : g * x * g⁻¹ * (g * y * g⁻¹) = g * (x * y) * g⁻¹ := by group
  have e₃ : g * y * g⁻¹ * g = g * y := by group
  rw [e₁] at h₂
  rw [e₂, e₃] at h₃
  simp only [MulAut.conj_apply]
  linear_combination h₂ - h₁ - h₃

theorem outer_trivialOnH2_mul {α β : MulAut G} (hα : TrivialOnH2Mod3 α) (hβ : TrivialOnH2Mod3 β) :
    TrivialOnH2Mod3 (α * β) := by
  intro f hf
  have h₁ := outer_isCoboundary_comp (hα f hf) β.toMonoidHom
  have h₂ := outer_isCoboundary_add h₁ (hβ f hf)
  obtain ⟨c, hc⟩ := h₂
  refine ⟨c, fun x y => ?_⟩
  rw [hc x y]
  simp [MulAut.mul_apply]

open scoped commutatorElement in
/-- Conjugation by `g` acts trivially on `H_1(G, ℤ/3)`. -/
theorem outer_trivialOnH1Mod3_conj (g : G) : TrivialOnH1Mod3 (MulAut.conj g) := by
  intro x
  refine Subgroup.mem_sup_left ?_
  have h : x⁻¹ * MulAut.conj g x = ⁅x⁻¹, g⁆ := by
    simp [MulAut.conj_apply, commutatorElement_def, mul_assoc]
  rw [h]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-! ### Transport along isomorphisms -/

theorem outer_map_mod3 (e : G ≃* H) {x : G}
    (hx : x ∈ commutator G ⊔ Subgroup.closure (Set.range fun y : G => y ^ 3)) :
    e x ∈ commutator H ⊔ Subgroup.closure (Set.range fun y : H => y ^ 3) := by
  have hle : (commutator G ⊔ Subgroup.closure (Set.range fun y : G => y ^ 3)).map e.toMonoidHom ≤
      commutator H ⊔ Subgroup.closure (Set.range fun y : H => y ^ 3) := by
    rw [Subgroup.map_sup]
    refine sup_le_sup ?_ ?_
    · rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    · rw [MonoidHom.map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, by simp⟩
  exact hle ⟨x, hx, rfl⟩

theorem outer_trivialOnH1Mod3_congr (e : G ≃* H) {α : MulAut G} (hα : TrivialOnH1Mod3 α) :
    TrivialOnH1Mod3 (MulAut.congr e α) := by
  intro x
  have h := outer_map_mod3 e (hα (e.symm x))
  simpa [MulAut.congr] using h

theorem outer_trivialOnH2_congr (e : G ≃* H) {α : MulAut G} (hα : TrivialOnH2Mod3 α) :
    TrivialOnH2Mod3 (MulAut.congr e α) := by
  intro f hf
  have h := outer_isCoboundary_comp
    (hα _ (outer_isCocycle_comp hf e.toMonoidHom)) e.symm.toMonoidHom
  obtain ⟨c, hc⟩ := h
  refine ⟨c, fun x y => ?_⟩
  rw [hc x y]
  simp [MulAut.congr]

/-- Goodness in degree two passes along group isomorphisms. -/
theorem outer_good_congr (e : G ≃* H) (hG : GoodInDegreeTwo G) : GoodInDegreeTwo H := by
  obtain ⟨hsurj, hinj⟩ := hG
  constructor
  · intro f hf
    obtain ⟨N, hN, hNf, f', hf', c, hc⟩ := hsurj _ (outer_isCocycle_comp hf e.toMonoidHom)
    let M : Subgroup H := N.comap e.symm.toMonoidHom
    have hM : M.Normal := hN.comap _
    have hMf : M.FiniteIndex := by
      have := hNf
      infer_instance
    let q : H ⧸ M →* G ⧸ N := QuotientGroup.map M N e.symm.toMonoidHom le_rfl
    refine ⟨M, hM, hMf, fun x y => f' (q x) (q y), outer_isCocycle_comp hf' q,
      fun x => c (e.symm x), fun x y => ?_⟩
    have h := hc (e.symm x) (e.symm y)
    simp only [← map_mul] at h
    rw [h]
    simp [inflate, q]
  · intro N hN hNf f' hf' hcob
    let K : Subgroup G := N.comap e.toMonoidHom
    have hK : K.Normal := hN.comap _
    have hKf : K.FiniteIndex := by
      have := hNf
      infer_instance
    let q : G ⧸ K →* H ⧸ N := QuotientGroup.map K N e.toMonoidHom le_rfl
    obtain ⟨M, hM, hMf, hMK, c, hc⟩ := hinj K hK hKf (fun x y => f' (q x) (q y))
      (outer_isCocycle_comp hf' q) (outer_isCoboundary_comp hcob e.toMonoidHom)
    let M' : Subgroup H := M.comap e.symm.toMonoidHom
    have hM' : M'.Normal := hM.comap _
    have hMf' : M'.FiniteIndex := by
      have := hMf
      infer_instance
    have hle : M' ≤ N := by
      intro x hx
      have h : e.symm x ∈ K := hMK hx
      simpa [K] using h
    let r : H ⧸ M' →* G ⧸ M := QuotientGroup.map M' M e.symm.toMonoidHom le_rfl
    refine ⟨M', hM', hMf', hle, fun x => c (r x), fun x y => ?_⟩
    have key : ∀ z : H ⧸ M', q (QuotientGroup.map M K (MonoidHom.id G) hMK (r z)) =
        QuotientGroup.map M' N (MonoidHom.id H) hle z := by
      rintro ⟨z⟩
      change (QuotientGroup.mk (e (e.symm z)) : H ⧸ N) = QuotientGroup.mk z
      rw [e.apply_symm_apply]
    have h := hc (r x) (r y)
    change c (r y) - c (r (x * y)) + c (r x) = f' _ _
    rw [map_mul, ← key x, ← key y]
    exact h

end FuchsianRigidity
