-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import FuchsianRigidity.Defs.Orbifold

/-!
# Euclidean signatures and finite-order matrices in `SL_2(ℤ)`

* `euclidean_signatures_proof`: the signatures with `χ = 0`.
* `rotation_orders_proof`: the orders and traces of the finite-order matrices in `SL_2(ℤ)`.
* `rotation_conjugate_proof`: two matrices in `SL_2(ℤ)` with the same trace in `{-1, 0, 1}` are
  conjugate in `GL_2(ℤ)`. The proof finds a vector `v` for which `v, A v` is a basis of `ℤ²`, by
  reduction of the binary quadratic form `v ↦ det (v, A v)`.
-/

@[expose] public section

namespace FuchsianRigidity

/-! ## Signatures with `χ = 0` -/

/-- A cone point of order at least `2` contributes at least `1/2` and less than `1`. -/
theorem rotation_term_bounds (m : ℕ) (hm : 2 ≤ m) :
    (1 : ℚ) / 2 ≤ 1 - 1 / (m : ℚ) ∧ 1 - 1 / (m : ℚ) < 1 := by
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have h1 : 1 / (m : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm'
  have h2 : 0 < 1 / (m : ℚ) := by positivity
  constructor <;> linarith

/-- The Euler characteristic as a sum over the list of cone orders. -/
theorem rotation_chi (g : ℕ) (l : List ℕ) :
    Signature.chi ⟨g, l⟩ = 2 - 2 * (g : ℚ) - (l.map fun m : ℕ => 1 - 1 / (m : ℚ)).sum := by
  rfl

/-- The contribution of a list of cone points is nonnegative. -/
theorem rotation_sum_nonneg (l : List ℕ) (hl : ∀ m ∈ l, 2 ≤ m) :
    0 ≤ (l.map fun m : ℕ => 1 - 1 / (m : ℚ)).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  have := (rotation_term_bounds m (hl m hm)).1
  linarith

/-- A cone point whose contribution is `1/2` has order `2`. -/
theorem rotation_term_half (m : ℕ) (hm : 2 ≤ m) (h : 1 - 1 / (m : ℚ) = 1 / 2) : m = 2 := by
  have hm' : (m : ℚ) ≠ 0 := by positivity
  field_simp at h
  have h' : (m : ℚ) = 2 := by linarith
  exact_mod_cast h'

/-- In a solution of `1/a + 1/b + 1/c = 1` with entries at least `2`, every entry is at most
`6`. -/
theorem rotation_triple_bound (a b c : ℤ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b * c + a * c + a * b = a * b * c) : a ≤ 6 := by
  by_contra hlt
  push Not at hlt
  rcases le_or_gt b 3 with hb3 | hb3
  · have hc3 : c ≤ 3 := by
      by_contra hc3
      push Not at hc3
      interval_cases b <;> nlinarith
    interval_cases b <;> interval_cases c <;> omega
  · rcases le_or_gt c 3 with hc3 | hc3
    · interval_cases c <;> nlinarith
    · nlinarith [mul_le_mul hb3.le hc3.le (by omega) (by omega), mul_pos (by omega : 0 < a)
        (by omega : 0 < b), mul_nonneg (by omega : 0 ≤ a) (mul_nonneg (by omega : 0 ≤ b - 4)
        (by omega : 0 ≤ c - 4))]

/-- The solutions of `1/a + 1/b + 1/c = 1` with entries at least `2`. -/
theorem rotation_triple (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b * c + a * c + a * b = a * b * c) :
    [a, b, c].Perm [3, 3, 3] ∨ [a, b, c].Perm [2, 4, 4] ∨ [a, b, c].Perm [2, 3, 6] := by
  have h' : (b : ℤ) * c + a * c + a * b = a * b * c := by exact_mod_cast h
  have ha6 : a ≤ 6 := by
    exact_mod_cast rotation_triple_bound a b c (by omega) (by omega) (by omega) h'
  have hb6 : b ≤ 6 := by
    exact_mod_cast rotation_triple_bound b a c (by omega) (by omega) (by omega)
      (by linear_combination h')
  have hc6 : c ≤ 6 := by
    exact_mod_cast rotation_triple_bound c a b (by omega) (by omega) (by omega)
      (by linear_combination h')
  clear h'
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | (exfalso; omega) | decide

/-- The lists of cone orders on the sphere with `χ = 0`. -/
theorem rotation_sphere (l : List ℕ) (hl : ∀ m ∈ l, 2 ≤ m)
    (h : (l.map fun m : ℕ => 1 - 1 / (m : ℚ)).sum = 2) :
    l.Perm [2, 2, 2, 2] ∨ l.Perm [3, 3, 3] ∨ l.Perm [2, 4, 4] ∨ l.Perm [2, 3, 6] := by
  match l, hl, h with
  | [], _, h => norm_num at h
  | [a], hl, h =>
    have ha := rotation_term_bounds a (hl a (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    linarith
  | [a, b], hl, h =>
    have ha := rotation_term_bounds a (hl a (by simp))
    have hb := rotation_term_bounds b (hl b (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    linarith
  | [a, b, c], hl, h =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hc := hl c (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    have ha' : (a : ℚ) ≠ 0 := by positivity
    have hb' : (b : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    have h1 : 1 / (a : ℚ) + 1 / b + 1 / c = 1 := by linarith
    have h2 : (b : ℚ) * c + a * c + a * b = a * b * c := by
      have h3 : (b : ℚ) * c + a * c + a * b = a * b * c * (1 / (a : ℚ) + 1 / b + 1 / c) := by
        field_simp
      rw [h3, h1, mul_one]
    exact Or.inr (rotation_triple a b c ha hb hc (by exact_mod_cast h2))
  | [a, b, c, d], hl, h =>
    have ha := rotation_term_bounds a (hl a (by simp))
    have hb := rotation_term_bounds b (hl b (by simp))
    have hc := rotation_term_bounds c (hl c (by simp))
    have hd := rotation_term_bounds d (hl d (by simp))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    have ha2 := rotation_term_half a (hl a (by simp)) (by linarith)
    have hb2 := rotation_term_half b (hl b (by simp)) (by linarith)
    have hc2 := rotation_term_half c (hl c (by simp)) (by linarith)
    have hd2 := rotation_term_half d (hl d (by simp)) (by linarith)
    subst ha2 hb2 hc2 hd2
    exact Or.inl (List.Perm.refl _)
  | a :: b :: c :: d :: e :: l, hl, h =>
    have ha := rotation_term_bounds a (hl a (by simp))
    have hb := rotation_term_bounds b (hl b (by simp))
    have hc := rotation_term_bounds c (hl c (by simp))
    have hd := rotation_term_bounds d (hl d (by simp))
    have he := rotation_term_bounds e (hl e (by simp))
    have hr := rotation_sum_nonneg l fun m hm => hl m (by simp [hm])
    simp only [List.map_cons, List.sum_cons] at h
    linarith

/-- `χ = 0` holds exactly for the torus and for the cone orders `(2, 2, 2, 2)`, `(3, 3, 3)`,
`(2, 4, 4)`, `(2, 3, 6)` on the sphere, in any order. -/
theorem euclidean_signatures_proof (σ : Signature) (hσ : σ.Valid) :
    σ.chi = 0 ↔ (σ.genus = 1 ∧ σ.periods = []) ∨
      (σ.genus = 0 ∧ (σ.periods.Perm [2, 2, 2, 2] ∨ σ.periods.Perm [3, 3, 3] ∨
        σ.periods.Perm [2, 4, 4] ∨ σ.periods.Perm [2, 3, 6])) := by
  obtain ⟨g, l⟩ := σ
  change ∀ m ∈ l, 2 ≤ m at hσ
  rw [rotation_chi]
  constructor
  · intro h
    have hs := rotation_sum_nonneg l hσ
    have hg : (g : ℚ) ≤ 1 := by linarith
    have hg' : g ≤ 1 := by exact_mod_cast hg
    interval_cases g
    · refine Or.inr ⟨rfl, rotation_sphere l hσ ?_⟩
      push_cast at h
      linarith
    · refine Or.inl ⟨rfl, ?_⟩
      cases l with
      | nil => rfl
      | cons a l =>
        have ha := rotation_term_bounds a (hσ a (by simp))
        have hr := rotation_sum_nonneg l fun m hm => hσ m (by simp [hm])
        simp only [List.map_cons, List.sum_cons] at h
        push_cast at h
        linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, h | h | h | h⟩)
    · norm_num
    all_goals
      rw [(h.map _).sum_eq]
      norm_num

/-! ## Finite-order matrices in `SL_2(ℤ)` -/

/-- Cayley–Hamilton for a `2 × 2` matrix of determinant `1`. -/
theorem rotation_sq (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) :
    M * M = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hdet
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := rfl
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, h01, h10]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first | ring1 | linear_combination -hdet

/-- The recursion of the traces of the powers. -/
theorem rotation_trace_rec (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (n : ℕ) :
    (M ^ (n + 2)).trace = M.trace * (M ^ (n + 1)).trace - (M ^ n).trace := by
  have h : M ^ (n + 2) = M.trace • M ^ (n + 1) - M ^ n := by
    rw [pow_add, pow_two, rotation_sq M hdet, mul_sub, mul_one, Matrix.mul_smul, ← pow_succ]
  rw [h, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

/-- If the trace is at least `3` in absolute value, the traces of the powers grow. -/
theorem rotation_trace_growth (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (ht : 3 ≤ |M.trace|) (n : ℕ) :
    2 ≤ |(M ^ n).trace| ∧ |(M ^ n).trace| < |(M ^ (n + 1)).trace| := by
  induction n with
  | zero =>
    rw [pow_zero, Matrix.trace_one, zero_add, pow_one]
    norm_num
    omega
  | succ n ih =>
    refine ⟨by omega, ?_⟩
    rw [rotation_trace_rec M hdet n]
    have h1 := abs_sub_abs_le_abs_sub (M.trace * (M ^ (n + 1)).trace) (M ^ n).trace
    rw [abs_mul] at h1
    nlinarith [abs_nonneg (M ^ (n + 1)).trace]

/-- A matrix of finite order in `SL_2(ℤ)` has trace at most `2` in absolute value. -/
theorem rotation_trace_le (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (n : ℕ) (hn : 0 < n)
    (h : M ^ n = 1) : |M.trace| ≤ 2 := by
  by_contra ht
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hg := rotation_trace_growth M hdet (by omega) k
  rw [h, Matrix.trace_one] at hg
  norm_num at hg
  omega

/-- The powers of a matrix of determinant `1` and trace `2`. -/
theorem rotation_unipotent_pow (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (ht : M.trace = 2) (n : ℕ) : M ^ n = 1 + (n : ℤ) • (M - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := rotation_sq M hdet
    rw [ht] at h2
    rw [pow_succ, ih, add_mul, one_mul, Matrix.smul_mul, sub_mul, one_mul, h2]
    push_cast
    module

/-- A matrix of finite order with determinant `1` and trace `2` is the identity. -/
theorem rotation_unipotent (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (ht : M.trace = 2) (n : ℕ) (hn : 0 < n) (h : M ^ n = 1) : M = 1 := by
  rw [rotation_unipotent_pow M hdet ht n] at h
  have h0 : (n : ℤ) • (M - 1) = 0 := by simpa using h
  ext i j
  have hij := congrFun (congrFun h0 i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul,
    mul_eq_zero] at hij
  omega

/-- A matrix of finite order `m` in `SL_2(ℤ)` has `m ∈ {1, 2, 3, 4, 6}`, with trace
`2, -2, -1, 0, 1` respectively. -/
theorem rotation_orders_proof (A : GL (Fin 2) ℤ) (hA : IsOfFinOrder A) (hdet : A.val.det = 1) :
    (orderOf A = 1 ∧ A.val.trace = 2) ∨ (orderOf A = 2 ∧ A.val.trace = -2) ∨
    (orderOf A = 3 ∧ A.val.trace = -1) ∨ (orderOf A = 4 ∧ A.val.trace = 0) ∨
    (orderOf A = 6 ∧ A.val.trace = 1) := by
  obtain ⟨n, hn, hAn⟩ := isOfFinOrder_iff_pow_eq_one.mp hA
  have hpow : ∀ k : ℕ, A ^ k = 1 ↔ A.val ^ k = 1 := fun k => by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
  have hMn := (hpow n).mp hAn
  have hsq := rotation_sq A.val hdet
  have ht := abs_le.mp (rotation_trace_le A.val hdet n hn hMn)
  have htr : ∀ k : ℕ, A ^ k = 1 → (A.val ^ k).trace = 2 := fun k hk => by
    rw [(hpow k).mp hk, Matrix.trace_one]
    simp
  have hneg : (-1 : Matrix (Fin 2) (Fin 2) ℤ).trace = -2 := by
    simp [Matrix.trace_neg, Matrix.trace_one]
  obtain ⟨ht1, ht2⟩ := ht
  have hcases : A.val.trace = 2 ∨ A.val.trace = -2 ∨ A.val.trace = -1 ∨ A.val.trace = 0 ∨
      A.val.trace = 1 := by omega
  rcases hcases with h | h | h | h | h
  · refine Or.inl ⟨?_, h⟩
    rw [orderOf_eq_one_iff, Units.ext_iff]
    exact rotation_unipotent A.val hdet h n hn hMn
  · refine Or.inr (Or.inl ⟨?_, h⟩)
    have hN : -A.val = 1 := by
      refine rotation_unipotent (-A.val) ?_ ?_ (2 * n) (by omega) ?_
      · rw [Matrix.det_neg, hdet]
        simp
      · rw [Matrix.trace_neg, h]
        norm_num
      · rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hMn, one_pow]
    have hM : A.val = -1 := by rw [← hN, neg_neg]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime ((hpow 2).mpr (by rw [hM, neg_one_sq])) fun h1 => ?_
    have := htr 1 (by rw [pow_one, h1])
    rw [pow_one, h] at this
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨?_, h⟩))
    rw [h] at hsq
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ((hpow 3).mpr ?_) fun h1 => ?_
    · rw [pow_succ, pow_two, hsq, sub_mul, Matrix.smul_mul, hsq, one_mul]
      module
    · have := htr 1 (by rw [pow_one, h1])
      rw [pow_one, h] at this
      omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, h⟩)))
    rw [h, zero_smul, zero_sub] at hsq
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h1 => ?_) ((hpow _).mpr ?_)
    · have := htr _ h1
      rw [pow_one, pow_two, hsq, hneg] at this
      omega
    · rw [show 2 ^ (1 + 1) = 2 * 2 from rfl, pow_mul, pow_two A.val, hsq, neg_one_sq]
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, h⟩)))
    rw [h, one_smul] at hsq
    have h3 : A.val ^ 3 = -1 := by
      rw [pow_succ, pow_two, hsq, sub_mul, hsq, one_mul]
      abel
    refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ((hpow 6).mpr ?_) fun p hp hp6 => ?_
    · rw [show 6 = 3 * 2 from rfl, pow_mul, h3, neg_one_sq]
    · have hp' : p = 2 ∨ p = 3 := by
        have hp2 := (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 from hp6)
        rcases hp2 with hp2 | hp2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp2)
      rcases hp' with rfl | rfl
      · intro h1
        have := htr _ h1
        rw [show 6 / 2 = 3 from rfl, h3, hneg] at this
        omega
      · intro h1
        have := htr _ h1
        rw [show 6 / 3 = 2 from rfl, pow_two, hsq, Matrix.trace_sub, h, Matrix.trace_one] at this
        simp at this

/-! ## Conjugacy of matrices with the same trace -/

/-- Adding a multiple of `2c` to `e` makes it at most `|c|` in absolute value. -/
theorem rotation_shear (c e : ℤ) (hc : c ≠ 0) : ∃ k : ℤ, |e + 2 * c * k| ≤ |c| := by
  have key : ∀ d : ℤ, 0 < d → ∃ k : ℤ, |e + 2 * d * k| ≤ d := fun d hd => by
    have hdm := Int.emod_add_mul_ediv (e + d) (2 * d)
    have h0 := Int.emod_nonneg (e + d) (by omega : 2 * d ≠ 0)
    have h1 := Int.emod_lt_of_pos (e + d) (by omega : 0 < 2 * d)
    refine ⟨-((e + d) / (2 * d)), abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith
  rcases lt_or_gt_of_ne hc with h | h
  · obtain ⟨k, hk⟩ := key (-c) (by omega)
    refine ⟨-k, ?_⟩
    rw [abs_of_neg h]
    convert hk using 2
    ring
  · obtain ⟨k, hk⟩ := key c h
    exact ⟨k, by rwa [abs_of_pos h]⟩

/-- An integral binary quadratic form `c x² + e x y + f y²` of discriminant `-3` or `-4` takes the
value `1` or `-1`. -/
theorem rotation_form (n : ℕ) : ∀ c e f : ℤ, c.natAbs ≤ n →
    (e * e - 4 * c * f = -3 ∨ e * e - 4 * c * f = -4) →
    ∃ x y : ℤ, c * x * x + e * x * y + f * y * y = 1 ∨
      c * x * x + e * x * y + f * y * y = -1 := by
  induction n with
  | zero =>
    intro c e f hc hD
    have hc0 : c = 0 := by omega
    subst hc0
    exfalso
    rcases hD with hD | hD <;> nlinarith [mul_self_nonneg e]
  | succ n ih =>
    intro c e f hc hD
    have hc0 : c ≠ 0 := by
      rintro rfl
      rcases hD with hD | hD <;> nlinarith [mul_self_nonneg e]
    by_cases hc1 : c.natAbs = 1
    · refine ⟨1, 0, ?_⟩
      rcases Int.natAbs_eq c with h | h <;> rw [hc1] at h <;> subst h <;> simp
    · obtain ⟨k, hk⟩ := rotation_shear c e hc0
      set e' := e + 2 * c * k with he'
      set f' := c * k * k + e * k + f with hf'
      have hD' : e' * e' - 4 * c * f' = e * e - 4 * c * f := by
        rw [he', hf']
        ring
      have hcn := Int.abs_eq_natAbs c
      have hfn := Int.abs_eq_natAbs f'
      have hc2 : 2 ≤ |c| := by omega
      have he2 : e' * e' ≤ |c| * |c| := by
        rw [← abs_mul_abs_self e']
        exact mul_self_le_mul_self (abs_nonneg _) hk
      have hfc : 4 * (|c| * |f'|) ≤ |c| * |c| + 4 := by
        rw [← abs_mul]
        have : c * f' ≤ |c * f'| ∧ 0 ≤ c * f' := by
          refine ⟨le_abs_self _, ?_⟩
          rcases hD with hD | hD <;> nlinarith [mul_self_nonneg e']
        rw [abs_of_nonneg this.2]
        rcases hD with hD | hD <;> nlinarith
      have hf : |f'| < |c| := by
        by_contra hge
        push Not at hge
        nlinarith
      obtain ⟨x, y, hxy⟩ := ih f' e' c (by omega) (by
        rw [← hD'] at hD
        rcases hD with hD | hD
        · exact Or.inl (by linear_combination hD)
        · exact Or.inr (by linear_combination hD))
      refine ⟨y + k * x, x, ?_⟩
      have hval : c * (y + k * x) * (y + k * x) + e * (y + k * x) * x + f * x * x =
          f' * x * x + e' * x * y + c * y * y := by
        rw [he', hf']
        ring
      rw [hval]
      exact hxy

/-- A matrix in `SL_2(ℤ)` with trace `-1`, `0` or `1` is conjugate in `GL_2(ℤ)` to the companion
matrix of its characteristic polynomial. -/
theorem rotation_companion (A : GL (Fin 2) ℤ) (hA : A.val.det = 1)
    (ht : A.val.trace = -1 ∨ A.val.trace = 0 ∨ A.val.trace = 1) :
    ∃ P : GL (Fin 2) ℤ, (P⁻¹ * A * P).val = !![0, -1; 1, A.val.trace] := by
  have hA' := hA
  rw [Matrix.det_fin_two] at hA'
  have htr := Matrix.trace_fin_two A.val
  obtain ⟨x, y, hxy⟩ := rotation_form (A.val 1 0).natAbs (A.val 1 0) (A.val 1 1 - A.val 0 0)
    (-A.val 0 1) le_rfl (by
      have hD : (A.val 1 1 - A.val 0 0) * (A.val 1 1 - A.val 0 0) -
          4 * A.val 1 0 * (-A.val 0 1) = A.val.trace * A.val.trace - 4 := by
        rw [htr]
        linear_combination (-4) * hA'
      rw [hD]
      rcases ht with h | h | h <;> rw [h] <;> norm_num)
  set N : Matrix (Fin 2) (Fin 2) ℤ :=
    !![x, A.val 0 0 * x + A.val 0 1 * y; y, A.val 1 0 * x + A.val 1 1 * y] with hN
  have hdet : N.det = A.val 1 0 * x * x + (A.val 1 1 - A.val 0 0) * x * y +
      -A.val 0 1 * y * y := by
    rw [hN, Matrix.det_fin_two_of]
    ring
  have hunit : IsUnit N.det := by
    rw [hdet, Int.isUnit_iff]
    exact hxy
  have hmul : A.val * N = N * !![0, -1; 1, A.val.trace] := by
    rw [htr, hN]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-x) * hA'
    · linear_combination (-y) * hA'
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) ℤ, P.val = N :=
    ⟨Matrix.GeneralLinearGroup.mk'' N hunit, rfl⟩
  refine ⟨P, ?_⟩
  rw [mul_assoc, Units.val_mul, Units.val_mul, hP, hmul, ← hP, Units.inv_mul_cancel_left]

/-- Two matrices in `SL_2(ℤ)` with the same trace `τ ∈ {-1, 0, 1}` are conjugate in `GL_2(ℤ)`. -/
theorem rotation_conjugate_proof (A B : GL (Fin 2) ℤ) (hA : A.val.det = 1) (hB : B.val.det = 1)
    (hτ : A.val.trace = B.val.trace)
    (hA' : A.val.trace = -1 ∨ A.val.trace = 0 ∨ A.val.trace = 1) :
    ∃ P : GL (Fin 2) ℤ, P * A * P⁻¹ = B := by
  obtain ⟨P, hP⟩ := rotation_companion A hA hA'
  obtain ⟨Q, hQ⟩ := rotation_companion B hB (hτ ▸ hA')
  have h : P⁻¹ * A * P = Q⁻¹ * B * Q := Units.ext (by rw [hP, hQ, hτ])
  refine ⟨Q * P⁻¹, ?_⟩
  calc Q * P⁻¹ * A * (Q * P⁻¹)⁻¹ = Q * (P⁻¹ * A * P) * Q⁻¹ := by group
    _ = B := by rw [h]; group

end FuchsianRigidity
