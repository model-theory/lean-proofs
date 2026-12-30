module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# P0095: interpolation by fractional linear transformations

The main result is `P0095.exists_interpolation`. Let `T₀` and `T₁` be disjoint finite subsets of a
field of characteristic zero. There are fractional linear transformations `x ↦ κ / (x + γ)` that
depend on a parameter `u`, such that their values at the points of `T₀` are polynomials in `u`, and
their values at the points `y` of `T₁` are the sum of a polynomial in `u` and the simple fraction
`1 / (u - a y)`.

The paper has a similar lemma. There, the numerators of the simple fractions are certain nonzero
elements of the field. Here the transformations have one more factor, which is a polynomial in `u`,
and so all numerators are equal to `1`.
-/

@[expose] public section

open Finset Polynomial

namespace P0095

/-- For distinct nodes `b y` and arbitrary values `c y` there is a nonconstant polynomial that takes
the value `c y` at `b y`. -/
theorem exists_eval_eq_of_injOn {K : Type*} [Field K] [DecidableEq K] {T : Finset K} {b : K → K}
    (hb : Set.InjOn b T) (c : K → K) :
    ∃ Q : K[X], 0 < Q.degree ∧ ∀ y ∈ T, Q.eval (b y) = c y := by
  refine ⟨Lagrange.interpolate T b c + X * Lagrange.nodal T b, ?_, fun y hy => ?_⟩
  · have h₁ : (X * Lagrange.nodal T b).degree = ((#T + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, Lagrange.degree_nodal, add_comm]
      rfl
    rw [degree_add_eq_right_of_degree_lt, h₁]
    · exact_mod_cast Nat.succ_pos #T
    · rw [h₁]
      refine (Lagrange.degree_interpolate_lt c hb).trans ?_
      exact_mod_cast Nat.lt_succ_self #T
  · rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node hy, mul_zero, add_zero,
      Lagrange.eval_interpolate_at_node c hb hy]

/-- A polynomial that vanishes at the distinct nodes `b y` is a multiple of the product of the
linear factors `X - b y`. -/
theorem nodal_dvd_of_eval_eq_zero {K : Type*} [Field K] {T : Finset K} {b : K → K}
    (hb : Set.InjOn b T) {Q : K[X]} (hQ : ∀ y ∈ T, Q.eval (b y) = 0) : Lagrange.nodal T b ∣ Q := by
  rw [Lagrange.nodal_eq]
  refine Finset.prod_dvd_of_coprime (fun y hy y' hy' hne => ?_) fun y hy =>
    dvd_iff_isRoot.2 (hQ y hy)
  exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun h => hne (hb hy hy' h)).isUnit

/-- **Interpolation.** Let `T₀` and `T₁` be disjoint finite subsets of a field `K` of characteristic
zero. For all `u` in `K` outside a finite set `Ξ` there is a fractional linear transformation
`x ↦ κ / (x + γ)` without pole in `T₀ ∪ T₁` whose value at a point `z` of `T₀` is `P z` evaluated at
`u`, and whose value at a point `y` of `T₁` is the sum of `P y` evaluated at `u` and of
`1 / (u - a y)`. Here the polynomials `P z` and the natural numbers `a y` do not depend on `u`. -/
theorem exists_interpolation {K : Type*} [Field K] [CharZero K] {T₀ T₁ : Finset K}
    (hT : Disjoint T₀ T₁) :
    ∃ (a : K → ℕ) (P : K → K[X]) (Ξ : Finset K), (∀ y ∈ T₁, (a y : K) ∈ Ξ) ∧
      ∀ u ∉ Ξ, ∃ κ γ : K, κ ≠ 0 ∧
        (∀ z ∈ T₀, z + γ ≠ 0 ∧ κ / (z + γ) = (P z).eval u) ∧
        ∀ y ∈ T₁, y + γ ≠ 0 ∧ κ / (y + γ) = (P y).eval u + (u - a y)⁻¹ := by
  classical
  let T : Finset K := T₀ ∪ T₁
  have hT₁ : ∀ y ∈ T₁, y ∈ T := fun y hy => mem_union_right _ hy
  -- the nodes
  obtain ⟨a, ha⟩ := Set.countable_iff_exists_injOn.1 T₁.countable_toSet
  let b : K → K := fun y => a y
  have hb : Set.InjOn b T₁ := fun y hy y' hy' h => ha hy hy' (Nat.cast_injective h)
  let G : K[X] := Lagrange.nodal T₁ b
  let G' : K → K[X] := fun y => Lagrange.nodal (T₁.erase y) b
  have hG : ∀ y ∈ T₁, G = (X - C (b y)) * G' y := fun y hy => Lagrange.nodal_eq_mul_nodal_erase hy
  -- the polynomials `γ` and `β`
  obtain ⟨γ, hγ₀, hγ⟩ := exists_eval_eq_of_injOn hb fun y => -y
  obtain ⟨β, hβ₀, hβ⟩ := exists_eval_eq_of_injOn hb fun y =>
    (G' y).eval (b y) / ∏ z ∈ T.erase y, (z - y)
  have hγz : ∀ z : K, C z + γ ≠ 0 := fun z h => by
    have h₁ : γ = C (-z) := by
      rw [C_neg]
      exact eq_neg_of_add_eq_zero_right h
    rw [h₁] at hγ₀
    exact absurd hγ₀ (not_lt.2 degree_C_le)
  have hβ₀' : β ≠ 0 := fun h => by simp [h] at hβ₀
  -- the numerators
  let N : K → K[X] := fun z => β * ∏ z' ∈ T.erase z, (C z' + γ)
  let R : K → K[X] := fun z => if z ∈ T₁ then G' z else 0
  have hdvd : ∀ z ∈ T, G ∣ N z - R z := by
    intro z hz
    refine nodal_dvd_of_eval_eq_zero hb fun y hy => ?_
    rcases eq_or_ne z y with rfl | hne
    · have h₁ : ∏ z' ∈ T.erase z, (z' - z) ≠ 0 :=
        prod_ne_zero_iff.2 fun z' hz' => sub_ne_zero.2 (ne_of_mem_erase hz')
      simp only [N, R, hy, ite_true, eval_sub, eval_mul, eval_prod, eval_add, eval_C, hγ z hy,
        hβ z hy, ← sub_eq_add_neg]
      rw [div_mul_cancel₀ _ h₁, sub_self]
    · have h₁ : (N z).eval (b y) = 0 := by
        have h₂ : ∏ z' ∈ T.erase z, (z' + γ.eval (b y)) = 0 :=
          prod_eq_zero (mem_erase.2 ⟨hne.symm, hT₁ y hy⟩) (by rw [hγ y hy, add_neg_cancel])
        simp only [N, eval_mul, eval_prod, eval_add, eval_C, h₂, mul_zero]
      have h₂ : (R z).eval (b y) = 0 := by
        by_cases hz₁ : z ∈ T₁
        · simp only [R, hz₁, ite_true, G']
          exact Lagrange.eval_nodal_at_node (mem_erase.2 ⟨hne.symm, hy⟩)
        · simp [R, hz₁]
      rw [eval_sub, h₁, h₂, sub_zero]
  choose! P hP using hdvd
  -- the exceptional set
  let E : K[X] := β * G * ∏ z ∈ T, (C z + γ)
  have hE : E ≠ 0 := mul_ne_zero (mul_ne_zero hβ₀' Lagrange.nodal_ne_zero)
    (prod_ne_zero_iff.2 fun z _ => hγz z)
  refine ⟨a, P, E.roots.toFinset, fun y hy => ?_, fun u hu => ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hE, IsRoot.def]
    simp only [E, eval_mul]
    rw [show G.eval (a y : K) = 0 from Lagrange.eval_nodal_at_node (v := b) hy]
    simp
  rw [Multiset.mem_toFinset, mem_roots hE, IsRoot.def] at hu
  simp only [E, eval_mul, eval_prod, eval_add, eval_C, mul_ne_zero_iff, prod_ne_zero_iff,
    ← ne_eq] at hu
  obtain ⟨⟨hu₁, hu₂⟩, hu₃⟩ := hu
  have key : ∀ z ∈ T, β.eval u * (∏ z' ∈ T, (z' + γ.eval u)) / G.eval u / (z + γ.eval u) =
      (P z).eval u + (R z).eval u / G.eval u := by
    intro z hz
    have h₁ := congrArg (eval u) (hP z hz)
    simp only [N, eval_sub, eval_mul, eval_prod, eval_add, eval_C] at h₁
    have h₂ := hu₃ z hz
    rw [← mul_prod_erase T (fun z' => z' + γ.eval u) hz]
    field_simp
    linear_combination h₁
  refine ⟨β.eval u * (∏ z' ∈ T, (z' + γ.eval u)) / G.eval u, γ.eval u,
    div_ne_zero (mul_ne_zero hu₁ (prod_ne_zero_iff.2 hu₃)) hu₂, fun z hz => ?_, fun y hy => ?_⟩
  · have hz₁ : z ∉ T₁ := Finset.disjoint_left.1 hT hz
    refine ⟨hu₃ z (mem_union_left _ hz), ?_⟩
    rw [key z (mem_union_left _ hz)]
    simp [R, hz₁]
  · refine ⟨hu₃ y (hT₁ y hy), ?_⟩
    rw [key y (hT₁ y hy)]
    have h₁ : G.eval u = (u - a y) * (G' y).eval u := by
      rw [hG y hy, eval_mul]
      simp [b]
    rw [h₁] at hu₂
    simp only [R, hy, ite_true, h₁]
    have h₂ := left_ne_zero_of_mul hu₂
    have h₃ := right_ne_zero_of_mul hu₂
    field_simp

end P0095
