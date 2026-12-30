module

public import Formalized.P0095.Interpolation

/-!
# P0095: interpolation with arbitrary nodes

This is a version of `P0095.exists_interpolation` for all fields. There, the numbers `a y` in the
simple fractions `1 / (u - a y)` are natural numbers, and so the field has to have characteristic
zero. Here they are arbitrary distinct elements of the field (`P0095.exists_interpolation_nodes`).
-/

@[expose] public section

open Finset Polynomial

namespace P0095

/-- **Interpolation with arbitrary nodes.** Let `T₀` and `T₁` be disjoint finite subsets of a field
`K`, and let the elements `b y` of `K`, for `y` in `T₁`, be distinct. For all `u` in `K` outside a
finite set `Ξ` there are `κ` and `γ` with the following property. The expression `κ / (x + γ)` has
no pole in `T₀ ∪ T₁`, its value at a point `z` of `T₀` is `P z` evaluated at `u`, and its value at a
point `y` of `T₁` is the sum of `P y` evaluated at `u` and of `1 / (u - b y)`. Here the polynomials
`P z` do not depend on `u`. It is not excluded that `κ` is zero. Then the expression is constant. -/
theorem exists_interpolation_nodes {K : Type*} [Field K] {T₀ T₁ : Finset K} (hT : Disjoint T₀ T₁)
    {b : K → K} (hb : Set.InjOn b T₁) :
    ∃ (P : K → K[X]) (Ξ : Finset K), (∀ y ∈ T₁, b y ∈ Ξ) ∧ ∀ u ∉ Ξ, ∃ κ γ : K,
      (∀ z ∈ T₀, z + γ ≠ 0 ∧ κ / (z + γ) = (P z).eval u) ∧
      ∀ y ∈ T₁, y + γ ≠ 0 ∧ κ / (y + γ) = (P y).eval u + (u - b y)⁻¹ := by
  classical
  let T : Finset K := T₀ ∪ T₁
  have hT₁ : ∀ y ∈ T₁, y ∈ T := fun y hy => mem_union_right _ hy
  let G : K[X] := Lagrange.nodal T₁ b
  let G' : K → K[X] := fun y => Lagrange.nodal (T₁.erase y) b
  have hG : ∀ y ∈ T₁, G = (X - C (b y)) * G' y := fun y hy => Lagrange.nodal_eq_mul_nodal_erase hy
  -- the polynomials `γ` and `β`
  obtain ⟨γ, hγ₀, hγ⟩ := exists_eval_eq_of_injOn hb fun y => -y
  obtain ⟨β, -, hβ⟩ := exists_eval_eq_of_injOn hb fun y =>
    (G' y).eval (b y) / ∏ z ∈ T.erase y, (z - y)
  have hγz : ∀ z : K, C z + γ ≠ 0 := fun z h => by
    have h₁ : γ = C (-z) := by
      rw [C_neg]
      exact eq_neg_of_add_eq_zero_right h
    rw [h₁] at hγ₀
    exact absurd hγ₀ (not_lt.2 degree_C_le)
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
  let E : K[X] := G * ∏ z ∈ T, (C z + γ)
  have hE : E ≠ 0 := mul_ne_zero Lagrange.nodal_ne_zero (prod_ne_zero_iff.2 fun z _ => hγz z)
  refine ⟨P, E.roots.toFinset, fun y hy => ?_, fun u hu => ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hE, IsRoot.def]
    simp only [E, eval_mul]
    rw [show G.eval (b y) = 0 from Lagrange.eval_nodal_at_node hy, zero_mul]
  rw [Multiset.mem_toFinset, mem_roots hE, IsRoot.def] at hu
  simp only [E, eval_mul, eval_prod, eval_add, eval_C, mul_ne_zero_iff, prod_ne_zero_iff,
    ← ne_eq] at hu
  obtain ⟨hu₂, hu₃⟩ := hu
  have key : ∀ z ∈ T, β.eval u * (∏ z' ∈ T, (z' + γ.eval u)) / G.eval u / (z + γ.eval u) =
      (P z).eval u + (R z).eval u / G.eval u := by
    intro z hz
    have h₁ := congrArg (eval u) (hP z hz)
    simp only [N, eval_sub, eval_mul, eval_prod, eval_add, eval_C] at h₁
    have h₂ := hu₃ z hz
    rw [← mul_prod_erase T (fun z' => z' + γ.eval u) hz]
    field_simp
    linear_combination h₁
  refine ⟨β.eval u * (∏ z' ∈ T, (z' + γ.eval u)) / G.eval u, γ.eval u, fun z hz => ?_,
    fun y hy => ?_⟩
  · have hz₁ : z ∉ T₁ := Finset.disjoint_left.1 hT hz
    refine ⟨hu₃ z (mem_union_left _ hz), ?_⟩
    rw [key z (mem_union_left _ hz)]
    simp [R, hz₁]
  · refine ⟨hu₃ y (hT₁ y hy), ?_⟩
    rw [key y (hT₁ y hy)]
    have h₁ : G.eval u = (u - b y) * (G' y).eval u := by
      rw [hG y hy, eval_mul, eval_sub, eval_X, eval_C]
    rw [h₁] at hu₂
    simp only [R, hy, ite_true, h₁]
    have h₂ := left_ne_zero_of_mul hu₂
    have h₃ := right_ne_zero_of_mul hu₂
    field_simp

end P0095
