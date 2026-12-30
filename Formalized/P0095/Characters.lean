module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Ring

/-!
# P0095: characters and partial fractions

Let `B` and `U` be disjoint finite subsets of a field `K` such that `U` has at least as many
elements as `B`. Then every function on `B` has the form `b ↦ ∑ u ∈ U, s u / (u - b)`
(`P0095.exists_sum_div_eq`). Hence characters `ω b` of the additive group of `K`, for `b` in `B`,
are trivial if the product of the numbers `ω b (l / (u - b))` over `b` is one for all `u` in `U` and
all `l` in `K` (`P0095.eq_one_of_prod_eq_one`).
-/

@[expose] public section

open Finset Polynomial

namespace P0095

/-- **Partial fractions.** Let `B` and `U` be disjoint finite subsets of a field such that `U` has
at least as many elements as `B`. Then for arbitrary values `y b` there are coefficients `s u` such
that the sum of the fractions `s u / (u - b)` over `u` in `U` is `y b` for all `b` in `B`. -/
theorem exists_sum_div_eq {K : Type*} [Field K] {B U : Finset K} (hBU : Disjoint B U)
    (hU : #B ≤ #U) (y : K → K) : ∃ s : K → K, ∀ b ∈ B, ∑ u ∈ U, s u / (u - b) = y b := by
  classical
  -- `q` has degree less than `#B` and the value `y b * N b` at `b`, where `N = ∏ u ∈ U, (X - u)`
  let N : K[X] := Lagrange.nodal U id
  let q : K[X] := Lagrange.interpolate B id fun b => y b * N.eval b
  have hq : q = Lagrange.interpolate U id fun u => q.eval (id u) :=
    Lagrange.eq_interpolate Function.injective_id.injOn
      ((Lagrange.degree_interpolate_lt _ Function.injective_id.injOn).trans_le
        (by exact_mod_cast hU))
  refine ⟨fun u => -(Lagrange.nodalWeight U id u * q.eval u), fun b hb => ?_⟩
  have hbU : ∀ u ∈ U, b ≠ id u := fun u hu h =>
    Finset.disjoint_left.1 hBU hb (by rw [show b = u from h]; exact hu)
  have h₁ : q.eval b =
      N.eval b * ∑ u ∈ U, Lagrange.nodalWeight U id u * (b - u)⁻¹ * q.eval u := by
    conv_lhs => rw [hq]
    exact Lagrange.eval_interpolate_not_at_node _ hbU
  have h₂ : q.eval b = y b * N.eval b :=
    Lagrange.eval_interpolate_at_node (v := id) (fun b => y b * N.eval b)
      Function.injective_id.injOn hb
  have h₃ : N.eval b ≠ 0 := Lagrange.eval_nodal_not_at_node hbU
  have h₄ : ∑ u ∈ U, Lagrange.nodalWeight U id u * (b - u)⁻¹ * q.eval u = y b :=
    mul_left_cancel₀ h₃ (by rw [← h₁, h₂]; ring)
  rw [← h₄]
  refine Finset.sum_congr rfl fun u _ => ?_
  change -(Lagrange.nodalWeight U id u * q.eval u) / (u - b) = _
  rw [show u - b = -(b - u) by ring, neg_div_neg_eq]
  ring

/-- A function that maps sums to products also maps finite sums to products. -/
theorem map_sum_eq_prod {K : Type*} [AddCommMonoid K] {ω : K → ℂ} (h₀ : ω 0 = 1)
    (hadd : ∀ s t, ω (s + t) = ω s * ω t) {ι : Type*} (s : Finset ι) (f : ι → K) :
    ω (∑ i ∈ s, f i) = ∏ i ∈ s, ω (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h₀
  | insert i s hi ih => rw [sum_insert hi, hadd, ih, prod_insert hi]

/-- Let `ω b`, for `b` in `B`, be characters of the additive group of `K`, and let `U` be a finite
set that is disjoint from `B` and has at least as many elements as `B`. If for all `u` in `U` and
all `l` in `K` the product of the numbers `ω b (l / (u - b))` over `b` is one, then all `ω b` are
trivial. -/
theorem eq_one_of_prod_eq_one {K : Type*} [Field K] (B U : Finset K) (hBU : Disjoint B U)
    (hU : #B ≤ #U) (ω : K → K → ℂ) (h₀ : ∀ b ∈ B, ω b 0 = 1)
    (hadd : ∀ b ∈ B, ∀ s t, ω b (s + t) = ω b s * ω b t)
    (h : ∀ u ∈ U, ∀ l : K, ∏ b ∈ B, ω b (l / (u - b)) = 1) : ∀ b ∈ B, ∀ t, ω b t = 1 := by
  classical
  intro b₀ hb₀ t
  obtain ⟨s, hs⟩ := exists_sum_div_eq hBU hU (Pi.single b₀ t : K → K)
  have h₁ : ∀ b ∈ B, ω b ((Pi.single b₀ t : K → K) b) = ∏ u ∈ U, ω b (s u / (u - b)) :=
    fun b hb => by rw [← hs b hb, map_sum_eq_prod (h₀ b hb) (hadd b hb)]
  have h₂ : ∏ b ∈ B, ω b ((Pi.single b₀ t : K → K) b) = ω b₀ ((Pi.single b₀ t : K → K) b₀) :=
    prod_eq_single_of_mem b₀ hb₀ fun b hb hne => by rw [Pi.single_eq_of_ne hne, h₀ b hb]
  calc ω b₀ t = ω b₀ ((Pi.single b₀ t : K → K) b₀) := by rw [Pi.single_eq_same]
    _ = ∏ b ∈ B, ω b ((Pi.single b₀ t : K → K) b) := h₂.symm
    _ = ∏ b ∈ B, ∏ u ∈ U, ω b (s u / (u - b)) := prod_congr rfl h₁
    _ = ∏ u ∈ U, ∏ b ∈ B, ω b (s u / (u - b)) := prod_comm
    _ = 1 := prod_eq_one fun u hu => h u hu (s u)

end P0095
