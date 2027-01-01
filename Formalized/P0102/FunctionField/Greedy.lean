module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.FieldTheory.Tower
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Vectors of small weight that are independent over a larger field

Let `E` be an extension of degree `d` of a field `F` and let `V` be a vector space over `E`.
Let `c₁, …, c_{rd}` be vectors of `V` that are linearly independent over `F`, with real weights
`a₁, …, a_{rd}`. Then `r` of these vectors are linearly independent over `E` and have weights
whose sum is at most `(∑ aᵢ) / d` (`P0102.exists_linearIndependent_comp_sum_le`).

For the proof let the weights increase. A subspace of dimension `j` over `E` has the dimension
`j d` over `F`, so it does not contain all of the vectors `c₁, …, c_{jd+1}`. So one can choose
the vectors one after the other such that the `(j + 1)`-th has an index of at most `j d + 1`, and
its weight is at most the average of the weights `a_{jd+1}, …, a_{jd+d}`.
-/

@[expose] public section

open Module

namespace P0102

variable {F E V : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V] {r : ℕ}

/-- Among `j d + 1` vectors that are linearly independent over `F` one is not contained in a
given subspace of dimension `j` over `E`. -/
theorem exists_notMem_span {n j : ℕ} (c : Fin n → V) (hc : LinearIndependent F c)
    (u : Fin j → V) (hn : finrank F E * j < n) :
    ∃ q : Fin n, (q : ℕ) ≤ finrank F E * j ∧ c q ∉ Submodule.span E (Set.range u) := by
  by_contra h
  push Not at h
  have : FiniteDimensional E (Submodule.span E (Set.range u)) :=
    FiniteDimensional.span_of_finite E (Set.finite_range u)
  have : Module.Finite F (Submodule.span E (Set.range u)) := Module.Finite.trans E _
  have h1 : finrank E (Submodule.span E (Set.range u)) ≤ j :=
    (finrank_range_le_card u).trans_eq (Fintype.card_fin j)
  have h2 := finrank_mul_finrank F E (Submodule.span E (Set.range u))
  let c' : Fin (finrank F E * j + 1) → Submodule.span E (Set.range u) := fun q =>
    ⟨c ⟨q, lt_of_lt_of_le q.2 hn⟩, h _ (Nat.lt_succ_iff.1 q.2)⟩
  have hc' : LinearIndependent F c' := by
    refine LinearIndependent.of_comp ((Submodule.span E (Set.range u)).subtype.restrictScalars F) ?_
    exact hc.comp (fun q : Fin (finrank F E * j + 1) => (⟨q, lt_of_lt_of_le q.2 hn⟩ : Fin n))
      fun q q' hq => Fin.ext (Fin.mk.inj hq)
  have h3 := hc'.fintype_card_le_finrank
  rw [Fintype.card_fin, ← h2] at h3
  have h4 := Nat.mul_le_mul_left (finrank F E) h1
  omega

/-- One can choose `j ≤ r` vectors that are linearly independent over `E` such that the `i`-th has
an index of at most `d i`. -/
theorem exists_linearIndependent_comp_le (c : Fin (r * finrank F E) → V)
    (hc : LinearIndependent F c) (j : ℕ) (hj : j ≤ r) :
    ∃ g : Fin j → Fin (r * finrank F E), LinearIndependent E (c ∘ g) ∧
      ∀ i, (g i : ℕ) ≤ finrank F E * i := by
  induction j with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
  | succ j ih =>
    obtain ⟨g, hg, hgi⟩ := ih (Nat.le_of_succ_le hj)
    have hn : finrank F E * j < r * finrank F E := by
      rw [mul_comm r]
      exact Nat.mul_lt_mul_of_pos_left hj finrank_pos
    obtain ⟨q, hq, hqS⟩ := exists_notMem_span c hc (c ∘ g) hn
    refine ⟨Fin.snoc g q, ?_, fun i => ?_⟩
    · rw [Fin.comp_snoc]
      exact linearIndependent_finSnoc.2 ⟨hg, hqS⟩
    · induction i using Fin.lastCases with
      | last => simpa using hq
      | cast i => simpa using hgi i

/-- Among `r d` vectors that are linearly independent over `F`, with real weights, there are `r`
vectors that are linearly independent over `E` and whose weights have a sum of at most the sum of
all weights divided by `d`. -/
theorem exists_linearIndependent_comp_sum_le (c : Fin (r * finrank F E) → V)
    (hc : LinearIndependent F c) (a : Fin (r * finrank F E) → ℝ) :
    ∃ g : Fin r → Fin (r * finrank F E), LinearIndependent E (c ∘ g) ∧
      finrank F E * ∑ j, a (g j) ≤ ∑ q, a q := by
  have hmono : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  obtain ⟨g, hg, hgi⟩ := exists_linearIndependent_comp_le (E := E) (c ∘ Tuple.sort a)
    (hc.comp _ (Tuple.sort a).injective) r le_rfl
  refine ⟨Tuple.sort a ∘ g, hg, ?_⟩
  have h1 (j : Fin r) : (finrank F E : ℝ) * a (Tuple.sort a (g j)) ≤
      ∑ l : Fin (finrank F E), a (Tuple.sort a (finProdFinEquiv (j, l))) := by
    have h2 (l : Fin (finrank F E)) :
        a (Tuple.sort a (g j)) ≤ a (Tuple.sort a (finProdFinEquiv (j, l))) := by
      refine hmono (Fin.le_def.2 ((hgi j).trans ?_))
      simp
    calc (finrank F E : ℝ) * a (Tuple.sort a (g j))
        = ∑ _l : Fin (finrank F E), a (Tuple.sort a (g j)) := by simp
      _ ≤ _ := Finset.sum_le_sum fun l _ => h2 l
  calc (finrank F E : ℝ) * ∑ j, a ((Tuple.sort a ∘ g) j)
      = ∑ j, (finrank F E : ℝ) * a (Tuple.sort a (g j)) := by rw [Finset.mul_sum]; rfl
    _ ≤ ∑ j, ∑ l : Fin (finrank F E), a (Tuple.sort a (finProdFinEquiv (j, l))) :=
      Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ q, a q := by
      rw [← Fintype.sum_prod_type', Equiv.sum_comp finProdFinEquiv fun q => a (Tuple.sort a q),
        Equiv.sum_comp (Tuple.sort a) a]

end P0102
