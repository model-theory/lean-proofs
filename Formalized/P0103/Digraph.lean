module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases

/-!
# A directed graph without short cycles in which small sets are dominated

We construct a countable directed graph without closed walks of length at most `4` such that for
every `n` there is a finite nonempty set `W` of vertices with the following property: for any `n`
vertices in `W` there is a vertex `w` in `W` with arrows to all of them.

* `P0103.NoShortCycles`: there are no closed walks of length at most `4`.
* `P0103.exists_digraph`: the graph.

A vertex is a tuple `(x, T₀, T₁, T₂, T₃)`, where `x` is a natural number and `T₀, …, T₃` are finite
sets of natural numbers that do not contain `x`. There is an arrow from `(x, T₀, …, T₃)` to
`(x', T₀', …, T₃')` if `x' ∈ T₀` and `Tᵢ' ⊆ Tᵢ₊₁` for `i < 3`. So if there is a walk of length
`s ≤ 4` from the first vertex to the second one, then `x'` belongs to the set with the number
`s - 1` of the first vertex, and `x' ≠ x`.
-/

@[expose] public section

namespace P0103

/-- The directed graph with the arrows `r` has **no closed walks** of length `1`, `2`, `3` or
`4`. -/
structure NoShortCycles {V : Type*} (r : V → V → Prop) : Prop where
  one (a : V) : ¬ r a a
  two (a b : V) : r a b → ¬ r b a
  three (a b c : V) : r a b → r b c → ¬ r c a
  four (a b c d : V) : r a b → r b c → r c d → ¬ r d a

/-- The vertices: a natural number `x` and four finite sets of natural numbers that do not contain
`x`. -/
def Vertex : Type := {v : ℕ × (Fin 4 → Finset ℕ) // ∀ i, v.1 ∉ v.2 i}

instance : Countable Vertex := Subtype.countable

/-- The arrows. -/
def Arrow (v w : Vertex) : Prop :=
  w.1.1 ∈ v.1.2 0 ∧ w.1.2 0 ⊆ v.1.2 1 ∧ w.1.2 1 ⊆ v.1.2 2 ∧ w.1.2 2 ⊆ v.1.2 3

theorem noShortCycles_arrow : NoShortCycles Arrow where
  one a h := a.2 0 h.1
  two a _ h h' := a.2 1 (h.2.1 h'.1)
  three a _ _ h h' h'' := a.2 2 (h.2.2.1 (h'.2.1 h''.1))
  four a _ _ _ h h' h'' h''' := a.2 3 (h.2.2.2 (h'.2.2.1 (h''.2.1 h'''.1)))

/-- **Small sets are dominated.** For every `n` there is a finite set `W` of vertices such that any
`n` vertices in `W` are dominated by a vertex in `W`. -/
theorem exists_finset_dominating (n : ℕ) : ∃ W : Finset Vertex,
    ∀ C ⊆ W, C.card ≤ n → ∃ w ∈ W, ∀ v ∈ C, Arrow w v := by
  classical
  -- the bounds for the sizes of the four sets, and the number of the possible values of `x`
  let M : ℕ := n + n ^ 2 + n ^ 3 + n ^ 4 + 1
  have hfin : {v : Vertex | v.1.1 < M ∧ ∀ i : Fin 4, v.1.2 i ⊆ Finset.range M ∧
      (v.1.2 i).card ≤ n ^ ((i : ℕ) + 1)}.Finite := by
    have h : ((Set.Iio M) ×ˢ (Set.univ.pi fun _ : Fin 4 =>
        {T : Finset ℕ | T ⊆ Finset.range M})).Finite :=
      (Set.finite_Iio M).prod (Set.Finite.pi fun _ =>
        ((Finset.range M).powerset.finite_toSet).subset fun T hT => Finset.mem_powerset.2 hT)
    exact (h.preimage Subtype.val_injective.injOn).subset fun v hv =>
      ⟨hv.1, fun i _ => (hv.2 i).1⟩
  refine ⟨hfin.toFinset, fun C hC hn => ?_⟩
  have hC' (v : Vertex) (hv : v ∈ C) := hfin.mem_toFinset.1 (hC hv)
  -- the sets of the dominating vertex
  let T : Fin 4 → Finset ℕ := ![C.image fun v => v.1.1, C.biUnion fun v => v.1.2 0,
    C.biUnion fun v => v.1.2 1, C.biUnion fun v => v.1.2 2]
  have hT (i : Fin 4) : T i ⊆ Finset.range M ∧ (T i).card ≤ n ^ ((i : ℕ) + 1) := by
    have key (i : Fin 4) : C.biUnion (fun v => v.1.2 i) ⊆ Finset.range M ∧
        (C.biUnion fun v => v.1.2 i).card ≤ n ^ ((i : ℕ) + 1 + 1) := by
      refine ⟨Finset.biUnion_subset.2 fun v hv => ((hC' v hv).2 i).1, ?_⟩
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun v hv =>
        ((hC' v hv).2 i).2).trans ?_)
      rw [smul_eq_mul, pow_succ' n (_ + 1)]
      exact Nat.mul_le_mul_right _ hn
    fin_cases i
    · refine ⟨?_, (Finset.card_image_le.trans hn).trans (pow_one n).ge⟩
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hC' v hv).1
    · exact key 0
    · exact key 1
    · exact key 2
  obtain ⟨x, hxM, hx⟩ : ∃ x ∈ Finset.range M, x ∉ Finset.univ.biUnion T := by
    refine Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_biUnion_le).trans_lt ?_)
    have h₀ := (hT 0).2
    have h₁ := (hT 1).2
    have h₂ := (hT 2).2
    have h₃ := (hT 3).2
    simp only [Fin.sum_univ_four, Finset.card_range, M]
    simp at h₀ h₁ h₂ h₃
    omega
  refine ⟨⟨(x, T), fun i hi => hx (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩)⟩,
    hfin.mem_toFinset.2 ⟨Finset.mem_range.1 hxM, hT⟩, fun v hv => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Finset.mem_image_of_mem (fun v : Vertex => v.1.1) hv
  · exact Finset.subset_biUnion_of_mem (fun v : Vertex => v.1.2 0) hv
  · exact Finset.subset_biUnion_of_mem (fun v : Vertex => v.1.2 1) hv
  · exact Finset.subset_biUnion_of_mem (fun v : Vertex => v.1.2 2) hv

/-- **The directed graph.** There is a countable directed graph without closed walks of length at
most `4` such that for every `n` there is a finite set `W` of vertices in which any `n` vertices are
dominated by a vertex in `W`. -/
theorem exists_digraph : ∃ (V : Type) (_ : Countable V) (r : V → V → Prop), NoShortCycles r ∧
    ∀ n : ℕ, ∃ W : Finset V, ∀ C ⊆ W, C.card ≤ n → ∃ w ∈ W, ∀ v ∈ C, r w v :=
  ⟨Vertex, inferInstance, Arrow, noShortCycles_arrow, exists_finset_dominating⟩

end P0103
