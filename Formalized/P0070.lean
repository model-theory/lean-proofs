module

public import Formalized.P0070.Defs
public import Formalized.P0070.Pure
import Formalized.P0070.Geometric
import Formalized.P0070.Residue
import Formalized.P0070.Ultrapower

/-!
# P0070: C-minimal fields have the exchange property

A C-minimal field is a field `K` with a nontrivial valuation, possibly with more structure, such
that in every elementarily equivalent structure each definable set in one variable, with parameters,
is a Boolean combination of balls and points. D. Haskell and D. Macpherson asked whether the
algebraic closure has the exchange property in every C-minimal field (*Cell decompositions of
C-minimal structures*, Ann. Pure Appl. Logic 66 (1994), 113–162, Problem 6.4).

The answer is yes (`P0070.answer`). This is a theorem of W. Johnson, *C-minimal fields have the
exchange property*, arXiv:2403.17478 (2024), Theorem 6.4. So every C-minimal field is a geometric
structure (`P0070.isGeometric`).

Haskell and Macpherson prove in Theorem C of their paper that every C-minimal field is algebraically
closed. This is neither assumed nor used here. Conversely, every algebraically closed field with a
nontrivial valuation is a C-minimal field (`P0070.isCMinimalField_valStructure`). This is a theorem
of D. Macpherson and C. Steinhorn.

## The notions in Lean

* `P0070.IsCMinimalField L V`: the structure of the language `L` on the field `K` expands the valued
  field `(K, V)`, where `V ≠ K` is a valuation ring, and it is C-minimal in the sense of
  `Formalized.Common.CMinimal`.
* `P0070.HasExchange L K`: if `c` is algebraic over `A ∪ {b}` but not over `A`, then `b` is
  algebraic over `A ∪ {c}`.
* `P0070.IsGeometric L K`: the algebraic closure has the exchange property in every structure that
  is elementarily equivalent to `K`, and in every definable family of subsets of `K` the finite sets
  have a bounded number of elements.

## The proof

The proof here is not the one of the paper. It uses only the shape of the definable subsets of `K`
and, at one place, a saturated extension. The valuation `v` is written multiplicatively.

1. *Saturation* (`Formalized.P0070.Ultrapower`). We replace `K` by an ultrapower. So decreasing
   sequences of nonempty definable sets have a common point. This is used in 4.
2. *The value group and the residue field* (`Formalized.P0070.Residue`). The value group is dense
   and the residue field is infinite.
3. *Generic points of a closed ball* (`Formalized.P0070.Valued`, `Formalized.P0070.Definable`,
   `Formalized.P0070.Generic`). Every definable set contains almost all or almost none of the open
   balls of radius `γ` in a closed ball of radius `γ`. If for the generic points `x` of a closed
   ball there is a value `δ` with the definable property `P x δ`, then there is one value `δ` for
   all generic points.
4. *A ball where `h` is not constant* (`Formalized.P0070.Tree`). Let `h : K → K` be a definable
   function with infinite image. There is a closed ball such that `h` is not constant on almost all
   of its open balls of the same radius.
5. *Distances* (`Formalized.P0070.Isometry`). Suppose that `h` is locally constant at the generic
   points of this ball. Then on some open ball the distance of `h x` and `h y` is a strictly
   increasing function `g` of the distance of `x` and `y`, for distances larger than some `ρ ≠ 0`,
   and `g` has the infimum `0` at `ρ`.
6. *Leading terms* (`Formalized.P0070.Leading`). There are no such functions `h`. So a definable
   function that is locally constant outside a finite set has finite image.
7. *The exchange property* (`Formalized.P0070.Exchange`). If the exchange property fails, then there
   is a definable family of finite sets that is locally constant outside a finite set and has
   infinitely many members. The products of `t - y` over the elements `y` of these sets are
   functions as in 6, a contradiction.
8. *Other models* (`Formalized.P0070.Geometric`). The exchange property follows from certain
   sentences, so it passes to all elementarily equivalent structures.
-/

public section

open FirstOrder FirstOrder.Language

universe u v w

namespace P0070

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {V : ValuationSubring K}

/-- **P0070.** The algebraic closure satisfies the exchange property in every C-minimal field. -/
theorem answer (hV : IsCMinimalField L V) : HasExchange L K := by
  intro A b c hc hc'
  obtain ⟨N, _, _, _, _, hsat, ⟨j⟩⟩ := hV.exists_isSat
  have : Ample N := CMin.ample L N
  change c ∈ L.acl K _ at hc
  change c ∉ L.acl K _ at hc'
  change b ∈ L.acl K _
  rw [← j.mem_acl_image_iff] at hc hc' ⊢
  rw [Set.image_insert_eq] at hc ⊢
  exact mem_acl_of_notMem_acl hsat hc hc'

/-- Every C-minimal field is a geometric structure. -/
theorem isGeometric (hV : IsCMinimalField L V) : IsGeometric L K where
  hasExchange M _ hKM := by
    obtain ⟨N, _, _, _, _, hsat, ⟨j⟩⟩ := hV.exists_isSat
    have : Ample N := CMin.ample L N
    refine hasExchange_of_forall_exists fun n k φ => ?_
    obtain ⟨l, m, h⟩ := exists_realize_exchangeSentence hsat k φ
    exact ⟨l, m, (elementarilyEquivalent_iff.1 (hKM.symm.trans j.elementarilyEquivalent) _).2 h⟩
  exists_encard_le n φ := by
    obtain ⟨N, _, _, _, _, hsat, ⟨j⟩⟩ := hV.exists_isSat
    have : Ample N := CMin.ample L N
    have hφ : L.DefinableOver (Set.univ : Set N) fun z : Fin n ⊕ Fin 1 → N => φ.Realize z :=
      (definableOver_iff_definable.2 (Set.empty_definable_iff.2 ⟨φ, rfl⟩)).mono (Set.empty_subset _)
    obtain ⟨k, hk⟩ := exists_encard_le hsat
      (E := fun b => {x | φ.Realize (Sum.elim b fun _ => x)})
      (.ofPred (hφ.comp (g := fun p : (Fin n → N) × N => Sum.elim p.1 fun _ => p.2) (by fun_prop)))
    refine ⟨k, fun b => ?_⟩
    have h (m : ℕ) : {x | φ.Realize (Sum.elim b fun _ => x)}.encard ≤ m ↔
        {x : N | φ.Realize (Sum.elim (j ∘ b) fun _ => x)}.encard ≤ m := by
      rw [← realize_fiberCardLeFormula_iff_encard_le, ← realize_fiberCardLeFormula_iff_encard_le,
        j.map_formula]
    refine (hk (j ∘ b)).imp (fun hinf hfin => hinf ?_) (h k).2
    obtain ⟨m, hm⟩ := hfin.exists_encard_eq_coe
    exact Set.finite_of_encard_le_coe ((h m).1 hm.le)

end P0070
