module

public import Formalized.P0080

/-!
# The topological dimension is a dimension function in d-minimal expansions of ordered groups

The theorems of `P0080.Challenge` with their proofs. The definitions come from
`Formalized.P0080.Defs`, and the proofs from `Formalized.P0080`. The comparison of the two files
checks that the definitions there and those in `P0080.Challenge` are the same.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0080

theorem dimTop_isDimensionFunction (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M) :
    IsDimensionFunction L M (dimTop (M := M)) :=
  isDimensionFunction_dimTop L M hadd h

theorem isDimensionFunction_iff_eq_dimTop (L : Language.{u, v}) [L.IsOrdered] (M : Type w)
    [LinearOrder M] [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M)
    (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) :
    IsDimensionFunction L M dim ↔
      ∀ {n : ℕ} {X : Set (Fin n → M)}, (univ : Set M).Definable L X → dim X = dimTop X :=
  isDimensionFunction_iff L M hadd h dim

end P0080
