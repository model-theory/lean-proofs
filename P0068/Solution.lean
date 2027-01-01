module

public import Formalized.P0068
public import Formalized.P0068.Sanity

/-!
# Normal generators of perfect groups definable in o-minimal structures

The theorems of `P0068.Challenge` with their proofs. The definition of o-minimal structures comes
from PaperLib, and the definitions of definable groups and definable subgroups and the proofs from
`Formalized.P0068`. The comparison of the two files checks that the definitions there and those in
`P0068.Challenge` are the same. The file `Formalized.P0068.Sanity` is not needed for the theorems.
It shows that they need some hypothesis on the group.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0068

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [Nonempty M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]

theorem exists_normal_generator_of_isPerfect {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G) (hperfect : Group.IsPerfect G) :
    ∃ x : G, ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N → x ∈ N → N = ⊤ :=
  answer G hG hperfect

theorem exists_normal_generator_of_no_commutative_quotient {n : ℕ} (G : Set (Fin n → M)) [Group G]
    (hG : DefinableGroup L G)
    (hcomm : ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N →
      (∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) → N = ⊤) :
    ∃ x : G, ∀ N : Subgroup G, N.Normal → DefinableSubgroup L N → x ∈ N → N = ⊤ :=
  exists_normal_generator G hG hcomm

end P0068
