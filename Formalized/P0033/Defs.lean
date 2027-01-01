module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps

/-!
# P0033: conservative extensions

Let `M` be a structure for a language `L`, and let `N` be an elementary extension of `M`, which is
given by an elementary embedding `j : M → N`. The extension is *conservative* if for every subset
`D` of `N` that is definable in `N` with parameters, the set `D ∩ M` is definable in `M` with
parameters (`PA.IsConservative`). Here `M` is identified with its image.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

/-- The elementary extension `N` of `M` that is given by `j` is **conservative**: if `D` is a set of
elements of `N` that is definable with parameters from `N`, then the set of all elements of `M`
whose image belongs to `D` is definable with parameters from `M`. -/
def IsConservative {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    (j : M ↪ₑ[L] N) : Prop :=
  ∀ D : Set N, (Set.univ : Set N).Definable₁ L D → (Set.univ : Set M).Definable₁ L (j ⁻¹' D)

end PA
