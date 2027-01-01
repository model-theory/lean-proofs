module

public import Formalized.P0070

/-!
# C-minimal fields have the exchange property

The theorems of `P0070.Challenge` with their proofs. The definitions come from
`Formalized.Common.CMinimal` and `Formalized.P0070.Defs`, and the proofs from `Formalized.P0070`.
The comparison of the two files checks that the definitions there and those in `P0070.Challenge` are
the same.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace P0070

variable {K : Type w} [Field K] {V : ValuationSubring K}

theorem exchange_property {L : Language.{u, v}} [L.Structure K] (hV : IsCMinimalField L V) :
    HasExchange L K :=
  answer hV

theorem geometric {L : Language.{u, v}} [L.Structure K] (hV : IsCMinimalField L V) :
    IsGeometric L K :=
  isGeometric hV

theorem valued_field [IsAlgClosed K] (hV : V ≠ ⊤) :
    ∃ (L : Language.{0, 0}) (_ : L.Structure K), IsCMinimalField L V :=
  ⟨TauCeti.valLang, V.valStructure, isCMinimalField_valStructure hV⟩

end P0070
