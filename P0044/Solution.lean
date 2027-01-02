module

public import Formalized.P0044

/-!
# Resilience is preserved under reducts

The two theorems of `P0044.Challenge` follow from `Formalized.P0044`. The definitions
of indiscernibility, entries, NTP₂ and resilience come from
`PaperLib.ModelTheory.Classification.Basic`, `Formalized.Common.NSOP1.Entries`,
`Formalized.Common.Forking` and `Formalized.P0044`, respectively.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w u' v'

namespace P0044

variable {L : Language.{u, v}} {T : L.Theory}

theorem resilient_iff_ntp2 : IsResilient T ↔ T.IsNTP2 :=
  isResilient_iff_isNTP2

theorem resilient_reduct {L₀ : Language.{u', v'}} (f : L₀ →ᴸ L) (hT : IsResilient T) {M : Type w}
    [Nonempty M] [L₀.Structure M] [L.Structure M] [f.IsExpansionOn M] [M ⊨ T] :
    IsResilient (L₀.completeTheory M) :=
  question f hT

end P0044
