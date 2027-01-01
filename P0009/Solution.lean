module

public import Formalized.P0009

/-!
# NSOP₃ theories are NSOP₂

The theorems of `P0009.Challenge` with their proofs. The definitions of SOP₂ and of NSOP₂ theories
come from `Formalized.P0009.Defs`, those of the properties SOPₙ from
`Formalized.P0091.StrictOrder`, and the proofs from `Formalized.P0009`. The comparison of the two
files checks that the definitions there and those in `P0009.Challenge` are the same.
-/

@[expose] public section

universe u v

open FirstOrder

namespace P0009

theorem nsop3_implies_nsop2 {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : ¬ T.HasStrongOrderProperty 3) : T.IsNSOP2 :=
  answer ‹_› h

theorem nsop2_iff_nsop3 {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete) :
    T.IsNSOP2 ↔ ¬ T.HasStrongOrderProperty 3 :=
  isNSOP2_iff ‹_›

end P0009
