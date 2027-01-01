module

public import Formalized.Common.Forking
public import Formalized.P0048

/-!
# Pseudo real closed fields of characteristic zero: NTP₂ if and only if bounded

The theorem of `P0048.Challenge` with its proof. The theory of a field is defined here as in
`P0048.Challenge`. The other definitions of `P0048.Challenge` are those of the library: the
definition of NTP₂ is in `Formalized.Common.Forking`, and the definitions of pseudo real closed
fields and of bounded fields are in `Formalized.P0048.Defs`. The comparison of the two files checks
that they are the same. The theorem is proved in `Formalized.P0048`.
-/

@[expose] public noncomputable section

universe u

namespace P0048

open FirstOrder FirstOrder.Language

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-- **Theorem** (S. Montenegro, Theorem 4.23). Let `K` be a pseudo real closed field of
characteristic zero. Then the theory of `K` is NTP₂ if and only if `K` is bounded. -/
theorem isNTP2_iff_isBounded (K : Type u) [Field K] [CharZero K] (hK : IsPRC K) :
    (fieldTheory K).IsNTP2 ↔ IsBounded K := by
  let := Ring.compatibleRingOfRing K
  exact answer hK

end P0048
