module

public import Formalized.Common.Forking
public import Formalized.P0048
public import Formalized.P0048.PositiveCones

/-!
# Pseudo real closed fields: the theory is NTP₂ if and only if the field is bounded

The theorems of `P0048.Challenge` with their proofs. The theory of a field is defined here as in
`P0048.Challenge`. The other definitions of `P0048.Challenge` are those of the library: the
definition of NTP₂ is in `Formalized.Common.Forking`, those of inp-patterns and of the burden are in
`Formalized.Common.Burden`, those of pseudo real closed fields and of bounded fields are in
`Formalized.P0048.Defs`, and that of the orders is in `Formalized.P0048.PositiveCones`. The
comparison of the two files checks that they are the same. The theorems are proved in
`Formalized.P0048` and in `Formalized.P0048.PositiveCones`.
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

/-- **Theorem** (S. Montenegro, Theorem 4.23, for the fields of characteristic zero; in positive
characteristic it follows from theorems of Z. Chatzidakis and A. Pillay and of Z. Chatzidakis). Let
`K` be a pseudo real closed field. Then the theory of `K` is NTP₂ if and only if `K` is bounded. -/
theorem isNTP2_iff_isBounded (K : Type u) [Field K] (hK : IsPRC K) :
    (fieldTheory K).IsNTP2 ↔ IsBounded K := by
  let := Ring.compatibleRingOfRing K
  exact answer hK

/-- **Theorem** (S. Montenegro, Theorem 4.22). Let `K` be a bounded pseudo real closed field that
has at least one order. Then `K` has only finitely many orders, and the burden of its theory in one
variable is the number of its orders. (A field that has an order has characteristic zero.) -/
theorem isBurden_orders (K : Type u) [Field K] (hK : IsPRC K) (hb : IsBounded K)
    (h : (orders K).Nonempty) :
    (orders K).Finite ∧ (fieldTheory K).IsBurden (Fin 1) ((orders K).ncard : Cardinal.{0}) := by
  let := Ring.compatibleRingOfRing K
  exact isBurden_ncard_orders hK hb h

end P0048
