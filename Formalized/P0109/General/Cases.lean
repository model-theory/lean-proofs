module

public import Formalized.P0109.General.Groups
import Formalized.P0109.General.Compact.Main
import Formalized.P0109.General.Criterion.Components
import Formalized.P0109.General.Noncompact.Main
import Formalized.P0109.General.Solvable

/-!
# Central extensions of tame groups: the cases of the induction

We want to show that every tame group in an o-minimal structure is `Nice`: its central extensions
by finite groups have a definable cocycle, and all abstract subgroups of finite index are definable.
The proof is an induction on the dimension. This file states the steps.

* `nice_of_finiteIndex`: it is enough to consider the identity component.
* `nice_of_quotient`: it is enough to consider the quotient by the radical.
* `nice_of_commute`, `nice_of_noncompact`, `nice_of_compact`, `nice_of_product`: the four
  possibilities for a definably connected group without a radical, see `HasStructure`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe u v w

namespace P0109.General

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [DenselyOrdered M] [NoMinOrder M]
  [NoMaxOrder M] [L.IsOrdered] [L.Structure M] [L.OrderedStructure M] [L.IsOMinimal M]
  {Q : Type w} [Group Q] {D : L.InterpGroup M Q}

/-- The definable structure on a central extension of a normal subgroup of finite index is unique,
so it is invariant under conjugation and extends to the whole group. -/
theorem nice_of_finiteIndex (_hD : IsTame D) {H : Subgroup Q} [H.Normal] [H.FiniteIndex]
    (hH : D.IsDefinable (H : Set Q)) (h : Nice (D.subgroup H hH)) : Nice D :=
  nice_of_normal_finiteIndex h

/-- A central extension by a finite group splits in a unique way over a solvable group without
elements of finite order. So one can pass to the quotient by such a normal subgroup. -/
theorem nice_of_quotient (hD : IsTame D) {N : Subgroup Q} [N.Normal]
    (hN : D.IsDefinable (N : Set Q)) (hsol : Group.IsSolvable N)
    (htor : ∀ x ∈ N, IsOfFinOrder x → x = 1) (h : Nice (D.quotient N hN)) : Nice D :=
  nice_of_quotient' hD hN hsol htor h

/-- A commutative definably connected group is divisible, and has finitely many elements of order
dividing `m`. A central extension by a group of order `m` is constructed by `m`-th powers. -/
theorem nice_of_commute (hD : IsTame D) (hc : IsDefinablyConnected D)
    (h : ∀ x y : Q, Commute x y) : Nice D :=
  nice_of_commute' hD hc h

/-- Groups with a semisimple quotient whose Killing form is not negative definite. The definable
structure is given on a big cell of the quotient, and it is equivariant under the preimages of
enough parabolic subgroups, which have smaller dimension. -/
theorem nice_of_noncompact (hD : IsTame D) (hc : IsDefinablyConnected D)
    (h : HasNoncompactQuotient D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D') : Nice D :=
  nice_of_hasNoncompactQuotient hD hc h ih

/-- Groups with a semisimple quotient by a central subgroup and negative definite Killing form. The
twist moves of `Formalized.P0109.General.Twist` give a section of the extension near `1` that is a
local homomorphism. -/
theorem nice_of_compact (hD : IsTame D) (hc : IsDefinablyConnected D) (h : HasCompactQuotient D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D') : Nice D :=
  nice_of_hasCompactQuotient hD hc h ih

/-- Products of two commuting definably connected subgroups. The preimages of the two subgroups in a
central extension commute. -/
theorem nice_of_product (hD : IsTame D) (h : IsCommutingProduct D)
    (ih : ∀ (Q' : Type w) [Group Q'] (D' : L.InterpGroup M Q'), IsTame D' → dim D' < dim D →
      Nice D') : Nice D :=
  nice_of_product' hD h ih

end P0109.General
