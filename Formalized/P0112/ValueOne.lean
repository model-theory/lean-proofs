module

public import Formalized.Common.Hyperimaginary
public import Formalized.Common.OmegaStable
public import Formalized.Common.Simple.FiniteRank
public import Formalized.P0112.ValueOne.Defs
import Formalized.Common.OmegaStable.Supersimple
import Formalized.P0112.ValueOne.AlgebraicForking
import Formalized.P0112.ValueOne.Converse
import Formalized.P0112.ValueOne.SpaceImaginary
import Formalized.P0112.ValueOne.SpaceOmegaStable

/-!
# Types with `F_Mb(p) = 1`

Let `p` be a complete type over a set `A`. We say that `p` has algebraic forking if the following is
true for all realizations `a` of `p` and all sets `B`: if `a` is not independent from `B` over `A`,
then `acl^eq(Aa) ∩ acl^eq(AB) ≠ acl^eq(A)`. This file has the results of the paper on P0112 on
types with `F_Mb(p) = 1` (Theorem 1.7). The definitions are in `Formalized.P0112.ValueOne.Defs`.

* `P0112.hasAlgebraicForking_iff_fMb_eq_one`: let `T` be a supersimple theory of finite SU-rank,
  that is, some number bounds the SU-rank of all elements of models of `T`. Then `p` has algebraic
  forking if and only if `F_Mb(p) = 1`.
* `P0112.hasAlgebraicForking_iff_fMb_eq_one_of_eliminatesHyperimaginaries`: the same under the
  weaker condition that each type of a finite tuple has finite SU-rank, with the additional
  hypothesis that `T` eliminates hyperimaginaries.
* `P0112.exists_isRegular_fMb_eq_one_not_hasAlgebraicForking`: there are an ω-stable theory and a
  regular type `p` over the empty set such that `F_Mb(p) = 1`, but the pregeometry of `p` is not
  trivial, and `p` does not have algebraic forking.

One direction is true in every theory (`P0112.CompleteType.HasAlgebraicForking.fMb_eq_one`): if `p`
has algebraic forking, then `F_Mb(p) = 1`.

## The other direction

Let `a` be a finite realization of `p` in a monster model that depends on `b` over `A`, and let
`F_Mb(p) = 1`. We do not use tuples of elements of rank one, as the paper does. A chain of
conjugates, along which the SU-rank of `a` grows, gives a conjugate `u` of `a` over `A` that is
independent from `b` over `A ∪ {a}` and from `a` over `A ∪ {b}`, but not from `a` over `A`
(`Formalized.P0112.ValueOne.Chain`). So the canonical base `e` of the strong type of `u` over
`A ∪ {a}` is bounded over `A ∪ {a}` and over `A ∪ {b}`, but not over `A`.

In general `e` is a hyperimaginary. By a theorem of S. Buechler, A. Pillay and F. O. Wagner
(J. Amer. Math. Soc. 14, 2001), all supersimple theories eliminate hyperimaginaries. This theorem
is not formalized here, and we do not use it in the first result. If some number bounds the
SU-rank of the elements, then we show directly that there is an imaginary element with the same
properties as `e`. The strong type of `u` over `A ∪ {a}` is a class of a type-definable equivalence
relation on the realizations of the type of `(a, u)` over `A`. By the bound on the rank, no tuple
depends on more than a fixed number of members of an independent family of pairs. So there is an
`A`-definable relation `R` such that the set `R(a, u, ·)` is the same for all pairs in this class,
and this set is not the same for independent pairs. The code of this set is the imaginary element
(`Formalized.P0112.ValueOne.Quotient`, `Formalized.P0112.ValueOne.BoundedRank`).

Under the weaker condition of the second result there can be elements of arbitrarily large finite
rank, and this argument does not work. So there the elimination of hyperimaginaries is a hypothesis.

## The example

The theory is the theory of a vector space over the field with two elements with a predicate for an
infinite linearly independent set such that the quotient by the span of this set is infinite. The
type `p` is the type of the elements outside this span.
-/

@[expose] public section

universe u v w u₁

open FirstOrder FirstOrder.Language Set

namespace P0112

/-- **Types with `F_Mb(p) = 1` in theories of finite rank.** Let `T` be a supersimple theory of
finite SU-rank: some number bounds the SU-rank of all elements of models of `T`. Let `p` be a
complete type over a subset of a model of `T`, in finitely or infinitely many variables. Then `p`
has algebraic forking if and only if `F_Mb(p) = 1`. -/
theorem hasAlgebraicForking_iff_fMb_eq_one {L : Language.{u, v}} {T : L.Theory}
    (hT : T.IsSupersimple) (hT' : T.HasBoundedSURank) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {A : Set M} {α : Type u₁} (p : CompleteType L A α) :
    p.HasAlgebraicForking ↔ p.fMb = 1 :=
  ⟨fun h => h.fMb_eq_one, fun h => p.hasAlgebraicForking_of_fMb_eq_one hT hT' h⟩

/-- **The same without a bound for the ranks.** Let `T` be a supersimple theory such that the type
of each finite tuple over each set has finite SU-rank. Suppose that `T` eliminates hyperimaginaries.
Let `p` be a complete type over a subset of a model of `T`. Then `p` has algebraic forking if and
only if `F_Mb(p) = 1`.

By a theorem of Buechler, Pillay and Wagner the hypothesis `hE` is true for all supersimple theories.
Their theorem is not formalized here. -/
theorem hasAlgebraicForking_iff_fMb_eq_one_of_eliminatesHyperimaginaries {L : Language.{u, v}}
    {T : L.Theory} (hT : T.IsSupersimple) (hT' : T.HasFiniteSURank)
    (hE : T.EliminatesHyperimaginaries) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {A : Set M} {α : Type u₁} (p : CompleteType L A α) :
    p.HasAlgebraicForking ↔ p.fMb = 1 :=
  ⟨fun h => h.fMb_eq_one,
    fun h => p.hasAlgebraicForking_of_fMb_eq_one_of_eliminatesHyperimaginaries hT hT' hE h⟩

/-- **A regular type without algebraic forking.** There are a complete ω-stable theory `T` and a
regular type `p` over the empty set in a model of `T` such that `F_Mb(p) = 1`, but the pregeometry
of `p` is not trivial, and `p` does not have algebraic forking. Every ω-stable theory is
supersimple, and we include this in the statement. -/
theorem exists_isRegular_fMb_eq_one_not_hasAlgebraicForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nonempty M)
      (_ : M ⊨ T) (p : CompleteType L (∅ : Set M) (Fin 1)),
      T.IsComplete ∧ T.IsOmegaStable ∧ T.IsSupersimple ∧ p.IsRegular ∧ p.fMb = 1 ∧
        ¬ p.HasTrivialPregeometry ∧ ¬ p.HasAlgebraicForking :=
  ⟨Space.lang, Space.theory, Space.Std, inferInstance, inferInstance, inferInstance,
    Space.genericType, completeTheory.isComplete _ _, Space.isOmegaStable,
    Space.isOmegaStable.isSupersimple, Space.isRegular_genericType, Space.fMb_genericType,
    Space.not_hasTrivialPregeometry_genericType, Space.not_hasAlgebraicForking_genericType⟩

end P0112
