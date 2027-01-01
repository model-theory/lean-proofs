module

public import Formalized.Common.Supersimple
public import Formalized.Common.Indiscernible
public import Mathlib.ModelTheory.Fraisse
public import TauCeti.ModelTheory.QuantifierElimination
public import Formalized.P0120.Sequences
import Formalized.Common.NSOP1.Transfer
import Formalized.P0120.FiniteRank
import Formalized.P0120.Homogeneous

/-!
# P0120: simple homogeneous structures are supersimple of finite rank

V. Koponen, *Binary simple homogeneous structures are supersimple with finite rank*, Proc. Amer.
Math. Soc. 144 (2016), arXiv:1406.7615, asks the following question. That the theory is supersimple
is conjectured in A. Aranda López, *Omega-categorical simple theories*, thesis, Leeds (2013),
Conjecture 2.0.9.

*Let `T` be the complete theory of an infinite structure in a finite relational language, and
suppose that `T` has quantifier elimination. If `T` is simple, must it be supersimple of finite
SU-rank?*

The answer is yes. This is a theorem of J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous
structures and indiscernible sequence invariants*, 2024, arXiv:2405.08211
(https://arxiv.org/abs/2405.08211), Theorem 6.2. They prove more: `T` is one-based. This part of
their theorem is not proved here.

## The notions in Lean

The textbooks work in a monster model. Here tuples and sets of parameters lie in an arbitrary model,
and new tuples may be taken from an elementary extension. The definitions are in the files
`Formalized.Common.Forking` and `Formalized.Common.Supersimple`.

* `L.IsRelational`, `Finite L.Symbols`: the language `L` has no function symbols and no constants,
  and it has only finitely many symbols.
* `T.IsComplete`: the theory `T` is satisfiable, and every sentence or its negation follows from it.
* `Theory.HasQuantifierElimination T`: every formula is equivalent modulo `T` to a formula without
  quantifiers.
* `T.IsSimple`: no formula has the tree property in a model of `T`.
* `T.IsSupersimple`: the theory is simple, and for every finite tuple `a` and every set `B` in a
  model of `T` there is a finite subset of `B` over which the type of `a` over `B` does not fork.
* `L.SURankGE n a C`: the type of `a` over `C` has SU-rank at least `n`. This is defined by
  recursion: the rank is at least `n + 1` if the type has a forking extension of rank at least `n`.
* `T.HasFiniteSURank`: for every finite tuple `a` and every set `C` in a model of `T` there is a
  number `n` such that the SU-rank of the type of `a` over `C` is not at least `n`.
* `L.IsUltrahomogeneous M`: every embedding of a finitely generated substructure of `M` into `M`
  extends to an automorphism of `M`. If the language is relational, then the finitely generated
  substructures are the finite ones.
* `L.IsIndiscernibleSeq ∅ a`: the tuples `a i` are an indiscernible sequence over the empty set.

## Main results

* `P0120.answer`: the answer to the question.
* `P0120.exists_forall_not_suRankGE`: one number `k` bounds the SU-rank of all elements, over all
  sets and in all models of `T`, and then `m * k` bounds the SU-rank of all `m`-tuples.
* `P0120.answer_of_isUltrahomogeneous`: the answer for homogeneous structures. If `M` is an
  ultrahomogeneous structure in a finite relational language and if its theory is simple, then the
  theory of `M` is supersimple of finite SU-rank.
* `P0120.exists_isIndiscernibleSeq_not_sameType`: if a countably categorical simple theory is not
  supersimple of finite SU-rank, then there are infinitely many indiscernible sequences of elements
  that begin with the same element and have pairwise different types. This contains Theorem 6.3 of
  the source, which treats simple theories that are not supersimple and sequences of tuples.

## The proof

As in the source, the idea is that in the theories of the question there are only finitely many
types of indiscernible sequences of `k`-tuples, for every `k`. The source derives a contradiction
from a theory that is not supersimple, and treats the supersimple theories of infinite rank
separately. Here both cases are treated at the same time, by a comparison of the SU-rank with a
local rank. Independence is nonforking independence in a monster model of `T`.

1. *Finitely many sequences* (`Formalized.P0120.AtomicTypes`). By quantifier elimination the type of
   a family of elements is determined by the equations and the relations between its members. If no
   relation symbol has more than `K ≥ 2` places, then the type of an indiscernible sequence is
   determined by its first `K` terms. So there are only finitely many such types. In particular,
   there are only finitely many types of `k`-tuples.
2. *Small bases* (`Formalized.P0120.Bases`). There is a number `m` such that for every element `a`
   and every finite nonempty set `B` there is an `m`-tuple `c` such that `a` is independent from `B`
   over `c` and from `c` over `B`. For the proof, let `I` be an indiscernible sequence that
   continues with `a`, such that `a` is independent from `I` over `B` and from `B` over `I`. Suppose
   that for every `m` there is a pair `(a, B)` without such an `m`-tuple. By step 1 the sequences
   `I, a` of infinitely many of these pairs have the same type. So for some `m` there are a pair
   `(a, B)` without such an `m`-tuple and a pair `(a', B')`, where `B'` has at most `m` elements,
   such that `I, a` and `I', a'` have the same type. An automorphism that moves `I', a'` to `I, a`
   moves `B'` to a set with at most `m` elements. This set can be moved over `I, a`, so that it
   becomes independent from `B` over `I, a`. An `m`-tuple `c` that lists its elements has the two
   properties, a contradiction.
3. *A bound for the rank* (`Formalized.P0120.RankBound`). There are only finitely many types of
   triples `(a, e, c)`, where `e` and `c` are `m`-tuples. So there are finitely many formulas
   `φᵢ(x; y, z)` and a number `K` such that, whenever `a` depends on `c` over `e`, one of the
   formulas `φᵢ(x; e, c)` is true of `a` and `K`-divides over `e`. If the type of `a` over a finite
   set `B` has SU-rank at least `n`, then its local rank for these formulas and for `K` is at least
   `n`. The proof is by induction on `n`: with step 2 a forking extension of the type of `a` over
   `B` can be replaced by one that is given by a triple `(a, e, c)`. In a simple theory the local
   rank is finite. So the SU-rank is bounded, and a simple theory of finite SU-rank is supersimple.
4. *All models* (`Formalized.P0120.FiniteRank`). The bound for a monster model holds in all models
   of `T`, and it gives a bound for all finite tuples.

The theory of an ultrahomogeneous structure in a finite relational language has quantifier
elimination (`Formalized.P0120.Homogeneous`). The last of the main results is in
`Formalized.P0120.Sequences`.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language

namespace P0120

variable {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]

/-- **A bound for the SU-rank.** Let `T` be a complete theory with quantifier elimination in a
finite relational language. If `T` is simple, then there is a number `k` such that in every model of
`T` the type of every `m`-tuple over every set has SU-rank at most `m * k`. -/
theorem exists_forall_not_suRankGE {T : L.Theory} (hT : T.IsComplete)
    (hqe : Theory.HasQuantifierElimination.{0} T) (hs : T.IsSimple) :
    ∃ k, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
      (C : Set M), ¬ L.SURankGE (m * k + 1) a C := by
  have : Finite (Σ n, L.Relations n) :=
    Finite.of_injective (Sum.inr : _ → L.Symbols) Sum.inr_injective
  -- a monster model of `T`
  obtain ⟨M⟩ := hT.1
  obtain ⟨𝕄, _, f, κ, _, _, _, _⟩ :=
    exists_elementaryEmbedding_bigMonster.{u, v, max u v, 0} (L := L) M ∅ (Fin 0)
  have : Nonempty 𝕄 := .map f inferInstance
  have : 𝕄 ⊨ T := f.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have := hs.isSimpleIn (𝕄 := 𝕄)
  have hqe' : Theory.HasQuantifierElimination.{0} (L.completeTheory 𝕄) :=
    hqe.mono Theory.completeTheory.subset
  exact Language.exists_forall_not_suRankGE hT (𝕄 := 𝕄) (fun _ => hqe'.finite_completeType)
    (hqe'.finite_indiscernibleTypes (Fin 1) 𝕄)

/-- **The answer to the question is yes** (J. Baldwin, J. Freitag and S. Mutchnik). Let `T` be a
complete theory with quantifier elimination in a finite relational language. If `T` is simple, then
it is supersimple of finite SU-rank. -/
theorem answer {T : L.Theory} (hT : T.IsComplete) (hqe : Theory.HasQuantifierElimination.{0} T)
    (hs : T.IsSimple) : T.IsSupersimple ∧ T.HasFiniteSURank := by
  obtain ⟨k, hk⟩ := exists_forall_not_suRankGE hT hqe hs
  have h : T.HasFiniteSURank := fun M _ _ _ m a C => ⟨m * k + 1, hk M m a C⟩
  exact ⟨hs.isSupersimple h, h⟩

/-- **Simple homogeneous structures.** Let `M` be an ultrahomogeneous structure in a finite
relational language. If the theory of `M` is simple, then it is supersimple of finite SU-rank. -/
theorem answer_of_isUltrahomogeneous {M : Type w} [L.Structure M] [Nonempty M]
    (hM : L.IsUltrahomogeneous M) (hs : (L.completeTheory M).IsSimple) :
    (L.completeTheory M).IsSupersimple ∧ (L.completeTheory M).HasFiniteSURank := by
  have : Finite (Σ n, L.Relations n) :=
    Finite.of_injective (Sum.inr : _ → L.Symbols) Sum.inr_injective
  exact answer (completeTheory.isMaximal L M).isComplete hM.hasQuantifierElimination hs

end P0120
