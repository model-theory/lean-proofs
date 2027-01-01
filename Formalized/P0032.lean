module

public import Formalized.P0032.Corollaries
public import Formalized.P0032.Sanity

/-!
# P0032: the small index property for recursively saturated models of Peano arithmetic

Let `M` be a countable recursively saturated model of Peano arithmetic, and give the automorphism
group of `M` the topology of pointwise convergence. Is every subgroup of countable index open? In
other words, does it contain all automorphisms that fix every element of some finite set?

D. Lascar proved this for arithmetically saturated models, that is, for models in which the standard
numbers are a strong cut (*The small index property and recursively saturated models of Peano
arithmetic*, in: Automorphisms of First-Order Structures, 1994, 281–292). For all other models the
question was asked by R. Kossak and J. H. Schmerl, *Arithmetically saturated models of arithmetic*,
Notre Dame J. Formal Logic 36 (1995), page 532, and again by R. Kossak, *Arithmetic saturation*,
2005, Problem 4.4.

The answer is yes for all these models (`P0032.question`). More generally, every subgroup of index
less than the continuum contains the pointwise stabilizer of a finite set (`P0032.main`). The
continuum hypothesis is not used.

## The notions in Lean

The language of arithmetic, Peano arithmetic and its models are taken from the library Foundation.
Recursive saturation and nonstandard elements are taken from the library AlphaCentauri.

* `ℒₒᵣ` is the language with the symbols `0`, `1`, `+`, `·`, `=` and `<`. A type `M` with these
  operations and a relation `<` (`ORingStructure M`) is a structure for this language, in which `=`
  means equality, and `M↓[ℒₒᵣ] ⊧* T` says that it is a model of the theory `T`.
* `𝗣𝗔` consists of the axioms of a discretely ordered commutative semiring and of the induction
  axioms for all formulas of the language, with parameters.
* `RecursivelySaturated ℒₒᵣ M`: let `p` be a set of formulas with finitely many parameters from `M`,
  such that the set of the Gödel numbers of these formulas is computable. If every finite subset of
  `p` is satisfied in `M`, then one tuple of elements of `M` satisfies all formulas in `p`. This
  definition allows formulas in any finite number of variables. For models of Peano arithmetic this
  is the same as recursive saturation for formulas in one variable, because finite tuples have codes
  (`P0028.recursivelySaturated_iff` in `Formalized.P0028.Sanity`).
* `RingAut M` is the group of all bijections of `M` that preserve `+` and `·`. They also preserve
  the order and all formulas (`P0032.ringAut_lt`, `P0032.ringAut_eval`). So this is the automorphism
  group of the model.
* `RingAut M ⧸ H` is the set of the left cosets of the subgroup `H`, the sign `#` stands for the
  cardinality of a type, and `𝔠` is the continuum.
* A group of automorphisms contains the pointwise stabilizer of a finite set if and only if it is
  open in the topology of pointwise convergence (`P0032.exists_finset_iff_isOpen`). For the
  topology, the files write the automorphism group as a subgroup `aut M` of the group of all
  permutations of `M` (`P0032.ringAutEquiv`).

There are countable recursively saturated models (`P0032.exists_countable_recursivelySaturated`). It
is well known that some of them are not arithmetically saturated, but this is not proved here. All
models lie in `Type`. Every countable model is isomorphic to one of these, so this is no
restriction.

## Main results

The numbers are those of the paper on P0032, *The small index property for recursively saturated
models of Peano arithmetic*. We write `G_a` for the group of all automorphisms that fix the element
`a`.

* `P0032.main` (Theorem 1.2): every subgroup of index less than the continuum contains the pointwise
  stabilizer of a finite set. In the language of topology this is `P0032.isOpen_of_mk_quotient_lt`.
* `P0032.question` (Question 1.1): the question itself, for subgroups of countable index.
* `P0032.continuous_of_monoidHom` (Corollary 1.3 (i)): every homomorphism from the automorphism
  group to the group of all permutations of a set with fewer than continuum many elements is
  continuous.
* `P0032.continuous_mulEquiv` (Corollary 1.3 (ii)): every isomorphism of abstract groups from the
  automorphism group to a closed group of permutations of a countable set, for example to the
  automorphism group of a countable structure, is a homeomorphism.
* `P0032.eq_top_of_normal` (Corollary 1.3 (iii)): there is no proper normal subgroup of index less
  than the continuum.
* `P0032.smul_eq_of_germTrivial` (Theorem 1.4): let `G_a` act on a set with fewer than continuum
  many elements. If every automorphism in `G_a` that fixes all elements up to some nonstandard
  element acts trivially, then `G_a` acts trivially.
* `P0032.exists_eq_mul_commutators` (Corollary 1.5): every element of `G_a` is a product of four
  commutators in `G_a`.
* `WeakAmalgamation.isOpen_of_mk_quotient_lt`: a theorem on arbitrary Polish groups. If a Polish
  group has weak amalgamation, then every subgroup of index less than the continuum is open.

## The proof

Let `T` be the group of all automorphisms that fix all elements up to some nonstandard element, and
let `H` be a subgroup of index less than the continuum.

* *Cuts* (`Formalized.P0032.GoodCut` and the files up to `Formalized.P0032.StrongCut`). Below every
  nonstandard element there is a cut whose pointwise stabilizer has the small index property
  (`P0032.exists_isCut_smallIndex`, Theorem 3.4). This is proved with generic tuples of
  automorphisms, and the part that does not depend on arithmetic is in
  `Formalized.Common.WeakAmalgamation`.
* *Reduction to germs* (`Formalized.P0032.Segments`, `Formalized.P0032.LocalIndex`). It follows that
  `H` contains `T ∩ G_a` for some element `a` (`P0032.exists_forall_germTrivial_mem`).
* *Actions on small sets* (`Formalized.P0032.Heisenberg`). Let `G_a` act on a set with fewer than
  continuum many elements, such that `T ∩ G_a` acts trivially. Suppose that an element `Z` of `G_a`
  is the commutator of two elements `p_σ` and `q_σ` for every infinite sequence `σ` of zeros and
  ones, and that for `σ ≠ τ` the commutator of `p_σ` and `q_τ` belongs to `T`. Then `Z` acts
  trivially, too (`P0032.smul_eq_of_commutator`). The reason is that there are more sequences than
  points. So for every point there are two sequences whose elements move it in the same way.
* *Enough such automorphisms* (`Formalized.P0032.Stage` and the files up to
  `Formalized.P0032.Germs`). Every element of `G_a` is a product of four factors, and each of them
  is such an automorphism `Z` or the inverse of one. The automorphisms `Z` are infinite products,
  and they are constructed step by step. In each step two actions of a finite product of Heisenberg
  groups are extended (`P0032.exists_extends`). For this we need iterated ultrapowers
  (`Formalized.Common.IteratedUltrapower`) and the theorem that countable recursively saturated
  models are resplendent (`Formalized.Common.Resplendent`).
* *The end* (`Formalized.P0032.Main`). The group `G_a` acts on the cosets of `H ∩ G_a` in `G_a`, and
  `T ∩ G_a` acts trivially. So `G_a` acts trivially, and this means that it is contained in `H`.

No theorem from the literature is used as a hypothesis.

## Differences from the paper

The proof is the one of the paper. The following steps have another form, which is easier to
formalize or more general.

* *Good cuts* (`P0032.IsGoodCut`). In Definition 7.1 of the paper a good cut has a truth predicate
  that satisfies induction (C1), and one property (C4) of sequences that contain solutions. Here the
  consequences of (C1) that we use are listed one by one, and two properties take the place of (C4):
  the tables decide whether there are solutions (`P0032.TablesDecide`), and there are sequences that
  contain solutions and long tables (`P0032.HasClosure`). All properties together are one
  first-order sentence (`P0032.expressible_isInternalGoodCut`). In the paper they are infinitely
  many sentences.
* *Generic tuples.* The paper uses them for the pointwise stabilizer of a good cut. Here the last
  part of Section 7 is a theorem on all Polish groups (`WeakAmalgamation.isOpen_of_mk_quotient_lt`).
* *Heisenberg groups.* These groups and their products do not occur in the files as groups. We only
  need automorphisms that satisfy some of the relations between the generators
  (`P0032.IsHeisenberg`). So Proposition 6.1 is here about limits of such automorphisms, and not
  about homomorphisms (`P0032.exists_two_towers`, `P0032.IsTower.exists_value`).
* *Iterated ultrapowers.* In Lemma 5.4 of the paper a group with an invariant order acts. Here the
  index set is any linear order without a largest element, and all its automorphisms act
  (`FirstOrder.Language.exists_iteratedUltrapower`). We apply this to `M` and not to the submodel of
  a stage.
* *The extension step* (Proposition 5.3). The paper finds the common image `v` and the nonstandard
  element `dₙ` at the same time. Here we first find `v` and the two actions for every standard
  number `ν` in the place of `dₙ` (`P0032.exists_marks_of_natCast`), and then for a nonstandard one
  (`P0032.exists_nonstandard_codes`).

The files do not contain Remarks 3.3 and 4.2. By Remark 3.3 the bound in Theorem 1.4 is the best
possible.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding Cardinal

namespace P0032

/-- **The small index property** for countable recursively saturated models of Peano arithmetic
(Theorem 1.2 of the paper). Every subgroup of the automorphism group of index less than the
continuum contains the pointwise stabilizer of a finite set. -/
theorem main {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) (H : Subgroup (RingAut M)) (hH : #(RingAut M ⧸ H) < 𝔠) :
    ∃ A : Finset M, ∀ g : RingAut M, (∀ a ∈ A, g a = a) → g ∈ H := by
  let ι : aut M →* RingAut M := ringAutEquiv.symm.toMonoidHom
  obtain ⟨a, ha⟩ := exists_forall_apply_eq_mem hM (H.comap ι)
    ((mk_quotient_comap_le ι H).trans_lt hH)
  refine ⟨{a}, fun g hg ↦ ?_⟩
  exact ha (ringAutEquiv g) (hg a (Finset.mem_singleton_self a))

/-- **The question** (Kossak, *Arithmetic saturation*, Problem 4.4): every subgroup of countable
index of the automorphism group of a countable recursively saturated model of Peano arithmetic
contains the pointwise stabilizer of a finite set. -/
theorem question {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M]
    (hM : RecursivelySaturated ℒₒᵣ M) (H : Subgroup (RingAut M))
    (hH : Countable (RingAut M ⧸ H)) :
    ∃ A : Finset M, ∀ g : RingAut M, (∀ a ∈ A, g a = a) → g ∈ H :=
  main hM H ((Cardinal.mk_le_aleph0_iff.2 hH).trans_lt Cardinal.aleph0_lt_continuum)

end P0032
