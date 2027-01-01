module

public import Formalized.P0080.Uniform
public import Formalized.P0080.Unique

/-!
# P0080: dimension functions in d-minimal expansions of ordered groups

Van den Dries (*Dimension of definable sets, algebraic boundedness and Henselian fields*, Ann. Pure
Appl. Logic 45 (1989), 189–209) gave axioms for the dimension of definable sets. Let `M` be a
d-minimal expansion of a densely ordered group. The notion of d-minimality comes from the work of
Miller on expansions of the real line (*Tameness in expansions of the real field*, in: Logic
Colloquium '01, Lect. Notes Log. 20, 2005, 281–316; see Section 3.4 of the upgraded version of
2017). Fujita (*Cardinality of the sets of dimension functions in ordered structures*,
arXiv:2512.10154v2, Theorem 3.10) proved that `M` has at most one dimension function in the sense of
van den Dries. The proof shows that it can only be the topological dimension. This leaves open
whether the topological dimension is always a dimension function.

The answer is yes: this is `P0080.isDimensionFunction_dimTop`. So `M` has exactly one dimension
function, the topological dimension: this is `P0080.isDimensionFunction_iff`.

Several cases were known. For expansions of ordered fields, the answer is due to Fornasiero
(*D-minimal structures*, arXiv:2107.04293v1, Lemma 4.5). For expansions of the ordered group of real
numbers, it follows from the dimension theory of Walsberg (*Externally definable quotients and NIP
expansions of the real ordered additive group*, Trans. Amer. Math. Soc. 375 (2022), 1551–1578; see
Theorems 2.17, 10.10 and 10.16 of the longer version arXiv:1910.10572v3).

## Definitions

*Definable* means definable with parameters. The order of `M` is part of the structure, and `M`
carries the order topology.

* `P0080.IsDMinimal`: the structure is definably complete and, in every structure that is
  elementarily equivalent to it, every definable set in one variable is the union of an open set and
  finitely many discrete sets.
* `P0080.dimTop`: the topological dimension of a set `X` of `n`-tuples. This is the largest `d` such
  that the projection of `X` to some `d` coordinates has nonempty interior, and `⊥` if `X` is empty.
  Here `⊥` stands for `-∞`.
* `P0080.IsDimensionFunction`: the axioms of van den Dries. We require them for the definable
  subsets of `M ^ n` for all natural numbers `n`, also for `n = 0`. What they say about `M ^ 0` is
  only that the empty set has dimension `-∞` and that the one point of `M ^ 0` has dimension `0`.

The group operation of `M` need not be a symbol of the language. It suffices that it is definable.
We do not assume that the group is commutative: it follows from the other hypotheses (Miller,
*Expansions of dense linear orders with the intermediate value property*, J. Symb. Log. 66 (2001),
1783–1790, Proposition 2.2).

## The proof

1. `P0080.IsDMinimal.tame` (`Formalized.P0080.Uniform`): if we remove the isolated points of a
   definable subset of `M` with empty interior, and repeat this, then the set becomes empty after
   finitely many steps. By compactness, the number of steps is bounded for the members with empty
   interior of a definable family that is indexed by the elements of `M`. The rest of the proof uses
   only this property and definable completeness (`P0080.Tame`).
2. `P0080.Tame.interior_iUnion_of_chain` (`Formalized.P0080.Chain`): if a definable chain of subsets
   of `M` with empty interior is indexed by the elements of `M`, then its union has empty interior.
   This is the main point. It takes the place of the Baire category theorem.
3. `P0080.Tame.interior_iUnion_tuple` (`Formalized.P0080.Union`): the same for the union of a
   definable family indexed by tuples, if each coordinate of these tuples takes its values in a set
   with empty interior.
4. `P0080.Tame.hasBox_union`, `P0080.Tame.exists_hasBox_forall_mem` (`Formalized.P0080.Box`):
   statements about definable sets of `n`-tuples that contain a box, by induction on `n`.
5. `P0080.Tame.isDimensionFunction` (`Formalized.P0080.Dimension`): the axioms.
6. `P0080.Tame.eq_dimTop` (`Formalized.P0080.Unique`): the uniqueness. Every dimension function has
   the value `1` on intervals and a value of at most `0` on the definable subsets of `M` with empty
   interior. So it agrees with the topological dimension on the definable subsets of `M`, and by the
   axioms on all definable sets.

## Differences from the paper

The proof follows the paper on P0080, *Topological dimension is a dimension function in d-minimal
expansions of ordered groups*, with these differences.

* In the paper, a definable family or a definable chain can be indexed by any definable set. Here
  the index set is `M` for the families in the first step, and it is `M` or a definable subset of
  `M` for the chains. This is enough for the proof.
* In the second step, one needs two disjoint definable sets that are both dense in an interval. The
  paper defines them with the two closest predecessors of a point. Here they are defined with least
  elements of open intervals.
* The third step does not use the group. The paper compares the lengths of intervals; here we go
  from local to global. So the first five steps use the group only in the fourth step.
* In the fourth step, no interval has to be divided into two halves.
* The axiom about fibres is required in the paper for subsets of `M ^ n` with `n ≥ 2`. Here `n = 1`
  is allowed too.
* Projections to a set of coordinates are replaced by the cylinders over them, which are again sets
  of `n`-tuples (`P0080.cyl`).
* The paper takes the uniqueness of the dimension function from Fujita. Here it is proved.
* The last section of the paper, on structures without a group, is not formalized. It contains a
  d-minimal expansion of a dense linear order that has no dimension function (Theorem 7.1). It also
  shows that the topological dimension is a dimension function on every d-minimal expansion of the
  ordered set of the real numbers (Theorem 7.7).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0080

/-- The hypotheses on the group in the form in which the proof uses them: a nontrivial ordered group
has no endpoints, and a group operation with a definable graph is a definable map. -/
private theorem noEndpoints_and_definableMap_add (L : Language.{u, v}) (M : Type w) [LinearOrder M]
    [AddGroup M] [AddLeftMono M] [AddRightMono M] [Nontrivial M] [L.Structure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) :
    NoMinOrder M ∧ NoMaxOrder M ∧ L.DefinableMap M fun x : M × M => x.1 + x.2 := by
  obtain ⟨a, ha⟩ : ∃ a : M, 0 < a := by
    obtain ⟨a, ha⟩ := exists_ne (0 : M)
    exact ha.lt_or_gt.elim (fun ha => ⟨-a, neg_pos.2 ha⟩) fun ha => ⟨a, ha⟩
  exact ⟨⟨fun x => ⟨x + -a, add_lt_of_neg_right x (neg_neg_iff_pos.2 ha)⟩⟩,
    ⟨fun x => ⟨x + a, lt_add_of_pos_right x ha⟩⟩,
    .of_graph ((definableMap_iff_definable.2 hadd).comp
      (g := fun p : (M × M) × M => ![p.1.1, p.1.2, p.2]) (by fun_prop))⟩

/-- **Theorem.** Let `M` be a d-minimal expansion of a densely ordered group. Then the topological
dimension is a dimension function on `M` in the sense of van den Dries.

Here the order is a relation of the language, and the group operation is definable. The group is not
trivial. Commutativity is not assumed. -/
theorem isDimensionFunction_dimTop (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M) :
    IsDimensionFunction L M (dimTop (M := M)) := by
  obtain ⟨_, _, hadd⟩ := noEndpoints_and_definableMap_add L M hadd
  exact h.tame.isDimensionFunction hadd

/-- **Corollary.** Every d-minimal expansion `M` of a densely ordered group has exactly one
dimension function, namely the topological dimension.

In other words, a function is a dimension function on `M` if and only if it agrees with the
topological dimension on the definable sets. It does not matter what values the function has on sets
that are not definable. -/
theorem isDimensionFunction_iff (L : Language.{u, v}) [L.IsOrdered] (M : Type w) [LinearOrder M]
    [AddGroup M] [AddLeftMono M] [AddRightMono M] [DenselyOrdered M] [Nontrivial M]
    [TopologicalSpace M] [OrderTopology M] [L.Structure M] [L.OrderedStructure M]
    (hadd : (univ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}) (h : IsDMinimal L M)
    (dim : ∀ {n : ℕ}, Set (Fin n → M) → WithBot ℕ) :
    IsDimensionFunction L M dim ↔
      ∀ {n : ℕ} {X : Set (Fin n → M)}, (univ : Set M).Definable L X → dim X = dimTop X := by
  obtain ⟨_, _, hadd⟩ := noEndpoints_and_definableMap_add L M hadd
  exact h.tame.isDimensionFunction_iff hadd

end P0080
