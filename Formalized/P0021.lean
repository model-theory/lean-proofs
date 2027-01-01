module

public import Formalized.P0021.Field.Answer
public import Formalized.P0021.Field.Corollary
public import Formalized.P0021.Main
public import Formalized.P0021.Reduction
public import Formalized.P0021.Subsets.Answer

/-!
# P0021: strongly minimal structures in algebraically closed valued fields

Let `K` be an algebraically closed field with a nontrivial valuation, and let `M` be a strongly
minimal structure that is interpretable in the valued field `K`. If `M` is not locally modular, does
`M` interpret an infinite field? P. Kowalski and S. Randriambololona conjectured that it does
(*Strongly minimal reducts of valued fields*, J. Symb. Log. 81 (2016), 510–523, Conjecture 1.1).
There is no condition on the characteristics of `K` and of its residue field `k`.

The answer is yes (`P0021.exists_infinite_interpRing`, in `Formalized.P0021.Subsets.Answer`). No
theorem from the literature is used as a hypothesis.

The paper on P0021, *Zilber's trichotomy for structures interpretable in algebraically closed valued
fields*, proves the conjecture in two steps. Suppose that `M` is not locally modular.

1. The universe of `M` has a definable embedding in a power of `K` or in a power of `k`. This is
   Theorem 1.2 (i) of the paper.
2. So one may assume that the universe is a definable subset of `K ^ n` or of `k ^ n`. For these
   structures the paper quotes Theorem 11.5 and Corollary 11.6 of B. Castle, A. Hasson and J. Ye,
   *Zilber's trichotomy in Hausdorff geometric structures* (arXiv:2405.02209v2).

If `k` has characteristic zero, or if the quotient `K/O` of the field by its valuation ring is
locally linear, then the first step is Theorem 12.26 of Castle, Hasson and Ye.

Here both steps are proved. The proof of the first step follows the plan of the paper and uses its
Proposition 4.1. For the second step the files have a proof of their own. It also gives Theorem 1.2
(ii) of the paper, which says that the field is isomorphic to `K` or to `k` and that `M` induces no
other structure on it (`P0021.exists_field_isomorphism`), and Corollary 1.3, on structures that are
not 1-based (`P0021.exists_field_of_not_oneBased`).

## The notions in Lean

* The valuation is given by its valuation ring, `V : ValuationSubring K`, and it is not trivial if
  `V ≠ ⊤`. The structure `V.valStructure`, in the language `TauCeti.valLang`, is the field `K` with
  one more relation between two elements `x` and `y`, which says that `y = a * x` for an element `a`
  of the valuation ring. So the same sets are definable as with a predicate for the valuation ring.
  *Definable* always means definable with parameters.
* `L'.IsStronglyMinimal M` is the usual definition of a strongly minimal structure: `M` is infinite,
  and for every formula `φ(x; y)` there is a number `N` such that each of the sets that `φ(x; b)`
  defines has at most `N` elements or a complement with at most `N` elements.
* `Trichotomy.InducedReduct valLang K L' M` says that `M` is interpretable in the valued field `K`:
  the elements of `M` are represented by tuples from `K`, and every relation that is definable in
  `M` is definable in `K`, as a relation between representatives. So `M` is the quotient of a
  definable set by a definable equivalence relation. The valued field `K` may induce more relations
  on this quotient than those that are definable in `M`.
* `Trichotomy.IsLocallyModular L' M` is defined as in the paper: there is no definable family of
  plane curves such that the set of its parameters has rank two and every curve has an infinite
  intersection with only finitely many others.
* `Trichotomy.InterpRing L' M F` says that the field `F` is interpretable in `M`: the elements of
  `F` are represented by the elements of a definable set of tuples from `M`, and the equality, the
  addition and the multiplication are definable relations between representatives.
* `P0021.KmodO V` is the quotient `K/O` of the additive groups, where `O` is the valuation ring, and
  `IsLocalRing.ResidueField V` is the residue field `k`.
* `P0021.EmbedsInField V I` and `P0021.EmbedsInResidueField V I` say that there is an injective map
  from the universe of `M` to a power of `K`, or to a power of `k`, that is definable in the valued
  field `K`. In the same way `P0021.IsDefinableToField V I D e` and
  `P0021.IsDefinableToResidueField V I D e` say that the map `e` from the interpreted field `F` to
  `K`, or to `k`, is definable. Elements of `F` are represented by tuples of tuples from `K`.
* `D.IsDefinable S` says that the subset `S` of a power of the interpreted field `F` is definable in
  `M`.
* `P0021.OneBased L N` is the definition of the paper: in every elementary extension of `N` every
  strongly minimal set, possibly a quotient, is locally modular with its induced structure.

The language `L'` of `M` is arbitrary, and `L'`, `K` and `M` may lie in any universes. The field `F`
lies in the universe of `M`. This is no restriction, because it is a quotient of a set of tuples
from `M`.

## Main results

* `P0021.exists_infinite_interpRing`: the answer to the question. If `M` is not locally modular,
  then an infinite field is interpretable in `M`.
* `P0021.exists_embedding`, Theorem 1.2 (i) of the paper: if `M` is not locally modular, then there
  is a definable embedding of the universe of `M` in a power of `K` or in a power of `k`.
* `P0021.exists_field_isomorphism`, Theorem 1.2 (ii) of the paper: if `M` is not locally modular,
  then there is an infinite field `F` that is interpretable in `M` and has the following properties.
  If `M` has a definable embedding in a power of `K`, then there is an isomorphism from `F` onto `K`
  that is definable in the valued field `K`. The same is true for `k` in place of `K`. Every subset
  of a power of `F` that is definable in `M` is definable in the field `F`.
* `P0021.exists_field_of_not_oneBased`, Corollary 1.3 of the paper: if a structure `N` is
  interpretable in the valued field `K` and is not 1-based, then an infinite field is interpretable
  in `N` that is isomorphic to `K` or to `k` by an isomorphism that is definable in the valued field
  `K`.
* `P0021.exists_inducedReduct`: so `M` has an interpretation in the valued field `K` whose universe
  is a definable subset of a power of `K`, or an interpretation in the pure field `k` whose universe
  is a definable subset of a power of `k`.
* `P0021.exists_interpRing_of_subset` and `P0021.exists_interpRing_of_subset_field`: in both cases
  an infinite field is interpretable in `M`. The second theorem is about an arbitrary algebraically
  closed field without a valuation. These are the parts of Theorem 11.5 and of Corollary 11.6 of
  Castle, Hasson and Ye that the answer needs.
* `P0021.exists_interpRing_points` and `P0021.exists_interpRing_points_field`: in both cases the
  interpreted field is `K` itself, or the given field without a valuation, and the map from the
  representatives to this field is definable.
* `P0021.definable_ring_of_isDefinableSetOver`: let a field be a strongly minimal sort of a
  structure, such that every definable family of subsets of its square with finite fibres lies on
  curves of bounded degree. Then the structure induces only the structure of a field on it.
* `P0021.BigPair.dim_le_one`: in the first case, for suitable elementary extensions of `K` and `M`,
  the universe of `M` has dimension at most one.
* `P0021.Labels.nonempty_interpRing`: in the same situation the field `K` itself is interpretable in
  `M`.
* `P0021.isLocallyModular_of_quotient`: if the universe of the strongly minimal structure `M` is a
  definable subset of a power of `K/O`, then `M` is locally modular.
* `P0021.finite_of_field`: no infinite field is definable in a power of `K/O`. This is close to a
  known theorem: every infinite field that is interpretable in the valued field `K` is isomorphic to
  `K` or to `k` (E. Hrushovski and S. Rideau-Kikuchi, *Valued fields, metastable groups*, Selecta
  Math. (N.S.) 25 (2019), Paper 47, Theorem 6.23).

## The proof of the first step

The plan is that of Section 7 of the paper, which follows Section 12 of Castle, Hasson and Ye. We
say that a definable subset of `M` is *related* to `K/O` or to the value group `Γ` if there is a
definable finite-to-finite correspondence between this set and a subset of a power of `K/O` or of
`Γ`. It is *related* to the residue field `k` if it is covered by a definable family of finite sets
of bounded size that is indexed by a power of `k`.

* *Quantifier elimination* (`Formalized.Common.ValuedFieldQE`, `Formalized.P0021.Description`).
  Definable sets are described by comparisons of the values of polynomials. From this we get what we
  need about definable subsets of `K`, of `K/O`, of `k` and of `Γ` (`Formalized.P0021.OneVariable`).
* *Germs* (`Formalized.P0021.Germs`). For a definable family of subsets of `(K/O) ^ n`, or of a
  power of `Γ`, the germ of a member at a given point depends only on a point of a power of `k`.
* *Curves* (`Formalized.P0021.Curves`, `Formalized.P0021.Planes`,
  `Formalized.P0021.QuotientSorts`). Since `M` is not locally modular, there are many plane curves
  through a suitable point. Suppose that an infinite definable subset of `M` is related to `K/O` or
  to `Γ`. Then only a bounded number of these curves have the same germ at this point. So infinitely
  many curves are described by points of a power of `k`. It follows that an infinite definable
  subset of `K/O` or of `Γ` is related to `k`, too, and this is impossible. For a field in a power
  of `K/O` we argue in the same way with lines (`Formalized.P0021.Fields`).
* *Embedding in a power of `K`* (`Formalized.P0021.Kinds`, `Formalized.P0021.EmbedField`), if no
  infinite definable subset of `M` is related to `k` either. An element `w` of `M` is a definable
  set `[w]` of tuples from `K`. The polynomials that vanish on projections of `[w]` determine `w` up
  to finitely many possibilities, and finite definable choice (`Formalized.P0021.FiniteChoice`)
  does the rest.
* *Embedding in a power of `k`* (`Formalized.P0021.Limits` and the files up to
  `Formalized.P0021.EmbedResidue`), if an infinite definable subset of `M` is related to `k`. Then
  `M` itself is related to `k`. We choose representatives of the elements of `M` that are as generic
  as possible. The values of polynomials at these representatives are close to one of finitely many
  seminorms, and each of these is the maximum of the values of linear forms. So an element of `M` is
  determined by residues.
* *The pure field `k`* (`Formalized.P0021.ResidueField`). Every subset of a power of `k` that is
  definable in the valued field `K` is definable in the field `k`.

## The proof of the second step

Let the universe of `M` be a definable subset of `K ^ n`. We replace `K` by a saturated elementary
extension, and `M` by the extension that is defined by the same formulas (`P0021.exists_bigPair`).
The plan is that of a proof of the same project for structures in o-minimal fields. The tools for
`K` are different, and they work in every characteristic. The files are in
`Formalized/P0021/Subsets`.

* *Infinitely near points* (`Near`, `SameType`, `Openness`). Two elements of `K` are infinitely near
  to each other over a small subfield `E` if the value of their difference is smaller than all
  nonzero values of elements of `E`. A point that is infinitely near to the point `a` and satisfies
  the same polynomial relations over a subfield belongs to the same sets that are definable over
  this subfield (`P0021.mem_iff_of_near`). If a system of polynomials with as many equations as
  unknowns has an isolated solution, then this solution persists for all infinitely near parameters
  (`P0021.exists_near_solution`). There is no condition on derivatives.
* *The counting lemma* (`Count`, `CountLemma`). Since `M` is not locally modular, it has a family of
  plane curves with good properties (`Trichotomy.ExcellentFamily`). Let `X` be a relation of three
  elements of `M` that is definable in `M` and in which each of the last two elements is algebraic
  over the others. The lemma says that this remains true for limits of generic points of `X`, under
  a condition on ranks (`P0021.BigPair.mem_acl_of_count`). Otherwise the points of `X` on two curves
  of the family would persist if the curves are moved, and there would be one more point. But their
  number depends only on the type of the parameters.
* *Dimension one* (`DimensionOne`). We consider pairs of curves through a generic point `P` that
  have a second common point near `P`. By Hartshorne's theorem a complete intersection is connected
  in codimension one (`Ideal.exists_height_le_of_minimalPrimes`), and so there are many limits of
  such pairs for which the second point becomes `P`. By the counting lemma the two parameters are
  algebraic over each other in the limit, and this is only possible in dimension one.
* *Labels* (`Curves` and the files up to `LabelsExist`). The curves through a generic point `(p, q)`
  are distinguished by their values at an element that is infinitely near to `p`. In a suitable
  affine coordinate these values have standard parts that depend on the curve. So the elements of a
  small ball in `K` correspond to parameters of curves, their *labels* in `M`. Calculations with
  curves show together with the counting lemma that the label of `x + y` is algebraic in `M` over
  the labels of `x` and `y`, and that the label of `l * x` is algebraic over the label of `x`, up to
  translations and for infinitely many `l` in `K`. This is the content of the structure
  `P0021.Labels`.
* *The group* (`Normal` and the files up to `ScalarGroup`). From here on `K` need not be saturated.
  The labels give a strongly minimal sort of `M` whose elements represent the points of a ball up to
  finitely many possibilities. The translations by the elements of the ball are generic isometries
  of this sort. The generic isometries form a group that is interpretable in `M`
  (`Formalized.Common.GenericIsometry`). It has a subgroup `V` of finite index that is strongly
  minimal and commutative, and there is an injective homomorphism from a ball of the additive group
  of `K` to `V`.
* *The field* (`Correspondences` and the files up to `Field`). We regard a subgroup of `V × V` as a
  homomorphism from `V` to itself with several values. There is a definable family of such
  subgroups, with at least one and only finitely many values at every element, in which infinitely
  many multiplications by elements of `K` occur. Every element of `K` is a quotient of differences
  of these scalars. So the field `K` is interpretable in `M`.
* *The end* (`Transfer`, `Valuation`, `Answer`). If a field is interpretable in an elementary
  extension of `M`, then the same formulas with other parameters define a field in `M`. It is
  infinite, because all equations `x * x + x = a` have solutions. If the universe is a definable
  subset of `k ^ n`, we apply all this to an elementary extension of the field `k` that has a
  nontrivial valuation.

## The isomorphism, and the structure on the field

The files are in `Formalized/P0021/Field`. By the first step we may assume that the elements of `M`
are points of `K ^ n` or of `k ^ n`.

* *Transfer* (`RingGraph`, `Transfer`). Let `M` be a structure on a set of points of `K ^ n`. In the
  extensions of `K` and `M` that were used for the second step the field `K` is interpretable in `M`
  by a map that is definable in `K`, because it is a definable condition that a correspondence
  represents a given scalar. So the same is true for the given `K` and `M`, with other parameters.
* *Without the valuation* (`PureField`, `PointIsomorphism`). If `M` is a structure on a set of
  points of `k ^ n`, then we apply this to an extension of the field `k` that has a valuation. So we
  get an isomorphism `e` from an interpreted field `F` onto a field `K`, where `F` is interpreted in
  the field `K` without the valuation, but `e` is definable with the valuation. There is a relation
  with finite fibres that contains the graph of `e` and is definable without the valuation. If its
  fibres are as small as possible, then it determines `e` up to the elements of a finite group. One
  more condition removes this ambiguity, and so `e` is definable without the valuation.
* *The interpreted field is strongly minimal* (`Dimension`). Otherwise `M` defines an infinite
  subset of the field that is bounded as a subset of `K`. It has infinitely many disjoint
  translates. This would give a relation with finite fibres on `K` that lies on a curve with
  infinitely many lines, which is impossible.
* *Curves* (`MinimalSort`, `Zeros`, `PlaneCurves`). An irreducible plane curve contains no infinite
  subset with an infinite complement that is definable in `M`. To see this, we count the zeros of
  polynomials of bounded degree on the curve. If `h` is the dimension of the space of the functions
  on the curve that they define, then a generic one of them has at least `h - 1` zeros in every
  infinite definable subset. So two disjoint infinite definable subsets would give too many zeros.
* *All definable sets* (`Families`, `Purity`, `Induced`). By induction on the number of variables
  all subsets of powers of the field that are definable in `M` are definable in the field.
* *The two cases exclude each other* (`Graphs`). An infinite set has no definable embedding in a
  power of `K` and in a power of `k`.
* *Structures that are not 1-based* (`InterpretedExtension`, `SaturatedInterpretation`,
  `StronglyMinimalSets`, `QuotientTransfer`, `Corollary`). A strongly minimal set in an elementary
  extension of `N` has a copy in the structure that is defined in a saturated extension of `K` by
  the same formulas as `N` in `K`. Theorem 1.2 (ii) for this copy gives the field, and the transfer
  gives a field in `N`.

## Differences from the paper

*The first step.* The paper works in a saturated extension of `K`, with generic points and the
dp-rank. Here `K` is arbitrary, and all statements are about definable families, with explicit
bounds for the finite sets. Only `M` is replaced by a saturated extension, for the combinatorics of
its curves (`Formalized.P0021.Curves`). The paper excludes `K/O` by its theorem on local linearity
(Theorems 1.4 and 5.3). Here the statement on germs in Section 4 of the paper is sufficient, and
local linearity is not proved. The facts on algebraically closed valued fields that the paper quotes
(Facts 2.1 and 7.2) are proved in the form in which they are needed.

*The second step and Theorem 1.2 (ii).* The paper quotes them. The proofs here are not in the paper.

*Corollary 1.3.* The paper states it for structures of finite Morley rank, and defines 1-based
structures only for them. The theorem here has no hypothesis on the rank.

*What is not proved here.* The files do not contain Theorems 1.4 and 1.5, on the local linearity of
`K/O`, or the remarks of the paper on `C`-minimal fields.
-/
