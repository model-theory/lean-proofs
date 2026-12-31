module

public import Formalized.P0095.Cutting
public import Formalized.P0095.Naturals
public import Formalized.P0095.PosChar
public import Formalized.P0095.Symmetric
import Mathlib.Algebra.CharP.Algebra

/-!
# P0095: infinite minimal fields are algebraically closed

A field `K` is *minimal* if every subset of `K` that is definable in `K` with parameters is finite
or cofinite. The question is:

Is every infinite minimal field algebraically closed?

Strong minimality, which asks for the same condition in all elementary extensions of `K`, is not
assumed. That the answer is yes was conjectured by K.-P. Podewski, *Minimale Ringe*, Math.-Phys.
Semesterber. 22 (1975), 193–197. This is Conjecture 1 in K. Krupiński, P. Tanović and F. O. Wagner,
*Around Podewski's conjecture*, Fund. Math. 222 (2013), 175–193, and Conjecture 5.2 in G. Conant,
J. Freitag, C. Terry and J. Ye, *Progress on the stable fields conjecture*, arXiv:2611.31356.

The answer is yes. In positive characteristic, this is a theorem of F. O. Wagner, *Minimal fields*,
J. Symb. Log. 65 (2000), 1833–1835. For characteristic zero A. Henriksson has also proved it, with a
proof in Lean (*A proof of Podewski's conjecture in characteristic zero*, hexagon:2612.12063v1). In
characteristic zero the conjecture was known in the following cases.

* Uncountable fields. Every uncountable minimal structure is strongly minimal (see T. Gogacz and
  K. Krupiński, *On regular groups and fields*, J. Symb. Log. 79 (2014), 826–844, Section 2), and
  infinite strongly minimal fields are algebraically closed by a theorem of A. Macintyre, *On
  ω₁-categorical theories of fields*, Fund. Math. 71 (1971), 1–25.
* Large fields, by an observation of J. Koenigsmann. See L. Bary-Soroker and A. Fehm, *Open problems
  in the theory of ample fields*, Sémin. Congr. 27 (2013), 1–11, Section 6.2, and W. Johnson,
  C.-M. Tran, E. Walsberg and J. Ye, *The étale-open topology and the stable fields conjecture*,
  J. Eur. Math. Soc. 26 (2024), 4033–4070, Section 9.2.
* Bounded fields, that is, fields with only finitely many separable extensions of each degree
  (Conant, Freitag, Terry and Ye, Corollary 5.6).
* Fields in which every definable strict partial order on the field is definable from equality
  (Krupiński, Tanović and Wagner, Theorem 1).

## The notions in Lean

* `Language.ring` is Mathlib's language of rings, with the symbols `+`, `*`, `-`, `0` and `1`. The
  instance `CompatibleRing K` regards the field `K` as a structure in this language. The symbols
  have their usual meaning, and every field has such an instance
  (`FirstOrder.Ring.compatibleRingOfRing`).
* `(Set.univ : Set K).Definable₁ Language.ring D` says that the subset `D` of `K` is definable by a
  first-order formula with parameters in `K`.
* `Language.ring.IsMinimal K` says that `K` is infinite and that every such set `D` is finite or has
  a finite complement. This is a condition on the field `K` alone. Elementary extensions of `K` do
  not occur in it, and they are not used in the proof.
* `IsAlgClosed K` says that `K` is algebraically closed.

As a check of the definition, the converse is proved in `Formalized.P0095.Converse`, which is not
needed here: every algebraically closed field is minimal (`P0095.isMinimal_of_isAlgClosed`). So the
infinite minimal fields are exactly the algebraically closed fields.

## Main results

* `P0095.isAlgClosed_of_isMinimal`: every infinite minimal field is algebraically closed.
* `P0095.isAlgClosed_of_forall_definable`: the same theorem, with the definition written out.
* `P0095.cutStatement`: the cutting theorem, which is step (I) below. It is a statement about
  arbitrary cofinal families of finite subsets of a field of characteristic zero.

Other theorems of the paper are proved in files that are listed at the end.

## The proof in characteristic zero

Let `K` be a field of characteristic zero. A family `𝒟` of finite subsets of `K` is *cofinal* if
every finite subset of `K` is contained in a member of `𝒟`. The proof has three steps.

* (I) **The cutting theorem** (`P0095.cutStatement`). Let `𝒟` be a cofinal family of finite subsets
  of `K`, and let `A ⊆ B` be finite subsets of `K`. There are a set `D` in `𝒟` and a fractional
  linear transformation `g` without pole in `B` such that `A` is the set of all `x` in `B` with
  `g x ∈ D`. Definability plays no role in this theorem.
* (II) **The quantifier "for all but finitely many" commutes with itself** (`P0095.symm_of_cut`).
  Let `K` be minimal. A definable subset of `K` is cofinite if and only if it covers `K` together
  with one of its translates, and so this quantifier preserves definability. Suppose that it does
  not commute with itself. Then there is a uniformly definable family of finite subsets of `K` that
  is cofinal. By the cutting theorem, all finite subsets of `K` are uniformly definable, and it
  follows that the set of natural numbers is definable in `K`. This is impossible, because it is
  neither finite nor cofinite.
* (III) **Then `K` is algebraically closed** (`P0095.isAlgClosed_of_symm`). Otherwise there is a
  proper finite extension `L` of `K` such that all elements of `L` outside of `K` have the same
  degree `n` over `K`. Counting quantifiers "for all but finitely many" gives a notion of dimension
  for definable sets of tuples. It shows that the generic monic polynomial of degree `n` is the
  minimal polynomial of an element of `L`, and so it is irreducible. But the generic polynomial has
  a root in `K`, because a polynomial that is not constant takes all but finitely many values in
  `K`.

Step (III), and the definability of the quantifier in step (II), are due to Krupiński, Tanović and
Wagner (Theorem 1 and Lemma 1.1). The proof of the cutting theorem has the following parts.

* The field `K` may be assumed to be countable, and then it can be embedded into the complex numbers
  (`P0095.cutStatement_of_countable`, `P0095.exists_ringHom_complex`).
* **Distinguishing pairs** (`P0095.exists_separating`). For every nonempty finite family of pairs
  `x e ≠ y e` there are a set `D` in `𝒟` and a fractional linear transformation `g` such that, for
  more than a twentieth of the indices `e`, exactly one of the points `g (x e)` and `g (y e)` lies
  in `D`. The proof uses random variables with values in `K`, namely the values of random
  polynomials that are taken from large boxes of polynomials with integer coefficients. One fixes a
  member of `𝒟` that contains all values of one of these variables, and considers the smallest scale
  at which an affine image of one of them falls into this set with probability at least one half.
* **An ergodic system** (`P0095.exists_system`). The previous part is applied to the pairs
  `(x, x + 1)`, for `x` in finite subsets of `K` that are almost invariant under translations. In
  the limit this gives an invariant probability measure on the space of all colourings of `K` with
  two colours, and one takes a suitable ergodic component of it. The result is an ergodic action of
  the additive group of `K` on a probability space `X` with a measurable set `E` such that neither
  `E` nor its complement is a null set. Suppose that, for given `w₁, …, wₙ` in `K`, a pattern of the
  points `wᵢ +ᵥ x` that lie in `E` occurs with positive probability. Then some member of `𝒟` and
  some fractional linear transformation give the same pattern on the points `wᵢ`. This is a form of
  the correspondence principle of H. Furstenberg.
* **All patterns occur** (`P0095.exists_pattern`). For every colouring of `B` with two colours there
  are `u` outside of `B` and `l ≠ 0` such that, with positive probability, the points
  `(l / (u - b)) +ᵥ x` with `b` in `B` lie in `E` or not, as the colouring prescribes. This follows
  from a theorem on joint ergodicity (`P0095.jointAvg_eq_prod_integral`): if `f b`, for `b` in `B`,
  are measurable functions on `X` with absolute value at most one, then the integral of the product
  of the functions `f b ((l / (u - b)) +ᵥ x)` tends to the product of the integrals of the functions
  `f b`, if one averages over `l` with an invariant mean on `K` and lets `u` go to infinity.

If `g'` is the fractional linear transformation that belongs to a pattern of the points
`l / (u - b)`, then the cutting theorem holds with `g x = g' (l / (u - x))`.

In positive characteristic, the file `Formalized.P0095.PosChar` follows Wagner's proof of his
theorem, which Gogacz and Krupiński outline.

The proof is divided into the following files.

* `Formalized.P0095.DefTools` and `Formalized.P0095.Defs`: the definitions, and tools for definable
  sets.
* `Formalized.P0095.PosChar`: positive characteristic.
* `Formalized.P0095.Naturals`: step (II).
* `Formalized.P0095.Dimension` and `Formalized.P0095.Symmetric`: step (III).
* `Formalized.P0095.Countable`: the reduction to countable fields.
* `Formalized.P0095.Interpolation`, `Formalized.P0095.Boxes`, `Formalized.P0095.Cycle` and
  `Formalized.P0095.Neighbours`: pairs are distinguished.
* `Formalized.P0095.Ergodic`: the ergodic system.
* `Formalized.P0095.Systems`, `Formalized.P0095.Eigenvectors` and `Formalized.P0095.Eigenfunctions`:
  eigenfunctions of ergodic actions.
* `Formalized.P0095.Cubes`, `Formalized.P0095.Means`, `Formalized.P0095.Dual`,
  `Formalized.P0095.Translates`, `Formalized.P0095.JointAverages`, `Formalized.P0095.Lowering`,
  `Formalized.P0095.Characters`, `Formalized.P0095.JointErgodicity` and
  `Formalized.P0095.Pattern`: joint ergodicity, and the patterns.
* `Formalized.P0095.Cutting`: the proof of the cutting theorem from these parts.

The proof follows the paper *Minimal fields are algebraically closed*, with these differences.

* The paper proves the cutting theorem in all characteristics at the same time, for all fields that
  are not *locally finite*, that is, for all fields in which some finite set generates an infinite
  subfield. It uses the theorem for all minimal fields with this property. For locally finite
  minimal fields it uses the first part of Wagner's proof, with Artin–Schreier theory and Kummer
  theory. Here the cutting theorem is used in characteristic zero only, and in positive
  characteristic Wagner's proof is given for all fields. In its first part we embed all finite
  fields of characteristic `p` into `K`, by means of roots of the polynomials `X ^ q - e` and
  `X ^ p - X - e`.
* The paper states the cutting theorem for single finite sets: for every finite set `B` there is a
  finite set `Ω` such that, for every finite set `S` that contains `Ω` and for every `A ⊆ B`, there
  is a fractional linear transformation `g` without pole in `B` such that `A` is the set of all `x`
  in `B` with `g x ∈ S`. The two forms are equivalent (`P0095.cutStatement_iff`): for given `A` and
  `B`, the theorem here says that the finite sets `S` for which there is no such `g` do not form a
  cofinal family.
* Both proofs derive the cutting theorem from a theorem on joint ergodicity
  (`P0095.jointAvg_eq_prod_integral`). They prove it by degree lowering, with averages over finite
  boxes (`P0095.boxAvg`), which play the role of uniformity seminorms. This method goes back to S.
  Peluse, *On the polynomial Szemerédi theorem in finite fields*, Duke Math. J. 168 (2019), 749–774,
  and N. Frantzikinakis brought it to ergodic theory (*Joint ergodicity of sequences*, Adv. Math.
  417 (2023), 108918). The paper states the theorem for countable fields. It takes the averages over
  `l` along a sequence of finite sets that are almost invariant under translations, and it shows the
  following for every `ε > 0`: for all but finitely many `u`, the limit superior of the distance
  between these averages and the product of the integrals is at most `ε`. Here `l` is averaged with
  an invariant mean on an arbitrary infinite field, and `u` goes to infinity along an ultrafilter
  (`P0095.IsLimitMean`).
* The paper distinguishes the pairs `(x, x + 1)` only, and more than a tenth of them at the same
  time. Here the pairs are arbitrary, and a tenth is replaced by a twentieth. Both proofs use the
  values of random polynomials from boxes. The paper goes to wider and wider boxes and shows that a
  finite set for which the result fails would have to be infinite. Here the boxes form a cycle, and
  we consider the smallest scale. The scales are compared by means of an embedding of the field into
  the complex numbers.
* The paper considers colourings of a countable subfield of `K` that come from finite subsets of
  `K`. Here the cutting theorem is reduced to countable fields at the beginning, and `K` itself is
  coloured. The paper obtains the ergodic measure as an extreme point of a compact convex set of
  invariant measures. Here it is an ergodic component of an invariant measure.
* In step (II), the natural numbers are defined only for fields without additional structure and for
  families with one parameter (`P0095.def_natCast_of_cut`). This is what the main theorem needs. The
  general theorem is in `Formalized.P0095.Arithmetic`.
* In step (III) the paper needs no dimension. It shows that `n - 1` elements of `K` cannot determine
  the elements of a *large* set of `n`-tuples (`P0095.Gen`) up to finitely many possibilities. Here
  a dimension for definable sets of tuples is used (`P0095.HasDimGE`), which is defined by recursion
  on the number of coordinates. The description of the elements of `L` by tuples is different, too
  (`P0095.param`).

## Other theorems of the paper

The following files contain other theorems of the paper. The main theorem does not need them, and
this file does not import them, because `Formalized.P0095.Structures` uses the main theorem.

* `Formalized.P0095.Structures`: the main theorem for fields with additional structure
  (`P0095.isAlgClosed_of_isMinimal_of_definesRing`). Here `K` is a structure for an arbitrary
  language, and the addition and the multiplication of `K` are definable in it with parameters.
* `Formalized.P0095.CuttingOut`: the cutting theorem in the form that the paper gives it, for all
  fields that are not locally finite. The converse is proved, too: for a locally finite field the
  statement is false (`P0095.cuttingOut_iff`). The part of the proof that is special to positive
  characteristic is in `Formalized.P0095.CutPosInterpolation`, `Formalized.P0095.CutPosGroups`,
  `Formalized.P0095.CutPosBoxes`, `Formalized.P0095.CutPosNeighbours` and `Formalized.P0095.CutPos`.
* `Formalized.P0095.Arithmetic`: cofinal families and arithmetic. Let `K` be a field with additional
  structure that is not locally finite, and suppose that some uniformly definable family of finite
  subsets of `K` is cofinal. Then the family of all finite subsets of `K` is uniformly definable,
  and a structure that is isomorphic to `(ℕ, +, ·)` is definable in `K`. In characteristic zero the
  set of natural numbers is definable, and for every element that is transcendental over the prime
  field the set of its powers is definable (`P0095.arithmetic_of_hasCofinalFamily`). If the symbols
  of the language are numbered in a computable way, for example if there are only finitely many of
  them, then the theory of `K` is undecidable (`P0095.isUndecidable_completeTheory`).
* `Formalized.P0095.Orders` and `Formalized.P0095.LocallyFinite`: partial orders. Let `K` be a
  minimal field with additional structure. Then no uniformly definable family of finite subsets of
  `K` is cofinal (`P0095.not_hasCofinalFamily_of_isMinimal`). It follows that the quantifier "for
  all but finitely many" commutes with itself (`P0095.eventually_comm_of_isMinimal`), and that every
  definable strict partial order on `K` is definable from equality alone, with parameters
  (`P0095.definable_empty_of_isStrictOrder_of_isMinimal`). The first file proves this for fields
  that are not locally finite, and the second one for the others. The second one also shows the
  following for an infinite locally finite field: if some uniformly definable family of finite
  subsets is cofinal, then the family of all finite subsets is uniformly definable
  (`P0095.isUniformlyDefinable_finite_of_isLocallyFinite`). The part of the proof that belongs to
  the cutting theorem is in `Formalized.P0095.LocallyFiniteCut`.
* `Formalized.P0095.AlmostEqual` and `Formalized.P0095.FewSets`: fields with few definable sets. Two
  sets are *almost equal* if their symmetric difference is finite. Let `K` be an infinite field with
  additional structure. If the definable subsets of `K` fall into only finitely many classes with
  respect to almost equality, then `K` is minimal, and so it is algebraically closed
  (`P0095.isMinimal_of_finite_classes`, `P0095.isAlgClosed_of_finite_classes`). It is enough that,
  for every formula `φ(x, y)`, the sets that are defined by `φ(x, c)` for tuples `c` of elements of
  `K` fall into only finitely many classes (`P0095.isMinimal_of_forall_finite_classes`). It is also
  enough that `X + 1` is almost equal to `X` for every definable subset `X` of `K`, and every
  minimal field has this property (`P0095.isMinimal_iff_almostEqual_add_one`). The first file is
  about arbitrary infinite structures. It shows that the definable subsets fall into only finitely
  many classes if and only if, for some `d`, the structure cannot be divided into more than `d`
  infinite definable sets (`P0095.finite_classes_iff_exists_isDMinimal`).
* `Formalized.P0095.Rings`: minimal rings. In a minimal ring all products are zero, or the ring is
  an algebraically closed field (`P0095.mul_eq_zero_or_isAlgClosed`). The proof uses that every
  minimal group is abelian (`P0095.mul_comm_of_isMinimal`). This is a theorem of J. Reineke,
  *Minimale Gruppen*, Z. Math. Logik Grundlagen Math. 21 (1975), 357–359.
* `Formalized.P0095.Consequences`: two further consequences of a cofinal family. Let `K` be a field
  with additional structure that is not locally finite, and suppose that some uniformly definable
  family of finite subsets of `K` is cofinal. Then some formula `ψ(x; y)` without parameters, where
  `x` is a single variable, has the independence property, the strict order property and the tree
  property of the second kind in the theory of `K` (`P0095.exists_formula_ip_sop_tp2`), and the
  Grothendieck ring of `K` is the zero ring (`P0095.grothendieck_eq_zero`). This ring is not
  constructed. The theorem says that every map from the definable sets of tuples to a ring is zero
  if it takes the same value on sets in definable bijection, the sum on disjoint unions and the
  product on products.
* `Formalized.P0095.Sorts`, `Formalized.P0095.Sorts.Consequences` and
  `Formalized.P0095.Sorts.Grothendieck`: the theorem on cofinal families and arithmetic, its
  consequences and the theorem on the finite subsets of an infinite field, for a field that is only
  a part of the structure. The parameters of the family of finite sets may then be arbitrary
  elements of the structure. The field is a definable subset of the structure, for example one of
  several sorts (`P0095.IsDefinableRing.arithmetic_of_hasCofinalFamilyOn`), or it is interpretable
  in the structure (`P0095.ImaginarySort.DefinesRing.arithmetic_of_hasCofinalFamily`).
  `Formalized.P0095.Sorts.Example` is about a field together with its finite subsets.
* `Formalized.P0095.Sorts.Coding` and `Formalized.P0095.Sorts.Several`: structures with several
  sorts. The languages of Mathlib have only one sort, and so a structure with several sorts is coded
  by a structure with one sort. The first file shows that this does not change the definable sets
  (`P0095.ManySorted.definable_iff`). The second file proves the theorem on cofinal families and
  arithmetic, without the undecidability of the theory, and the theorem on the finite subsets of an
  infinite field for structures with several sorts themselves, and not for their codes
  (`P0095.ManySorted.DefinesRing.arithmetic_of_hasCofinalFamily`,
  `P0095.ManySorted.DefinesRing.isUniformlyDefinable_finite_of_infinite`).
* `Formalized.P0095.Remarks`, `Formalized.P0095.RemarksAffine` and `Formalized.P0095.RemarksFlat`:
  the example and the remarks that show why the cutting theorem has its form. A finite set `S`
  *cuts out* `A` from `B` if `A` is the set of all `x` in `B` with `g x ∈ S`, for some fractional
  linear transformation `g` without pole in `B`. The set `{1, …, N}` of rational numbers cuts out
  all subsets of a set of prime numbers whose product is at most `N` (`P0095.cutsOut_primes`). In
  an infinite field, all subsets of a set `B` with at most three elements are cut out by every
  finite set that has at least as many elements as `B` (`P0095.cutsOut_of_card_le_three`). If `B`
  has at least four elements, then there are arbitrarily large finite sets that do not cut out `B`
  from `B` (`P0095.exists_card_eq_not_cutsOut`). Affine maps are not enough in place of fractional
  linear transformations (`P0095.exists_not_affine_of_charZero`,
  `P0095.exists_not_affine_of_charP`), and in a torsion-free abelian group the maps `x ↦ n • x + t`
  are not enough (`P0095.exists_not_zsmul_add`). In a locally finite field, the statement on
  distinguishing the pairs `(x, x + 1)` fails for every set of at least `40` elements `x`
  (`P0095.IsLocallyFinite.exists_card_filter_le_div_ten`). In a field of rational functions over
  the rational numbers, a finite set of rational numbers does not distinguish the pairs
  `(x, x + 1)` for `30` variables `x` (`P0095.card_filter_le_div_ten`). If a finite set `Ω` has the
  property of the cutting theorem for a set `B` with `d ≥ 3` elements, as the paper states the
  theorem, then `Ω` has at least `2 ^ (d / 3) / (2 * d)` elements
  (`P0095.rpow_div_le_card_of_forall`).
* `Formalized.P0095.RemarksStrong`: strong minimality. A structure is *strongly minimal* if all its
  elementary extensions are minimal (`P0095.IsStronglyMinimal`). Every minimal field without
  additional structure is strongly minimal (`P0095.isStronglyMinimal_of_isMinimal`). A minimal
  field `K` with additional structure is strongly minimal if and only if, for every uniformly
  definable family of finite subsets of `K`, the sizes of its members are bounded
  (`P0095.isStronglyMinimal_iff`). If the sets `D y` with `y` in `K` form a uniformly definable
  family of finite subsets of a minimal field `K` with additional structure, then all but finitely
  many elements of `K` lie in only finitely many of the sets `D y`
  (`P0095.eventually_finite_of_forall_finite`).
* `Formalized.P0095.RemarksQuasi`: two reasons why the proof does not apply to uncountable fields
  in which every definable subset is countable or has a countable complement. The cutting theorem
  fails if countable sets take the place of the finite sets `Ω` and `S`
  (`P0095.exists_countable_not_cutsOut`). The field of complex numbers with a predicate for the set
  of natural numbers has this property, although the set of natural numbers is definable in it
  (`P0095.countable_or_countable_compl_complex`).

These statements of the paper are not formalized. Results that the paper only quotes from other
works, and remarks that depend on such results, are not listed here.

* The remark that the field with an equivalence relation, which the paper announces in Section 9.1,
  does not satisfy an assumption of K. Fukuzaki, *On minimal fields*, RIMS Kôkyûroku 1390 (2004),
  30–33. The reason is that for every `n` and for all but finitely many `y`, at least `n` elements
  are equivalent to `y` and at least `n` elements are not.
* The example `(ℕ, <)` of a minimal structure that is not strongly minimal.
* The three examples on the hypotheses of the theorem on cofinal families and arithmetic: the
  ordered group of the integers, the field of real numbers with a predicate for the powers of two,
  and the algebraic closure of a finite field with a relation for which a cofinal family is
  uniformly definable, but no structure isomorphic to `(ℕ, +, ·)` is definable.
* The following remark, as a statement of its own. In a field with additional structure that is not
  locally finite, let `φ(x, y)` be a definable relation such that all sets `{x | φ(x, y)}` are
  finite and all sets `{y | φ(x, y)}` are cofinite. Then the sets `{x | φ(x, y)}` form a cofinal
  family, and so arithmetic is definable. This argument occurs here only for minimal fields, in
  the proof of `P0095.eventually_comm_of_not_hasCofinalFamily`.
* The description of the quantifier "for all but finitely many" by the generic type, and the
  comparison with the symmetric minimal fields of Krupiński, Tanović and Wagner.
* The description of the minimal rings in which all products are zero: the additive group of such a
  ring is an elementary abelian `p`-group, or it is divisible and has only finitely many elements of
  each finite order.
* The remark that the additive group and the multiplicative group of a minimal field, with all the
  structure that they have in the field, have no definable strict partial orders except those that
  are definable from equality alone, with parameters.
* The theorem that passes from pairs `(x, x + 1)` to finite sets, as a statement of its own. The
  paper proves it for arbitrary subsets of a field. Here this step is given by
  `P0095.exists_system` and `P0095.exists_pattern`, for families of finite subsets.
* The remark that the finitely many exceptional elements `u` in the theorem on joint ergodicity
  cannot be avoided if `B` has at least three elements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring

universe u

namespace P0095

/-- **Podewski's conjecture.** Every infinite minimal field is algebraically closed. The definition
of `FirstOrder.Language.IsMinimal` contains the condition that the field is infinite. -/
theorem isAlgClosed_of_isMinimal (K : Type u) [Field K] [CompatibleRing K]
    (h : Language.ring.IsMinimal K) : IsAlgClosed K := by
  obtain ⟨p, _⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact isAlgClosed_of_isMinimal_of_charP K p h
  · have : CharZero K := CharP.charP_to_charZero K
    exact isAlgClosed_of_symm h (symm_of_cut h (cutStatement K))

/-- The same statement with the definition of minimality written out: if every subset of an infinite
field `K` that is definable with parameters is finite or cofinite, then `K` is algebraically
closed. -/
theorem isAlgClosed_of_forall_definable (K : Type u) [Field K] [CompatibleRing K] [Infinite K]
    (h : ∀ D : Set K, (Set.univ : Set K).Definable₁ Language.ring D → D.Finite ∨ Dᶜ.Finite) :
    IsAlgClosed K :=
  isAlgClosed_of_isMinimal K ⟨inferInstance, h⟩

end P0095
