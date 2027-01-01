module

public import Formalized.Common.Forking
public import Formalized.Common.KimForking
public import Formalized.Common.Monster
public import Formalized.Common.Rosy
public import Formalized.Common.WeakElimination
public import Formalized.P0059.Theory
import Formalized.P0059.Imaginaries
import Formalized.P0059.KimForking
import Formalized.P0059.NSOPOne
import Formalized.P0059.Rosy
import Formalized.P0059.TreeProperty

/-!
# P0059: a rosy NSOP₁ theory that is not simple

Every simple theory is rosy and NSOP₁. The question is whether the converse is true:

Is every theory that is both NSOP₁ and rosy simple?

It was asked independently by B. Kim and by C. d'Elbée. See A. Miguel-Gómez, *On stable Kim-forking
and rosy theories*, J. Symb. Log. (2025), Question 1.1, and C. d'Elbée, *Forking, imaginaries, and
other features of ACFG*, J. Symb. Log. 86 (2021), 669–700; in version 2 of the preprint
arXiv:1812.09378, from 2019, it is a part of Question 2 in Section 3.4.

The answer is no (`P0059.not_forall_isNSOP1_isRosy_isSimple`). There is a complete theory in a
countable language that is NSOP₁ and rosy, but has the tree property of the second kind, and so it
is not simple (`P0059.exists_isNSOP1_isRosy_not_isSimple`). The theory also has quantifier
elimination and weak elimination of imaginaries, and no monster model of it has stable Kim-forking
over models (`P0059.exists_theory`).

Miguel-Gómez proved that a rosy NSOP₁ theory is simple if stable Kim-forking over models holds for
imaginary elements (Theorem 4.6). So the last property also follows from the others. Here it is
proved directly.

## The notions in Lean

* `T.IsSimple`, `T.IsNTP2` and `T.IsNSOP1` mean that no formula `φ(x; y)` in finitely many variables
  has, in a model of `T`, the tree property, the tree property of the second kind, or the property
  SOP₁. These are the usual definitions by trees and arrays of tuples. They are in
  `Formalized.Common.Forking`.
* `T.IsRosy` means that the local thorn ranks for finitely many formulas `φ(x; y)`, `ψ(z; y)` and a
  number `k` are finite. This is the definition of A. Onshuus, *Properties and consequences of
  thorn-independence*, J. Symb. Log. 71 (2006), 1–21. There the formulas and the parameters are
  taken from `T^eq`. The file `Formalized.Common.Rosy` explains how this is expressed here, and why
  it is the same. Miguel-Gómez uses an equivalent definition: thorn-forking in `T^eq` has local
  character. As a test, `Formalized.Common.RosyExamples` contains proofs that all simple theories
  are rosy and that some complete theory is not rosy.
* `T.HasQuantifierElimination`: every formula is equivalent modulo `T` to one without quantifiers.
* `T.HasWeakEliminationOfImaginaries`: for every model `M` of `T` and every class `X` of a definable
  equivalence relation on the `n`-tuples of `M` there is a formula `φ(x; z)` such that the number of
  the tuples `c` with `X = φ(M; c)` is finite, but not zero. In other words, every imaginary element
  `e` is definable over a finite tuple `c` of elements that are algebraic over `e`. See
  `Formalized.Common.WeakElimination`.
* `L.HasStableKimForkingIn 𝕄 κ` says that the `κ`-monster model `𝕄` has stable Kim-forking over
  models: if the type of a finite tuple `a` over a small set `B` Kim-forks over a model `M ⊆ B`,
  then this type contains a formula `φ(x; b, c)` that Kim-forks over `M`, with `b` from `B` and `c`
  from `M`, such that `φ(x; y, c)` is stable. The definitions are in `Formalized.Common.KimForking`.
  They follow I. Kaplan and N. Ramsey, *On Kim-independence*, and Miguel-Gómez, Definition 3.1.

**Imaginary elements in the last property.** The paper on P0059 states that the theory `T^eq` is
NSOP₁ and does not have stable Kim-forking over models. This is the same as the statement for `T`. A
formula of `T^eq` is a formula of `T` in variables for representatives. So if a formula of `T^eq`
has SOP₁, then a formula of `T` has SOP₁. In `P0059.exists_points` the property fails for the type
of an element `a` over `M ∪ {b}`, where `b` is an element, too. All elements of `M^eq ∪ {b}` have
representatives in `M ∪ {b}`. So a formula of `T^eq` with parameters in `M^eq ∪ {b}` that belongs to
the type of `a` is a formula of `T` with parameters in `M ∪ {b}`, and it is stable, or Kim-forks
over `M`, in `T^eq` if and only if it does so in `T`.

## The theory

Let `rad k = 1 / 2 ^ (k + 5)`. In a structure of the class that we consider, every element `p`
arranges all elements on disjoint lines, which we call the *components* with respect to `p`. So two
elements of one component have positions on the same line. The language contains neither the
components nor the positions. For every number `k` and every integer `g` it has a relation symbol
with three places. It says about `p`, `x` and `y` that `x` and `y` are in one component with respect
to `p` and that `2 * rad k * g` is the difference of their positions, rounded to a multiple of
`2 * rad k`. The number `g` is the *colour* of precision `k` of `x` and `y`. The rounding may have a
small error.

The language also has unary functions `mv 0, mv 1, …`, which do not depend on `p`. If one of them
sends `x` to `y ≠ x`, then the errors of the colours of `x` and `y` may be larger than for other
pairs. This is a device to express, by a formula without quantifiers, that there is a point with
given colours to some given points.

These structures belong to *families of frames* (`P0059.Family`, `P0059.IsFamily`). They are the
models of a universal theory. The theory `P0059.theory` is the model completion of this universal
theory. It is complete and has quantifier elimination (`Formalized.P0059.Theory`).

## The proof

* **The theory is not NTP₂** (`P0059.not_isNTP2_theory`), and therefore it is not simple. Different
  components with respect to one element `p` are disjoint, but the components of a point with
  respect to different elements can be chosen independently of each other.
* **It is NSOP₁** (`P0059.isNSOP1_theory`). If a formula `φ(x; y)` has the property SOP₁, then there
  are tuples `a`, `cᵢ` and `dᵢ` such that `φ(a; cᵢ)` holds for all `i`, the tuples `cᵢ` and `dᵢ`
  have the same type over the earlier ones, and `φ(x; dᵢ)` and `φ(x; cⱼ)` have no common solution
  for `i < j` (`FirstOrder.Language.Theory.HasSOPOne.exists_rows`). But a common solution of
  `φ(x; d₁)` and `φ(x; c₂)` can be constructed by gluing three families of frames.
* **It is rosy** (`P0059.isRosy_theory`), because the components are not definable. Let `E` be a
  definable equivalence relation on tuples, let `S` be a set that is closed under the functions, and
  let `b` and `b'` be tuples that have the same type over the set `C` of those points of `S` that
  are obtained from `b`. Suppose that two copies of `b` over `S` are equivalent. A formula sees only
  finitely many colours, and in a stack of copies over `C` these do not change if each copy is
  shifted by a small number `s` against the one before it. So neighbouring copies of `b` are
  equivalent, and by transitivity the first copy is equivalent to the copy with the shift `h * s`,
  for every `h`. If this shift is large, then `E` cannot distinguish the components of the two
  copies from different components. For this reason `E` still holds if the first copy of `b` is
  replaced by a copy of `b'`, and so `b` and `b'` are equivalent. This argument shows that
  inequivalent tuples have infinitely many pairwise inequivalent copies
  (`P0059.exists_copies_not_equiv`). By a general fact about local thorn ranks that are not bounded
  (`FirstOrder.Language.Theory.exists_chain`) the theory is rosy.
* **It has weak elimination of imaginaries** (`P0059.hasWeakEliminationOfImaginaries_theory`). Let
  `C` be the set of the points that are obtained from `a` and are algebraic over the class of `a`.
  By Neumann's lemma there is an equivalent tuple `a₁` that has only points of `C` in common with
  `a`. If some tuple with the same type over `C` were not equivalent to `a`, then there would be
  copies of the model that agree on `a₁`, in which the copies of `a` are pairwise inequivalent. But
  all of them are equivalent to the one copy of `a₁`.
* **It does not have stable Kim-forking over models** (`P0059.not_hasStableKimForkingIn`). Let `M`
  be a model and `p` an element of `M`, let `b` be a point that is isolated from `M`, and let `a` be
  a point in the component of `b` with respect to `p`, at the same position. Then the type of `a`
  over `M` and `b` Kim-forks over `M`, because the members of a Morley sequence lie in different
  components. But a stable formula does not see whether `a` lies in the component of `b`. If its
  truth value depended on how a difference of positions is rounded, then the formula would order a
  sequence. So the truth value does not change if `a` is moved along the line, and far away from `b`
  the point `a` looks like an isolated point (`P0059.realize_iff_of_isStableAt`).

## Differences from the paper

The paper on P0059 is *A rosy NSOP₁ theory that is not simple*.

* The theory is not the theory of the paper, but a variant of it. The paper has two sorts, one for
  parameters and one for points. Here there is only one sort, and every element is both. Also the
  numbers `k` and `n` in the colours and in the functions `mv n` begin with `0` here and with `1` in
  the paper.
* The paper first shows that the theory has weak elimination of imaginaries, and then that there is
  a strict independence relation on `T^eq`. By a theorem of H. Adler such a theory is rosy. Here the
  local thorn ranks are treated directly, and both weak elimination of imaginaries and rosiness
  follow from one statement on copies of a tuple that are not equivalent. The main idea, that small
  shifts add up to large ones, is the same.
* The paper proves NSOP₁ with a criterion of A. Chernikov and N. Ramsey. Here the definition is used
  directly, without monster models.
* The paper derives the statement on stable Kim-forking from the theorem of Miguel-Gómez, and it
  also gives a direct proof (Proposition 7.3). The proof here is the direct one.
* The results of the paper on hyperimaginaries are not formalized, and neither is the remark that
  the theory is not superrosy and not pregeometric.
-/

@[expose] public section

universe w

namespace P0059

open FirstOrder Language Cardinal

/-- **Theorem.** There is a complete theory in a countable language that is NSOP₁ and rosy, but has
the tree property of the second kind, so that it is not simple. -/
theorem exists_isNSOP1_isRosy_not_isSimple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ¬T.IsNTP2 ∧ ¬T.IsSimple :=
  ⟨lang Rounded.line, theory, mk_le_aleph0, isComplete_theory, isNSOP1_theory, isRosy_theory,
    not_isNTP2_theory, not_isSimple_theory⟩

/-- **The theory of the example.** There is a complete theory in a countable language with the
following properties. It has quantifier elimination and weak elimination of imaginaries. It has the
tree property of the second kind, and so it is not simple. It is NSOP₁ and rosy. No monster model of
it, in any universe and for any uncountable cardinal `κ`, has stable Kim-forking over models. -/
theorem exists_theory :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      (Theory.HasQuantifierElimination.{0} T ∧ T.HasWeakEliminationOfImaginaries) ∧
      (¬T.IsNTP2 ∧ ¬T.IsSimple) ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ∀ (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T],
        ℵ₀ < κ → L.IsMonster κ 𝕄 → ¬L.HasStableKimForkingIn 𝕄 κ :=
  ⟨lang Rounded.line, theory, mk_le_aleph0, isComplete_theory,
    ⟨hasQuantifierElimination_theory, hasWeakEliminationOfImaginaries_theory⟩,
    ⟨not_isNTP2_theory, not_isSimple_theory⟩, isNSOP1_theory, isRosy_theory,
    fun _ _ _ _ _ hκ h => not_hasStableKimForkingIn hκ h.isSaturated⟩

/-- The theory of the example has monster models: for every cardinal `κ` there is a model that is
`κ`-saturated and strongly `κ`-homogeneous. -/
theorem exists_isMonster (κ : Cardinal.{w}) :
    ∃ 𝕄 : theory.ModelType.{0, 0, w}, (lang Rounded.line).IsMonster κ 𝕄 :=
  isComplete_theory.1.exists_isMonster κ

/-- **The answer to the question of Kim and d'Elbée**: it is not true that every complete theory
that is NSOP₁ and rosy is simple. -/
theorem not_forall_isNSOP1_isRosy_isSimple :
    ¬∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 → T.IsRosy → T.IsSimple :=
  fun h =>
    let ⟨L, T, _, hT, hN, hR, _, hS⟩ := exists_isNSOP1_isRosy_not_isSimple
    hS (h L T hT hN hR)

end P0059
