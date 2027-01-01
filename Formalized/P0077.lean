module

public import Formalized.P0076
public import Formalized.P0077.Cyclic
public import Formalized.P0077.Reduct
public import Formalized.P0077.Stable

/-!
# P0077: a convexly orderable theory that is not a reduct of a VC-minimal theory

Every VC-minimal theory is convexly orderable, and reducts of convexly orderable theories are
convexly orderable (V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, Arch.
Math. Logic 52 (2013), 743–758, arXiv:1110.4274, Section 2). So every reduct of a VC-minimal theory
is convexly orderable. This is only background. It is not used in the proofs, and it is not
formalized here. V. Guingona (*On definability of types in dependent theories*, Ph.D. thesis,
University of Maryland, 2011, Section 4.2) asked whether the converse holds. Guingona and Laskowski
repeated this question in Section 4 of their paper and added a second one:

1. Is every convexly orderable theory the reduct of a VC-minimal theory?
2. Is every convexly orderable theory weakly VC-minimal?

The answer to both questions is no. For the first question, the example `P0077.theory` is the
complete theory of a structure with two equivalence relations `E₁` and `E₂` and unary predicates
`P₀, P₁, …`. It is stable, convexly orderable and weakly VC-minimal, but it is not the reduct of any
VC-minimal theory. For the second question, the theory of dense cyclic orders is an example
(`Formalized.P0076`). It is the reduct of a VC-minimal theory. So for convexly orderable theories,
neither of the two properties in the questions implies the other.

## The notions in Lean

Languages, theories, models and formulas are those of Mathlib. The following notions are defined in
`Formalized.Common.VCMinimal`. A formula `φ(x; y)` has no parameters, but its instances `φ(x; b)`
may use any parameters `b`.

* Two subsets `A` and `B` of a model are *independent*, `A.Crosses B`, if none of the four sets
  `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ` is empty.
* `T.IsVCMinimal`: there is a family of formulas `φ(x; y)`, where `x` is a single variable, such
  that no two instances of formulas in this family are independent, and every subset of a model that
  is definable with parameters is a Boolean combination of instances of formulas in this family.
* `T.IsWeaklyVCMinimal`: every subset of a model that is definable with parameters is a Boolean
  combination of instances of formulas `φ(x; y)` such that no two instances of the same formula are
  independent.
* `T.IsConvexlyOrderable`: every model has a linear order, which need not be definable, such that
  for every formula `φ(x; y)` in a single variable `x` there is a number `K` for which all instances
  of this formula are unions of at most `K` convex sets.

Guingona and Laskowski state VC-minimality and weak VC-minimality for a monster model of a complete
theory. In Lean these conditions are required in all models in the universe of the language. For a
complete theory this is the same, by compactness and the Löwenheim–Skolem theorem. This is proved in
`Formalized.Common.VCMinimalMonster`. Convex orderability is defined in their paper as here, for all
models. By their Proposition 2.3, a complete theory is convexly orderable if one of its models is.

Stability, `T.IsStable`, is defined in `Formalized.Vendor.PaperLib.ModelTheory.Stability`: no
formula has the order property.

Let `ι` be a map from the symbols of a language `L` to the symbols of a language `L'`, for example
the inclusion if `L'` contains `L`. Then `P0077.IsReduct T ι T'` says that the `L`-theory `T` is the
*reduct* of the `L'`-theory `T'`: a sentence of `L` follows from `T` if and only if it follows from
`T'`. Equivalently for complete theories, some model of `T` can be expanded by new relations,
functions and constants to a model of `T'` (`P0077.isReduct_iff_exists`). For the example, we show
both forms, `P0077.not_isVCMinimal_of_isReduct` and `P0077.not_isVCMinimal_completeTheory`. New
sorts are not allowed: the languages of Mathlib have one sort.

## Main results

* `P0077.main`: there is a complete theory in a countable language that is stable, convexly
  orderable and weakly VC-minimal, but is not the reduct of any VC-minimal theory.
* `P0077.question_one`, `P0077.question_two`: the answers to the two questions.
* `P0077.question_structures`: the answer to the first question for structures. A convexly orderable
  structure need not be the reduct of a structure with a VC-minimal theory. Guingona and Laskowski
  ask this in Section 2 of their paper.
* `P0077.not_isVCMinimal_of_isReduct`: the example is not the reduct of any VC-minimal theory.
* `P0077.not_isVCMinimal_completeTheory`: if a model of the example is expanded by new relations,
  functions and constants, then the theory of the expansion is not VC-minimal.
* `P0077.isStable`, `P0077.isConvexlyOrderable`, `P0077.isWeaklyVCMinimal`: the example is stable,
  convexly orderable and weakly VC-minimal.
* `P0077.exists_reduct`: there is also a complete convexly orderable theory that is the reduct of a
  complete VC-minimal theory, but is not weakly VC-minimal. This is the theory of dense cyclic
  orders.

## The proof

The second question is answered in `Formalized.P0076`. For the first question, the proof follows the
paper on P0077, *A convexly orderable theory that is not a reduct of a VC-minimal theory*. The main
differences are these.

* All indices start from `0`, not from `1`. So `Pᵢ` is the predicate with the index `i + 1` in the
  paper.
* There is no monster model. Compactness is used in one place only, to represent all classes of the
  two equivalence relations uniformly (`Formalized.P0077.Reduct`).
* The combinatorial lemma on directed families of sets (`Formalized.P0077.Directed`) has a shorter
  proof, by induction on the number of sets.
* The definable sets are described by a back-and-forth argument between finite tuples, not by
  automorphisms, and every model is ordered directly (`Formalized.P0077.Tame`).
* Stability is proved by means of the order property and an ultrafilter, not by counting types
  (`Formalized.P0077.Stable`).

To show that the theory of dense cyclic orders is the reduct of a VC-minimal theory, the paper adds
a linear order to the language and uses that the new theory is o-minimal. Here we only add a
constant symbol, and we prove directly that the new theory is VC-minimal
(`Formalized.P0077.Cyclic`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace P0077

/-! ### The first question -/

/-- The theory `P0077.theory` is not the reduct of any VC-minimal theory. -/
theorem not_isVCMinimal_of_isReduct {L' : Language.{u, v}} (ι : lang →ᴸ L') (T' : L'.Theory)
    (h : IsReduct theory ι T') : ¬ T'.IsVCMinimal := by
  refine not_isVCMinimal ι T' (h.isSatisfiable isComplete_theory.1) fun N _ _ _ => ?_
  let := ι.reduct N
  have := h.model N
  exact isMarked N

/-- If a model of `P0077.theory` is expanded by new relations, functions and constants, then the
complete theory of the expansion is not VC-minimal. -/
theorem not_isVCMinimal_completeTheory (N : Type w) [Nonempty N] [lang.Structure N] [N ⊨ theory]
    {L' : Language.{u, v}} (ι : lang →ᴸ L') [L'.Structure N] [ι.IsExpansionOn N] :
    ¬ (L'.completeTheory N).IsVCMinimal :=
  not_isVCMinimal_of_isReduct ι _
    (isReduct_of_model isComplete_theory (completeTheory.isComplete L' N) N)

/-- The language of the example has countably many symbols. -/
instance : Countable lang.Symbols := by
  have h : Function.Injective fun r : Σ n, Rel n => match r with
      | ⟨_, .eqv₁⟩ => 0
      | ⟨_, .eqv₂⟩ => 1
      | ⟨_, .mark i⟩ => i + 2 := by
    rintro ⟨_, _ | _ | i⟩ ⟨_, _ | _ | j⟩ h <;> simp_all
  have : Countable (Σ n, lang.Relations n) := h.countable
  have : IsEmpty (Σ n, lang.Functions n) := ⟨fun f => f.2.elim⟩
  exact inferInstanceAs (Countable ((Σ n, lang.Functions n) ⊕ Σ n, lang.Relations n))

/-- **Main theorem.** There is a complete theory in a countable language that is stable, convexly
orderable and weakly VC-minimal, but is not the reduct of any VC-minimal theory. -/
theorem main : ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧
    T.IsComplete ∧ T.IsStable ∧ T.IsConvexlyOrderable ∧ T.IsWeaklyVCMinimal ∧
      ∀ (L' : Language.{u, v}) (ι : L →ᴸ L') (T' : L'.Theory),
        IsReduct T ι T' → ¬ T'.IsVCMinimal :=
  ⟨lang, theory, inferInstance, isComplete_theory, isStable, isConvexlyOrderable, isWeaklyVCMinimal,
    fun _ => not_isVCMinimal_of_isReduct⟩

/-- **The answer to the first question** of Guingona and Laskowski: it is not true that every
complete convexly orderable theory is the reduct of a complete VC-minimal theory. -/
theorem question_one : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
    T.IsComplete → T.IsConvexlyOrderable →
      ∃ (L' : Language.{u, v}) (ι : L →ᴸ L') (T' : L'.Theory),
        T'.IsComplete ∧ T'.IsVCMinimal ∧ IsReduct T ι T' := fun h =>
  let ⟨_, ι, T', _, h₁, h₂⟩ := h lang theory isComplete_theory isConvexlyOrderable
  not_isVCMinimal_of_isReduct ι T' h₂ h₁

/-- **The answer to the first question for structures**: it is not true that every convexly
orderable structure `M` can be expanded by new relations, functions and constants to a structure
with a VC-minimal theory. -/
theorem question_structures : ¬ ∀ (L : Language.{0, 0}) (M : Type) [Nonempty M] [L.Structure M],
    L.IsConvexlyOrderable M →
      ∃ (L' : Language.{u, v}) (ι : L →ᴸ L') (_ : L'.Structure M),
        ι.IsExpansionOn M ∧ (L'.completeTheory M).IsVCMinimal := fun h =>
  let ⟨_, ι, _, _, h'⟩ := h lang Point (isConvexlyOrderable Point)
  not_isVCMinimal_completeTheory Point ι h'

/-! ### The second question -/

/-- **The answer to the second question** of Guingona and Laskowski: it is not true that every
complete convexly orderable theory is weakly VC-minimal. The example is the theory of dense cyclic
orders. -/
theorem question_two : ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
    T.IsComplete → T.IsConvexlyOrderable → T.IsWeaklyVCMinimal :=
  P0076.question_convexlyOrderable

open P0076 in
/-- There is a complete convexly orderable theory that is the reduct of a complete VC-minimal theory
in a larger language, but is not weakly VC-minimal: the theory of dense cyclic orders. It becomes
VC-minimal if one adds a constant symbol to the language. Together with `P0077.main` this shows that
for convexly orderable theories, neither of the two properties in the questions implies the
other. -/
theorem exists_reduct : ∃ (L : Language.{0, 0}) (T : L.Theory),
    T.IsComplete ∧ T.IsConvexlyOrderable ∧ ¬ T.IsWeaklyVCMinimal ∧
      ∃ (L' : Language.{0, 0}) (ι : L →ᴸ L') (T' : L'.Theory), ι.Injective ∧
        T'.IsComplete ∧ T'.IsVCMinimal ∧ IsReduct T ι T' :=
  ⟨cyclicLang, denseCyclicOrder, isComplete_denseCyclicOrder, isConvexlyOrderable_denseCyclicOrder,
    not_isWeaklyVCMinimal_denseCyclicOrder, pointedCyclicLang, cyclicInclusion, pointedCyclicOrder,
    lhomWithConstants_injective _ _, isComplete_pointedCyclicOrder, isVCMinimal_pointedCyclicOrder,
    isReduct_pointedCyclicOrder⟩

end P0077
