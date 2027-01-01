module

public import Formalized.P0029

/-!
# Recursively saturated models of Peano arithmetic without full satisfaction classes

The theorems of `P0029.Challenge` with their proofs. They are proved in `Formalized.P0029`. The
definitions come from `Formalized.Common.PeanoMathlib.Defs` and from `Formalized.P0029.Defs`. The
comparison of the two files checks that the definitions there and those in `P0029.Challenge` are the
same.
-/

@[expose] public section

open FirstOrder
open scoped Cardinal

namespace P0029

/-- **The answer to the question of Kotlarski, Krajewski and Lachlan** (S. T. Smith). There is an
uncountable recursively saturated model of Peano arithmetic that has no full satisfaction class. It
has `ℵ₁` elements. -/
theorem exists_model_without_satisfactionClass :
    ∃ (N : Type) (_ : PA.Model N), PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
      ¬∃ S : Set N, PA.IsFullSatisfactionClass S :=
  answer

/-- **Every countable recursively saturated model** `M` of Peano arithmetic has an elementary end
extension `N` that is recursively saturated, has `ℵ₁` elements and has no full satisfaction class.
Here "end extension" means that the image of `M` is an initial segment of `N`. Moreover, every
element of `N` has only countably many predecessors. -/
theorem exists_endExtension_without_satisfactionClass (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) :
    ∃ (N : Type) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N), (∀ x y, y < j x → y ∈ Set.range j) ∧
      (∀ a : N, (Set.Iio a).Countable) ∧ PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
        ¬∃ S : Set N, PA.IsFullSatisfactionClass S :=
  exists_endExtension M hM

/-- **The theorem of Kotlarski, Krajewski and Lachlan.** Every countable recursively saturated model
of Peano arithmetic has a full satisfaction class. -/
theorem exists_satisfactionClass_of_countable (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) : ∃ S : Set M, PA.IsFullSatisfactionClass S :=
  exists_isFullSatisfactionClass M hM

/-- **The theorem of Smith** (*Nonstandard definability*, Theorem 2.10). Every model `M` of Peano
arithmetic with a full satisfaction class has an undefinable class. This is a set `X` of elements of
`M` that is not definable with parameters, although for every `b` in `M` the set of all `x < b` in
`X` is definable with parameters. -/
theorem exists_undefinable_class_of_satisfactionClass {M : Type*} [PA.Model M] {S : Set M}
    (hS : PA.IsFullSatisfactionClass S) :
    ∃ X : Set M, (∀ b : M, (Set.univ : Set M).Definable₁ PA.lang (X ∩ Set.Iio b)) ∧
      ¬(Set.univ : Set M).Definable₁ PA.lang X :=
  exists_undefinable_class hS

end P0029
