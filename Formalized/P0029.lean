module

public import Formalized.P0029.Defs
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Aleph
import Formalized.Common.PeanoMathlib.Existence
import Formalized.P0029.Countable
import Formalized.P0029.Model
import Formalized.P0029.Sanity
import Formalized.P0029.Transfer

/-!
# P0029: recursively saturated models without full satisfaction classes

Let `M` be a model of Peano arithmetic. A *full satisfaction class* on `M` is a set of sentences in
the sense of `M`, with names for the elements of `M`, that satisfies Tarski's inductive conditions
for truth for all such sentences, including those of nonstandard length. Every countable recursively
saturated model has a full satisfaction class. This is a theorem of H. Kotlarski, S. Krajewski and
A. H. Lachlan, *Construction of satisfaction classes for nonstandard models*, Canad. Math. Bull. 24
(1981), 283–293 (https://doi.org/10.4153/CMB-1981-045-3). On page 284 they ask whether there is an
uncountable recursively saturated model without a full satisfaction class.

The answer is yes (`P0029.answer`). It is due to S. T. Smith, *Nonstandard definability*, Ann. Pure
Appl. Logic 42 (1989), 21–43 (https://doi.org/10.1016/0168-0072(89)90064-X). By Theorem 2.10 of this
paper, every model with a full satisfaction class has an undefinable class: an undefinable set `X`
of elements such that all sets `{x ∈ X | x < b}` are definable. And there are uncountable
recursively saturated models without undefinable classes, by M. Kaufmann, *A rather classless
model*, Proc. Amer. Math. Soc. 62 (1977), 330–333
(https://doi.org/10.1090/s0002-9939-1977-0476498-7), if Jensen's principle `◇` is true, and by
S. Shelah, *Models with second order properties. II. Trees with no undefined branches*, Ann. Math.
Logic 14 (1978), 73–87 (https://doi.org/10.1016/0003-4843(78)90009-8), Theorem 6, without this
hypothesis.

## The notions in Lean

The statements use the notions of Mathlib. The definitions are in `Formalized.P0029.Defs` and in
`Formalized.Common.PeanoMathlib.Defs`.

* `PA.Model M` says that `M` is a model of Peano arithmetic, and `PA.lang` is the language with the
  symbols `0`, `1`, `+`, `·` and `<`.
* `PA.IsRecursivelySaturated M`: let `p` be a recursive set of formulas in one variable with
  finitely many parameters from `M`. If every finite subset of `p` is satisfied by an element of
  `M`, then one element of `M` satisfies all formulas in `p`.
* `PA.IsFullSatisfactionClass S`: the set `S` is a full satisfaction class on `M`. The formulas are
  built from the atomic formulas `s = t`, `s + t = u` and `s · t = u`, where `s`, `t` and `u` are
  variables or names, with `¬`, `∨` and `∃`. The file `Formalized.P0029.Sanity` contains some tests
  of this definition.

The models in the theorems belong to `Type`, except in Smith's theorem. This is no restriction for
countable models and for models with `ℵ₁` elements.

## Main results

* `P0029.answer`: there is a recursively saturated model with `ℵ₁` elements that has no full
  satisfaction class.
* `P0029.exists_endExtension`: every countable recursively saturated model `M` has an elementary end
  extension of this kind, in which moreover every element has only countably many predecessors.
* `P0029.exists_elementarilyEquivalent`: every completion of Peano arithmetic has such a model.
* `P0029.exists_isFullSatisfactionClass`: the theorem of Kotlarski, Krajewski and Lachlan for
  countable models. So the answer is different for countable and for uncountable models.
* `P0029.exists_undefinable_class`: Smith's theorem.

## The proof

In the place of undefinable classes in general we consider *fast classes* (`P0029.IsFastClass`).
Such a class `X` consists of pairs `⟪u, w⟫`. Every bounded part of `X` is definable, for every `u`
there is a pair `⟪u, w⟫` in `X`, and for all these pairs `w` is larger than every element that is
definable from `u`. A fast class is not definable (`P0029.IsFastClass.not_definable`).

* *A nonstandard model with a full satisfaction class `S` has a fast class*
  (`Formalized.P0029.FastClass`). This is a form of Smith's theorem. The proof follows R. Kossak and
  B. Wcisło, *Disjunctions with stopping conditions*, Bull. Symb. Log. 27 (2021)
  (https://arxiv.org/abs/1810.07437), Sections 3 to 5. Every formula `γ` in the sense of `M` with
  one free variable defines with `S` a set of elements of `M`. We want this set to be a fast class,
  which means that it has a certain sequence of properties. From `γ` one obtains a formula `γ'` that
  has at least one more of these properties: `γ'` has the first property that `γ` does not have, and
  all earlier ones. If one repeats this a nonstandard number of times, then one of the formulas has
  all properties, because otherwise there would be an infinite descending sequence of natural
  numbers.
* *The syntax* (`Formalized.P0029.Syntax`, `Formalized.P0029.Evaluate`). For this we need some
  syntax in `M`: a definable function for the substitution, and the fact that `S` is right about all
  standard formulas.
* *The good cut* (`Formalized.P0029.GoodCut`). Every countable recursively saturated model `M` has a
  proper initial segment `C` that is an elementary submodel isomorphic to `M` and has the following
  property: no element of `M` codes a fast class of `C`. We construct `C` from an increasing
  sequence `a₀ < a₁ < …` and a decreasing sequence `b₀ ≥ b₁ ≥ …` such that `aₙ₊₁` and `bₙ` are
  larger than all elements that are definable from `aₙ`. In the `n`-th step we take the `n`-th
  element `s` of `M` and the least `w` such that `⟪aₙ, w⟫` belongs to the set that is coded by `s`.
  If `w` is larger than all elements that are definable from `aₙ`, then we choose `bₙ₊₁ ≤ w`, so
  that `w` does not belong to `C`.
* *The chain* (`Formalized.P0029.Chain`, `Formalized.P0029.Model`). We repeat the extension of `C`
  to `M` along the ordinal number `ω₁`. The union `N` is recursively saturated. Suppose that `N` has
  a fast class `X`, and choose for every `u` in `N` a partner `w` with `⟪u, w⟫ ∈ X`. Then one of the
  copies of `C` in `N` is closed under this function. A bounded part of `X` contains all pairs in
  `X` with entries from this copy. It is coded by an element of the corresponding copy of `M`, a
  contradiction.

So the second half shows less than the theorems of Kaufmann and Shelah, which are about all
undefinable classes, and it needs neither `◇` nor an absoluteness theorem.

The theorem of Kotlarski, Krajewski and Lachlan (`Formalized.P0029.Countable`) is proved with the
method of A. Enayat and A. Visser. The general theorem `P0026.exists_isFullTruth` of our library
contains this method.

No theorem from the literature is used as a hypothesis.
-/

@[expose] public section

open scoped FirstOrder Cardinal

namespace P0029

/-- **Countable models have uncountable end extensions without full satisfaction classes.** Every
countable recursively saturated model `M` of Peano arithmetic has an elementary end extension `N`
with `ℵ₁` elements that is recursively saturated and has no full satisfaction class. Moreover, every
element of `N` has only countably many predecessors. -/
theorem exists_endExtension (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) :
    ∃ (N : Type) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N), (∀ x y, y < j x → y ∈ Set.range j) ∧
      (∀ a : N, (Set.Iio a).Countable) ∧ PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
        ¬∃ S : Set N, PA.IsFullSatisfactionClass S := by
  obtain ⟨N, hN, j, hj, hcount, hcard, hsat, hfast⟩ := exists_model hM
  refine ⟨N, hN, j, hj, hcount, hsat, hcard, fun ⟨S, hS⟩ ↦ ?_⟩
  have := PA.models_peano N
  obtain ⟨b, hb⟩ := exists_exceeds ((PA.isRecursivelySaturated_iff N).mp hsat) 0
  obtain ⟨X, hX⟩ := exists_isFastClass_of_isFullSatisfactionClass
    ⟨b, (PA.isNonstandardElement_iff b).mp hb.isNonstandardElement⟩ hS
  exact hfast X hX

/-- **Every completion of Peano arithmetic** has a recursively saturated model with `ℵ₁` elements
that has no full satisfaction class: every model `K` has the same theory as such a model. -/
theorem exists_elementarilyEquivalent (K : Type) [PA.Model K] :
    ∃ (N : Type) (_ : PA.Model N), (K ≅[PA.lang] N) ∧ PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
      ¬∃ S : Set N, PA.IsFullSatisfactionClass S := by
  obtain ⟨M, hM, hMc, hMsat, hKM⟩ := PA.exists_countable_isRecursivelySaturated K
  obtain ⟨N, hN, j, -, -, hsat, hcard, hS⟩ := exists_endExtension M hMsat
  exact ⟨N, hN, hKM.trans j.elementarilyEquivalent, hsat, hcard, hS⟩

/-- **The answer to the question of Kotlarski, Krajewski and Lachlan** (S. T. Smith). There is an
uncountable recursively saturated model of Peano arithmetic that has no full satisfaction class. It
has `ℵ₁` elements. -/
theorem answer : ∃ (N : Type) (_ : PA.Model N), PA.IsRecursivelySaturated N ∧ #N = ℵ₁ ∧
    ¬∃ S : Set N, PA.IsFullSatisfactionClass S := by
  have : PA.Model ℕ := PA.modelOfPeano ℕ
  obtain ⟨N, hN, -, h⟩ := exists_elementarilyEquivalent ℕ
  exact ⟨N, hN, h⟩

/-- **The theorem of Kotlarski, Krajewski and Lachlan.** Every countable recursively saturated model
of Peano arithmetic has a full satisfaction class. -/
theorem exists_isFullSatisfactionClass (M : Type) [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) : ∃ S : Set M, PA.IsFullSatisfactionClass S := by
  have := PA.models_peano M
  obtain ⟨S, hS⟩ := exists_isSat ((PA.isRecursivelySaturated_iff M).mp hM)
  exact ⟨S, isFullSatisfactionClass_iff.mpr hS⟩

/-- **Smith's theorem** (S. T. Smith, *Nonstandard definability*, Theorem 2.10). Every model `M` of
Peano arithmetic with a full satisfaction class has an undefinable class. This is a set `X` of
elements of `M` that is not definable with parameters, although for every `b` in `M` the set of all
`x < b` in `X` is definable with parameters. -/
theorem exists_undefinable_class {M : Type*} [PA.Model M] {S : Set M}
    (hS : PA.IsFullSatisfactionClass S) :
    ∃ X : Set M, (∀ b : M, (Set.univ : Set M).Definable₁ PA.lang (X ∩ Set.Iio b)) ∧
      ¬(Set.univ : Set M).Definable₁ PA.lang X :=
  exists_undefinable hS

end P0029
