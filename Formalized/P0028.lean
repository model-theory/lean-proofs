module

public import Formalized.P0028.Arithmetic
public import Formalized.P0028.Lofty
public import Formalized.P0028.Model
public import Formalized.P0028.Sanity
public import Formalized.P0028.Simple

/-!
# P0028: a lofty model of arithmetic without a recursively saturated simple extension

Let `M` be a nonstandard model of Peano arithmetic, and consider the recursive sets `p` of formulas
in one variable with finitely many parameters from `M` such that every finite subset of `p` is
satisfied by an element of `M`. The model `M` is *recursively saturated* if for each such `p` one
element of `M` satisfies all formulas in `p`. It is *`e`-lofty*, for an element `e` of `M`, if for
each such `p` there is a definable set `R` that has exactly `e` elements in the sense of `M`, such
that every finite subset of `p` is satisfied by an element of `R`. It is *lofty* if it is `e`-lofty
for some `e`. An elementary extension of `M` is *simple* if it is generated over `M` by one element.

M. Kaufmann and J. H. Schmerl ask in *Saturation and simple extensions of models of Peano
arithmetic*, Ann. Pure Appl. Logic 27 (1984), Section 7, whether every lofty model has a simple
elementary extension that is recursively saturated. The answer is yes for models of countable
cofinality. R. Kossak and J. H. Schmerl ask in *The Structure of Models of Peano Arithmetic* (2006),
Chapter 12, Question 16, whether there is an `ω₁`-like lofty model that is not recursively
saturated.

The theorem `P0028.main` answers both questions: every completion of Peano arithmetic has an
`ω₁`-like model that is `e`-lofty for every nonstandard `e`, but is not recursively saturated and
has no recursively saturated simple elementary extension. So the answer to the first question is no,
and the answer to the second question is yes (`P0028.exists_lofty`).

## The notions in Lean

Theories, models and provability are taken from the library Foundation. Recursive saturation and
nonstandard elements are taken from the library AlphaCentauri. The other notions are defined in
`Formalized.P0028.Defs`. The theorems in `Formalized.P0028.Sanity` compare them with the usual
notions and show that they are not trivial.

* `ℒₒᵣ` is the language with the symbols `0`, `1`, `+`, `·`, `=` and `<`. A type `M` with these
  operations and a relation `<` (`ORingStructure M`) is a structure for this language, in which `=`
  means equality, and `M↓[ℒₒᵣ] ⊧* T` says that it is a model of the theory `T`.
* `𝗣𝗔` consists of the axioms of a discretely ordered commutative semiring and of the induction
  axioms for all formulas of the language, with parameters. A completion of Peano arithmetic is a
  theory `T` that is consistent, complete, and proves all axioms of `𝗣𝗔`.
* `IsNonstandardElement e`: the element `e` is larger than all numerals.
* `P0028.IsOmegaOneLike M`: the model `M` has `ℵ₁` elements, but only countably many elements below
  every element.
* `P0028.IsLofty e`: the model is `e`-lofty. The set `R` has exactly `e` elements in the sense of
  `M` if there is a bijection from the set of all `i < e` onto `R` that is definable with parameters
  (`P0028.HasCard`). For every set `R` there is at most one such `e` (`P0028.HasCard.unique`).
* `RecursivelySaturated ℒₒᵣ M`: the model `M` is recursively saturated. This definition allows
  formulas in any finite number of variables. For models of Peano arithmetic this is the same as
  recursive saturation for formulas in one variable, because finite tuples have codes
  (`P0028.recursivelySaturated_iff`).
* `P0028.CodesTheory M`: some element of `M` codes, as a finite set in the sense of `M`, a set that
  contains the Gödel number of a sentence if and only if this sentence is true in `M`. Every
  recursively saturated model has this property (`P0028.codesTheory_of_recursivelySaturated`).
* `P0028.IsSimpleExtension j`: the map `j : M → N` is an elementary embedding, and there is an
  element `w` of `N` such that no proper elementary submodel of `N` contains `w` and the image of
  `M`. This means that every element of `N` is definable from `w` and finitely many elements of `M`
  (`P0028.isSimpleExtension_iff`).

All models lie in `Type`. A simple extension of `M` has as many elements as `M`, so this is no
restriction for the last part of the theorem.

## The proof

Peano arithmetic is replaced by a complete theory `T` in a countable language with symbols for all
Skolem functions, and only a few properties of `T` are used (`P0028.IsArithmetic` in
`Formalized.P0028.Basic`). For such a theory `P0028.IsArithmetic.exists_model` in
`Formalized.P0028.Model` gives an `ω₁`-like model `M` with two properties. It does not code a given
set `S` of natural numbers, provided that `S` is not definable without parameters. For every `a` and
every nonstandard `e` there is a sequence in `M` whose first `e` entries contain all elements that
are definable from `a`. The model is constructed as follows.

* `Formalized.P0028.Homogeneous`: a countable model `K` that is generated by order indiscernibles
  `c q`, for `q ∈ ℚ`. The elements `c q` with `q < 0` generate a proper initial segment `K₀` of `K`.
  Every finite subset of `K` can be moved into `K₀` by an automorphism of `K` that fixes all
  elements up to a given element of `K₀`.
* `Formalized.P0028.Conditions`, `Formalized.P0028.GenericSpace`, `Formalized.P0028.GenericPair`:
  for all `b` and all nonstandard `e` in `K` we add to `K` the code of a sequence whose first `e`
  entries contain all elements of `K` below `b`. By Baire's theorem the new elements can be chosen
  generically.
* `Formalized.P0028.GenericModel`, `Formalized.P0028.CoverPair`: let `A` be the part of this
  extension that is generated by `K₀` and by the new elements for `b, e ∈ K₀`. With the
  automorphisms of `K` one sees that the pair `(A,K₀)` has a proper elementary end extension. So it
  satisfies the collection scheme.
* `Formalized.Common.EndExtension`, `Formalized.P0028.Model`: by a theorem of Keisler, the pair
  `(A,K₀)` has an elementary end extension that is `ω₁`-like. Its first component is `M`.

The theorem follows in three steps.

* `Formalized.P0028.SkolemLanguage` and `Formalized.P0028.Arithmetic`: the completions of Peano
  arithmetic give such theories. For `S` we take the set of the Gödel numbers of the true sentences.
  It is not definable, by Tarski's theorem.
* `Formalized.P0028.Lofty`: the property of the sequences implies that `M` is `e`-lofty.
* `Formalized.P0028.Simple`: if an `ω₁`-like model is recursively saturated, or if it has a
  recursively saturated simple elementary extension, then it codes its theory. But `M` does not.

## Differences from the paper

The proof follows the paper on P0028, *Lofty models of Peano arithmetic without recursively
saturated simple extensions*. It differs from the paper in the following points.

* In the paper the new elements code sets with at most `e` elements. Here they code sequences, and
  only the entries at the places `i < e` are used. So numbers of elements occur only in the last
  step (`P0028.exists_hasCard`).
* The unbounded sets of Lemma 3.2 are defined without codes of sequences of truth values
  (`Formalized.P0028.HomogeneousThin`).
* A condition is defined by its solutions in `K`, so Lemma 4.1 is not needed. The points of the
  space of generic extensions are ultrafilters and not complete theories
  (`Formalized.P0028.GenericSpace`).
* Keisler's theorem is derived from the omitting types theorem. The `ω₁`-like model comes from
  Zorn's lemma inside an `ℵ₁`-saturated model, and not from a chain of length `ω₁`
  (`Formalized.Common.EndExtension`).
* Lemma 9.2 is proved by a diagonal argument with truth tables (`Formalized.P0028.SimpleBound`). The
  formulas `P n` of Lemma 9.3 are defined without prenex normal forms
  (`Formalized.P0028.SimpleTruth`). The last step in the proof of Theorem 9.1 uses overspill in the
  place of a recursion in `M` (`Formalized.P0028.Tables`).

Section 10 of the paper, about larger cardinals in the place of `ω₁`, and the remarks in Section 11
are not formalized. The positive answer for models of countable cofinality, which is mentioned
above, is not proved here either.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028

/-- Every completion of Peano arithmetic has an `ω₁`-like model `M` that is `e`-lofty for every
nonstandard `e ∈ M`, does not code its theory, is not recursively saturated, and has no recursively
saturated simple elementary extension.

The proof does not use that `T` is complete. The hypothesis is there because the theorem is about
completions. Without it the theorem would not say more, because every consistent theory has a
completion. -/
theorem main (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] [Entailment.Consistent T] [Entailment.Complete T] :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔), M↓[ℒₒᵣ] ⊧* T ∧ IsOmegaOneLike M ∧
      (∀ e : M, IsNonstandardElement e → IsLofty e) ∧ ¬ CodesTheory M ∧
      ¬ RecursivelySaturated ℒₒᵣ M ∧
      ∀ (N : Type) [ORingStructure N] (j : M → N), IsSimpleExtension j →
        ¬ RecursivelySaturated ℒₒᵣ N := by
  -- a model `M₀` of `T`
  have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔) inferInstance
  obtain ⟨M₀, _, hT, -⟩ :=
    exists_countermodel_of_unprovable (Entailment.Consistent.not_bot (𝓢 := T))
  have : M₀↓[ℒₒᵣ] ⊧* 𝗣𝗔 := models_of_subtheory hT
  -- the model `M` for the language with Skolem functions, and its structure as a model of `𝗣𝗔`
  obtain ⟨M, _, _, _, _, hcard, hIio, hcodes, hcover⟩ :=
    (isArithmetic M₀).exists_model (S := trueCodes M₀) (not_definesTrace_trueCodes M₀)
  obtain ⟨_, _, rfl, rfl, hσ⟩ := exists_oRingStructure_linearOrder (M₀ := M₀) (M := M)
  -- its properties
  have hM : IsOmegaOneLike M := ⟨hcard, hIio⟩
  have hM' : ¬ CodesTheory M := fun h ↦ hcodes (h.codes_of_iff hσ)
  refine ⟨M, inferInstance, inferInstance, ?_, hM, fun e he ↦ ?_, hM',
    fun h ↦ hM' (codesTheory_of_recursivelySaturated h),
    fun N _ j hj h ↦ hM' (codesTheory_of_isSimpleExtension hM hj h)⟩
  · exact models_theory_iff.mpr fun σ h ↦ (hσ σ).mpr (models_theory_iff.mp hT σ h)
  · refine isLofty_of_forall_exists appSymb fun a ↦ hcover a e ?_
    rw [isStandard_iff]
    rintro ⟨n, rfl⟩
    simpa using he n

/-- An `ω₁`-like model of Peano arithmetic has a nonstandard element. -/
theorem IsOmegaOneLike.exists_isNonstandardElement {M : Type} [ORingStructure M]
    [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hM : IsOmegaOneLike M) : ∃ e : M, IsNonstandardElement e := by
  by_contra! h
  have : Countable M := Set.countable_univ_iff.mp <|
    (Set.countable_range (Nat.cast : ℕ → M)).mono fun x _ ↦ by
      simpa [isNonstandardElement_iff_not_mem_range] using h x
  exact (Cardinal.aleph0_lt_aleph_one.trans_eq hM.1.symm).not_ge Cardinal.mk_le_aleph0

/-- **The answers to the two questions.** There is an `ω₁`-like model of Peano arithmetic that is
`e`-lofty for a nonstandard element `e`, but is not recursively saturated and has no recursively
saturated simple elementary extension. -/
theorem exists_lofty :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔), IsOmegaOneLike M ∧
      (∃ e : M, IsNonstandardElement e ∧ IsLofty e) ∧ ¬ RecursivelySaturated ℒₒᵣ M ∧
      ∀ (N : Type) [ORingStructure N] (j : M → N), IsSimpleExtension j →
        ¬ RecursivelySaturated ℒₒᵣ N := by
  have : Entailment.Consistent 𝗧𝗔 := inferInstance
  have : Entailment.Complete 𝗧𝗔 := ⟨fun σ ↦ by simp [TA.provable_iff, em]⟩
  obtain ⟨M, _, _, -, hM, hlofty, -, hsat, hsimple⟩ := main 𝗧𝗔
  obtain ⟨e, he⟩ := hM.exists_isNonstandardElement
  exact ⟨M, inferInstance, inferInstance, hM, ⟨e, he, hlofty e he⟩, hsat, hsimple⟩

end P0028
