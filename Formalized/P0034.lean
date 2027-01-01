module

public import Formalized.P0034.Existence

/-!
# P0034: the fixed points of an automorphism of a model of Peano arithmetic

Let `M` be a countable recursively saturated model of Peano arithmetic in which `ℕ` is a strong cut.
Is there, for every elementary submodel `M₀` of `M`, an automorphism of `M` whose fixed-point set is
isomorphic to `M₀`? This is a conjecture of J. H. Schmerl. It is Question 9 in R. Kossak and
J. H. Schmerl, *The Structure of Models of Peano Arithmetic*, 2006.

The answer is yes (`P0034.answer`). This is Theorem 4.2.1 of A. Enayat, *Automorphisms of models of
arithmetic: a unified view*, Ann. Pure Appl. Logic 145 (2007), 16–36
(https://doi.org/10.1016/j.apal.2006.05.013). J. H. Schmerl, *Fixed sets of automorphisms of
countable, arithmetically saturated structures*, 2026 (arXiv:2605.20522), states a more general
theorem, for all countable arithmetically saturated structures in a finite language. These files are
about models of Peano arithmetic only, and the proof is another one.

## The notions in Lean

The statements use the notions of Mathlib. Two of them are defined in `Formalized.P0034.Defs`, the
others in `Formalized.Common.PeanoMathlib.Defs`.

* `PA.Model M` says that `M` is a model of Peano arithmetic, and `PA.lang` is the language with the
  symbols `0`, `1`, `+`, `·` and `<`.
* `PA.IsRecursivelySaturated M`: let `p` be a recursive set of formulas in one variable with
  finitely many parameters from `M`. If every finite subset of `p` is satisfied by an element of
  `M`, then one element of `M` satisfies all formulas in `p`.
* `PA.IsStrongCut I`: the set `I` is a cut of `M`, and for every function `f` that is definable with
  parameters there is an element `c` above `I` such that for every `i` in `I` the value `f i` either
  belongs to `I` or is larger than `c`. The set of the standard numbers is
  `Set.range ((↑) : ℕ → M)`.
* `PA.lang.ElementarySubstructure M` consists of the elementary submodels of `M`.
* `RingAut M` is the group of all bijections from `M` to `M` that preserve `+` and `·`. They also
  preserve `0`, `1` and the order. So this is the automorphism group of the model.
* `PA.fixedPoints f` is the set of all fixed points of `f`, with the structure of `M`, and
  `M₀ ≃[PA.lang] PA.fixedPoints f` is the type of all isomorphisms from `M₀` to it.

A countable recursively saturated model of Peano arithmetic in which `ℕ` is a strong cut is usually
called arithmetically saturated. All models lie in `Type`. Every countable model is isomorphic to
one of these, so this is no restriction.

## Main results

* `P0034.answer`: the answer to the question.
* `P0034.exists_elementaryEmbedding`: a slightly more precise form. There is an elementary embedding
  of `M₀` into `M` whose image is the set of all fixed points of an automorphism.
* `P0034.isElementary_fixedPoints`: conversely, the fixed points of every automorphism form an
  elementary submodel. So the fixed-point sets of the automorphisms of `M` are, up to isomorphism,
  exactly the elementary submodels of `M`.
* `P0034.exists_countable_model` (in `Formalized.P0034.Existence`): every completion of Peano
  arithmetic has a model that satisfies the hypotheses.

## The proof

The idea is that of an iterated ultrapower along the ordered set `ℤ`: the shift of `ℤ` acts on it,
and only the elements of the original model are fixed. We take the iterated ultrapower of `M₀` with
respect to an ultrafilter on `ℕ` and to those functions that are coded in `M`. Then it is
isomorphic to `M`. The files do not construct this model. They work with the functions.

* *The ultrafilter* (`Formalized.P0034.Ultrafilter`). Since `ℕ` is a strong cut, there is a
  nonprincipal ultrafilter `D` on `ℕ` with the following property: if a sequence of sets is coded in
  `M`, then the set of the indices of those sets that belong to `D` is coded in `M`. We construct
  `D` in countably many steps. In every step we have an infinite coded set `Z` and a coded sequence
  of sets, and we need an infinite coded subset of `Z` that is almost contained in each set of the
  sequence or almost disjoint from it. For this we take a small nonstandard element `e` of a
  definable set that extends `Z`, and choose standard elements that belong to the same of the first
  sets as `e` does. The strong cut gives the bound below which `e` has to lie.
* *Coded functions* (`Formalized.P0034.Limits`, `Formalized.P0034.Functions`). Let `Ω` be the set of
  all functions `ω : ℤ → ℕ`, with the iterated ultrafilter of `D`
  (`Formalized.Common.IteratedUltrafilter`). We consider the functions `f` from `Ω` to `M₀` that
  depend on finitely many coordinates of `ω` and are coded in `M`. The set of all formulas that
  almost all values of `f` satisfy is coded in `M`. So by recursive saturation some element of `M`
  satisfies exactly these formulas.
* *Back and forth* (`Formalized.P0034.Functions`, `Formalized.P0034.Main`). In this way the elements
  of `M` correspond to the functions `f`, if we identify functions that are equal almost everywhere.
  For the direction from `M` to the functions we need a function whose values satisfy more and more
  of countably many formulas. It uses a new coordinate `r` below all others and satisfies the first
  `ω(r)` formulas.
* *The automorphism* (`Formalized.P0034.Shift`, `Formalized.P0034.Main`). The shift of `ℤ` maps the
  functions `f` to functions of the same kind and preserves all types. So it gives an automorphism
  of `M`. If a function `f` does not change under the shift, then it does not change under many
  shifts, which move its coordinates above the old ones, and so it is constant almost everywhere.
  Its value is an element of `M₀`.
* *The notions of Mathlib* (`Formalized.P0034.Transfer`). Our library on models of Peano arithmetic
  uses the formulas of the library Foundation. This file contains the passage.

No theorem from the literature is used as a hypothesis.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0034

/-- **Fixed points.** Let `M` be a countable recursively saturated model of Peano arithmetic in
which `ℕ` is a strong cut, and let `M₀` be an elementary submodel of `M`. Then there are an
automorphism `f` of `M` and an elementary embedding `e` of `M₀` into `M` whose image is the set of
all fixed points of `f`. -/
theorem exists_elementaryEmbedding {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ (f : RingAut M) (e : M₀ ↪ₑ[PA.lang] M), Set.range e = {x | f x = x} := by
  have := PA.models_peano M
  obtain ⟨g, hg, e, he, hfix⟩ := exists_aut (C := (M₀ : Set M))
    ((PA.isRecursivelySaturated_iff M).mp hM) (isStrong_of_isStrongCut hN) (scl_coe_subset M₀)
  refine ⟨⟨g, hg.2, hg.1⟩, ⟨e, fun n φ x ↦ ?_⟩, Set.ext fun y ↦ (hfix y).symm⟩
  obtain ⟨ψ, rfl⟩ := PA.toFormula_surjective (ξ := Fin n) (n := 0) φ
  exact ((PA.eval_bindVars ψ _).symm.trans ((he _ x).trans (PA.eval_bindVars ψ _))).trans
    (M₀.subtype.map_formula _ x)

/-- **The answer to the question** (A. Enayat, Theorem 4.2.1). Let `M` be a countable recursively
saturated model of Peano arithmetic in which `ℕ` is a strong cut. For every elementary submodel `M₀`
of `M` there is an automorphism `f` of `M` such that the fixed-point set of `f` is isomorphic to
`M₀`. -/
theorem answer {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ f : RingAut M, Nonempty (M₀ ≃[PA.lang] PA.fixedPoints f) := by
  obtain ⟨f, e, he⟩ := exists_elementaryEmbedding hM hN M₀
  have h : e.toEmbedding.toHom.range = PA.fixedPoints f := SetLike.coe_injective <| by
    rw [Hom.range_coe]
    exact he
  exact ⟨f, ⟨h ▸ e.toEmbedding.equivRange⟩⟩

/-- **The converse.** The fixed points of every automorphism of a model of Peano arithmetic form an
elementary submodel. -/
theorem isElementary_fixedPoints {M : Type} [PA.Model M] (f : RingAut M) :
    (PA.fixedPoints f).IsElementary :=
  isElementary_of_scl_subset _ (scl_fixedPoints_subset f)

end P0034
