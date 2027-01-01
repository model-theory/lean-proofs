module

public import Formalized.P0049.Values
import Formalized.Common.NTP2Arrays
import Formalized.P0045.NTP2
import Formalized.P0049.Examples

/-!
# P0049: Adler's conjecture on two-cardinal type-counting functions

Let `T` be a complete theory. For infinite cardinals `κ ≤ λ` let `f_T(κ, λ)` be the supremum of the
cardinalities of families of pairwise inconsistent partial types in finitely many variables, each of
size at most `κ`, over a common set of `λ` parameters.

1. *Are there only finitely many functions of the form `f_T` with `T` countable?*
2. *Can one tell from `f_T` whether `T` is NTP₂, that is, without the tree property of the second
   kind?*

These functions were introduced by S. Shelah, *Simple unstable theories*, Ann. Math. Logic 19
(1980), 177–203. H. Adler conjectured that the answers to both questions are positive
(*Combinatorics and geometry in an unstable world*, slides, Banff 2009). A. Chernikov and C. Jiang,
*Fractional Helly property and combinatorics of forking in NTP₂ theories*, 2026, arXiv:2605.18123v1,
state this as Conjecture 10.6 and prove the following theorems.

* The answer to the first question is yes under the generalized continuum hypothesis (Corollary
  10.17). Without this hypothesis upper bounds for NIP theories are missing, which the paper states
  as Conjecture 10.16.
* The answer to the second question is no (Corollary 10.18): if a countable theory `T` is neither
  simple nor NIP, then `f_T(κ, λ) = λ ^ κ` for all infinite cardinals `κ ≤ λ`, and there are such
  theories that are NTP₂ and others that are not.

The first theorem, as joint work of A. Chernikov and S. Shelah, and the value of `f_T` in the second
one are also stated on slides of a talk of Chernikov, *On the number of Dedekind cuts*, Évora 2013
(https://chernikov.umd.edu/slides/ded_nopause.pdf, pages 15 and 16).

This file proves these theorems (`P0049.answer`).

## The notions in Lean

* Languages, theories and structures are those of Mathlib. A theory `T` in a language `L` is
  *countable and complete* (`Theory.IsCountableComplete`) if `L` has at most countably many symbols,
  `T` is satisfiable and decides every sentence, and `T` has an infinite model. Chernikov and Jiang
  make the last assumption, too. The cardinal `f_T(κ, λ)` is about sets of `λ` parameters, which
  only exist in infinite models.
* `IsPartialType A p`: the set `p` consists of formulas in the variables `x₀, …, xₙ₋₁` with
  parameters from the subset `A` of the model `M`, and any finitely many of them have a common
  solution in `M`. This is the same as consistency with the complete theory of `M` with constants
  for the elements of `A`.
* `IsTypeFamily κ A P`: the elements of `P` are partial types over `A` with at most `κ` formulas,
  and the union of any two different ones is not a partial type.
* `T.typeCount κ λ`: the supremum `f_T(κ, λ)` of the cardinalities of these families, for all models
  `M` of `T`, all subsets `A` of `M` with exactly `λ` elements, and all numbers `n` of variables.
  The models lie in the smallest universe that contains the language, and the cardinals belong to
  this universe. The sizes of the families are bounded (`FirstOrder.Language.bddAbove_typeCount`),
  so the supremum is not a default value.
* `T.countingFunction`: the function `f_T` on the set `InfinitePairs` of all pairs of infinite
  cardinals `κ ≤ λ`.
* `T.IsSimple`, `T.IsSupersimple`, `T.IsStable`, `T.IsOmegaStable`, `T.IsNIP`, `T.IsNTP2`: the
  usual notions. The definitions are in `Formalized.Common` and, for stable theories, in
  `Formalized.Vendor.PaperLib.ModelTheory.Stability`. In the definition of TP₂ the formulas in a row
  of the array are `k`-inconsistent for some number `k`; this gives the same NTP₂ theories as
  `k = 2`. A theory is superstable if it is stable and supersimple.
* The generalized continuum hypothesis is the assumption that `2 ^ c` is the successor of `c` for
  every infinite cardinal `c`.

## Main results

* `P0049.finite_setOf_countingFunction`: under the generalized continuum hypothesis there are only
  finitely many functions `f_T`.
* `P0049.exists_countingFunction_eq`: there are an NTP₂ theory `T₁` and a theory `T₂` that is not
  NTP₂ such that `f_T₁ = f_T₂`.
* `P0049.answer`: both statements together.
* `P0049.countingFunction_mem_fiveFunctions`, `P0049.countingFunction_eq_power`: if `T` is simple,
  then `f_T` is one of five functions, and if `T` is neither simple nor NIP, then
  `f_T(κ, λ) = λ ^ κ`. This does not need the generalized continuum hypothesis. Under this
  hypothesis `f_T(κ, λ) = λ ^ κ` for all theories `T` that are not simple
  (`P0049.countingFunction_eq_power_of_gch`).
* The values of `f_T` for all theories `T` that are simple or have the independence property,
  without any additional assumption, are in `Formalized.P0049.Values`:

  | `T` | `f_T(κ, λ)` |
  |---|---|
  | ω-stable | `λ` |
  | superstable, not ω-stable | `λ + 2 ^ ℵ₀` |
  | stable, not superstable | `λ ^ ℵ₀` |
  | supersimple, not stable | `λ + 2 ^ κ` |
  | simple, neither supersimple nor stable | `λ ^ ℵ₀ + 2 ^ κ` |
  | neither simple nor NIP | `λ ^ κ` |

  If `T` is NIP but not simple, then `f_T(κ, λ) = λ ^ κ` whenever `2 ^ κ < λ ^ κ`.

## The proof

* *Simple theories, upper bounds* (`LocalCharacter`, `Amalgamation`, `Upper`). A family of partial
  types gives tuples `bᵢ` in a monster model and sets `Cᵢ` of at most `κ` elements of a model `A` of
  size `λ` such that the types of `bᵢ` over `Cᵢ` are pairwise inconsistent. The type of `bᵢ` over
  `A` does not fork over a countable subset of `A`, and over a finite one if `T` is supersimple.
  There are `λ ^ ℵ₀` such subsets, or `λ` finite ones, and each of them is contained in a countable
  model `M ⊆ A`. By the independence theorem there are at most `2 ^ κ` indices `i` for which the
  type of `bᵢ` over `A` does not fork over `M`. If `T` is NIP, then such a type is determined by its
  restriction to `M`.
* *Simple theories, lower bounds* (`Lower`, `ForkingTree`, `NotSupersimple`). The independence
  property gives `2 ^ κ` types, and a theory that is not ω-stable has `2 ^ ℵ₀` types over some
  countable set. If `T` is simple but not supersimple, then there is a tree of formulas with
  `λ ^ ℵ₀` branches. The formulas at the children of a node need not be pairwise inconsistent, but
  the maximal consistent subtrees are.
* *Theories that are not simple* (`Dichotomy`, `Cardinals`, `NotSimple`). The tree property gives
  TP₂ or a tree of formulas in which different children of a node are inconsistent. In the first
  case there are `λ ^ κ` pairwise inconsistent paths. In the second case one needs a tree with at
  most `κ` levels, at most `λ` nodes and `λ ^ κ` branches. Such a tree exists if `2 ^ κ < λ ^ κ`,
  and otherwise the independence property gives enough types. Under the generalized continuum
  hypothesis there is also a tree with at most `κ` levels, at most `κ` nodes and `2 ^ κ` branches.
* *The examples* (`Examples`). The theory `T₁` is that of the generic coloured ultrametric spaces,
  which is NTP₂ by the results in `Formalized.P0045.NTP2`, and `T₂` is the theory of a graph.

## Differences from the paper

* The paper cites the bounds for simple theories from works of Shelah, Keisler and E. Casanovas, and
  the theorem that the stable theories are the simple NIP theories from Shelah. They are proved
  here.
* The paper uses the theorem that a theory that is not simple has the tree property of the first
  kind or of the second kind, for a formula `φ(x; y)` with a single variable `x`. Here `x` can be a
  tuple, and in the first case only the children of the same node are inconsistent. The proof is
  another one: it uses a criterion for the property SOP₁ and the finite Ramsey theorem for products.
* The trees with few nodes and many branches are constructed in another way.
* The paper does not name theories `T₁` and `T₂` for the second question.
* The functions for a fixed number of variables, and the bounds of the paper for NIP theories in the
  case `λ ^ κ ≤ 2 ^ κ`, are not formalized.
-/

@[expose] public section

universe u v

open Cardinal FirstOrder FirstOrder.Language

namespace P0049

/-- Five functions on the pairs of infinite cardinals `κ ≤ λ`. They map the pair `(κ, λ)` to `λ`,
`λ + 2 ^ ℵ₀`, `λ ^ ℵ₀`, `λ + 2 ^ κ` and `λ ^ ℵ₀ + 2 ^ κ`. -/
noncomputable def fiveFunctions : Set (InfinitePairs.{u} → Cardinal.{u}) :=
  {fun p => p.1.2, fun p => p.1.2 + 2 ^ ℵ₀, fun p => p.1.2 ^ ℵ₀, fun p => p.1.2 + 2 ^ p.1.1,
    fun p => p.1.2 ^ ℵ₀ + 2 ^ p.1.1}

theorem finite_fiveFunctions : fiveFunctions.{u}.Finite := by
  simp [fiveFunctions]

variable {L : Language.{u, v}} {T : L.Theory}

/-- If `T` is simple, then `f_T` is one of five functions. -/
theorem countingFunction_mem_fiveFunctions (hT : T.IsCountableComplete) (h : T.IsSimple) :
    T.countingFunction ∈ fiveFunctions := by
  simp only [fiveFunctions, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hω : T.IsOmegaStable
  · exact .inl (funext fun p => hT.typeCount_of_isOmegaStable p.2.1 p.2.2 hω)
  by_cases hs : T.IsSupersimple <;> by_cases hst : T.IsStable
  · exact .inr (.inl (funext fun p =>
      hT.typeCount_of_isStable_of_isSupersimple p.2.1 p.2.2 hst hs hω))
  · exact .inr (.inr (.inr (.inl (funext fun p =>
      hT.typeCount_of_isSupersimple p.2.1 p.2.2 hs hst))))
  · exact .inr (.inr (.inl (funext fun p => hT.typeCount_of_isStable p.2.1 p.2.2 hst hs)))
  · exact .inr (.inr (.inr (.inr (funext fun p =>
      hT.typeCount_of_isSimple p.2.1 p.2.2 h hs hst))))

/-- If `T` is neither simple nor NIP, then `f_T` maps the pair `(κ, λ)` to `λ ^ κ`. -/
theorem countingFunction_eq_power (hT : T.IsCountableComplete) (hS : ¬ T.IsSimple)
    (hN : ¬ T.IsNIP) : T.countingFunction = fun p => p.1.2 ^ p.1.1 :=
  funext fun p => hT.typeCount_of_not_isSimple p.2.1 p.2.2 hS hN

/-- Under the generalized continuum hypothesis, `f_T` maps the pair `(κ, λ)` to `λ ^ κ` if `T` is
not simple. -/
theorem countingFunction_eq_power_of_gch
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) (hT : T.IsCountableComplete)
    (hS : ¬ T.IsSimple) : T.countingFunction = fun p => p.1.2 ^ p.1.1 :=
  funext fun p => hT.typeCount_of_not_isSimple_of_gch p.2.1 p.2.2 gch hS

/-- **The first question** has a positive answer under the generalized continuum hypothesis: there
are only finitely many functions `f_T`, where `T` is a countable complete theory. -/
theorem finite_setOf_countingFunction
    (gch : ∀ c : Cardinal.{max u v}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) :
    {f : InfinitePairs.{max u v} → Cardinal.{max u v} | ∃ (L : Language.{u, v})
      (T : L.Theory), T.IsCountableComplete ∧ T.countingFunction = f}.Finite := by
  refine (finite_fiveFunctions.insert fun p => p.1.2 ^ p.1.1).subset ?_
  rintro _ ⟨L, T, hT, rfl⟩
  by_cases hS : T.IsSimple
  · exact .inr (countingFunction_mem_fiveFunctions hT hS)
  · exact .inl (countingFunction_eq_power_of_gch gch hT hS)

/-- **The second question** has a negative answer: there are countable complete theories `T₁` and
`T₂` such that `f_T₁ = f_T₂`, although `T₁` is NTP₂ and `T₂` is not. Both functions map the pair
`(κ, λ)` to the largest possible value `λ ^ κ`. -/
theorem exists_countingFunction_eq : ∃ (L₁ L₂ : Language.{0, 0}) (T₁ : L₁.Theory) (T₂ : L₂.Theory),
    T₁.IsCountableComplete ∧ T₂.IsCountableComplete ∧ T₁.countingFunction = T₂.countingFunction ∧
      T₁.IsNTP2 ∧ ¬ T₂.IsNTP2 := by
  refine ⟨_, _, P0045.T, arrayTheory, isCountableComplete_ultrametric,
    isCountableComplete_arrayTheory, ?_, P0045.isNTP2_T, not_isNTP2_arrayTheory⟩
  rw [countingFunction_eq_power isCountableComplete_ultrametric not_isSimple_ultrametric
    not_isNIP_ultrametric, countingFunction_eq_power isCountableComplete_arrayTheory
      (fun h => not_isNTP2_arrayTheory h.isNTP2) fun h => not_isNTP2_arrayTheory h.isNTP2]

/-- **The answers to both questions.** Under the generalized continuum hypothesis there are only
finitely many functions `f_T` for countable complete theories `T`. The function `f_T` does not
determine whether `T` is NTP₂. -/
theorem answer :
    ((∀ c : Cardinal.{0}, ℵ₀ ≤ c → 2 ^ c = Order.succ c) →
      {f : InfinitePairs.{0} → Cardinal.{0} | ∃ (L : Language.{0, 0}) (T : L.Theory),
        T.IsCountableComplete ∧ T.countingFunction = f}.Finite) ∧
    ∃ (L₁ L₂ : Language.{0, 0}) (T₁ : L₁.Theory) (T₂ : L₂.Theory), T₁.IsCountableComplete ∧
      T₂.IsCountableComplete ∧ T₁.countingFunction = T₂.countingFunction ∧ T₁.IsNTP2 ∧
        ¬ T₂.IsNTP2 :=
  ⟨finite_setOf_countingFunction, exists_countingFunction_eq⟩

end P0049
