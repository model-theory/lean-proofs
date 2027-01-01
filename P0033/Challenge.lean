module

public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# An expansion of the standard model of arithmetic without conservative extensions

Let `S` be a family of sets of natural numbers. We expand the standard model `ℕ` of Peano arithmetic
by a predicate for every member of `S`. An elementary extension `N` of this structure is
*conservative* if for every subset `D` of `N` that is definable in `N`, the set `D ∩ ℕ` is definable
in the expansion of `ℕ`. Here and below, definable means definable with parameters. If `S` is
countable, then the expansion has a proper conservative elementary extension, by a theorem of
H. Gaifman and of R. G. Phillips. A. Blass asked whether there is a family `S` for which there is no
such extension (Question 7 in R. Kossak and J. H. Schmerl, *The Structure of Models of Peano
Arithmetic*, 2006; cited after the article of A. Enayat that is named below, Question 1.2).

**The answer is yes.** This is a theorem of A. Enayat, *A standard model of Peano arithmetic with no
conservative elementary extension*, Ann. Pure Appl. Logic 156 (2008), 308–318, Theorem A. There is
such a family of cardinality `ℵ₁`, and it can be taken *arithmetically closed*: it contains every
set that is definable in the expansion of `ℕ` by `S`. So for every proper elementary extension `N`
there is a definable subset `D` of `N` such that `D ∩ ℕ` does not belong to `S`.

* `P0033.exists_arithmeticallyClosed_forall_not_isConservative`: the theorem of Enayat.
* `P0033.exists_forall_not_isConservative_of_le`: there is such a family in every cardinality `κ`
  with `ℵ₁ ≤ κ ≤ 2 ^ ℵ₀`. This also follows from Theorem 3.6 and Proposition 5.6 of S. Shelah,
  *Models of expansions of ℕ with no end extensions*, Math. Log. Q. 57 (2011), 341–365,
  arXiv:0808.2960v2 (there Theorem 1.6 and Proposition 3.7), together with Lemma 2.1 of the article
  of Enayat.

The proof in Lean is not the one of these articles; see `README.md`.

## Conventions

* `L.sum L'` is the language with the symbols of `L` and those of `L'`. In
  `PA.lang.sum (PA.setLang S)` there are the symbols `0`, `1`, `+`, `·` and `<`, and one predicate
  for every member of `S`. In `ℕ` all these symbols have their usual meaning. In the article the
  symbols are `+`, `·` and the predicates. This makes no difference, because `0`, `1` and `<` can be
  defined from `+` and `·`.
* `[L.Structure N]` says that `N` is a structure for the language `L`, and `ℕ ↪ₑ[L] N` consists of
  the elementary embeddings from `ℕ` to `N`. These are the maps `j : ℕ → N` such that every tuple of
  natural numbers satisfies the same formulas in `ℕ` as its image in `N`. So `N` is an elementary
  extension of `ℕ`, if `ℕ` is identified with the image of `j`.
* `Function.Surjective j` says that every element of `N` is the image of a natural number. So
  `¬ Function.Surjective j` says that the extension is proper.
* `A.Definable₁ L D` says that the set `D` of elements of a structure is definable by a formula of
  the language `L` with parameters from the set `A`. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₁ L D` means definable with arbitrary parameters.
* `Set (Set ℕ)` consists of the families of sets of natural numbers, and `j ⁻¹' D` is the set of all
  `x` such that `j x` belongs to `D`.
* `#S` is the cardinality of `S`. `ℵ₁` is the first uncountable cardinal, and `𝔠` is the cardinality
  `2 ^ ℵ₀` of the continuum. `Cardinal.{0}` contains the cardinalities of all sets that belong to
  `Type`, and among them those of all families of sets of natural numbers.
* The letter `u` in `Type u` is a parameter of Lean for the size of `N`. It is arbitrary.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

/-! ### The expansions of the standard model -/

/-- The function symbols `0`, `1`, `+` and `·`, with 0, 0, 2 and 2 arguments. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- The relation symbol `<`, with 2 arguments. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The **language of arithmetic**, with the symbols `0`, `1`, `+`, `·` and `<`. -/
abbrev lang : Language := ⟨Func, Rel⟩

/-- Every set `M` with elements `0` and `1`, operations `+` and `·` and a relation `<` is a
structure for the language of arithmetic, in which the symbols have this meaning. As an `instance`,
this structure is meant whenever formulas are used in such a set `M`; here this is used for `M = ℕ`
only. In Lean `funMap` and `RelMap` give the meaning of the symbols, and `x 0` and `x 1` are the two
entries of a pair `x`. -/
instance instStructure (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] : lang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1

/-- The relation symbols of `setLang S`: a symbol with 1 argument for every member `A` of `S`. -/
inductive SetRel (S : Set (Set ℕ)) : ℕ → Type
  | mem (A : S) : SetRel S 1

/-- The language that has a predicate for every member of the family `S`, and no other symbols. -/
abbrev setLang (S : Set (Set ℕ)) : Language := ⟨fun _ => Empty, SetRel S⟩

/-- In `ℕ` the predicate of `A` is true for the elements of `A`. Here `x 0` is the only entry of
`x`. As an `instance`, this structure is meant whenever formulas with these predicates are used. -/
instance instStructureSetLang (S : Set (Set ℕ)) : (setLang S).Structure ℕ where
  funMap f _ := f.elim
  RelMap
    | .mem A, x => x 0 ∈ (A : Set ℕ)

/-- The set `B` of natural numbers is **definable from members of** `S`: it is defined in the
standard model `ℕ` by a formula of arithmetic in which the members of `S` may occur as predicates.
(A formula contains only finitely many of them.) -/
def DefinableFrom (S : Set (Set ℕ)) (B : Set ℕ) : Prop :=
  (Set.univ : Set ℕ).Definable₁ (lang.sum (setLang S)) B

/-- The family `S` is **arithmetically closed**: it contains every set of natural numbers that is
definable from members of `S`. -/
def ArithmeticallyClosed (S : Set (Set ℕ)) : Prop :=
  ∀ B : Set ℕ, DefinableFrom S B → B ∈ S

/-! ### Conservative extensions -/

/-- The elementary extension `N` of `M` that is given by `j` is **conservative**: if `D` is a set of
elements of `N` that is definable with parameters from `N`, then the set of all elements of `M`
whose image belongs to `D` is definable with parameters from `M`. -/
def IsConservative {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]
    (j : M ↪ₑ[L] N) : Prop :=
  ∀ D : Set N, (Set.univ : Set N).Definable₁ L D → (Set.univ : Set M).Definable₁ L (j ⁻¹' D)

end PA

namespace P0033

/-! ### The theorems -/

open Cardinal

universe u

/-- **The theorem of Enayat.** There is an arithmetically closed family `S` of sets of natural
numbers, of cardinality `ℵ₁`, such that the expansion of the standard model of Peano arithmetic by
all members of `S` has no proper conservative elementary extension. -/
theorem exists_arithmeticallyClosed_forall_not_isConservative :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ #S = ℵ₁ ∧
      ∀ (N : Type u) [(PA.lang.sum (PA.setLang S)).Structure N]
        (j : ℕ ↪ₑ[PA.lang.sum (PA.setLang S)] N),
        ¬ Function.Surjective j → ¬ PA.IsConservative j := by
  sorry

/-- **Families of other cardinalities.** Let `κ` be a cardinal with `ℵ₁ ≤ κ ≤ 2 ^ ℵ₀`. Then there is
an arithmetically closed family `S` of cardinality `κ` with the same property. (S. Shelah,
Theorem 3.6 and Proposition 5.6, with Lemma 2.1 of Enayat.) -/
theorem exists_forall_not_isConservative_of_le {κ : Cardinal.{0}} (h₁ : ℵ₁ ≤ κ) (hκ : κ ≤ 𝔠) :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ #S = κ ∧
      ∀ (N : Type u) [(PA.lang.sum (PA.setLang S)).Structure N]
        (j : ℕ ↪ₑ[PA.lang.sum (PA.setLang S)] N),
        ¬ Function.Surjective j → ¬ PA.IsConservative j := by
  sorry

end P0033
