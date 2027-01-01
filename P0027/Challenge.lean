module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# An uncountable model of Peano arithmetic without minimal cofinal extensions

The first three theorems of this file are about models of Peano arithmetic. The last two are about
families of sets of natural numbers. The proof of the first three begins with such a family.

## Minimal cofinal extensions

All extensions in this file are elementary. An extension `N` of a model `M` of Peano arithmetic is
*cofinal* if every element of `N` lies below an element of `M`. It is *minimal* if it is proper and
no model lies strictly between `M` and `N`. (Cofinal extensions are necessarily elementary, so for
them the first sentence is no restriction; see page 1 of the article of J. H. Schmerl that is named
below.) Every countable nonstandard model has a minimal cofinal extension, by a theorem of A. Blass.
(The standard model has no proper cofinal extension at all, but every nonstandard model has one.)
The usual proof goes through a list of all definable functions, and it does not apply to uncountable
models. Some uncountable models have minimal cofinal extensions, too, for example every nonstandard
one in which only countably many sets of natural numbers are coded (V. Gitman, *Scott's problem for
proper Scott sets*, arXiv:0801.4364v1, Section 5). R. Kossak and J. H. Schmerl, *The Structure of
Models of Peano Arithmetic* (2006), Chapter 12, Question 2, ask whether every uncountable model has
a minimal cofinal extension. (The question is quoted here after J. H. Schmerl, *The pentagon as a
substructure lattice of models of Peano arithmetic*, arXiv:1910.05284v5, page 2.) A. Abdul-Quader
and R. Kossak, *The lattice problem for models of PA*, arXiv:2406.06338v3, Section 2.3, call it a
long-standing open question.

**The answer is no.**

* `P0027.exists_uncountable_model`: the answer. Some uncountable model of Peano arithmetic has no
  minimal cofinal extension.
* `P0027.exists_cofinal_extension`: a more precise theorem. Every countable nonstandard model has a
  cofinal extension of cardinality `ℵ₁` that has no minimal cofinal extension. This is proved
  without the continuum hypothesis or other additional hypotheses.
* `P0027.exists_uncountable_of_completion`: it follows that every completion of Peano arithmetic has
  an uncountable model without minimal cofinal extensions.

## Families of sets without minimal ultrafilters

A family `S` of sets of natural numbers is *arithmetically closed* if it contains every set that is
definable in the standard model from finitely many members of `S`. Then it is a Boolean algebra. An
ultrafilter of this Boolean algebra that contains no finite set is *minimal* if every function from
`ℕ` to `ℕ` that belongs to `S` is constant or one-to-one on some set in the ultrafilter. On every
countable family `S` of this kind there is a minimal ultrafilter. A. Enayat, *A standard model of
Peano arithmetic with no conservative elementary extension*, Ann. Pure Appl. Logic 156 (2008),
308–318, Question III, asks whether one can prove in ZFC that there is an arithmetically closed
family on which there is no minimal ultrafilter.

**The answer is yes.** This is a theorem of S. Shelah, *Models of PA: standard systems without
minimal ultrafilters*, Sarajevo J. Math. 14 (2018), 3–11, Theorem 2.1 (Theorem 1.1 in
arXiv:0901.1499v3): there is a model of Peano arithmetic of cardinality `ℵ₁` such that the sets of
natural numbers that are coded in it form a family of this kind. Here it is stated for families of
sets only. The proof is not that of Shelah; see `README.md`, which also explains what a proof in
Lean says about ZFC.

* `P0027.exists_arithmeticallyClosed`: Shelah's theorem, for families of sets. Every countable
  family `C` is contained in an arithmetically closed family of cardinality `ℵ₁` on which there is
  no minimal ultrafilter, and also no Q-point and no rapid ultrafilter. Moreover, one can leave out
  any given set that is not definable from members of `C`.
* `P0027.exists_arithmeticallyClosed_forall_not_isMinimalOn`: the answer to the question of Enayat.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model. The axioms are those in L. Galeotti
  and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022),
  182–206, Section 2.1.
* `M ↪ₑ[PA.lang] N` consists of the elementary embeddings from `M` to `N`, that is, of the maps
  `j : M → N` such that every tuple of elements of `M` satisfies the same formulas in `M` as its
  image in `N`. So `N` is an elementary extension of `M`, if `M` is identified with the image
  `Set.range j`.
* `PA.lang.ElementarySubstructure N` consists of the elementary submodels of `N`. They are again
  models of Peano arithmetic, because they satisfy the same sentences as `N`. If `A` is one of them,
  then `(A : Set N)` is the set of its elements. `Set.univ` is the set of all elements of `N`.
* `Function.Surjective j` says that every element of `N` is the image of an element of `M`. So
  `¬ Function.Surjective j` says that the extension is proper.
* `#M` is the cardinality of `M`, and `ℵ₁` is the first uncountable cardinal.
* If `n` is a natural number, then `(n : M)` is the element `1 + … + 1` of `M` with `n` summands.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₁ PA.lang S` means definable with arbitrary parameters.
* `K ≅[PA.lang] M` says that the models `K` and `M` satisfy the same sentences.
* `Set (Set ℕ)` consists of the families of sets of natural numbers. `L.sum L'` is the language with
  the symbols of `L` and those of `L'`. `Aᶜ` is the complement of `A`, and `A.encard` is the number
  of its elements, which may be infinite. `Set.range f` is the set of the values of the function
  `f`, and `h ⁻¹' {k}` is the set of all `n` with `h n = k`. `Set.InjOn h A` says that `h` is
  one-to-one on `A`.
* `Nat.pair` is a one-to-one map from the set of all pairs of natural numbers onto `ℕ`. It maps
  `(m, n)` to `n ^ 2 + m` if `m < n`, and to `m ^ 2 + m + n` otherwise. A function `h` from `ℕ` to
  `ℕ` *belongs to* a family `S` if the set `Set.range fun n => Nat.pair n (h n)` of the codes of all
  pairs `(n, h n)` is a member of `S`. If `S` is arithmetically closed, then one may use any other
  arithmetical code for the pairs.
* The models `K` and `M` belong to `Type`. For `K` this is no restriction, because every countable
  model is isomorphic to one that belongs to `Type`, and every completion of Peano arithmetic has a
  countable model. The letter `u` in `Type u` is a parameter of Lean for the size of the extensions
  `N`. It is arbitrary, and it plays no role: a minimal extension of `M` is generated over `M` by
  one element, so it has as many elements as `M`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace PA

/-! ### Peano arithmetic -/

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
this structure is meant whenever formulas are used in such a set `M`, also for `M = ℕ`. In Lean
`funMap` and `RelMap` give the meaning of the symbols, and `x 0` and `x 1` are the two entries of a
pair `x`. -/
instance instStructure (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] : lang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1

/-- `M` is a **model of Peano arithmetic**. This means the following. `M` is a commutative semiring
(`CommSemiring`) with a linear order (`LinearOrder`). In `M` we have `0 ≠ 1`, `x < y` implies
`x + z < y + z`, and if `0 < z`, it also implies `x · z < y · z` (`IsStrictOrderedRing`). The
inequality `x ≤ y` holds if and only if `y = x + z` for some `z` (`CanonicallyOrderedAdd`). And `M`
satisfies the axioms of induction for all formulas with parameters.

(L. Galeotti and B. Löwe, Section 2.1. Their language has a symbol `s` for the function `x + 1`
instead of the symbol `1`, and further axioms say that `x + 1` is the next element after `x`. Here
this follows by induction.) -/
class Model (M : Type*) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M where
  /-- **Induction.** Let `S` be a set that is definable with parameters. If `0` belongs to `S`, and
  `x + 1` belongs to `S` for every `x` in `S`, then all elements of `M` belong to `S`. -/
  induction (S : Set M) : (Set.univ : Set M).Definable₁ lang S → 0 ∈ S → (∀ x ∈ S, x + 1 ∈ S) →
    ∀ x, x ∈ S

/-- The model `M` is **nonstandard**: it has an element that is larger than all natural numbers.
This holds if and only if `M` is not isomorphic to `ℕ`. -/
def IsNonstandard (M : Type*) [Model M] : Prop := ∃ c : M, ∀ n : ℕ, (n : M) < c

/-! ### Extensions -/

section

variable {M N : Type*} [Model M] [Model N]

/-- The elementary extension `N` of `M` that is given by `j` is **minimal**: it is proper, and there
is no model strictly between `M` and `N`. In other words, if `A` is an elementary submodel of `N`
that contains `M`, then `A` is `M` or `N`. Here `M` is identified with its image `Set.range j`. (V.
Gitman, Definition 5.3.) -/
def IsMinimalExtension (j : M ↪ₑ[lang] N) : Prop :=
  ¬ Function.Surjective j ∧ ∀ A : lang.ElementarySubstructure N, Set.range j ⊆ A →
    (A : Set N) = Set.range j ∨ (A : Set N) = Set.univ

/-- The model `M` is **cofinal** in its elementary extension `N` that is given by `j`: every element
of `N` is smaller than some element of `M`. (A. Abdul-Quader and R. Kossak, Section 2.1.) -/
def IsCofinalExtension (j : M ↪ₑ[lang] N) : Prop :=
  ∀ y : N, ∃ x : M, y < j x

end

/-! ### Arithmetically closed families of sets -/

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
definable from members of `S`. (S. Shelah, Definition 0.3 (1) in arXiv:0901.1499v3.) -/
def ArithmeticallyClosed (S : Set (Set ℕ)) : Prop :=
  ∀ B : Set ℕ, DefinableFrom S B → B ∈ S

end PA

namespace P0027

/-! ### Ultrafilters on a family of sets -/

/-- `U` is an **ultrafilter** of the Boolean algebra `S` of sets of natural numbers, and it contains
no finite set. In particular, the empty set does not belong to `U`. -/
structure IsUltrafilterOn (S U : Set (Set ℕ)) : Prop where
  subset : U ⊆ S
  superset : ∀ A ∈ U, ∀ B ∈ S, A ⊆ B → B ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  mem_or_compl : ∀ A ∈ S, A ∈ U ∨ Aᶜ ∈ U
  infinite : ∀ A ∈ U, A.Infinite

/-- `U` is a **minimal ultrafilter** on `S`: every function `h` that belongs to `S` is constant or
one-to-one on some set in `U`. (S. Shelah, Definition 0.4 (1).) -/
structure IsMinimalOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  minimal : ∀ h : ℕ → ℕ, (Set.range fun n => Nat.pair n (h n)) ∈ S →
    ∃ A ∈ U, (∃ k, ∀ n ∈ A, h n = k) ∨ Set.InjOn h A

/-- `U` is a **Q-point** on `S`: every function `h` that belongs to `S` and takes every value only
finitely often is one-to-one on some set in `U`. -/
structure IsQPointOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  qpoint : ∀ h : ℕ → ℕ, (Set.range fun n => Nat.pair n (h n)) ∈ S → (∀ k, (h ⁻¹' {k}).Finite) →
    ∃ A ∈ U, Set.InjOn h A

/-- `U` is a **rapid ultrafilter** on `S`: for every function `f` that belongs to `S` there is a set
in `U` that has, for all `n`, at most `n` elements below `f n`. -/
structure IsRapidOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  rapid : ∀ f : ℕ → ℕ, (Set.range fun n => Nat.pair n (f n)) ∈ S →
    ∃ A ∈ U, ∀ n, {v ∈ A | v < f n}.encard ≤ (n : ℕ∞)

/-! ### The theorems -/

open Cardinal

universe u

/-- **The main theorem.** Every countable nonstandard model `K` of Peano arithmetic has a cofinal
elementary extension `M` of cardinality `ℵ₁` that has no minimal cofinal extension: if an elementary
extension `N` of `M` is minimal, then it is not cofinal. -/
theorem exists_cofinal_extension (K : Type) [PA.Model K] [Countable K] (hK : PA.IsNonstandard K) :
    ∃ (M : Type) (_ : PA.Model M) (i : K ↪ₑ[PA.lang] M), PA.IsCofinalExtension i ∧ #M = ℵ₁ ∧
      ∀ (N : Type u) [PA.Model N] (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j → ¬ PA.IsCofinalExtension j := by
  sorry

/-- **Every completion of Peano arithmetic has such a model.** For every model `K` of Peano
arithmetic there is an uncountable model `M` that satisfies the same sentences and has no minimal
cofinal extension. -/
theorem exists_uncountable_of_completion (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Uncountable M ∧ (K ≅[PA.lang] M) ∧
      ∀ (N : Type u) [PA.Model N] (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j → ¬ PA.IsCofinalExtension j := by
  sorry

/-- **The answer to the question of Kossak and Schmerl is no.** There is an uncountable model `M` of
Peano arithmetic that has no minimal cofinal extension. -/
theorem exists_uncountable_model :
    ∃ (M : Type) (_ : PA.Model M), Uncountable M ∧
      ¬ ∃ (N : Type u) (_ : PA.Model N) (j : M ↪ₑ[PA.lang] N),
        PA.IsMinimalExtension j ∧ PA.IsCofinalExtension j := by
  sorry

/-- **Shelah's theorem**, for families of sets. Let `C` be a countable family of sets of natural
numbers, and let `r` be a set that is not definable from members of `C`. Then there is an
arithmetically closed family `S` of cardinality `ℵ₁` that contains `C` and not `r`, such that there
is no rapid ultrafilter, no Q-point and no minimal ultrafilter on `S`. -/
theorem exists_arithmeticallyClosed (C : Set (Set ℕ)) (hC : C.Countable) (r : Set ℕ)
    (hr : ¬ PA.DefinableFrom C r) :
    ∃ S : Set (Set ℕ), C ⊆ S ∧ r ∉ S ∧ PA.ArithmeticallyClosed S ∧ #S = ℵ₁ ∧
      (∀ U, ¬ IsRapidOn S U) ∧ (∀ U, ¬ IsQPointOn S U) ∧ ∀ U, ¬ IsMinimalOn S U := by
  sorry

/-- **The answer to the question of Enayat is yes.** There is an arithmetically closed family of
sets of natural numbers on which there is no minimal ultrafilter. -/
theorem exists_arithmeticallyClosed_forall_not_isMinimalOn :
    ∃ S : Set (Set ℕ), PA.ArithmeticallyClosed S ∧ ∀ U, ¬ IsMinimalOn S U := by
  sorry

end P0027
