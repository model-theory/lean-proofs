module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Definability
public import PaperLib.ModelTheory.Arithmetic.SemiringLanguage

/-!
# P0027: families of sets of natural numbers, and ultrafilters on them

This file contains the definitions for a theorem of S. Shelah (*Models of PA: standard systems
without minimal ultrafilters*, Sarajevo J. Math. 14 (2018), 3–11, Theorem 2.1; in arXiv:0901.1499v3
it is Theorem 1.1), which the paper cites as Fact 2.3. It says that there are arithmetically closed
families of sets of natural numbers, of cardinality `ℵ₁`, on which there is no minimal ultrafilter.
The theorem is proved in `Formalized.P0027.Family`, in the form in which the paper needs it.

## The definitions

* `P0027.Lₐ` is the language `{0, 1, +, ·, ≤}` of arithmetic. For a family `C` of sets of natural
  numbers, `P0027.setLang C` is the language that has one unary predicate for every member of `C`.
  The predicate of `A` is interpreted in `ℕ` by the set `A`.
* `P0027.arithClosure C` is the family of all sets that are definable in `ℕ` in the language of
  arithmetic together with these predicates. A formula contains only finitely many of them. So these
  are the sets that are *definable in the standard model from finitely many members of `C`*.
* `P0027.ArithClosed S`: the family `S` is *arithmetically closed*, that is, it contains every set
  that is definable in the standard model from finitely many members of `S`.
* `P0027.IsUltrafilterOn S U`: `U` is an ultrafilter of the Boolean algebra `S`, and it contains no
  finite set.
* `P0027.IsMinimalOn S U`: `U` is a *minimal ultrafilter* on `S`. Every function in `S` is constant
  or one-to-one on some set in `U`.
* `P0027.IsQPointOn S U`: `U` is a *Q-point* on `S`. Every function in `S` that takes every value
  only finitely often is one-to-one on some set in `U`.
* `P0027.IsRapidOn S U`: `U` is a *rapid ultrafilter* on `S`. For every function `f` in `S`, some
  set in `U` has at most `n` elements below `f n`, for all `n`.

## Comparison with the paper

The paper defines arithmetically closed families before Theorem 1.3, and minimal ultrafilters in
Definition 2.2. The definitions here are the same. Q-points and rapid ultrafilters are well-known
notions of set theory, here with a condition only for the functions that belong to `S`. The paper
mentions Q-points after Fact 2.3, but it does not need them. Some details:

* **Parameters.** Formulas may contain natural numbers as parameters. This makes no difference,
  because every natural number is definable in `ℕ` without parameters.
* **The Boolean algebra.** The paper defines ultrafilters on a Boolean algebra `S` of subsets of `ℕ`
  that contains all finite sets. Here `S` can be any family of sets, but the definitions are meant
  for such Boolean algebras. Every arithmetically closed family is one, see
  `Formalized.P0027.Examples`.
* **Ultrafilters.** `U` is a subset of `S`, it is closed under finite intersections and under
  supersets that belong to `S`, and it contains `A` or the complement of `A` for every `A ∈ S`.
  Since all members of `U` are infinite, the empty set is not among them, and `U` is not empty if
  `S` is not empty. So `U` is a proper filter, and it is not principal. If `S` is the family of all
  sets, then these are exactly the ultrafilters on `ℕ` in the sense of Mathlib that are not
  principal (`P0027.isUltrafilterOn_univ_iff`).
* **Functions in `S`.** A function `h` belongs to `S` if the set of the codes of all pairs
  `(n, h n)` belongs to `S`. The paper uses the code `2 ^ n * 3 ^ (h n)`, and we use Cantor's
  pairing function. If `S` is arithmetically closed, then this makes no difference
  (`P0027.ArithClosed.graph_mem_iff`). For other Boolean algebras the two definitions could be
  different.
* **No function is left out.** The conditions are about all functions from `ℕ` to `ℕ` that belong to
  `S`. In an arithmetically closed family these are at least all arithmetical functions.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

namespace P0027

/-! ### Arithmetically closed families -/

/-- The language `{0, 1, +, ·, ≤}` of arithmetic. -/
abbrev Lₐ : Language := Language.arithmetic

/-- The language that has one unary predicate for every set in the family `S`, and no other
symbols. -/
def setLang (S : Set (Set ℕ)) : Language.{0, 0} where
  Functions _ := Empty
  Relations n := {_A : S // n = 1}

/-- The set of the natural numbers as a structure for the language `setLang S`: the predicate of `A`
is true for the elements of `A`. -/
instance (S : Set (Set ℕ)) : (setLang S).Structure ℕ where
  funMap f _ := f.elim
  RelMap r x := x ⟨0, by have := r.2; omega⟩ ∈ (r.1 : Set ℕ)

/-- The *arithmetic closure* of the family `C`: all sets of natural numbers that are definable in
the standard model from finitely many members of `C`. If `C` is empty, then these are the
arithmetical sets. -/
def arithClosure (C : Set (Set ℕ)) : Set (Set ℕ) :=
  {B | (Set.univ : Set ℕ).Definable₁ (Lₐ.sum (setLang C)) B}

/-- The family `S` is *arithmetically closed*: it contains every set of natural numbers that is
definable in the standard model from finitely many members of `S`. In particular, it contains all
arithmetical sets, and so it is not empty. -/
def ArithClosed (S : Set (Set ℕ)) : Prop :=
  ∀ B : Set ℕ, (Set.univ : Set ℕ).Definable₁ (Lₐ.sum (setLang S)) B → B ∈ S

theorem arithClosed_iff {S : Set (Set ℕ)} : ArithClosed S ↔ arithClosure S ⊆ S := Iff.rfl

/-! ### Ultrafilters -/

/-- `U` is an ultrafilter of the Boolean algebra `S` of sets of natural numbers, and it contains no
finite set. The condition `infinite` also says that the empty set does not belong to `U`. -/
structure IsUltrafilterOn (S U : Set (Set ℕ)) : Prop where
  subset : U ⊆ S
  superset : ∀ A ∈ U, ∀ B ∈ S, A ⊆ B → B ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  mem_or_compl : ∀ A ∈ S, A ∈ U ∨ Aᶜ ∈ U
  infinite : ∀ A ∈ U, A.Infinite

/-- `U` is a *minimal ultrafilter* on `S` (Definition 2.2 of the paper): an ultrafilter without
finite sets such that every function `h : ℕ → ℕ` that belongs to `S` is constant or one-to-one on
some set in `U`. On the family of all sets, these are the Ramsey ultrafilters. -/
structure IsMinimalOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  minimal : ∀ h : ℕ → ℕ, (range fun n => Nat.pair n (h n)) ∈ S →
    ∃ A ∈ U, (∃ k, ∀ n ∈ A, h n = k) ∨ InjOn h A

/-- `U` is a *Q-point* on `S`: an ultrafilter without finite sets such that every function
`h : ℕ → ℕ` that belongs to `S` and takes every value only finitely often is one-to-one on some set
in `U`. -/
structure IsQPointOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  qpoint : ∀ h : ℕ → ℕ, (range fun n => Nat.pair n (h n)) ∈ S → (∀ k, (h ⁻¹' {k}).Finite) →
    ∃ A ∈ U, InjOn h A

/-- `U` is a *rapid ultrafilter* on `S`: an ultrafilter without finite sets such that for every
function `f : ℕ → ℕ` that belongs to `S` there is a set in `U` that has at most `n` elements below
`f n`, for all `n`. -/
structure IsRapidOn (S U : Set (Set ℕ)) : Prop extends IsUltrafilterOn S U where
  rapid : ∀ f : ℕ → ℕ, (range fun n => Nat.pair n (f n)) ∈ S →
    ∃ A ∈ U, ∀ n, {v ∈ A | v < f n}.encard ≤ (n : ℕ∞)

/-- Every minimal ultrafilter is a Q-point: a function that takes every value only finitely often is
not constant on an infinite set. -/
theorem IsMinimalOn.isQPointOn {S U : Set (Set ℕ)} (hU : IsMinimalOn S U) : IsQPointOn S U where
  toIsUltrafilterOn := hU.toIsUltrafilterOn
  qpoint := fun h hh hf => by
    obtain ⟨A, hA, ⟨k, hk⟩ | hinj⟩ := hU.minimal h hh
    · exact absurd ((hf k).subset fun n hn => hk n hn) (hU.infinite A hA)
    · exact ⟨A, hA, hinj⟩

end P0027
