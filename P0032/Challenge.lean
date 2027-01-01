module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Order

/-!
# The small index property for recursively saturated models of Peano arithmetic

Let `M` be a countable structure. Its automorphism group `Aut(M)` carries the topology of pointwise
convergence, in which a subgroup is open if and only if it contains all automorphisms that fix every
element of some finite subset of `M`. Every open subgroup has countable index, because `M` is
countable. The structure `M` has the **small index property** if, conversely, every subgroup of
`Aut(M)` whose index is less than the cardinality `𝔠` of the continuum is open. Then the group alone
determines the topology, because the open subgroups are exactly those of countable index.

This file is about models of Peano arithmetic. Such a model `M` is *recursively saturated* if the
following holds for every recursive set of formulas in one variable with finitely many parameters
from `M`: if every finite part of it is satisfied by an element of `M`, then one element of `M`
satisfies all formulas in it. Countable models with this property have many automorphisms. D.
Lascar, *The small index property and recursively saturated models of Peano arithmetic* (1994),
proved the small index property for those countable models that are *arithmetically saturated*,
which is a stronger condition. For all others the question was open. R. Kossak and J. H. Schmerl,
*Arithmetically saturated models of arithmetic*, Notre Dame J. Formal Logic 36 (1995), 531–546, say
on page 532:

*It is an interesting open problem whether recursively saturated models of PA that are not
arithmetically saturated have the small index property.*

They add that one of their results seems to suggest that they might not. There are countable models
of this kind in every completion of Peano arithmetic. This follows from two remarks on page 533 of
the article, and it is not proved here. In the article the small index property is stated for
subgroups of countable index (Theorem 2.11). The theorems here are about all subgroups whose index
is less than `𝔠`. This is the same under the continuum hypothesis, which is not assumed here, and it
says more without it.

**All countable recursively saturated models of Peano arithmetic have the small index property.**

* `P0032.exists_finset_forall_mem`: every subgroup of `Aut(M)` whose index is less than `𝔠` contains
  all automorphisms that fix every element of some finite subset of `M`.
* `P0032.smallIndexProperty`: the same in the language of topology.
* `P0032.exists_countable_model`: a check of the hypotheses. Every completion of Peano arithmetic
  has a countable recursively saturated model `M` such that the group `Aut(M)` is not discrete. So
  the theorems speak about something, and they are not true for the trivial reason that every
  subgroup is open.

**What the theorems do not say.** They are about one model `M` and the topology of its automorphism
group. They do not say that the group determines the model. This is the answer to another question,
and it has an entry of its own, in the folder `P0031` of this repository: if the automorphism groups
of two countable recursively saturated models are isomorphic as abstract groups, then the models are
isomorphic. The proof there uses the small index property, that is, the theorem of this file.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model. The axioms are those in L. Galeotti
  and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022),
  182–206, Section 2.1.
* `RingAut M` is the group of all bijections from `M` to `M` that preserve `+` and `·`, with
  composition. They also preserve `0`, `1` and the order, because `x ≤ y` holds if and only if
  `y = x + z` for some `z`. So this is the automorphism group `Aut(M)` of the model.
* `H : Subgroup (RingAut M)` is a subgroup, `RingAut M ⧸ H` is the set of its left cosets, `#X` is
  the cardinality of the set `X`, and `𝔠` is that of the continuum. So `#(RingAut M ⧸ H) < 𝔠` says
  that the index of `H` is less than the continuum. This holds, for example, if the index is
  countable. The continuum hypothesis is not assumed.
* `A : Finset M` is a finite subset of `M`, and `1 : RingAut M` is the identity. `IsOpen[t] U` says
  that the set `U` is open in the topology `t`.
* `Fin m` is the set `{0, …, m - 1}`, so `a : Fin m → M` is an `m`-tuple of elements of `M`.
  `PA.lang.BoundedFormula (Fin m) 1` consists of the formulas of the language of arithmetic whose
  free variables are among `v₀, …, vₘ₋₁` and `x₀`. For such a formula `φ`, `φ.Realize a ![x]` says
  that `φ` is true in `M` if the value of `vᵢ` is `a i` and the value of `x₀` is `x`.
* `ComputablePred` says that a property of natural numbers can be decided by an algorithm, that is,
  that the set of all numbers with this property is recursive.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₁ PA.lang S` means definable with arbitrary parameters.
* `K ≅[PA.lang] M` says that the models `K` and `M` satisfy the same sentences.
* The models in the theorems belong to `Type`. This is no restriction, because every countable model
  is isomorphic to one that belongs to `Type`.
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

/-! ### Recursive saturation -/

/-- The Gödel number of a term in the variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. Here `Nat.pair` is
a bijection from `ℕ × ℕ` to `ℕ`. -/
def termCode {m n : ℕ} : lang.Term (Fin m ⊕ Fin n) → ℕ
  | .var (.inl i) => Nat.pair 0 i
  | .var (.inr i) => Nat.pair 1 i
  | .func .zero _ => Nat.pair 2 0
  | .func .one _ => Nat.pair 3 0
  | .func .add t => Nat.pair 4 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | .func .mul t => Nat.pair 5 (Nat.pair (termCode (t 0)) (termCode (t 1)))

/-- The **Gödel number** of a formula with the free variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. In
Mathlib formulas are built from `⊥`, equations and relations with `→` and `∀`. (Every other
effective numbering of the formulas gives the same recursive sets of formulas.) -/
def code {m : ℕ} : {n : ℕ} → lang.BoundedFormula (Fin m) n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel .lt t => Nat.pair 2 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (code φ) (code ψ))
  | _, .all φ => Nat.pair 4 (code φ)

/-- The structure `M` is **recursively saturated**. Let `a` be a finite tuple of elements of `M`,
and let `p` be a recursive set of formulas `φ(v, x)`; this means that the set of the Gödel numbers
of the formulas in `p` is computable. If for every finite subset `s` of `p` some element `x` of `M`
satisfies `φ(a, x)` for all `φ` in `s`, then some element `x` of `M` satisfies `φ(a, x)` for all `φ`
in `p`. (H. Kotlarski, *Automorphisms of countable recursively saturated models of PA: a survey*,
Notre Dame J. Formal Logic 36 (1995), 505–518, Definition 2. Kotlarski has a recursive sequence of
formulas in the place of a recursive set. This gives the same notion.) -/
def IsRecursivelySaturated (M : Type*) [lang.Structure M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ x : M, ∀ φ ∈ p, φ.Realize a ![x]

end PA

namespace P0032

open Cardinal Topology

/-- The **topology of pointwise convergence** on the automorphism group of `M`: the coarsest
topology such that for every `x` in `M` the map `g ↦ g x` from the group to `M` is continuous, where
`M` has the discrete topology `⊥`. In other words, a set `U` of automorphisms is open if and only if
for every `g` in `U` there is a finite subset `A` of `M` such that `U` contains all automorphisms
that agree with `g` on `A`. In particular, a subgroup is open if and only if it contains all
automorphisms that fix every element of some finite set. (Kossak and Schmerl describe the topology
after Theorem 2.11 of their article: its basic open subgroups are the stabilizers of the finite
subsets of `M`.) -/
@[instance_reducible]
def pointwiseConvergence (M : Type) [PA.Model M] : TopologicalSpace (RingAut M) :=
  ⨅ x : M, TopologicalSpace.induced (fun g : RingAut M => g x) ⊥

/-- **The small index property.** Let `M` be a countable recursively saturated model of Peano
arithmetic, and let `H` be a subgroup of the automorphism group of `M` whose index is less than the
continuum. Then there is a finite subset `A` of `M` such that `H` contains all automorphisms of `M`
that fix every element of `A`. -/
theorem exists_finset_forall_mem {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (H : Subgroup (RingAut M)) (hH : #(RingAut M ⧸ H) < 𝔠) :
    ∃ A : Finset M, ∀ g : RingAut M, (∀ a ∈ A, g a = a) → g ∈ H := by
  sorry

/-- **The small index property**, in the language of topology. Let `M` be a countable recursively
saturated model of Peano arithmetic. Then every subgroup of the automorphism group of `M` whose
index is less than the continuum is open in the topology of pointwise convergence. -/
theorem smallIndexProperty {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (H : Subgroup (RingAut M)) (hH : #(RingAut M ⧸ H) < 𝔠) :
    IsOpen[pointwiseConvergence M] (H : Set (RingAut M)) := by
  sorry

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model `M` that satisfies the same sentences. Moreover, for every
finite subset `A` of `M` some automorphism of `M` that is not the identity fixes every element of
`A`. So the trivial subgroup is not open. -/
theorem exists_countable_model (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧ (K ≅[PA.lang] M) ∧
      ∀ A : Finset M, ∃ g : RingAut M, (∀ a ∈ A, g a = a) ∧ g ≠ 1 := by
  sorry

end P0032
