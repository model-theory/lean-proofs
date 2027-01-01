module

public import Mathlib.ModelTheory.Satisfiability

/-!
# An NSOP₁ theory without the existence axiom

A theory satisfies the *existence axiom* if no complete type over a set `A` forks over `A`. All
simple theories satisfy it. J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets
in NSOP₁ theories*, Ann. Pure Appl. Logic 173 (2022), 103058, arXiv:1909.08368v1, study
Kim-independence over arbitrary sets of parameters in the NSOP₁ theories that satisfy this axiom.
Question 6.6 there asks:

*Does every NSOP₁ theory satisfy the existence axiom?*

**The answer** is no. This is a theorem of S. Mutchnik, *An NSOP₁ theory without the existence
axiom*, arXiv:2407.13082v1, Theorem 1.5.

* `P0062.exists_nsop1_not_hasExistence`: there is a complete NSOP₁ theory, in a countable language,
  that does not satisfy the existence axiom. This is the theorem of Mutchnik.
* `P0062.not_forall_nsop1_hasExistence`: the same as an answer to the question.
* `P0062.exists_nsop1_forall_typeForks`: there is such a theory in which the existence axiom fails
  for all types over the empty set. In every model, the type of every nonempty finite tuple over
  the empty set forks over the empty set.

The example in the proof is a variant of the one of Mutchnik, whose theory has two sorts. There the
types over the empty set fork for all tuples with an entry in one of these sorts. The variant has
one sort, and so this is true for all nonempty tuples.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`, and `a : Fin m → M` is an `m`-tuple of elements
  of `M`.
* The literature defines the notions below in a monster model of a complete theory `T`. Here tuples
  and sets of parameters lie in some model of `T`, and further tuples may be taken from an
  elementary extension of it. The condition that infinitely many formulas are consistent is replaced
  by the condition that any finitely many of them have a common solution. By compactness, this gives
  the same notions for complete theories.
* A complete type over a set `A` of elements of a model is the type of a tuple `a` in an elementary
  extension of this model. So it is enough to speak of the types of the tuples in all models.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `L.Structure M` consists of the structures for the language `L` on the set `M`;
  `M ⊨ T` says that `M` is a model of `T`; `M ↪ₑ[L] N` consists of the elementary embeddings of `M`
  into `N`; `L.card` is the number of the symbols of the language `L`, so `L.card ≤ ℵ₀` says that
  `L` is countable.
* `e '' C` is the image of the set `C` under the function `e`, and `e ∘ b` is the image of the tuple
  `b`. `Finset ℕ` consists of the finite sets of natural numbers, and `s.card` is the number of the
  elements of `s`. `List Bool` is the set of all finite sequences of zeros and ones, also of the
  empty sequence. Here `false` stands for zero and `true` for one, `s ++ [true]` is the sequence `s`
  with one more entry, and `t <+: s` says that `t` is an initial segment of `s`.
* `Type (max u v w)` and the like are bounds of Lean for the size of the models, and the numbers in
  `Language.{0, 0}` are bounds of the same kind for the size of a language. By the theorem of
  Löwenheim and Skolem they are no restriction.
* The theories in the theorems have only infinite models. In a finite model, every type over a set
  `A` is the type of a tuple that is algebraic over `A`, and such a type does not fork over `A`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w u₁ u₂

namespace FirstOrder.Language

/-! ### Dividing and forking -/

section

variable (L : Language.{u, v}) {ι ι' M N : Type*} [L.Structure M] [L.Structure N]

/-- Two families `a` and `b` of elements of structures, with the same set of indices, have the
**same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

section

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]

variable (L) in
/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. A formula with parameters from `C` is given as a formula without
parameters whose variables are those of the tuple and one more variable for each element of `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, c₂, …` of tuples with the same type as
`b` over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (J. Dobrowolski, B. Kim
and N. Ramsey, Definition 2.1. There the sequence is indiscernible over `C`. By Ramsey's theorem and
compactness, this gives the same notion.) -/
def Formula.Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, L.SameTypeOver (e '' C) (c i) (e ∘ b)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(J. Dobrowolski, B. Kim and N. Ramsey, Definition 2.1.) -/
def Formula.Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, (ψ l).Divides (d l) (e '' C)) ∧
    ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (J. Dobrowolski, B. Kim and
N. Ramsey, Definition 2.1. By compactness, a type that implies a formula with this property also
contains one.) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

end

/-! ### NSOP₁ theories -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the property **SOP₁** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones such that for every `s` some tuple satisfies the formulas `φ(x; bₜ)`
for all initial segments `t` of `s`, but no tuple satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t`
is `s0` or a sequence that begins with `s0`. Here `false` stands for zero and `true` for one.
(M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure Appl. Logic 125 (2004), Definition 2.2;
J. Dobrowolski, B. Kim and N. Ramsey, Definition 2.8.) -/
def Formula.HasSOPOneIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the property SOP₁ in some model of `T`. -/
def HasSOPOne (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPOneIn M

/-- The theory `T` is **NSOP₁**: no formula `φ(x; y)` in finitely many variables has the property
SOP₁. -/
def IsNSOP1 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPOne φ

/-! ### The existence axiom -/

/-- The theory `T` satisfies the **existence axiom**: no complete type over a set `A` forks over
`A`. Here `A` is any set of elements of a model `M` of `T`, and the type is that of a finite tuple
`a` of elements of `M`. (J. Dobrowolski, B. Kim and N. Ramsey, Section 2.1; S. Mutchnik,
Definition 1.2. It is enough to consider types of finite tuples, because every formula has only
finitely many variables.) -/
def HasExistence : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M) (m : ℕ) (a : Fin m → M),
    ¬ L.TypeForks a A A

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0062

/-- **There is an NSOP₁ theory without the existence axiom** (a theorem of S. Mutchnik). It is a
complete theory in a countable language. -/
theorem exists_nsop1_not_hasExistence :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ¬ T.HasExistence := by
  sorry

/-- **The answer to the question.** It is not true that every complete NSOP₁ theory satisfies the
existence axiom. -/
theorem not_forall_nsop1_hasExistence :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 → T.HasExistence := by
  sorry

/-- **An NSOP₁ theory in which all types over the empty set fork.** There is a complete NSOP₁ theory
`T`, in a countable language, with the following property. In every model `M` of `T`, the type of
every nonempty finite tuple `a` over the empty set forks over the empty set.

In the proof, the language has two binary function symbols `o₀` and `o₁`. The elements of `M` are
the vertices of a graph, and every element `p` also gives an orientation of this graph: the edges
that leave a vertex `v` in this orientation lead to `o₀(p, v)` and to `o₁(p, v)`. So at most two
edges leave a vertex. Let `{v, w}` be an edge. In the orientation of every `x` it leaves `v` or `w`,
and for suitable edges each of these two formulas in `x` divides over the empty set. -/
theorem exists_nsop1_forall_typeForks :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧
      ∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M), 0 < m →
        L.TypeForks a ∅ ∅ := by
  sorry

end P0062
