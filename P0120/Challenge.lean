module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Satisfiability

/-!
# Simple homogeneous structures are supersimple of finite rank

A countable structure in a finite relational language is *homogeneous* if every isomorphism between
finite substructures extends to an automorphism. V. Koponen, *Binary simple homogeneous structures
are supersimple with finite rank*, Proc. Amer. Math. Soc. 144 (2016), 1745–1759, arXiv:1406.7615v2,
proves for infinite homogeneous structures whose relation symbols are all unary or binary: if the
theory of the structure is simple, then it is supersimple of finite SU-rank (Theorem 1). The paper
asks on page 3 whether the theorem is true without the condition that the relation symbols are unary
or binary. A countable structure in a finite relational language is homogeneous if and only if its
theory has quantifier elimination (page 1 there). So the question can be stated as follows:

*Let `T` be the complete theory of an infinite structure in a finite relational language, and
suppose that `T` has quantifier elimination. If `T` is simple, must it be supersimple of finite
SU-rank?*

That such a theory is supersimple is Conjecture 2.0.9 of A. Aranda López, *Omega-categorical simple
theories*, thesis, University of Leeds (2013). For stable theories the answer is yes, by a theorem
of G. Cherlin and A. H. Lachlan (page 3 of the paper of Koponen).

**The answer is yes for all simple theories.** This is a theorem of J. Baldwin, J. Freitag and S.
Mutchnik, [BFM] = *Simple homogeneous structures and indiscernible sequence invariants*, 2024,
arXiv:2405.08211v3.

* `P0120.supersimple_of_finite_rank`: the answer, a part of Theorem 6.2 of [BFM].
* `P0120.exists_bound_suRank`: the same with a bound. There is a number `k` such that the SU-rank of
  the type of an `m`-tuple over a set is at most `m * k`, for all `m`-tuples and all sets in models
  of `T`.
* `P0120.supersimple_of_homogeneous`: the answer for homogeneous structures. The structure may also
  be uncountable.
* `P0120.exists_indiscernible_sequences`: let `T` be a complete, countably categorical and simple
  theory in a countable language. If `T` is not supersimple of finite SU-rank, then there are
  infinitely many indiscernible sequences of elements that begin with the same element and have
  pairwise different types. This contains Theorem 6.3 of [BFM], which says this for theories that
  are not supersimple, with finite tuples in the place of elements. For supersimple theories it is
  the argument of footnote 15 there.

Theorem 6.2 of [BFM] also says that `T` is one-based. The theorems here say nothing about that.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* The literature defines the notions below in a monster model of a complete theory `T`. Here tuples
  and sets of parameters lie in some model of `T`, and further tuples and sets may be taken from an
  elementary extension of it. The condition that infinitely many formulas are consistent is replaced
  by the condition that any finitely many of them have a common solution. By compactness, this gives
  the same notions for complete theories.
* From Mathlib: `L.Structure M` consists of the structures for the language `L` on the set `M`;
  `L.IsRelational` says that `L` has no function symbols and no constants; `L.Symbols` is the set of
  the symbols of `L`, and `L.card` is their number; `M ⊨ T` says that `M` is a model of `T`;
  `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `L.completeTheory M` is the set of all sentences that are true in `M`; `φ ⇔[T] ψ` says that `φ`
  and `ψ` are equivalent in all models of `T`; `ψ.IsQF` says that `ψ` has no quantifiers;
  `M ↪ₑ[L] N` consists of the elementary embeddings of `M` into `N`; `Cardinal.Categorical ℵ₀ T`
  says that any two models of `T` with exactly `ℵ₀` elements are isomorphic.
* Also from Mathlib: `L.IsUltrahomogeneous M` says that every embedding of a finitely generated
  substructure of `M` into `M` extends to an automorphism of `M`. In a relational language the
  finitely generated substructures are the finite ones, so this says that `M` is homogeneous.
* A complete theory with a finite model is supersimple, and its types have rank zero. So it does no
  harm that the theorems do not require that the models of `T` are infinite.
* `e '' C` is the image of the set `C` under the function `e`, and `e ∘ b` is the image of the tuple
  `b`. `Finset ℕ` consists of the finite sets of natural numbers, and `s.card` is the number of the
  elements of `s`. For finite sequences, `s ++ [i]` is `s` with one more entry `i`, and `t <+: s`
  says that `t` is an initial segment of `s`. `StrictMono f` says that `f` is strictly increasing.
* `Type (max u v w)` and the like are bounds of Lean for the size of the models. By the theorem of
  Löwenheim and Skolem they are no restriction. The numbers in `Language.{u, v}` are bounds of the
  same kind for the size of a language, and here they are arbitrary.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v

namespace FirstOrder.Language

universe w u₁ u₂

/-! ### Dividing and forking -/

section

variable (L : Language.{u, v}) {ι ι' M N : Type*} [L.Structure M] [L.Structure N]

/-- Two families `a` and `b` of elements of structures, with the same set of indices, have the
**same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {M : Type w} [L.Structure M]

variable (L) in
/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. A formula with parameters from `C` is given as a formula without
parameters whose variables are those of the tuple and one more variable for each element of `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, c₂, …` of tuples with the same type as
`b` over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (E. Casanovas, *Stable and
simple theories*, lecture notes, 2007, Definition 3.6.)

If `φ(x; b)` has a solution, then this implies `k ≥ 2`. -/
def Formula.Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, L.SameTypeOver (e '' C) (c i) (e ∘ b)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (E.
Casanovas, Definition 4.3.) -/
def Formula.Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, (ψ l).Divides (d l) (e '' C)) ∧
    ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (E. Casanovas, Definition 4.3
and Remark 4.4 (3).) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

/-! ### Simple theories -/

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) -/
def Formula.HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def HasTreeProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. (K. Tent and M. Ziegler, Definition 7.2.1.) -/
def IsSimple : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

end Theory

/-! ### Supersimple theories and the SU-rank -/

variable (L) in
/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**, for a natural number
`n`. This is defined by recursion on `n`. The first line says that every type has rank at least `0`.
By the second line, a type has rank at least `n + 1` if it has a forking extension of rank at least
`n`: in an elementary extension `N` of the model there are a set `B` that contains `C` and a tuple
`a'` with the same type as `a` over `C` such that the type of `a'` over `B` forks over `C` and has
rank at least `n`. (E. Casanovas, Definition 13.5.) -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ L.SameTypeOver (e '' C) a' (e ∘ a) ∧ L.TypeForks a' B (e '' C) ∧
        SURankGE n a' B

namespace Theory

variable (T : L.Theory)

/-- The theory `T` **has finite SU-rank**: for every finite tuple `a` and every set `C` in a model
of `T` there is a number `n` such that the type of `a` over `C` does not have SU-rank at least `n`.
Here `n` may depend on `a` and `C`. In the second theorem below it depends only on the length of
`a`. -/
def HasFiniteSURank : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M) (C : Set M),
    ∃ n, ¬ L.SURankGE n a C

/-- The theory `T` is **supersimple**: it is simple, and for every finite tuple `a` and every set
`B` in a model of `T` there is a finite subset `A` of `B` such that the type of `a` over `B` does
not fork over `A`. (E. Casanovas, Definition 13.1. There it is not required that `T` is simple,
because this follows.) -/
def IsSupersimple : Prop :=
  T.IsSimple ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B : Set M), ∃ A ⊆ B, A.Finite ∧ ¬ L.TypeForks a B A

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0120

/-- **The answer to the question is yes** (Theorem 6.2 of J. Baldwin, J. Freitag and S. Mutchnik,
without the part that `T` is one-based). Let `T` be a complete theory in a finite relational
language, and suppose that every formula is equivalent modulo `T` to a formula without quantifiers.
If `T` is simple, then `T` is supersimple of finite SU-rank. -/
theorem supersimple_of_finite_rank {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hqe : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ)
    (hs : T.IsSimple) : T.IsSupersimple ∧ T.HasFiniteSURank := by
  sorry

/-- **One bound for all types.** Let `T` be as in the last theorem. Then there is a number `k` such
that the type of an `m`-tuple over a set has SU-rank at most `m * k`, for all numbers `m`, and for
all `m`-tuples and all sets in models of `T`. -/
theorem exists_bound_suRank {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {T : L.Theory} (hT : T.IsComplete)
    (hqe : ∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ)
    (hs : T.IsSimple) :
    ∃ k : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
      (C : Set M), ¬ L.SURankGE (m * k + 1) a C := by
  sorry

/-- **Homogeneous structures.** Let `M` be a homogeneous structure in a finite relational language.
If the theory of `M` is simple, then it is supersimple of finite SU-rank. -/
theorem supersimple_of_homogeneous {L : Language.{u, v}} [L.IsRelational] [Finite L.Symbols]
    {M : Type*} [L.Structure M] [Nonempty M] (hM : L.IsUltrahomogeneous M)
    (hs : (L.completeTheory M).IsSimple) :
    (L.completeTheory M).IsSupersimple ∧ (L.completeTheory M).HasFiniteSURank := by
  sorry

/-- **Infinitely many types of indiscernible sequences** (J. Baldwin, J. Freitag and S. Mutchnik:
Theorem 6.3 for theories that are not supersimple, with a finite tuple in the place of the element
`b`, and footnote 15 for supersimple theories whose SU-rank is not finite). Let `T` be a complete
theory in a countable language. Suppose that `T` is countably categorical, that is, it has an
infinite model, and any two of its models with exactly `ℵ₀` elements are isomorphic. If `T` is
simple, but not supersimple of finite SU-rank, then there are an element `b` of a model `M` of `T`
and sequences `I 0, I 1, I 2, …` of elements of `M` such that

* every sequence `I i` is indiscernible (over the empty set): all its increasing subsequences of the
  same finite length have the same type;
* every sequence `I i` begins with `b`;
* for `i ≠ j` the sequences `I i` and `I j` have different types. -/
theorem exists_indiscernible_sequences {L : Language.{u, v}} (hL : L.card ≤ ℵ₀) {T : L.Theory}
    (hT : T.IsComplete) (hinf : ∃ (M : Type (max u v)) (_ : L.Structure M), Infinite M ∧ M ⊨ T)
    (hcat : Cardinal.Categorical.{u, v, max u v} ℵ₀ T) (hs : T.IsSimple)
    (h : ¬ (T.IsSupersimple ∧ T.HasFiniteSURank)) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (b : M)
      (I : ℕ → ℕ → M),
      (∀ (i n : ℕ) (f g : Fin n → ℕ), StrictMono f → StrictMono g →
        L.SameType (I i ∘ f) (I i ∘ g)) ∧
      (∀ i, I i 0 = b) ∧
      ∀ i j, i ≠ j → ¬ L.SameType (I i) (I j) := by
  sorry

end P0120
