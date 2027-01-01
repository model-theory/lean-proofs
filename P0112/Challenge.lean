module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.ModelTheory.Types

/-!
# A dichotomy for Morley sequences in supersimple theories

Let `a₀, a₁, …` be a sequence in a simple theory that is indiscernible over a set `A`. How many of
its terms do we have to look at in order to see that it is not a Morley sequence over `A`, that is,
that its terms are not independent over `A`? J. Baldwin, J. Freitag and S. Mutchnik, *Simple
homogeneous structures and indiscernible sequence invariants*, arXiv:2405.08211v3, Definition 2.1.6,
measure this by an invariant of a complete type `p` over `A`. The number `F_Mb(p)` is the least `n`
such that, for every sequence `a₀, a₁, …` of realizations of `p` that is indiscernible over `A` and
is not a Morley sequence over `A`, the type of `aₙ` over `A` and `a₀, …, aₙ₋₁` forks over `A`. If
there is no such `n`, then `F_Mb(p) = ∞`. Their Question 4.14 is:

*Let `T` be supersimple, and `p` a complete type. Is `F_Mb(p)` either `1` or `∞`?*

They show that in stable theories every finite value `n ≥ 1` occurs (Theorem 4.19), but no value
other than `1` and `∞` was known in a supersimple theory. The answer was known to be yes if `T` is
superstable of finite rank, or supersimple of finite rank and ω-categorical (Corollary 4.9), or if
forking in `T` is geometrically trivial (Proposition 4.13). It was open even for ω-stable theories
(Example 7.30). For supersimple theories of finite rank they show that the question is equivalent to
a conjecture of B. Kim, the pseudolinearity conjecture (Theorem 4.2). They use the invariant in
their proof of a conjecture of V. Koponen: every simple theory with quantifier elimination in a
finite relational language has finite rank and is one-based (Section 6). In several of their results
on generalizations of the stable forking conjecture, `F_Mb(p)` has to be finite (Section 7).

The answer is yes.

* `P0112.fMb_eq_one_or_eq_top`: in a supersimple theory, `F_Mb(p)` is `1` or `∞` for every complete
  type `p` over a set, in finitely or infinitely many variables.
* `P0112.fMb_eq_one_or_eq_top_of_isRegular`: in every simple theory, `F_Mb(p)` is `1` or `∞` if `p`
  is the type of finitely many tuples that are independent over `A` and have regular types over `A`.
  This is the main step of the proof. In a supersimple theory, the type of a finite tuple can be
  reduced to a type of this kind.

Which types have the value `1`? The type `p` over `A` has *algebraic forking* if the following is
true for all realizations `a` of `p` and all sets `B` such that the type of `a` over `A ∪ B` forks
over `A`: some imaginary element is algebraic over `A ∪ {a}` and over `A ∪ B`, but not over `A`
(Definition 2.1.7 of the same authors). Then `F_Mb(p) = 1` (Proposition 2.1.10). Their Question 4.10
is whether the converse is true in supersimple theories of finite rank. Their Question 4.15 is
whether a regular type `p` with `F_Mb(p) = 1` in a supersimple theory must have algebraic forking or
a trivial pregeometry. The first answer is yes, and the second one is no.

* `P0112.hasAlgebraicForking_iff`: in a supersimple theory of finite SU-rank, which means here that
  some number bounds the SU-rank of all elements, a complete type `p` has algebraic forking if and
  only if `F_Mb(p) = 1`.
* `P0112.exists_isRegular_not_hasAlgebraicForking`: there are an ω-stable theory and a regular type
  `p` over the empty set such that `F_Mb(p) = 1`, but `p` does not have algebraic forking, and the
  pregeometry of `p` is not trivial.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean its variables are the elements of `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`, and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. The index sets may be
  infinite, but in a formula only finitely many variables occur. `Fin n` is the set `{0, …, n - 1}`.
* *Parameters.* A formula with parameters from a set `C` is a formula `φ(x; y)` that has one
  variable `y_c` for each element `c` of `C`; the element `c` is assigned to this variable. In Lean
  the set of its variables is `α ⊕ C`. `A.Definable₁ L S` says that the set `S` of elements is
  definable by a formula with parameters from the set `A`.
* `M ↪ₑ[L] N` consists of the elementary embeddings of `M` into `N`. If `e` is one of them, then `N`
  is regarded as an elementary extension of `M`, in which `e '' C` is the image of the set `C` and
  `e ∘ a` that of the tuple `a`.
* The textbooks work in a monster model of a complete theory. Here the sets of parameters lie in an
  arbitrary model `M` of `T`, and new elements may be taken from an elementary extension of `M`.
  This is the same, because a monster model realizes every situation that occurs in an elementary
  extension. The theory `T` does not have to be complete. Models are not empty.
* An imaginary element is the class of a finite tuple modulo an equivalence relation that is
  definable without parameters. In Lean it is an element of `Quotient E`, where `E` is an
  equivalence relation (a `Setoid`) on the set `Fin n → N` of the `n`-tuples of elements of `N`, and
  `Quotient.mk E x` is the class of the tuple `x`. `D.Definable L X` says that the set `X` of tuples
  is definable by a formula with parameters from the set `D`.
* The letters in `Type u` are parameters of Lean for the size of the sets. They are arbitrary, and
  `Type (max u v w)` is a bound for the size of the elementary extensions. By the theorem of
  Löwenheim and Skolem it is no restriction.
* `M ⊨ T` says that `M` is a model of `T`. `ℕ∞` consists of the natural numbers and `∞`, and `⊤` is
  the sign of Lean for `∞`. `StrictMono i` says that the sequence `i` is strictly increasing. If `s`
  is a finite set of numbers, a `Finset ℕ`, then `s.card` is the number of its elements.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w u₁ u₂

/-! ### Simple theories -/

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) In Lean `s ++ [i]` is `si`, and `t <+: s` says that `t` is an initial
segment of `s`. -/
def Formula.HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def Theory.HasTreeProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def Theory.IsSimple (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

end FirstOrder.Language

namespace P0112

/-! ### Forking, supersimple theories and Morley sequences

The numbers of the definitions are those of E. Casanovas, *Stable and simple theories*, lecture
notes, version of 5 September 2007. -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  ∀ φ : L.Formula (α ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : M)) ↔ φ.Realize (Sum.elim b fun c => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (Definition 3.6.) -/
def Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(Definition 4.3.) -/
def Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
      ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

/-- The theory `T` is **supersimple**: it is simple, and for every finite tuple `a` and every set
`B` in a model of `T` there is a finite subset `A` of `B` such that the type of `a` over `B` does
not fork over `A`. (Definition 13.1. There it is said that the second condition implies the first
one.) -/
def IsSupersimple (T : L.Theory) : Prop :=
  T.IsSimple ∧ ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B : Set M), ∃ A ⊆ B, A.Finite ∧ ¬ TypeForks L a B A

variable (L) in
/-- The sequence `a₀, a₁, …` of tuples is **indiscernible** over the set `A`: for all numbers
`i₁ < … < iₙ` and `j₁ < … < jₙ`, the tuple that consists of `a_{i₁}, …, a_{iₙ}` and the tuple that
consists of `a_{j₁}, …, a_{jₙ}` have the same type over `A`. (Definition 16.1, where the sequences
consist of hyperimaginaries.) In Lean `q` is a pair of the number `q.1` of a term and the index
`q.2` of an entry of this term. -/
def IsIndiscernible (A : Set M) (a : ℕ → α → M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n → ℕ), StrictMono i → StrictMono j →
    SameTypeOver L A (fun q : Fin n × α => a (i q.1) q.2) fun q => a (j q.1) q.2

variable (L) in
/-- The term `aₙ` **depends** over `A` on the terms before it: the type of `aₙ` over `A` and the
entries of `a₀, …, aₙ₋₁` forks over `A`. -/
def DependsAt (A : Set M) (a : ℕ → α → M) (n : ℕ) : Prop :=
  TypeForks L (a n) (A ∪ {x | ∃ i < n, ∃ k, x = a i k}) A

variable (L) in
/-- The sequence `a₀, a₁, …` of tuples is a **Morley sequence** over the set `A`: it is
indiscernible over `A`, and no term depends over `A` on the terms before it. (Definition 5.8.) -/
def IsMorleySequence (A : Set M) (a : ℕ → α → M) : Prop :=
  IsIndiscernible L A a ∧ ∀ n, ¬ DependsAt L A a n

/-! ### The invariant -/

variable (L) in
/-- A **complete type** over the subset `A` of the structure `M`, in the variables `α`: a set of
formulas with parameters from `A` that is finitely satisfiable in `M` and that contains every
formula or its negation. -/
structure CompleteType (A : Set M) (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ A))
  /-- Finitely many formulas of the type are satisfied by some tuple of `M`. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ A)), (s : Set (L.Formula (α ⊕ A))) ⊆ formulas →
    ∃ a : α → M, ∀ φ ∈ s, φ.Realize (Sum.elim a fun x : A => (x : M))
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

/-- The tuple `a` of the elementary extension `N` of `M` realizes the type `p`. -/
def CompleteType.Realizes {A : Set M} {α : Type u₁} (p : CompleteType L A α) {N : Type*}
    [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) : Prop :=
  ∀ φ ∈ p.formulas, φ.Realize (Sum.elim a fun x : A => e x)

/-- For the type `p` over `A` it is **enough** to look at `a₀, …, aₙ`: if `a₀, a₁, …` is a sequence
of realizations of `p` in an elementary extension of `M` that is indiscernible over `A` and is not a
Morley sequence over `A`, then `aₙ` depends over `A` on the terms before it. -/
def IsEnough {A : Set M} (p : CompleteType L A α) (n : ℕ) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : ℕ → α → N),
    (∀ i, p.Realizes e (a i)) → IsIndiscernible L (e '' A) a →
      ¬ IsMorleySequence L (e '' A) a → DependsAt L (e '' A) a n

/-- The invariant **`F_Mb(p)`** of J. Baldwin, J. Freitag and S. Mutchnik (Definition 2.1.6): the
least `n ≥ 1` such that it is enough to look at `a₀, …, aₙ`, and `∞` if there is no such `n`. In
Lean it is the infimum of these numbers in `ℕ∞`.

The source defines it only for types `p` that are not algebraic. For them the condition `n ≥ 1` is
no restriction: a constant sequence is not a Morley sequence, but its first term does not depend on
anything. If `p` is algebraic, then all sequences of realizations of `p` that are indiscernible over
`A` are constant, and they are Morley sequences. So the value here is `1`. -/
noncomputable def FMb {A : Set M} (p : CompleteType L A α) : ℕ∞ :=
  ⨅ n ∈ {n : ℕ | 1 ≤ n ∧ IsEnough p n}, (n : ℕ∞)

/-! ### Regular types -/

variable (L) in
/-- The type over `A` of the tuple `x` is **regular**: it is not algebraic, and it is orthogonal to
all its forking extensions.

*Not algebraic:* some entry of `x` lies in no finite set that is definable with parameters from `A`.
*Orthogonal to the forking extensions:* let `D` be a set that contains `A`, in an elementary
extension of `M`, and let `y` and `z` be tuples with the same type over `A` as `x`. If the type of
`y` over `D` does not fork over `A` and the type of `z` over `D` forks over `A`, then the type of
`y` over `D` and the entries of `z` does not fork over `D`. (Definition 3.1 of the paper on which
this file is based; D. Palacín, *Forking in simple theories and CM-triviality*, thesis, Barcelona
2012, Definition 1.3.7, has several tuples `z`, which is the same by induction.) -/
def IsRegular (A : Set M) (x : α → M) : Prop :=
  (∃ k, ∀ S : Set M, A.Definable₁ L S → x k ∈ S → S.Infinite) ∧
    ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (D : Set N) (y z : α → N),
      e '' A ⊆ D → SameTypeOver L (e '' A) y (e ∘ x) → SameTypeOver L (e '' A) z (e ∘ x) →
        ¬ TypeForks L y D (e '' A) → TypeForks L z D (e '' A) →
          ¬ TypeForks L y (D ∪ Set.range z) D

/-! ### Algebraic forking -/

variable (L) in
/-- Let `E` be an equivalence relation on the `n`-tuples of elements of `M`. The class `c` is
**algebraic** over the set `D`: it belongs to a finite set of classes that is definable over `D`,
that is, to a finite set that consists of the classes of the tuples in a set `X` that is definable
with parameters from `D`. If `E` is definable without parameters, then `c` is an imaginary element,
and this says that `c` belongs to `acl^eq(D)`. -/
def IsAlgebraicClass (D : Set M) {n : ℕ} (E : Setoid (Fin n → M)) (c : Quotient E) : Prop :=
  ∃ X : Set (Fin n → M), D.Definable L X ∧ (Quotient.mk E '' X).Finite ∧ c ∈ Quotient.mk E '' X

/-- The type `p` over `A` has **algebraic forking** (J. Baldwin, J. Freitag and S. Mutchnik,
Definition 2.1.7): if `a` is a realization of `p`, and if `B` is a set such that the type of `a`
over `A ∪ B` forks over `A`, then the intersection of `acl^eq(Aa)` and `acl^eq(AB)` is larger than
`acl^eq(A)`. In Lean: there is an imaginary element `c`, the class of an `n`-tuple modulo `E`, that
is algebraic over `A ∪ {a}` and over `A ∪ B`, but not over `A`. -/
def HasAlgebraicForking {A : Set M} (p : CompleteType L A α) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (B : Set N),
    p.Realizes e a → TypeForks L a (e '' A ∪ B) (e '' A) →
      ∃ (n : ℕ) (E : Setoid (Fin n → N)) (c : Quotient E),
        (∅ : Set N).Definable L {x : Fin n ⊕ Fin n → N | E (x ∘ Sum.inl) (x ∘ Sum.inr)} ∧
          IsAlgebraicClass L (e '' A ∪ Set.range a) E c ∧ IsAlgebraicClass L (e '' A ∪ B) E c ∧
            ¬ IsAlgebraicClass L (e '' A) E c

/-- The **pregeometry** of the type `p` over `A` is **trivial** (J. Baldwin, J. Freitag and
S. Mutchnik, Definition 4.12): if `X` and `Y` are sets of realizations of `p`, and if a realization
`a` of `p` depends over `A` on `X ∪ Y`, then it depends over `A` on `X` or on `Y`. Here `a` depends
over `A` on `X` if the type of `a` over `A` and the entries of all members of `X` forks over `A`. -/
def HasTrivialPregeometry {A : Set M} (p : CompleteType L A α) : Prop :=
  ∀ (N : Type (max u v w u₁)) [L.Structure N] (e : M ↪ₑ[L] N) (a : α → N) (X Y : Set (α → N)),
    p.Realizes e a → (∀ x ∈ X ∪ Y, p.Realizes e x) →
      TypeForks L a (e '' A ∪ {y | ∃ x ∈ X ∪ Y, ∃ k, y = x k}) (e '' A) →
        TypeForks L a (e '' A ∪ {y | ∃ x ∈ X, ∃ k, y = x k}) (e '' A) ∨
          TypeForks L a (e '' A ∪ {y | ∃ x ∈ Y, ∃ k, y = x k}) (e '' A)

/-! ### The SU-rank, and ω-stable theories -/

variable (L) in
/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**. This is defined by
recursion on `n`. Every type has rank at least `0`. A type has rank at least `n + 1` if it has a
forking extension of rank at least `n`: in an elementary extension `N` of the model there are a set
`B` that contains `C` and a tuple `a'` with the same type as `a` over `C` such that the type of `a'`
over `B` forks over `C` and has rank at least `n`. (Definition 13.5.) -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ SameTypeOver L (e '' C) a' (e ∘ a) ∧ TypeForks L a' B (e '' C) ∧
        SURankGE n a' B

/-- The theory `T` is **of finite SU-rank**: some number bounds the SU-rank of all elements of
models of `T` over the empty set. Then the rank of the `m`-tuples is bounded as well, for every `m`,
by the Lascar inequalities. -/
def HasBoundedSURank (T : L.Theory) : Prop :=
  ∃ n, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin 1 → M),
    ¬ SURankGE L n a ∅

/-- The theory `T` is **ω-stable**: for every countable set `A` in a model `M` of `T` and every `n`,
there are only countably many complete types over `A` in `n` variables. Here `L[[A]]` is the
language `L` with a constant for each element of `A`, and a complete type over `A` is a complete
type of the theory of `M` in this language, in the sense of Mathlib. -/
def IsOmegaStable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, Countable ((L[[A]].completeTheory M).CompleteType (Fin n))

/-! ### The theorems -/

/-- **The answer to Question 4.14 is yes.** Let `T` be supersimple, let `A` be a subset of a model
of `T`, and let `p` be a complete type over `A`, in finitely or infinitely many variables. Then
`F_Mb(p)` is `1` or `∞`. -/
theorem fMb_eq_one_or_eq_top {T : L.Theory} (hT : IsSupersimple T) [Nonempty M] [M ⊨ T] {A : Set M}
    (p : CompleteType L A α) : FMb p = 1 ∨ FMb p = ⊤ := by
  sorry

/-- **Independent realizations of regular types.** Let `T` be simple, let `A` be a subset of a model
`M` of `T`, and let `b₁, …, bₙ` be tuples in `M` that are independent over `A`: the type of each
`bᵢ` over `A` and the entries of the others does not fork over `A`. If all types of the `bᵢ` over
`A` are regular, and `p` is the type over `A` of the tuple that consists of `b₁, …, bₙ`, then
`F_Mb(p)` is `1` or `∞`. The tuples may be infinite, and they may have different lengths: `α i` is
the index set of `bᵢ`, and `Σ i, α i` is the disjoint union of these sets. (That `α i` lies in the
same `Type w` as `M` is no restriction, because a tuple in `M` has at most as many different entries
as `M` has elements.) The last hypothesis says that this tuple realizes `p`; `.refl L M` is the
identity of `M`. -/
theorem fMb_eq_one_or_eq_top_of_isRegular {T : L.Theory} (hT : T.IsSimple) [Nonempty M] [M ⊨ T]
    {A : Set M} {n : ℕ} {α : Fin n → Type w} (b : ∀ i, α i → M)
    (hb : ∀ i, ¬ TypeForks L (b i) (A ∪ {x | ∃ j ≠ i, ∃ k, x = b j k}) A)
    (hreg : ∀ i, IsRegular L A (b i)) (p : CompleteType L A (Σ i, α i))
    (hp : p.Realizes (.refl L M) fun q => b q.1 q.2) : FMb p = 1 ∨ FMb p = ⊤ := by
  sorry

/-- **Types with `F_Mb(p) = 1` in theories of finite rank.** Let `T` be supersimple, and suppose
that some number bounds the SU-rank of all elements of models of `T`. Let `A` be a subset of a model
of `T`, and let `p` be a complete type over `A`, in finitely or infinitely many variables. Then `p`
has algebraic forking if and only if `F_Mb(p) = 1`. (The first implication is Proposition 2.1.10 of
Baldwin, Freitag and Mutchnik. It is true in every theory.) -/
theorem hasAlgebraicForking_iff {T : L.Theory} (hT : IsSupersimple T) (hT' : HasBoundedSURank T)
    [Nonempty M] [M ⊨ T] {A : Set M} (p : CompleteType L A α) :
    HasAlgebraicForking p ↔ FMb p = 1 := by
  sorry

/-- **A regular type with `F_Mb(p) = 1` without algebraic forking.** There are a complete ω-stable
theory `T`, a model `M` of `T` and an element of `M` such that its type `p` over the empty set is
regular and `F_Mb(p) = 1`, but the pregeometry of `p` is not trivial, and `p` does not have
algebraic forking. (Every ω-stable theory is supersimple, and the statement includes this. In Lean
an element is a tuple `x` with one entry, and the condition `p.Realizes (.refl L M) x` says that `p`
is the type of `x`.) -/
theorem exists_isRegular_not_hasAlgebraicForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (M : Type) (_ : L.Structure M) (_ : Nonempty M)
      (_ : M ⊨ T) (x : Fin 1 → M) (p : CompleteType L (∅ : Set M) (Fin 1)),
      T.IsComplete ∧ IsOmegaStable T ∧ IsSupersimple T ∧ p.Realizes (.refl L M) x ∧
        IsRegular L ∅ x ∧ FMb p = 1 ∧ ¬ HasTrivialPregeometry p ∧ ¬ HasAlgebraicForking p := by
  sorry

end P0112
