module

public import Mathlib.ModelTheory.Satisfiability

/-!
# A countably categorical supersimple theory without stable forking

A theory has *stable forking* if forking always comes from stable formulas: whenever the type of a
tuple `a` over a set `B` forks over a subset `C` of `B`, this type contains a formula `φ(x; b)` that
forks over `C` and for which `φ(x; y)`, a formula without parameters, is stable. The *stable forking
conjecture* of B. Hart, B. Kim and A. Pillay from 1996 says that every simple theory has stable
forking (B. Kim and A. Pillay, *Around stable forking*, Fund. Math. 170 (2001), Section 1). If it
were true, forking in simple theories could be studied with the methods of stability theory.

J. Freitag and S. Mutchnik, *A counterexample to the stable forking conjecture*,
arXiv:2609.00436v2, found a simple theory without stable forking in 2026 (Theorem 1.3). It is even
supersimple (Remark 4.6). They write that some main cases of the conjecture remain open. Two of
these cases are treated here. They are the following parts of Question 4.7:

1. *Do supersimple theories of finite SU-rank satisfy the conclusion of the stable forking
   conjecture?*
2. *Do countably categorical simple theories satisfy the conclusion of the stable forking
   conjecture?*

The conclusion was known for the countably categorical supersimple theories that are CM-trivial (D.
Palacín and F. O. Wagner, *Elimination of hyperimaginaries and stable independence in simple
CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), arXiv:1006.5526v5, Corollary 4.4). In all
countably categorical supersimple theories it was known for forking between elements of rank two (A.
Peretz, *Geometry of forking in simple theories*, J. Symb. Log. 71 (2006), arXiv:math/0412356v1,
Theorem 2).

The answer to both questions is no, and one theory is enough for this.

* `P0110.not_forall_finite_rank_hasStableForking`: the answer to the first question.
* `P0110.not_forall_categorical_hasStableForking`: the answer to the second question.
* `P0110.exists_categorical_finite_rank_not_hasStableForking`: there is a complete theory in a
  finite relational language that is countably categorical and supersimple of finite SU-rank, and
  that does not have stable forking.
* `P0110.exists_two_elements_without_stable_formula`: in such a theory, stable forking fails already
  for the type of a single element `a` over a single element `b`, over the empty set. The type of an
  `m`-tuple over any set has SU-rank at most `200 * m`.

Question 4.7 has two further parts, on tuples of SU-rank three and on counterexamples that do not
interpret a group. The theorems here say nothing about them.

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
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `L.Structure M` consists of the structures for the language `L` on the set `M`;
  `M ⊨ T` says that `M` is a model of `T`; `Cardinal.Categorical ℵ₀ T` says that any two models of
  `T` with exactly `ℵ₀` elements are isomorphic; `L.IsRelational` says that `L` has no function
  symbols and no constants; `L.Symbols` is the set of the symbols of `L`, and `L.card` is their
  number; `M ↪ₑ[L] N` consists of the elementary embeddings of `M` into `N`.
* A complete theory with a finite model has stable forking, because no formula has the order
  property in a finite structure. So the theories in the last two theorems have only infinite
  models. (For theories without infinite models, countable categoricity would say nothing.)
* `e '' C` is the image of the set `C` under the function `e`, and `e ∘ b` is the image of the tuple
  `b`. `{b}` is the set with the only element `b`. `fun _ => b` is a tuple `(b, …, b)`, and
  `fun _ : Fin 1 => a` is the element `a` as a tuple of length one. `Finset ℕ` consists of the
  finite sets of natural numbers, and `s.card` is the number of the elements of `s`. For finite
  sequences, `s ++ [i]` is `s` with one more entry `i`, and `t <+: s` says that `t` is an initial
  segment of `s`.
* `Type (max u v w)` and the like are bounds of Lean for the size of the models. By the theorem of
  Löwenheim and Skolem they are no restriction for stable formulas, dividing and forking, simple and
  supersimple theories and the SU-rank. The definition of stable forking speaks of the models below
  such a bound. The theorems say that stable forking fails, so the bound makes them only stronger.
  The numbers in `Language.{0, 0}` are bounds of the same kind for the size of a language.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v

namespace FirstOrder.Language

/-! ### Stable formulas -/

section

universe u₁ u₂ w

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **order property** in the structure `M`: there are tuples
`a₀, a₁, a₂, …` and `b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`. (B. Kim
and A. Pillay, *Around stable forking*, Definition 1.1.) -/
def Formula.HasOrderPropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- The formula `φ(x; y)` has the order property in some model of `T`. -/
def Theory.HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- The formula `φ(x; y)` is **stable** in the theory `T`: it does not have the order property in
any model of `T`. (B. Kim and A. Pillay, Definition 1.1.) -/
def Theory.IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

end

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
Here `n` may depend on `a` and `C`. In the last theorem below it depends on the length of `a` only.
-/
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

/-! ### Stable forking -/

/-- The theory `T` has **stable forking**: whenever the type of a finite tuple `a` over a set `B`
forks over a subset `C` of `B`, it contains a formula `φ(x; b)` that forks over `C` and for which
`φ(x; y)`, a formula without parameters, is stable. (E. Casanovas and J. Potier, *Stable forking and
imaginaries*, arXiv:1508.02199v1, Section 1; B. Kim and A. Pillay, Remark 2.4.) -/
def Theory.HasStableForking (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M)
    (B C : Set M), C ⊆ B → L.TypeForks a B C →
      ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → M),
        T.IsStableFormula φ ∧ (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

end FirstOrder.Language

/-! ### The theorems -/

namespace P0110

/-- **The answer to the first question is no.** Not every complete supersimple theory of finite
SU-rank has stable forking. -/
theorem not_forall_finite_rank_hasStableForking :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSupersimple →
      T.HasFiniteSURank → T.HasStableForking := by
  sorry

/-- **The answer to the second question is no.** Not every complete, countably categorical, simple
theory in a countable language has stable forking. -/
theorem not_forall_categorical_hasStableForking :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T → T.IsSimple → T.HasStableForking := by
  sorry

/-- **One theory for both questions.** There is a complete theory in a finite relational language
that is countably categorical and supersimple of finite SU-rank and that does not have stable
forking. -/
theorem exists_categorical_finite_rank_not_hasStableForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.IsRelational ∧ Finite L.Symbols ∧ T.IsComplete ∧
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T ∧ T.IsSupersimple ∧ T.HasFiniteSURank ∧
      ¬ T.HasStableForking := by
  sorry

/-- **Failure for two elements.** There is a complete theory `T` in a finite relational language
that is countably categorical and supersimple and has the following properties.

* The type of an `m`-tuple over any set has SU-rank at most `200 * m`.
* There are elements `a` and `b` of a model of `T` such that the type of `a` over the set `{b}`
  forks over the empty set, but no formula in this type that forks over the empty set is an instance
  of a stable formula: if `φ(x; b, …, b)` is true for `x = a` and forks over the empty set, then the
  formula `φ(x; y)` without parameters has the order property.

All finite tuples from the set `{b}` are of the form `(b, …, b)`. So this implies the previous
theorem. -/
theorem exists_two_elements_without_stable_formula :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.IsRelational ∧ Finite L.Symbols ∧ T.IsComplete ∧
      Cardinal.Categorical.{0, 0, 0} ℵ₀ T ∧ T.IsSupersimple ∧
      (∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (m : ℕ) (a : Fin m → M) (C : Set M),
        ¬ L.SURankGE (200 * m + 1) a C) ∧
      ∃ (M : Type) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T) (a b : M),
        L.TypeForks (fun _ : Fin 1 => a) {b} ∅ ∧
        ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
          φ.Realize (Sum.elim (fun _ => a) fun _ => b) → φ.Forks (fun _ => b) ∅ →
            T.HasOrderProperty φ := by
  sorry

end P0110
