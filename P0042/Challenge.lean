module

public import Mathlib.ModelTheory.Satisfiability

/-!
# A simple theory without dependent dividing

A theory `T` has *dependent dividing* if the following holds: whenever a type over a model `N` of
`T` divides over an elementary submodel `M` of `N`, the type contains a formula `φ(x; c)` that
divides over `M` and for which `φ(x; y)` does not have the independence property. A. Chernikov,
*Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165 (2014),
arXiv:1204.0832v3, introduced this notion (Definition 4.13) and proved that every theory with
dependent dividing is NTP₂ (Proposition 4.14). Chernikov writes on page 16: "It is natural to ask if
every NTP₂ theory T has dependent dividing." So the question is:

*Does every NTP₂ theory have dependent dividing?*

Theories in which no formula has the independence property have dependent dividing by definition.
For simple theories, as Chernikov remarks on the same page, dependent dividing is equivalent to the
stable forking conjecture of B. Hart, B. Kim and A. Pillay. If the answer were yes, then every NTP₂
theory without the strict order property would be simple (S. Mutchnik, arXiv:2607.09069v3, page 3).

The answer is no, even for simple theories. It follows from Theorem 1.3 of J. Freitag and S.
Mutchnik, *A counterexample to the stable forking conjecture*, arXiv:2609.00436v2, which gives a
simple theory without stable forking, and from the remark of Chernikov. The proof in Lean is another
one, with another theory. It is simple, but unlike the theory of Freitag and Mutchnik it is not
supersimple.

* `P0042.not_forall_ntp2_hasDependentDividing`: the answer to the question.
* `P0042.exists_simple_not_hasDependentDividing`: there is a complete simple theory in a countable
  language that does not have dependent dividing.
* `P0042.exists_simple_two_types_over_every_model`: there is a complete simple theory in a countable
  language for which this happens over every model `M` and for types of single elements: over some
  model `N ≽ M` there are two types that contain the same instances of formulas without the
  independence property, but only one of the two types divides over `M`.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* The textbooks define the notions below in a monster model of a complete theory `T`. Here the
  tuples lie in some model of `T`, or in an elementary extension of a given model. The condition
  that infinitely many formulas are consistent is replaced by the condition that any finitely many
  of them have a common solution. By compactness, this gives the same notions for complete theories.
* A complete type over a model `N` is the type over `N` of a tuple `a` of elements of an elementary
  extension of `N`.
* A complete theory with a finite model has dependent dividing. So all models of the theories in the
  second and the third theorem are infinite.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`; `L.card` is the number of the symbols
  of the language `L`; `M ↪ₑ[L] N` consists of the elementary embeddings of the structure `M` into
  the structure `N`, and `L.ElementarySubstructure U` of the elementary substructures of `U`.
* `e '' C` is the image of the set `C` under the function `e`, `Set.range e` is the image of `e`,
  and `e ∘ b` is the image of the tuple `b`. `Finset ℕ` consists of the finite sets of natural
  numbers, and `s.card` is the number of the elements of `s`. For finite sequences, `s ++ [i]` is
  `s` with one more entry `i`, and `t <+: s` says that `t` is an initial segment of `s`.
* `Type (max u v w)` and the like are bounds of Lean for the size of the models. By the theorem of
  Löwenheim and Skolem they are no restriction for simple theories, NTP₂ theories, the independence
  property and dividing. The definition of dependent dividing speaks of the models below such a
  bound. The theorems say that the property fails, so the bound makes them only stronger. The
  numbers in `Language.{0, 0}` are bounds of the same kind for the size of a language.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

/-! ### The independence property -/

universe u v

section IndependenceProperty

universe u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b₀, …, bₙ₋₁` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The formula `φ(x; y)` has the **independence property** in `T`: for every `n` there are tuples
`b₀, …, bₙ₋₁` in a model of `T` such that every set of indices is the set of all `i` for which
`φ(a; bᵢ)` is true, for a suitable tuple `a`. (E. Casanovas, *Stable and simple theories*, lecture
notes, 2007, Definition 2.15 and Remark 2.16, where `x` and `y` are exchanged. This does not change
which formulas have the property; see P. Simon, *A guide to NIP theories*, author's version of 2015,
Lemma 2.5.) -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

end FirstOrder.Language

end IndependenceProperty

/-! ### Simple theories and NTP₂ theories -/

universe w u₁ u₂ u₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.)

If `M` is not empty, then the two properties imply `k ≥ 2`. -/
def HasTreePropertyIn : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (A. Chernikov, Definition 3.1. There only `k = 2` is allowed.
This gives the same NTP₂ theories, by the proof of Lemma 3.2 there.)

If `M` is not empty, then the two properties imply `k ≥ 2`. -/
def HasTreePropertyTwoIn : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def HasTreeProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def IsSimple : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def HasTreePropertyTwo (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def IsNTP2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end Theory

/-! ### Dividing -/

section

variable (L) {ι ι' M N : Type*} [L.Structure M] [L.Structure N]

/-- Two families `a` and `b` of elements of structures, with the same set of indices, have the
**same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

variable {M : Type w} [L.Structure M]

variable (L) in
/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. A formula with parameters from `C` is given as a formula without
parameters whose variables are those of the tuple and one more variable for each element of `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, c₂, …` of tuples with the same type as
`b` over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (E. Casanovas,
Definition 3.6.)

If `φ(x; b)` has a solution, then this implies `k ≥ 2`. -/
def Formula.Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, L.SameTypeOver (e '' C) (c i) (e ∘ b)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

variable (L) in
/-- The type of the tuple `a` over the set `B` **divides** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that divides over `C`. (E. Casanovas,
Definition 4.1.) -/
def TypeDivides (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Divides b C

end FirstOrder.Language

namespace P0042

/-! ### Dependent dividing -/

/-- The complete theory `T` has **dependent dividing** if the following holds for all models `M ≼ N`
of `T` and every complete type `p(x)` over `N`, in finitely many variables, that divides over `M`:
there are a formula `φ(x; y)` without the independence property and a tuple `c` from `N` such that
`φ(x; c)` belongs to `p` and divides over `M`. (A. Chernikov, Definition 4.13.)

The models `M` and `N` are elementary substructures of a third model `U`, and `p` is the type over
`N` of a tuple `a` from `U`. This covers all types, because every complete type over `N` is realized
in an elementary extension of `N`. -/
def HasDependentDividing {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (U : Type (max u v)) [L.Structure U] [Nonempty U] [U ⊨ T] (M N : L.ElementarySubstructure U),
    (M : Set U) ⊆ N → ∀ (m : ℕ) (a : Fin m → U), L.TypeDivides a (N : Set U) (M : Set U) →
      ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (c : Fin n → U),
        ¬ T.HasIndependenceProperty φ ∧ (∀ i, c i ∈ N) ∧ φ.Realize (Sum.elim a c) ∧
          φ.Divides c (M : Set U)

/-- The formula `φ(x; y, d)`, with a tuple `d` of parameters from the structure `M`, has the
**independence property**: for every `n` there are tuples `b₀, …, bₙ₋₁` in an elementary extension
`V` of `M` such that every set of indices is the set of all `i` for which `φ(a; bᵢ, d)` is true, for
a suitable tuple `a` from `V`. -/
def HasIndependencePropertyOver {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}
    {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ (β ⊕ γ))) (d : γ → M) : Prop :=
  ∀ n : ℕ, ∃ (V : Type (max u v w)) (_ : L.Structure V) (e : M ↪ₑ[L] V) (b : Fin n → β → V),
    ∀ I : Set (Fin n), ∃ a : α → V, ∀ i,
      φ.Realize (Sum.elim a (Sum.elim (b i) (e ∘ d))) ↔ i ∈ I

/-! ### The theorems -/

/-- **The answer to the question is no.** Not every complete NTP₂ theory has dependent dividing. -/
theorem not_forall_ntp2_hasDependentDividing :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNTP2 → HasDependentDividing T := by
  sorry

/-- **A simple theory without dependent dividing.** There is a complete theory in a countable
language that is simple and does not have dependent dividing. -/
theorem exists_simple_not_hasDependentDividing :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ¬ HasDependentDividing T := by
  sorry

/-- **Failure over every model.** There is a complete simple theory `T` in a countable language with
the following property. For every model `M` of `T` there are a model `U`, an elementary embedding
`i` of `M` into `U`, a model `N ≼ U` that contains the image of `M`, and elements `a` and `a'` of
`U`, written as tuples of length one, such that:

* the type of `a` over `N` divides over `M`;
* the type of `a'` over `N` does not divide over `M`;
* if `φ(x; y, d)` is a formula with parameters `d` from `M` that does not have the independence
  property, and `c` is a tuple from `N`, then `φ(a; c, d)` is true if and only if `φ(a'; c, d)` is
  true.

So no formula `φ(x; c)` in the type of `a` over `N` for which `φ(x; y)` does not have the
independence property divides over `M`. This implies the second theorem.

The model `M` may have any size. (In Lean the theory is allowed to depend on the bound `w` for this
size. In the proof it does not.) -/
theorem exists_simple_two_types_over_every_model :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsSimple ∧
      ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
        ∃ (U : Type w) (_ : L.Structure U) (i : M ↪ₑ[L] U) (N : L.ElementarySubstructure U)
          (a a' : Fin 1 → U), Set.range i ⊆ N ∧
            L.TypeDivides a (N : Set U) (Set.range i) ∧
            ¬ L.TypeDivides a' (N : Set U) (Set.range i) ∧
            ∀ (n l : ℕ) (φ : L.Formula (Fin 1 ⊕ (Fin n ⊕ Fin l))) (c : Fin n → U) (d : Fin l → M),
              (∀ j, c j ∈ N) → ¬ HasIndependencePropertyOver φ d →
                (φ.Realize (Sum.elim a (Sum.elim c (i ∘ d))) ↔
                  φ.Realize (Sum.elim a' (Sum.elim c (i ∘ d)))) := by
  sorry

end P0042
