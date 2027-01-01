module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.BooleanSubalgebra

/-!
# A convexly orderable theory that is not a reduct of a VC-minimal theory

V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, Arch. Math. Logic 52 (2013),
arXiv:1110.4274v1, Section 4, ask:

*If `T` is convexly orderable, then is `T` the reduct of a VC-minimal theory?*

In Section 2 they ask the same for structures: *Does being the reduct of a structure with a
VC-minimal theory characterize convex orderability?* The question is also in the thesis of
V. Guingona, *On definability of types in dependent theories*, University of Maryland, 2011,
page 123.

The VC-minimal theories of H. Adler include the strongly minimal and the weakly o-minimal theories
and the theories of algebraically closed valued fields. But a reduct of a VC-minimal theory need not
be VC-minimal. For example, the theory of dense cyclic orders is not VC-minimal, but it is the
reduct of an o-minimal theory (Guingona and Laskowski, Example 1.3). Convex orderability was
introduced as a more robust property. Every VC-minimal theory is convexly orderable (Guingona and
Laskowski, Theorem 2.4), and so are all reducts of convexly orderable theories (J. Flenner and
V. Guingona, *Convexly orderable groups and valued fields*, arXiv:1210.0404v2, Proposition 2.2). So
every reduct of a VC-minimal theory is convexly orderable, and the question is whether the converse
holds.

For the theories of infinite ordered groups, of abelian groups and of ordered fields it holds,
because the convexly orderable ones among them are VC-minimal (Flenner and Guingona, Theorems 3.1
and 5.11; V. Guingona, *On VC-minimal fields and dp-smallness*, arXiv:1307.8004v1, Theorem 1.7).

In general the answer is no.

* `P0077.exists_convexlyOrderable_not_reduct` is the answer for theories. There is a complete theory
  in a countable language that is convexly orderable, but not the reduct of any VC-minimal theory.
  It is even stable and weakly VC-minimal.
* `P0077.exists_convexlyOrderable_structure_not_reduct` is the answer for structures. There is a
  convexly orderable structure such that no expansion of it by new relations, functions and
  constants has a VC-minimal theory.

In the same place Guingona and Laskowski also ask whether every convexly orderable theory is weakly
VC-minimal. The two theorems say nothing about this second question.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. An *instance* of `φ` is a formula
  `φ(x; b)`. The formula `φ` itself has no parameters.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`. If the index set of `x` is `Fin 1`, then `x` is a
  single variable, and `![a]` is the tuple with the single entry `a`.
* `Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)` is the set of all pairs of a number `n` and a formula
  `φ(x; y)`, where `x` is a single variable and `y` has length `n`. The two entries of such a pair
  `p` are `p.1` and `p.2`.
* `(Set.univ : Set M).Definable₁ L D` says that the set `D` of elements of `M` is definable by a
  formula of `L` with arbitrary parameters from `M`. `BooleanSubalgebra.closure 𝒜` is the set of all
  Boolean combinations of members of `𝒜`.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `M ⊨ T` says that `M` is a model of `T`; `T ⊨ᵇ σ` says that the sentence `σ` follows from `T`.
  `L.completeTheory M` is the set of all sentences of `L` that are true in `M`. All models are
  nonempty. `Countable L.Symbols` says that the language `L` has only countably many symbols.
* `ι : L →ᴸ L'` is a map from the symbols of `L` to the symbols of `L'`, for example the inclusion
  if `L'` contains `L`, and `ι.onSentence σ` is the sentence `σ` with the new symbols. If `M` is a
  structure for `L` and for `L'`, then `ι.IsExpansionOn M` says that every symbol of `L` has the
  same meaning in `M` as its image in `L'`. In other words, the structure for `L'` is an *expansion*
  of the structure for `L`. Languages have only one sort, so an expansion has no new elements.
* The sources define VC-minimal, weakly VC-minimal and stable theories in a monster model of a
  complete theory. Here the conditions are about all models of the theory. For complete theories
  this is the same, by the compactness theorem and the theorem of Löwenheim and Skolem.
* In the definitions, `Type (max u v)` is a bound of Lean for the size of the models. By the theorem
  of Löwenheim and Skolem it is no restriction. The numbers and letters in `Language.{0, 0}` and
  `Language.{u, v}` are bounds of the same kind for the size of a language. In the theorems, the
  language `L'` may have any size. (In Lean the example is allowed to depend on the bound for this
  size. In the proof it does not.)
* A complete theory with a finite model is VC-minimal, because the formula `x = y` is enough. So all
  models of the theory in the first theorem are infinite.
-/

@[expose] public section

open FirstOrder

universe u v u₁ u₂ w

/-! ### VC-minimal and weakly VC-minimal theories -/

namespace Set

variable {X : Type w}

/-- Two subsets `A` and `B` of a set **cross** each other, or are *independent*, if none of the four
sets `A ∩ B`, `A \ B`, `B \ A` and `(A ∪ B)ᶜ` is empty. So two sets do not cross each other if and
only if they are disjoint, or one of them contains the other, or their union is the whole set.
(H. Adler, *Theories controlled by formulas of Vapnik-Chervonenkis codimension 1*, preprint, 2008,
Remark 1.) -/
def Crosses (A B : Set X) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

end Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The set `φ(M; b)` of all elements `a` of the structure `M` for which `φ(a; b)` is true. Here `x`
is a single variable. -/
def unarySet (φ : L.Formula (Fin 1 ⊕ β)) (b : β → M) : Set M := {a | φ.Realize (Sum.elim ![a] b)}

end Formula

namespace Theory

variable (T : L.Theory)

/-- The theory `T` is **VC-minimal**: there is a set `Φ` of formulas `φ(x; y)`, where `x` is a
single variable and the length of `y` depends on the formula, such that every model `M` of `T` has
the following two properties. No two sets `φ(M; b)` and `ψ(M; c)` with `φ` and `ψ` in `Φ` cross each
other. Every subset of `M` that is definable with parameters is a Boolean combination of sets
`φ(M; b)` with `φ` in `Φ`. (H. Adler, Definition 3; Guingona and Laskowski, Definition 1.1.)

Other authors ask that any two of the sets `φ(M; b)` are disjoint or nested (Flenner and Guingona,
Section 1.1). This is a stronger condition, so the theorems below hold for this definition, too. -/
def IsVCMinimal : Prop :=
  ∃ Φ : Set (Σ n : ℕ, L.Formula (Fin 1 ⊕ Fin n)),
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
      (∀ φ ∈ Φ, ∀ ψ ∈ Φ, ∀ (b : Fin φ.1 → M) (c : Fin ψ.1 → M),
        ¬ (φ.2.unarySet b).Crosses (ψ.2.unarySet c)) ∧
      ∀ D : Set M, (Set.univ : Set M).Definable₁ L D →
        D ∈ BooleanSubalgebra.closure {A | ∃ φ ∈ Φ, ∃ b : Fin φ.1 → M, A = φ.2.unarySet b}

/-- The formula `φ(x; y)`, where `x` is a single variable, has **independence dimension at most
one** in the theory `T`: in every model `M` of `T`, no two sets `φ(M; b)` and `φ(M; c)` cross each
other. (Guingona and Laskowski, Section 1.) -/
def IndependenceDimensionLEOne {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (b c : Fin n → M),
    ¬ (φ.unarySet b).Crosses (φ.unarySet c)

/-- The theory `T` is **weakly VC-minimal**: in every model `M` of `T`, every subset of `M` that is
definable with parameters is a Boolean combination of sets `φ(M; b)`, where each of the formulas
`φ(x; y)` has independence dimension at most one. Sets that belong to different formulas may cross
each other. (Guingona and Laskowski, Definition 3.1.) -/
def IsWeaklyVCMinimal : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (D : Set M),
    (Set.univ : Set M).Definable₁ L D →
      D ∈ BooleanSubalgebra.closure {A | ∃ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
        T.IndependenceDimensionLEOne φ ∧ ∃ b : Fin n → M, A = φ.unarySet b}

end Theory

/-! ### Convexly orderable theories -/

/-- The structure `M` is **convexly orderable**: it has a linear order, which need not be definable,
such that for every formula `φ(x; y)` in which `x` is a single variable there is a number `K` for
which all sets `φ(M; b)` are unions of at most `K` convex sets. A set is *convex* (`OrdConnected`)
if it contains with any two elements all elements between them. (Guingona and Laskowski,
Definition 2.1.) -/
def IsConvexlyOrderable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ _ : LinearOrder M, ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ∃ K : ℕ, ∀ b : Fin n → M,
    ∃ 𝒞 : Finset (Set M), 𝒞.card ≤ K ∧ (∀ C ∈ 𝒞, C.OrdConnected) ∧ φ.unarySet b = ⋃ C ∈ 𝒞, C

/-- The theory `T` is **convexly orderable** if all its models are. (Guingona and Laskowski,
Definition 2.1. By their Proposition 2.3, a complete theory is convexly orderable if one of its
models is.) -/
def Theory.IsConvexlyOrderable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], L.IsConvexlyOrderable M

/-! ### Stable theories -/

/-- The formula `φ(x; y)` has the **order property** in the structure `M`: there are tuples
`a₀, a₁, a₂, …` and `b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`. (P. Simon,
*A guide to NIP theories*, author's version of 2015, Definition 2.53, with `i ≤ j` in the place of
`i < j`. This gives the same property, because one can leave out `a₀` or `b₀`.) -/
def Formula.HasOrderPropertyIn {α : Type u₁} {β : Type u₂} (φ : L.Formula (α ⊕ β)) (M : Type w)
    [L.Structure M] : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

namespace Theory

/-- The formula `φ(x; y)` has the order property in some model of `T`. -/
def HasOrderProperty {α : Type u₁} {β : Type u₂} (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- The formula `φ(x; y)` is **stable** in the theory `T`: it does not have the order property in
any model of `T`. (P. Simon, Definition 2.56.) -/
def IsStableFormula {α : Type u₁} {β : Type u₂} (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ¬ T.HasOrderProperty φ

/-- The theory `T` is **stable**: all formulas `φ(x; y)` in finitely many variables are stable.
(P. Simon, Definition 2.56.) -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0077

/-- **The answer for theories is no.** There is a complete theory `T` in a countable language `L`
that is convexly orderable, stable and weakly VC-minimal, but not the reduct of any VC-minimal
theory `T'`, in whatever language `L'`. That `T` is the *reduct* of `T'` means that a sentence of
`L` follows from `T` if and only if it follows from `T'`. Here `ι` is a map from the symbols of `L`
to the symbols of `L'`, for example the inclusion.

The language `L'` may also contain new constant symbols. So the theory does not become VC-minimal if
elements of a model are named, and it is not the reduct of a theory that becomes VC-minimal in this
way. -/
theorem exists_convexlyOrderable_not_reduct :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧
      T.IsConvexlyOrderable ∧ T.IsStable ∧ T.IsWeaklyVCMinimal ∧
      ∀ (L' : Language.{u, v}) (ι : L →ᴸ L') (T' : L'.Theory),
        (∀ σ : L.Sentence, T ⊨ᵇ σ ↔ T' ⊨ᵇ ι.onSentence σ) → ¬ T'.IsVCMinimal := by
  sorry

/-- **The answer for structures is no.** There is a structure `M` for a countable language `L` that
is convexly orderable, but not the reduct of any structure with a VC-minimal theory: if `M` is
expanded by new relations, functions and constants to a structure for a language `L'`, then the
theory of the expansion is not VC-minimal. -/
theorem exists_convexlyOrderable_structure_not_reduct :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (_ : L.Structure M),
      Countable L.Symbols ∧ L.IsConvexlyOrderable M ∧
      ∀ (L' : Language.{u, v}) (ι : L →ᴸ L') [L'.Structure M] [ι.IsExpansionOn M],
        ¬ (L'.completeTheory M).IsVCMinimal := by
  sorry

end P0077
