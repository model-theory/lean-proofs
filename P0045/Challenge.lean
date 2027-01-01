module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Bundled
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Invariant types with the same Morley sequences need not be compatible in NTP₂ theories

Let `T` be an NTP₂ theory with the monster model `U`, and let `M` be a small elementary submodel of
`U`. Let `p` and `q` be `M`-invariant types: complete types over `U` that are fixed by all
automorphisms of `U` over `M`. A Morley sequence of `p` over `M` is a sequence `a₀, a₁, …` such that
every `aᵢ` realizes the restriction of `p` to `M ∪ {aⱼ | j < i}`. All Morley sequences of `p` over
`M` have the same type over `M`. It is denoted by `p^(ω)|_M`.

The types `p` and `q` are *compatible* over `M` if they can be amalgamated over independent sets of
parameters: for all small sets `B` and `C` that contain `M` and are independent over `M`, the
restrictions of `p` to `B` and of `q` to `C` have a common realization that is independent from
`B ∪ C` over `M`. Here independence means nonforking. P. Simon, *On amalgamation in NTP₂ theories
and generically simple generics*, Notre Dame J. Formal Logic 61 (2020), arXiv:1708.00182v1,
Question 2.6, asks:

*Assume that `p` and `q` are `M`-invariant types such that `p^(ω)|_M = q^(ω)|_M`. Does it follow
that `p` and `q` are compatible?*

Simon remarks that this is true in the two classes of theories that NTP₂ theories generalize. In a
simple theory, any two `M`-invariant types with the same restriction to `M` are compatible. In an
NIP theory, the condition implies `p = q`. S. Mutchnik, *Properties of independence in NSOP₃
theories*, arXiv:2305.09908v2, comes back to the question (Question 5.2). The introduction explains
that a positive answer would give an independence theorem for invariant types with the same Morley
sequences in all NTP₂ theories.

The answer is no, also for types in a single variable. There are two examples. The first one is the
theory of a generic ultrametric space whose balls have two colours. The second one is the theory, in
the language of rings, of the field `F((t^ℚ))` of generalized power series with rational exponents
and coefficients in a finite field `F`. The elements of this field are the formal sums `∑ a_γ t^γ`
with `γ` in `ℚ` and `a_γ` in `F` whose support `{γ | a_γ ≠ 0}` is well-ordered.

* `P0045.exists_not_compatible` is the answer to the question.
* `P0045.exists_forks_for_all_conjugates` is stronger. In the definition of Simon, the set `B` may
  be replaced by a conjugate `B'` over `M`, and it is required that `B'` is independent from `C`
  over `M`, or that `C` is independent from `B'`. By the second theorem there are `B` and `C` such
  that `B` is independent from `C` over `M`, but the types cannot be amalgamated for any conjugate
  `B'` of `B`, whatever its position is. So the answer does not depend on the version of the
  definition.
* `P0045.exists_counterexample_ultrametric` and `P0045.exists_counterexample_hahnSeries` are
  Theorem 1.3 of the paper that has the title of this file (see `README.md`), for its two examples.
  The types `p` and `q` have all properties that are listed in `P0045.IsCounterexample`, and so they
  are not compatible over `M`.

The first three theorems say that there is a theory with certain properties. In the proof this is
the theory of the first example. The last theorem is about the theories of the fields `F((t^ℚ))`.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. Index sets may be infinite.
* A formula with parameters from a set `C` is given as a formula without parameters that has one
  more variable for each element of `C`. To this variable one assigns the element itself. In Lean
  this is the tuple `fun c : C => (c : M)`, or `id` if `C` is the whole structure.
* `Fin n` is the set `{0, …, n - 1}`. So `L.GlobalType U (Fin 1)` consists of the complete types
  over `U` in a single variable.
* *Small* means: with fewer than `κ` elements. `#B` is the number of elements of the set `B`. The
  cardinal `κ` is uncountable, and otherwise arbitrary.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `M ⊨ T` says that `M` is a model of `T`, and `T.ModelType` consists of the models of `T`; `L.card`
  is the number of the symbols of the language `L`; `L.ElementarySubstructure U` consists of the
  elementary substructures of `U`, and `(M : Set U)` is the set of the elements of such a
  substructure `M`; `e : M ↪ₑ[L] N` is an elementary embedding, `e '' C` is the image of the set
  `C`, and `e ∘ b` is that of the tuple `b`; `U ≃[L] U` consists of the automorphisms of `U`.
* `Finset X` consists of the finite subsets of `X`, and `s.card` is the number of elements of `s`.
* `F⟦ℚ⟧` is the field `F((t^ℚ))`. The words `[Field F] [Finite F]` say that `F` is a finite field.
  For every prime power `q` there is exactly one with `q` elements, up to isomorphism.
  `Language.ring` is the language of rings, and `L.completeTheory M` is the set of all sentences of
  the language `L` that are true in `M`.
* If `B` is a set, then `fun b : B => (b : U)` is the tuple of all its elements. A set `B'` with the
  same type over `M` as `B` is given by a map `f` on `B` such that the tuples of all `b` and of all
  `f b`, with `b ∈ B`, have the same type over `M`. The set `B'` is the image `Set.range f`.
* `Function.uncurry a` is the sequence `a` of tuples as one infinite tuple.
* The letters and numbers in `Type w`, `Language.{0, 0}`, `Cardinal.{0}` and so on are bounds of
  Lean for the sizes of sets. The definitions speak of models in `Type (max u v u₁ u₂)` and of
  elementary extensions in `Type (max u v w)`. By the theorem of Löwenheim and Skolem this is no
  restriction.
-/

@[expose] public section

open Cardinal

/-! ### Types over sets, and forking -/

section

universe u v u_1 u_3 u_4

/-- Two tuples `a` and `b` in structures `M` and `N` **have the same type** (over the empty set):
they satisfy the same formulas. -/
def FirstOrder.Language.SameType (L : Language.{u, v}) {ι : Type u_1} {M : Type u_3} {N : Type u_4}
    [L.Structure M] [L.Structure N] (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

universe u v w u₁ u₂

namespace FirstOrder.Language

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (L : Language.{u, v}) {α : Type u₁} {M : Type w} [L.Structure M] (C : Set M)
    (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

section

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension `N` of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as
`b` over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (E. Casanovas, *Stable and
simple theories*, lecture notes, 2007, Definition 3.6. There `k ≥ 2`, which makes no difference.) -/
def Formula.Divides {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) :
    Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, L.SameTypeOver (e '' C) (c i) (e ∘ b)) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(E. Casanovas, Definition 4.3.) -/
def Formula.Forks {M : Type w} [L.Structure M] (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) :
    Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, (ψ l).Divides (d l) (e '' C)) ∧
    ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. If it does not fork over `C`,
then `a` is **independent** from `B` over `C`. (Below, `B` always contains `C`.) -/
def TypeForks (L : Language.{u, v}) {α : Type u₁} {M : Type w} [L.Structure M] (a : α → M)
    (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.Forks b C

/-! ### NTP₂ theories -/

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. By compactness, this is the usual condition that the formulas
`φ(x; b i (f i))` for all `i` are consistent. (A. Chernikov, *Theories without the tree property of
the second kind*, Ann. Pure Appl. Logic 165 (2014), arXiv:1204.0832v3, Definition 3.1, where only
`k = 2` is allowed. This gives the same NTP₂ theories, by the proof of Lemma 3.2 there.) -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end

/-! ### Global types -/

/-- A **global type** over the structure `U`, in the variables with the index set `α`: a complete
type with parameters from `U`. So it is a set of formulas with parameters from `U` such that any
finitely many of them have a common solution in `U`, and which contains every formula or its
negation. -/
structure GlobalType (L : Language.{u, v}) (U : Type w) [L.Structure U] (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ U))
  /-- Finitely many formulas of the type are satisfied by some tuple. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ formulas →
    ∃ a : α → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

namespace GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; b)` belongs to the type `p`. -/
def Contains (p : L.GlobalType U α) (φ : L.Formula (α ⊕ β)) (b : β → U) : Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The tuple `a` **realizes** the restriction of the global type `p` to the set `A`: it satisfies
all formulas in `p` whose parameters belong to `A`. -/
def Realizes (p : L.GlobalType U α) (A : Set U) (a : α → U) : Prop :=
  ∀ φ : L.Formula (α ⊕ A), p.Contains φ (fun c => (c : U)) →
    φ.Realize (Sum.elim a fun c => (c : U))

/-- The global type `p` is **invariant** over the set `A`: if the tuples `b` and `c` have the same
type over `A`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; c)`. In a monster model
and for small sets `A` this means that the automorphisms over `A` fix `p`. (P. Simon, *A guide to
NIP theories*, author's version of 2015, Definition 2.15.) -/
def IsInvariant (p : L.GlobalType U α) (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U),
    L.SameTypeOver A b c → (p.Contains φ b ↔ p.Contains φ c)

/-- The global type `p` is **finitely satisfiable** in the set `A`: any finitely many formulas in
`p` are satisfied by a common tuple from `A`. Then `p` is invariant over `A`. (P. Simon, *A guide to
NIP theories*, Example 2.17.) -/
def IsFinitelySatisfiableIn (p : L.GlobalType U α) (A : Set U) : Prop :=
  ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ p.formulas →
    ∃ a : α → U, (∀ k, a k ∈ A) ∧ ∀ φ ∈ s, φ.Realize (Sum.elim a id)

/-- The sequence `a₀, a₁, …` of tuples is a **Morley sequence** of the global type `p` over the set
`A`: every `aᵢ` realizes the restriction of `p` to `A` and the entries of the `aⱼ` with `j < i`.
(P. Simon, *A guide to NIP theories*, Section 2.2.1.) -/
def IsMorleySequence (p : L.GlobalType U α) (A : Set U) (a : ℕ → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

/-- The global types `p` and `q` are **compatible** over the set `A`: for all small sets `B` and `C`
that contain `A`, and for every set `B'` that has the same type as `B` over `A` and is independent
from `C` over `A`, there is a common realization `a` of the restrictions of `p` to `B'` and of `q`
to `C` that is independent from `B' ∪ C` over `A`. (P. Simon, Definition 2.5; in this form
S. Mutchnik, Question 5.2.) -/
def Compatible (κ : Cardinal.{w}) (A : Set U) (p q : L.GlobalType U α) : Prop :=
  ∀ B C : Set U, A ⊆ B → A ⊆ C → #B < κ → #C < κ →
    ∀ f : B → U, L.SameTypeOver A (fun b : B => (b : U)) f → ¬ L.TypeForks f C A →
      ∃ a : α → U, p.Realizes (Set.range f) a ∧ q.Realizes C a ∧
        ¬ L.TypeForks a (Set.range f ∪ C) A

end GlobalType

end FirstOrder.Language

namespace P0045

open FirstOrder FirstOrder.Language
open scoped HahnSeries

variable {L : Language.{u, v}} {U : Type w} [L.Structure U]

/-- The global types `p` and `q` **have the same Morley sequences** over the set `A`: both have
Morley sequences over `A`, and all Morley sequences of `p` and of `q` over `A` have the same type
over `A`. This is the condition `p^(ω)|_A = q^(ω)|_A`. -/
def SameMorleySequences {α : Type u₁} (A : Set U) (p q : L.GlobalType U α) : Prop :=
  (∃ a, p.IsMorleySequence A a) ∧ (∃ b, q.IsMorleySequence A b) ∧
    ∀ a b, p.IsMorleySequence A a → q.IsMorleySequence A b →
      L.SameTypeOver A (Function.uncurry a) (Function.uncurry b)

/-! ### Monster models -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (U : Type w) [L.Structure U] :
    Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a set `A` that has
  fewer than `κ` elements. If any finitely many formulas in `S` have a common solution, then all of
  them have a common solution. -/
  saturated (A : Set U) (S : Set (L.Formula (Fin 1 ⊕ A))) : #A < κ →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → U, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : U))) →
    ∃ a : Fin 1 → U, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : U))
  /-- If two tuples with fewer than `κ` entries have the same type, then some automorphism maps the
  first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → U) : #ι < κ → L.SameType a b →
    ∃ σ : U ≃[L] U, ∀ i, σ (a i) = b i

/-! ### The properties of the two types -/

/-- The global types `p` and `q` in a single variable are a **counterexample** over the elementary
substructure `M` of `U`: they have the properties (i), (ii) and (iii) of Theorem 1.3 of the paper.
So they have the same Morley sequences over `M`, but they are not compatible over `M`. -/
structure IsCounterexample {L : Language.{0, 0}} {U : Type} [L.Structure U]
    (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)) : Prop where
  /-- (i) Both types are finitely satisfiable in `M`. -/
  isFinitelySatisfiableIn : p.IsFinitelySatisfiableIn (M : Set U) ∧
    q.IsFinitelySatisfiableIn (M : Set U)
  /-- (i) Hence both types are invariant over `M`. -/
  isInvariant : p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U)
  /-- (ii) Both types have the same Morley sequences over `M`. -/
  sameMorleySequences : SameMorleySequences (M : Set U) p q
  /-- (iii) There are countable sets `B` and `C` that contain `M` such that `B` is independent from
  `C` over `M`, and such that the following holds. The restrictions of `p` to `B` and of `q` to `C`
  have no common realization. For every set `B'` with the same type as `B` over `M`, given by its
  enumeration `f` along `B`, if `a` realizes the restrictions of `p` to `B'` and of `q` to `C`, then
  the type of `a` over `B' ∪ C` forks over `M`. -/
  exists_sets : ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
    ¬ L.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
    (¬ ∃ a, p.Realizes B a ∧ q.Realizes C a) ∧
    ∀ f : B → U, L.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
      ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
        L.TypeForks a (Set.range f ∪ C) (M : Set U)

/-- The theory of the field `K` in the language of rings: the set of all sentences that are true in
`K`. The symbols `+`, `·`, `-`, `0`, `1` have their usual meaning (`compatibleRingOfRing`). -/
noncomputable def fieldTheory (K : Type u) [Field K] : Language.ring.Theory :=
  letI := Ring.compatibleRingOfRing K
  Language.ring.completeTheory K

/-! ### The theorems -/

/-- **The answer to the question of Simon is no.** There is a complete NTP₂ theory `T` in a
countable language with the following property. For every uncountable cardinal `κ`, the theory has a
monster model for `κ`, and in every such monster model `U` there are a countable elementary
submodel `M` and two `M`-invariant global types `p` and `q` in a single variable that have the same
Morley sequences over `M`, but are not compatible over `M`. -/
theorem exists_not_compatible :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → (∃ U : T.ModelType.{0, 0, 0}, IsMonster L κ U) ∧
        ∀ U : T.ModelType.{0, 0, 0}, IsMonster L κ U →
          ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
            p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
            SameMorleySequences (M : Set U) p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  sorry

/-- **The amalgamation fails for all conjugates of `B`.** There is a complete NTP₂ theory `T` in a
countable language with the following property. In every monster model `U` of `T` for an uncountable
cardinal `κ` there are a countable elementary submodel `M` and two `M`-invariant global types `p`
and `q` in a single variable that have the same Morley sequences over `M`, and there are countable
sets `B` and `C` that contain `M` such that `B` is independent from `C` over `M`, but such that the
following holds for every set `B'` with the same type as `B` over `M`: if `a` realizes the
restrictions of `p` to `B'` and of `q` to `C`, then the type of `a` over `B' ∪ C` forks over `M`. -/
theorem exists_forks_for_all_conjugates :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ (κ : Cardinal.{0}) (U : T.ModelType.{0, 0, 0}), ℵ₀ < κ → IsMonster L κ U →
        ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
          p.IsInvariant (M : Set U) ∧ q.IsInvariant (M : Set U) ∧
          SameMorleySequences (M : Set U) p q ∧
          ∃ B C : Set U, (M : Set U) ⊆ B ∧ (M : Set U) ⊆ C ∧ B.Countable ∧ C.Countable ∧
            ¬ L.TypeForks (fun b : B => (b : U)) C (M : Set U) ∧
            ∀ f : B → U, L.SameTypeOver (M : Set U) (fun b : B => (b : U)) f →
              ∀ a, p.Realizes (Set.range f) a → q.Realizes C a →
                L.TypeForks a (Set.range f ∪ C) (M : Set U) := by
  sorry

/-- **The main theorem for the first example.** There is a complete NTP₂ theory `T` in a countable
language with the following property. For every uncountable cardinal `κ`, the theory has a monster
model for `κ`, and in every such monster model `U` there are a countable elementary submodel `M` and
two global types `p` and `q` in a single variable that have the properties (i), (ii) and (iii) in
`P0045.IsCounterexample`. In particular, they are not compatible over `M`. In the proof, `T` is the
theory of a generic ultrametric space whose balls have two colours. -/
theorem exists_counterexample_ultrametric :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ → (∃ U : T.ModelType.{0, 0, 0}, IsMonster L κ U) ∧
        ∀ U : T.ModelType.{0, 0, 0}, IsMonster L κ U →
          ∃ (M : L.ElementarySubstructure U) (p q : L.GlobalType U (Fin 1)), Countable M ∧
            IsCounterexample M p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  sorry

/-- **The main theorem for the second example.** Let `F` be a finite field. The theory of the field
`F((t^ℚ))` of generalized power series, in the language of rings, is a complete NTP₂ theory with the
following property. For every uncountable cardinal `κ`, the theory has a monster model for `κ`, and
in every such monster model `U` there are a countable elementary submodel `M` and two global types
`p` and `q` in a single variable that have the properties (i), (ii) and (iii) in
`P0045.IsCounterexample`. In particular, they are not compatible over `M`. -/
theorem exists_counterexample_hahnSeries (F : Type u) [Field F] [Finite F] :
    (fieldTheory F⟦ℚ⟧).IsComplete ∧ (fieldTheory F⟦ℚ⟧).IsNTP2 ∧
      ∀ κ : Cardinal.{0}, ℵ₀ < κ →
        (∃ U : (fieldTheory F⟦ℚ⟧).ModelType.{0, 0, 0}, IsMonster Language.ring κ U) ∧
        ∀ U : (fieldTheory F⟦ℚ⟧).ModelType.{0, 0, 0}, IsMonster Language.ring κ U →
          ∃ (M : Language.ring.ElementarySubstructure U)
            (p q : Language.ring.GlobalType U (Fin 1)), Countable M ∧
            IsCounterexample M p q ∧ ¬ p.Compatible κ (M : Set U) q := by
  sorry

end P0045
