module

public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# A characterization of NTP₂ theories by singular local character

Let `T` be a complete theory with the monster model `U`, and let `|T|` be the number of the formulas
of its language. In a simple theory, every type over a set `A` does not divide over some subset of
`A` of size at most `|T|`. This property is called local character, and only simple theories have
it. I. Kaplan and P. Simon, *Some NIP-like phenomena in NTP₂*, in: Model Theory and Groups, Münster
Lectures in Mathematics 5 (2026), arXiv:1707.05087v2, prove a weaker property for NIP theories,
which they call singular local character (Theorem 5.1). Let `μ` be a singular cardinal with
`|T| < cf(μ)`. Then every type over a set `A` of size `μ` does not divide over some subset of `A` of
size less than `μ`, and every type over a model `M` of size `μ` is finitely satisfiable in some
model `N ≼ M` of size less than `μ`. In particular, it does not fork over `N`.

The class of NTP₂ theories contains all simple theories and all NIP theories. Kaplan and Simon ask
whether the statements on dividing and forking are true in all NTP₂ theories (Question 5.2). Then
they ask the same for types over the monster model, which are called global types (Question 5.7):

*Assume `T` is NTP₂ and that `p(x) ∈ S(ℭ)` is a global (finitary) type which does not fork over a
model `M` such that `μ = |M|` is singular with `|T| < cof(μ)`. Does it follow that `p` does not fork
over some model `M₀ ≺ M` such that `|M₀| < μ`, or at least over some `M₀ ≺ ℭ` of size `< μ`?*

Here `ℭ` is the monster model `U`. A weaker version of the question is about types `p` that are
finitely satisfiable in `M`. In simple theories the answers are yes, because dividing has local
character and forking is transitive. For NIP theories Kaplan and Simon prove the weaker version
(Corollary 5.4). The first version was not known for them, and Question 5.8 asks whether it is true
there for types that are invariant over `M`.

The answer to all these questions is yes, also in the strongest version, where `M₀` is a submodel of
`M`. Conversely, each of the statements in Questions 5.2 and 5.7 characterizes the NTP₂ theories.

* `P0046.exists_smaller_model_nonforking` is the answer to Question 5.7.
* `P0046.localCharacter_over_models_and_sets` is the answer to Question 5.2.
* `P0046.exists_smaller_model_invariant` is the answer to Question 5.8.
* `P0046.isNTP2_tfae`: let `μ` be a singular cardinal with `|T| < cf(μ)`. Then `T` is NTP₂ if and
  only if the statement of Question 5.7 is true for this `μ`. The same holds for the weakest version
  of it and for the two statements of Question 5.2. It is enough to consider types in a single
  variable.
* `P0046.exists_type_that_divides`: if `T` is not NTP₂, then for every cardinal `μ > |T|` there is a
  global type that is finitely satisfiable in a model of size `μ`, but divides over all sets of size
  less than `μ`.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → U` and `b : β → U` of elements of a structure `U`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `U`. `Fin n` is the set
  `{0, …, n - 1}`, so a tuple with the index set `Fin n` has length `n`.
* A formula with parameters from a set `C` is given as a formula without parameters that has one
  more variable for each element of `C`. To this variable one assigns the element itself. In Lean
  this is the tuple `fun c : C => (c : U)`, or `id` if `C` is the whole structure.
* As in the source, everything takes place in a monster model `U` for a cardinal `κ`, and the
  cardinal `μ` is less than `κ`. *Models* are elementary substructures of `U`. They are the elements
  of `L.ElementarySubstructure U`. `N ≤ M` says that `N` is contained in `M`, and `(M : Set U)` is
  the set of the elements of `M`.
* A type in `n` variables over a set `A` with fewer than `κ` elements is given by a tuple `a` of
  length `n` in `U` that realizes it.
* `Finset X` consists of the finite subsets of `X`, and `s.card` is the number of elements of `s`.
* `#A` is the number of elements of `A`. `L.card` is the number of the symbols of the language `L`,
  so `max ℵ₀ L.card` is `|T|`. `μ.ord.cof` is the cofinality `cf(μ)`. `T.IsComplete` says that `T`
  has a model and that every sentence or its negation follows from `T`; `U ⊨ T` says that `U` is a
  model of `T`; `U ≃[L] U` consists of the automorphisms of `U`; `List.TFAE [P₁, …, Pₙ]` says that
  the statements `P₁, …, Pₙ` are equivalent.
* The letter `w` in `Type w`, `Language.{w, w}` and `Cardinal.{w}` is a bound of Lean for the size
  of the sets. It is arbitrary.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe w

namespace P0046

variable {L : Language.{w, w}} {U : Type w} [L.Structure U] {m n : ℕ}

/-! ### NTP₂ theories and NIP theories -/

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` has the *tree property of the second kind* in a
model `M` of `T`. This property says that there are a number `k` and an array of tuples `b i j` such
that in every row `i` no tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`,
`φ(x; b i 2)`, …, but for every choice `f` of one column in each row and for every `r`, some tuple
`a` satisfies the formulas `φ(x; b i (f i))` for all `i < r`. (Kaplan and Simon, Definition 2.2. The
last condition says that the formulas `φ(x; b i (f i))` for all `i` are consistent.) -/
def IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
    ¬ ∃ (k : ℕ) (b : ℕ → ℕ → Fin n → M),
      (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
        ¬ ∃ a : Fin m → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
      ∀ (f : ℕ → ℕ) (r : ℕ), ∃ a : Fin m → M, ∀ i < r, φ.Realize (Sum.elim a (b i (f i)))

/-- The theory `T` is **NIP**: no formula `φ(x; y)` has the *independence property*. This property
says that for every `r` there are tuples `a₁, …, aᵣ` in a model `M` of `T` such that for every set
`I` of indices some tuple `b` in `M` satisfies `φ(aᵢ; b)` for the indices `i ∈ I` and for no others.
(Kaplan and Simon, Definition 2.1, with an infinite sequence of tuples `aᵢ`. By compactness this is
the same.) -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ r : ℕ,
    ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T], ¬ ∃ a : Fin r → Fin m → M,
      ∀ I : Set (Fin r), ∃ b : Fin n → M, ∀ i, φ.Realize (Sum.elim (a i) b) ↔ i ∈ I

/-! ### Monster models, dividing and forking -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
structure IsMonster (L : Language.{w, w}) (κ : Cardinal.{w}) (U : Type w) [L.Structure U] :
    Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a set `A` that has
  fewer than `κ` elements. If any finitely many formulas in `S` have a common solution, then all of
  them have a common solution. -/
  saturated (A : Set U) (S : Set (L.Formula (Fin 1 ⊕ A))) : #A < κ →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → U, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : U))) →
    ∃ a : Fin 1 → U, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : U))
  /-- If two tuples with fewer than `κ` entries satisfy the same formulas, then some automorphism
  maps the first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → U) : #ι < κ →
    (∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) → ∃ σ : U ≃[L] U, ∀ i, σ (a i) = b i

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (L : Language.{w, w}) [L.Structure U] (C : Set U) (a b : Fin n → U) : Prop :=
  ∀ φ : L.Formula (Fin n ⊕ C), φ.Realize (Sum.elim a fun c : C => (c : U)) ↔
    φ.Realize (Sum.elim b fun c : C => (c : U))

/-- The formula `φ(x; b)` **divides** over the set `C`: there are a number `k` and tuples
`c₀, c₁, …` with the same type over `C` as `b` such that no tuple satisfies `k` of the formulas
`φ(x; cᵢ)`. (E. Casanovas, *Stable and simple theories*, lecture notes, 2007, Definition 3.6. There
`k ≥ 2`, which makes no difference.) -/
def Divides (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) (C : Set U) : Prop :=
  ∃ (k : ℕ) (c : ℕ → Fin m → U), (∀ i, SameTypeOver L C (c i) b) ∧
    ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : Fin n → U, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (E. Casanovas,
Definition 4.3.) -/
def Forks (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) (C : Set U) : Prop :=
  ∃ (r : ℕ) (l : Fin r → ℕ) (ψ : ∀ i, L.Formula (Fin n ⊕ Fin (l i))) (d : ∀ i, Fin (l i) → U),
    (∀ i, Divides (ψ i) (d i) C) ∧
      ∀ a : Fin n → U, φ.Realize (Sum.elim a b) → ∃ i, (ψ i).Realize (Sum.elim a (d i))

/-! ### Global types -/

/-- A **global type** in `n` variables is a complete type over `U`: a set of formulas with
parameters from `U` such that any finitely many of them have a common solution in `U`, and which
contains every formula or its negation. -/
structure GlobalType (L : Language.{w, w}) (U : Type w) [L.Structure U] (n : ℕ) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (Fin n ⊕ U))
  /-- Any finitely many of them have a common solution. -/
  exists_realize : ∀ s : Finset (L.Formula (Fin n ⊕ U)), (s : Set (L.Formula (Fin n ⊕ U))) ⊆
    formulas → ∃ a : Fin n → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type is complete. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

/-- The formula `φ(x; b)` belongs to the type `p`. -/
def GlobalType.Contains (p : GlobalType L U n) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U) :
    Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The global type `p` **does not fork** over the set `C`: it contains no formula that forks over
`C`. (By definition a set of formulas forks if finitely many of its members together imply such a
disjunction. The type `p` contains the conjunction of any finitely many of its members.) -/
def GlobalType.DoesNotForkOver (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), p.Contains φ b → ¬ Forks φ b C

/-- The global type `p` is **finitely satisfiable** in the set `C`: every formula in `p` is
satisfied by a tuple from `C`. -/
def GlobalType.IsFinitelySatisfiableIn (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), p.Contains φ b →
    ∃ a : Fin n → U, (∀ i, a i ∈ C) ∧ φ.Realize (Sum.elim a b)

/-- The global type `p` is **invariant** over the set `C`: if the tuples `b` and `b'` have the same
type over `C`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; b')`. In a monster model
and for small sets `C` this means that the automorphisms over `C` fix `p`. (P. Simon, *A guide to
NIP theories*, Definition 2.15.) -/
def GlobalType.IsInvariantOver (p : GlobalType L U n) (C : Set U) : Prop :=
  ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b b' : Fin m → U),
    SameTypeOver L C b b' → (p.Contains φ b ↔ p.Contains φ b')

/-! ### Four forms of singular local character

Here `U` is a monster model, `μ` is a cardinal, and `n` is a number of variables. -/

/-- **Global types that do not fork over a model** (Question 5.7, the strongest version). For every
model `M` of size `μ` and every global type `p` in `n` variables that does not fork over `M` there
is a model `N ≼ M` of size less than `μ` such that `p` does not fork over `N`. -/
def LocalCharacterForGlobalTypes (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (p : GlobalType L U n), #M = μ → p.DoesNotForkOver M →
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.DoesNotForkOver N

/-- **Global types that are finitely satisfiable in a model** (Question 5.7, the weakest version).
For every model `M` of size `μ` and every global type `p` in `n` variables that is finitely
satisfiable in `M` there is a model `N ≼ U` of size less than `μ` such that `p` does not fork over
`N`. -/
def LocalCharacterForCoheirs (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (p : GlobalType L U n), #M = μ →
    p.IsFinitelySatisfiableIn M → ∃ N : L.ElementarySubstructure U, #N < μ ∧ p.DoesNotForkOver N

/-- **Types over models** (Question 5.2). For every model `M` of size `μ` and every tuple `a` of
length `n` there is a model `N ≼ M` of size less than `μ` such that the type of `a` over `M` does
not fork over `N`: it contains no formula that forks over `N`. -/
def LocalCharacterOverModels (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (M : L.ElementarySubstructure U) (a : Fin n → U), #M = μ →
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧
      ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ M) →
        φ.Realize (Sum.elim a b) → ¬ Forks φ b (N : Set U)

/-- **Types over sets** (Question 5.2). For every set `A` of size `μ` and every tuple `a` of length
`n` there is a set `B ⊆ A` of size less than `μ` such that the type of `a` over `A` does not divide
over `B`: it contains no formula that divides over `B`. -/
def LocalCharacterOverSets (L : Language.{w, w}) (U : Type w) [L.Structure U]
    (μ : Cardinal.{w}) (n : ℕ) : Prop :=
  ∀ (A : Set U) (a : Fin n → U), #A = μ → ∃ B ⊆ A, #B < μ ∧
    ∀ (m : ℕ) (φ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → U), (∀ i, b i ∈ A) →
      φ.Realize (Sum.elim a b) → ¬ Divides φ b B

/-! ### The theorems -/

variable {T : L.Theory} [Nonempty U] [U ⊨ T] {κ μ : Cardinal.{w}}

/-- **The answer to Question 5.7 is yes.** Let `U` be a monster model of the NTP₂ theory `T`. Let
`M` be a model whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `p` be a global
type that does not fork over `M`. Then there is a model `N ≼ M` of size less than `μ` such that `p`
does not fork over `N`. -/
theorem exists_smaller_model_nonforking (hT : IsNTP2 T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (M : L.ElementarySubstructure U)
    (hM : #M = μ) (p : GlobalType L U n) (hp : p.DoesNotForkOver (M : Set U)) :
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.DoesNotForkOver (N : Set U) := by
  sorry

/-- **The answer to Question 5.2 is yes**, for types over models and for types over sets. Let `U` be
a monster model of the NTP₂ theory `T`, and let `μ` be a singular cardinal with `|T| < cf(μ)`. Then
the last two of the four statements above are true, for types in any finite number of variables. -/
theorem localCharacter_over_models_and_sets (hT : IsNTP2 T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (n : ℕ) :
    LocalCharacterOverModels L U μ n ∧ LocalCharacterOverSets L U μ n := by
  sorry

/-- **The answer to Question 5.8 is yes.** Let `U` be a monster model of the NIP theory `T`. Let `M`
be a model whose size `μ` is a singular cardinal with `|T| < cf(μ)`, and let `p` be a global type
that is invariant over `M`. Then there is a model `N ≼ M` of size less than `μ` such that `p` is
invariant over `N`. -/
theorem exists_smaller_model_invariant (hT : IsNIP T) (hU : IsMonster L κ U) (hμκ : μ < κ)
    (hμ : μ.IsSingular) (hTμ : max ℵ₀ L.card < μ.ord.cof) (M : L.ElementarySubstructure U)
    (hM : #M = μ) (p : GlobalType L U n) (hp : p.IsInvariantOver (M : Set U)) :
    ∃ N : L.ElementarySubstructure U, N ≤ M ∧ #N < μ ∧ p.IsInvariantOver (N : Set U) := by
  sorry

/-- **A characterization of NTP₂ theories.** Let `U` be a monster model of the complete theory `T`,
and let `μ` be a singular cardinal with `|T| < cf(μ)`. Then `T` is NTP₂ if and only if any one of
the four statements above is true for types in any finite number of variables. It is enough that one
of them is true for types in a single variable. -/
theorem isNTP2_tfae (hT : T.IsComplete) (hU : IsMonster L κ U) (hμκ : μ < κ) (hμ : μ.IsSingular)
    (hTμ : max ℵ₀ L.card < μ.ord.cof) :
    List.TFAE [IsNTP2 T,
      ∀ n, LocalCharacterForGlobalTypes L U μ n, ∀ n, LocalCharacterForCoheirs L U μ n,
      ∀ n, LocalCharacterOverModels L U μ n, ∀ n, LocalCharacterOverSets L U μ n,
      LocalCharacterForGlobalTypes L U μ 1, LocalCharacterForCoheirs L U μ 1,
      LocalCharacterOverModels L U μ 1, LocalCharacterOverSets L U μ 1] := by
  sorry

/-- **Theories that are not NTP₂.** Let `T` be a complete theory that is not NTP₂. Then there is a
formula `φ(x; y)`, where `x` is a single variable, with the following property. Let `U` be a monster
model of `T`, and let `μ > |T|` be any cardinal, regular or singular. Then there are a model `M` of
size `μ` and a global type `p` that is finitely satisfiable in `M` such that for every set `B ⊆ U`
of size less than `μ` some formula `φ(x; b)` belongs to `p` and divides over `B`. If `B ⊆ M`, then
there is such a tuple `b` in `M`. -/
theorem exists_type_that_divides (hT : T.IsComplete) (hT' : ¬ IsNTP2 T) :
    ∃ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), ∀ (U : Type w) [L.Structure U] [Nonempty U] [U ⊨ T]
      (κ μ : Cardinal.{w}), IsMonster L κ U → μ < κ → max ℵ₀ L.card < μ →
      ∃ (M : L.ElementarySubstructure U) (p : GlobalType L U 1), #M = μ ∧
        p.IsFinitelySatisfiableIn M ∧
        (∀ B : Set U, #B < μ → ∃ b : Fin m → U, p.Contains φ b ∧ Divides φ b B) ∧
        ∀ B ⊆ (M : Set U), #B < μ →
          ∃ b : Fin m → U, (∀ i, b i ∈ M) ∧ p.Contains φ b ∧ Divides φ b B := by
  sorry

end P0046
