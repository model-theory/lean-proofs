module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Morley products of generically stable types are generically stable

Let `T` be a complete theory with the monster model `U`, and let `M` be a small elementary submodel
of `U`. A *global type* is a complete type over `U`. The global type `p` is *generically stable*
over `M` if it is invariant over `M` and every Morley sequence `a₀, a₁, …` of `p` over `M` converges
to `p`. This means that every formula in `p` is true of all but finitely many of the `aᵢ`.

Let `p(x)` and `q(y)` be global types that are invariant over `M`. The *Morley product* `p ⊗ q` is
the global type in the variables `x` and `y` that contains the formula `φ(x, y)`, which may have
parameters, if `φ(x, b)` belongs to `p`, where `b` realizes the restriction of `q` to `M` and the
parameters of `φ`. G. Conant, K. Gannon and J. E. Hanson, *Generic stability, randomizations, and
NIP formulas*, J. Math. Log. (2025), arXiv:2308.01801v3, Question 4.1, ask:

> Is the Morley product of two generically stable types generically stable?

The answer is yes, in every theory. This is a theorem of the same three authors: Theorem 5.4 of
*Generically stable Keisler measures*, arXiv:2608.24605v2. They prove it for discrete and for
continuous logic. The theorem below is the one for discrete logic, that is, for classical
first-order logic.

* `P0054.morleyProduct_isGenericallyStable` says that the Morley product of two types that are
  generically stable over `M` exists, that it is unique, and that it is generically stable over `M`.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → U` and `b : β → U` of elements of a structure `U`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `U`.
* A formula with parameters from a set `C` is given as a formula without parameters that has one
  more variable for each element of `C`. To this variable one assigns the element itself. In Lean
  this is the tuple `fun c : C => (c : U)`, or `id` if `C` is the whole structure.
* `Fin n` is the set `{0, …, n - 1}`. `Equiv.sumAssoc α β γ` is the bijection from `(α ⊕ β) ⊕ γ` to
  `α ⊕ (β ⊕ γ)`. `φ.relabel f` is the formula `φ` with the variable `f i` in the place of `i`.
* The theory `T` is the theory of `U`. *Small* means: with fewer than `κ` elements, and `#M` is the
  number of elements of the set `M`. The cardinal `κ` is uncountable, and otherwise arbitrary. In
  the theorem, `M` may be any small subset of `U`; it need not be an elementary submodel.
* `U ≃[L] U` consists of the automorphisms of `U`. `Finset X` consists of the finite subsets of `X`.
  `∃! r, …` says that there is exactly one such `r`.
* The letters in `Type w`, `Language.{u, v}` and so on are bounds of Lean for the sizes of sets.
  They are arbitrary.
-/

@[expose] public section

open Cardinal

/-! ### Types of tuples -/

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
and for small sets `A` this means that the automorphisms over `A` fix `p`. -/
def IsInvariant (p : L.GlobalType U α) (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U),
    L.SameTypeOver A b c → (p.Contains φ b ↔ p.Contains φ c)

/-- The sequence `a₀, a₁, …` of tuples is a **Morley sequence** of the global type `p` over the set
`A`: every `aᵢ` realizes the restriction of `p` to `A` and the entries of the `aⱼ` with `j < i`. -/
def IsMorleySequence (p : L.GlobalType U α) (A : Set U) (a : ℕ → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

/-- The global type `p` is **generically stable** over the set `A`: it is invariant over `A`, and
every Morley sequence `a₀, a₁, …` of `p` over `A` converges to `p`. This means that every formula in
`p`, with arbitrary parameters, is true of all but finitely many of the tuples `aᵢ`. (G. Conant,
K. Gannon and J. E. Hanson, *Generically stable Keisler measures*, Definition 3.1. In their Morley
sequences every `aᵢ` realizes the restriction of `p` to `A` and the entries of the `aⱼ` with
`j > i`. In a monster model and for small sets `A` this gives the same generically stable types.) -/
def IsGenericallyStable (p : L.GlobalType U α) (A : Set U) : Prop :=
  p.IsInvariant A ∧ ∀ a : ℕ → α → U, p.IsMorleySequence A a →
    ∀ φ ∈ p.formulas, ∃ N, ∀ i ≥ N, φ.Realize (Sum.elim (a i) id)

/-- The global type `r(x, y)` is the **Morley product** `p(x) ⊗ q(y)` of the global types `p` and
`q`, which are invariant over the set `A`: a formula `φ(x, y; c)` with a finite tuple `c` of
parameters belongs to `r` if and only if `φ(x; b, c)` belongs to `p`, where `b` is any tuple that
realizes the restriction of `q` to `A` and `c`. -/
def IsMorleyProduct (r : L.GlobalType U (α ⊕ β)) (A : Set U) (p : L.GlobalType U α)
    (q : L.GlobalType U β) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula ((α ⊕ β) ⊕ Fin n)) (c : Fin n → U) (b : β → U),
    q.Realizes (A ∪ Set.range c) b →
      (r.Contains φ c ↔ p.Contains (φ.relabel (Equiv.sumAssoc α β (Fin n))) (Sum.elim b c))

end GlobalType

end FirstOrder.Language

namespace P0054

open FirstOrder FirstOrder.Language

/-! ### Monster models -/

/-- The structure `U` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. -/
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

/-! ### The theorem -/

/-- **Morley products of generically stable types are generically stable.** Let `U` be a monster
model for the uncountable cardinal `κ`, and let `M` be a small subset of `U`, for example a small
elementary submodel. Let `p(x)` and `q(y)` be global types, where `x` and `y` are finite tuples of
variables, and let both of them be generically stable over `M`. Then there is exactly one global
type `r` that is the Morley product `p ⊗ q`, and it is generically stable over `M`. -/
theorem morleyProduct_isGenericallyStable {L : Language.{u, v}} {U : Type w} [L.Structure U]
    [Nonempty U] {κ : Cardinal.{w}} {M : Set U} {α β : Type} [Finite α] [Finite β]
    {p : L.GlobalType U α} {q : L.GlobalType U β} (hU : IsMonster L κ U) (hκ : ℵ₀ < κ)
    (hM : #M < κ) (hp : p.IsGenericallyStable M) (hq : q.IsGenericallyStable M) :
    (∃! r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q) ∧
      ∀ r : L.GlobalType U (α ⊕ β), r.IsMorleyProduct M p q → r.IsGenericallyStable M := by
  sorry

end P0054
