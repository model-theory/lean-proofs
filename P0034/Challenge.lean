module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# The fixed points of automorphisms of models of Peano arithmetic

Let `M` be a model of Peano arithmetic. The fixed points of an automorphism of `M` form an
elementary submodel of `M`. Which elementary submodels occur in this way, up to isomorphism?

The model `M` is *recursively saturated* if the following holds for every recursive set of formulas
in one variable with finitely many parameters from `M`: if every finite part of it is satisfied by
an element of `M`, then one element of `M` satisfies all formulas in it. Countable models with this
property have many automorphisms. The set `ℕ` of the standard numbers is a *strong cut* of `M` if
for every function `f` from `M` to `M` that is definable with parameters there is a nonstandard
element `c` such that every value `f n` with `n` in `ℕ` is either a standard number or larger than
`c`. The models in question are countable and recursively saturated, and `ℕ` is a strong cut in
them. They are usually called arithmetically saturated.

**The question** (J. H. Schmerl). Let `M` be a countable recursively saturated model of Peano
arithmetic in which `ℕ` is a strong cut. Is there, for every elementary submodel `M₀` of `M`, an
automorphism of `M` whose fixed points form a model that is isomorphic to `M₀`?

Schmerl conjectured that this is true. The question which models occur as sets of fixed points is
Question 2.7 in R. Kossak, *Automorphisms of recursively saturated models of Peano arithmetic: fixed
point sets*, Log. J. IGPL 5 (1997), 787–794, and Question 9 in the book of R. Kossak and
J. H. Schmerl, *The Structure of Models of Peano Arithmetic*, 2006.

**The answer** is yes. This is a theorem of A. Enayat, *Automorphisms of models of arithmetic: a
unified view*, Ann. Pure Appl. Logic 145 (2007), 16–36, Theorem 4.2.1.

* `P0034.exists_fixedPoints_equiv`: the theorem of Enayat.
* `P0034.exists_range_eq_fixedPoints`: the same in a slightly more precise form. Some elementary
  embedding of `M₀` into `M` maps `M₀` onto the set of all fixed points of an automorphism.
* `P0034.fixedPoints_isElementary`: conversely, the fixed points of every automorphism form an
  elementary submodel.
* `P0034.exists_countable_isStrongCut`: a check of the hypotheses. Every completion of Peano
  arithmetic has a countable recursively saturated model in which `ℕ` is a strong cut.

J. H. Schmerl, *Fixed sets of automorphisms of countable, arithmetically saturated structures*,
arXiv:2605.20522, states a more general theorem, in which `M` need not be a model of Peano
arithmetic. This file is about models of Peano arithmetic only.

## Conventions

* A model `M` of Peano arithmetic is a set with the elements `0` and `1`, the operations `+` and `·`
  and the order. `[PA.Model M]` says that `M` is such a model. The axioms are those in L. Galeotti
  and B. Löwe, *Order types of models of fragments of Peano arithmetic*, Bull. Symb. Log. 28 (2022),
  182–206, Section 2.1.
* `RingAut M` is the group of all bijections from `M` to `M` that preserve `+` and `·`, with
  composition. They also preserve `0`, `1` and the order, because `x ≤ y` holds if and only if
  `y = x + z` for some `z`. So this is the automorphism group of the model.
* `PA.lang.ElementarySubstructure M` consists of the elementary submodels of `M`. For such a
  submodel `M₀`, `M₀ ↪ₑ[PA.lang] M` consists of the elementary embeddings of `M₀` into `M`, and
  `Set.range e` is the image of the embedding `e`. `PA.lang.Substructure M` consists of the subsets
  of `M` that contain `0` and `1` and are closed under `+` and `·`, with the structure of `M`. If
  `K` is one of them, then `M₀ ≃[PA.lang] K` consists of the isomorphisms from `M₀` to `K`, and
  `Nonempty (M₀ ≃[PA.lang] K)` says that there is one. `K.IsElementary` says that `K` is an
  elementary submodel.
* `Set.range ((↑) : ℕ → M)` is the set of the standard numbers, that is, of the elements
  `0, 1, 1 + 1, …` of `M`.
* `Fin m` is the set `{0, …, m - 1}`, so `a : Fin m → M` is an `m`-tuple of elements of `M`.
  `PA.lang.BoundedFormula (Fin m) 1` consists of the formulas of the language of arithmetic whose
  free variables are among `v₀, …, vₘ₋₁` and `x₀`. For such a formula `φ`, `φ.Realize a ![x]` says
  that `φ` is true in `M` if the value of `vᵢ` is `a i` and the value of `x₀` is `x`.
* `ComputablePred` says that a property of natural numbers can be decided by an algorithm, that is,
  that the set of all numbers with this property is recursive.
* `A.Definable₁ PA.lang S` says that the set `S` of elements is definable by a formula of the
  language `PA.lang` with parameters from the set `A`, and `A.Definable₂ PA.lang S` says the same
  of a set `S` of pairs. `Set.univ` is the set of all elements. So
  `Set.univ.Definable₂ PA.lang {p | f p.1 = p.2}` says that the function `f` is definable with
  arbitrary parameters.
* `K ≅[PA.lang] M` says that the models `K` and `M` satisfy the same sentences.
* The models in the theorems belong to `Type`. This is no restriction. Every countable model is
  isomorphic to one that belongs to `Type`, and the last two theorems, where the given model may be
  uncountable, follow from the countable case by the theorem of Löwenheim and Skolem.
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
Notre Dame J. Formal Logic 36 (1995), 505–518, Definition 2. He has a recursive sequence of formulas
in the place of a recursive set. This gives the same notion.) -/
def IsRecursivelySaturated (M : Type*) [lang.Structure M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ x : M, ∀ φ ∈ p, φ.Realize a ![x]

/-! ### Strong cuts and fixed points -/

section

variable {M : Type*} [Model M]

/-- The set `I` is a **strong cut** of `M`. First, `I` is a cut: it contains `0`, with every element
`x` it contains `x + 1` and all elements below `x`. Second, for every function `f` that is definable
with parameters there is an element `c` above `I` such that for every `i` in `I` the value `f i`
either belongs to `I` or is larger than `c`.

(S. Coskey and R. Kossak, *The complexity of classification problems for models of arithmetic*,
Bull. Symb. Log. 16 (2010), 345–358, arXiv:0908.1718v2, Section 6. They have functions `f` that are
coded in `M` and defined on a set that contains `I`. This gives the same notion, because a function
is the restriction of such an `f` to `I` if and only if it is the restriction to `I` of a function
that is definable with parameters.) -/
structure IsStrongCut (I : Set M) : Prop where
  zero_mem : 0 ∈ I
  succ_mem : ∀ x ∈ I, x + 1 ∈ I
  lt_mem : ∀ x ∈ I, ∀ y < x, y ∈ I
  exists_bound : ∀ f : M → M, (Set.univ : Set M).Definable₂ lang {p | f p.1 = p.2} →
    ∃ c : M, (∀ i ∈ I, i < c) ∧ ∀ i ∈ I, f i ∈ I ∨ c < f i

/-- The **fixed-point set** of the automorphism `f` of `M`, as a substructure of `M`: it contains
`0` and `1`, it is closed under `+` and `·`, and it has the operations and the order of `M`. -/
def fixedPoints (f : RingAut M) : lang.Substructure M where
  carrier := {x | f x = x}
  fun_mem {n} F x hx := by
    cases F
    · exact map_zero f
    · exact map_one f
    · exact (map_add f _ _).trans (congrArg₂ (· + ·) (hx 0) (hx 1))
    · exact (map_mul f _ _).trans (congrArg₂ (· * ·) (hx 0) (hx 1))

end

end PA

namespace P0034

/-- **The answer to the question of Schmerl**, a theorem of A. Enayat (Theorem 4.2.1). Let `M` be a
countable recursively saturated model of Peano arithmetic in which `ℕ` is a strong cut. For every
elementary submodel `M₀` of `M` there is an automorphism `f` of `M` such that the fixed-point set of
`f` is isomorphic to `M₀`. -/
theorem exists_fixedPoints_equiv {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ f : RingAut M, Nonempty (M₀ ≃[PA.lang] PA.fixedPoints f) := by
  sorry

/-- **The same with an elementary embedding.** Under the hypotheses of
`P0034.exists_fixedPoints_equiv` there are an automorphism `f` of `M` and an elementary embedding
`e` of `M₀` into `M` whose image is the set of all fixed points of `f`. -/
theorem exists_range_eq_fixedPoints {M : Type} [PA.Model M] [Countable M]
    (hM : PA.IsRecursivelySaturated M) (hN : PA.IsStrongCut (Set.range ((↑) : ℕ → M)))
    (M₀ : PA.lang.ElementarySubstructure M) :
    ∃ (f : RingAut M) (e : M₀ ↪ₑ[PA.lang] M), Set.range e = {x | f x = x} := by
  sorry

/-- **The converse.** The fixed points of every automorphism of a model of Peano arithmetic form an
elementary submodel. So the fixed-point sets of the automorphisms of a model `M` as in
`P0034.exists_fixedPoints_equiv` are, up to isomorphism, exactly the elementary submodels of `M`. -/
theorem fixedPoints_isElementary {M : Type} [PA.Model M] (f : RingAut M) :
    (PA.fixedPoints f).IsElementary := by
  sorry

/-- **The hypotheses can be satisfied.** For every model `K` of Peano arithmetic there is a
countable recursively saturated model that satisfies the same sentences and in which `ℕ` is a strong
cut. -/
theorem exists_countable_isStrongCut (K : Type) [PA.Model K] :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      PA.IsStrongCut (Set.range ((↑) : ℕ → M)) ∧ (K ≅[PA.lang] M) := by
  sorry

end P0034
