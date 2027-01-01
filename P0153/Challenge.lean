module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.ModelTheory.Semantics

/-!
# Monadically dependent classes have few types over finite sets

How many types are there over a finite set `A` of parameters? The *type of quantifier rank `q`* of a
tuple over `A` consists of the formulas with parameters from `A` that are true for the tuple and in
which at most `q` quantifiers are nested. In arbitrary graphs the number of these types can be a
tower of exponentials of height `q + 1` in the number `|A|` of elements of `A`.

A class of graphs or of other structures is *monadically independent* if one formula `θ(x, y)`, in
which finitely many additional unary predicates may occur, encodes all finite graphs in structures
of the class: every finite graph is an induced subgraph of the graph that `θ` defines in some
structure of the class, for some interpretation of the predicates. Otherwise the class is
*monadically dependent*. Examples of monadically dependent classes are the class of the planar
graphs and, more generally, all nowhere dense classes of graphs, and all classes of graphs of
bounded twin-width.

J. Dreier, N. Mählmann and S. Toruńczyk, *First-order model checking on monadically dependent graph
classes*, arXiv:2611.08143v2, prove for all monadically dependent classes of graphs that the number
of types is bounded by a polynomial in `|A|` (Theorem 5.4). With this bound they show that for every
fixed first-order sentence and every `ε > 0` one can decide in time `O(n ^ (3 + ε))` whether the
sentence is true in a graph of the class with `n` vertices (Theorem 1.1). They extend the polynomial
bound to finitely many binary relations (Remark 6.9), and for arbitrary structures they conjecture
the best possible exponent (Conjecture 6.10). `Types_{k,q}(M/A)` is the set of the types of
quantifier rank `q` over `A` that are realized by `k`-tuples in `M`:

*Let `C` be a monadically dependent class of structures over a finite relational signature. Then for
every `k, q ∈ ℕ` and real `ε > 0` there is a constant `c = c(C, k, q, ε)` such that for every
`M ∈ C` and every finite, non-empty `A ⊆ M`, `|Types_{k,q}(M/A)| ≤ c |A| ^ (k + ε)`.*

For nowhere dense classes of graphs, they note, this follows from the proof of a theorem of
M. Pilipczuk, S. Siebertz and S. Toruńczyk (arXiv:1705.09336v2, Theorem 4), and even for these
classes the number `ε` cannot be omitted in general. If the structures in `C` can be arbitrarily
large, then no exponent smaller than `k` is enough, because different `k`-tuples of elements of `A`
have different types over `A`.

The conjecture is true.

* `P0153.ncard_types_le`: the conjecture.
* `P0153.ncard_formulaTypes_le`: the same bound for the types of a single formula `φ(x; y)`. Here
  the signature may be infinite. For the monadically stable classes of graphs, which are special
  monadically dependent classes, this is Conjecture 3 of J. Dreier, I. Eleftheriadis, N. Mählmann,
  R. McCarty, M. Pilipczuk and S. Toruńczyk, *First-order model checking on monadically stable graph
  classes*, arXiv:2311.18740v1.
* `P0153.exists_class_not_ncard_types_le`: the number `ε` cannot be omitted in the conjecture, for
  any `k ≥ 1` and any `q`. The example is a class of finite graphs.
* `P0153.vc_eq_of_isMonadicallyNIP`: a consequence for theories. A complete theory `T` without
  finite models is *monadically NIP* if no expansion of a model of `T` by unary predicates has the
  independence property. The *VC-density* of a formula `φ(x; y)` is the infimum of all `r ≥ 0` such
  that every finite nonempty set `Y` of tuples has at most `c |Y| ^ r` subsets `{a ∈ Y | φ(a; b)}`,
  for a constant `c`. M. Aschenbrenner, A. Dolich, D. Haskell, D. Macpherson and S. Starchenko
  (arXiv:1109.5438v1, Section 3.2) denote by `vc^T(n)` the supremum of the VC-densities of all
  formulas in which `y` has length `n`. It is at least `n`, and they look for upper bounds in terms
  of `n`. In a monadically NIP theory `vc^T(n)` is equal to `n` for all `n ≥ 1`.

## Conventions

* A *language* `L` is a signature: a set of function symbols and relation symbols. `L.IsRelational`
  says that it has no function symbols and no constants, and `Finite L.Symbols` says that it has
  only finitely many symbols. `(M : Type w) [L.Structure M]` stands for a structure `M` for the
  language `L`. Structures may be finite or infinite.
* A *class* of structures is given by a property `C`: `C M` says that the structure `M` is in the
  class.
* `φ : L.Formula α` is a first-order formula in the language `L` whose free variables are indexed by
  the set `α`, and `φ.Realize b` says that `φ` is true if the variables have the values `b`. `Fin k`
  is the set `{0, …, k - 1}`. So `b : Fin k → M` is a `k`-tuple of elements of `M`, and `![a, b]` is
  the pair `(a, b)`.
* `α ⊕ β` is the disjoint union of the sets `α` and `β`. A formula with the variables `α ⊕ β` has
  two tuples of variables, `x` with the index set `α` and `y` with the index set `β`. The function
  `Sum.elim a b` gives the values `a` to `x` and `b` to `y`.
* `L.sum L'` is the language that has the symbols of `L` and those of `L'`. If `M` is a structure
  for `L` and for `L'`, then it is also regarded as a structure for `L.sum L'`.
* `A : Finset M` is a finite subset of `M`, and `A.card` is the number of its elements. For a set
  `S`, `S.Finite` says that `S` is finite, and `S.ncard` is the number of its elements. (Lean gives
  the value `0` to `S.ncard` if `S` is infinite. So the first theorem also says that the set of the
  types is finite. The set in the second theorem is always finite.) `(n : ℝ)` is the number `n` as a
  real number.
* `H : SimpleGraph V` is an undirected graph without loops with the set `V` of vertices.
  `SimpleGraph.fromRel r` is the graph in which two different elements `a` and `b` are adjacent if
  `r a b` or `r b a` is true. `H.IsIndContained G` says that `H` is isomorphic to an induced
  subgraph of `G`.
* `T : L.Theory` is a set of sentences, and `M ⊨ T` says that they are true in `M`. `T.IsComplete`
  says that `T` has a model and that every sentence or its negation follows from `T`.
* `ℝ≥0∞` is the set of all real numbers `r ≥ 0` together with `∞`. `⨅` is the infimum and `⨆` the
  supremum in this set; the infimum of the empty set is `∞`. `ℝ≥0` is the set of the real numbers
  `r ≥ 0`.
* `Language.graph` is the language with one relation symbol with two arguments, and
  `Theory.simpleGraph` says that the relation is symmetric and irreflexive.
* The letters in `Language.{u, v}` and `Type w` are bounds of Lean for the size of the language and
  of the structures. They are arbitrary. A condition on all models of a theory is required for the
  models in `Type (max u v)`, which is the smallest of these collections with room for the language.
  By the Löwenheim–Skolem theorem it makes no difference if one allows other models.
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped NNReal ENNReal

universe u v w u₁

namespace P0153

variable {L : Language.{u, v}}

/-! ### Monadically dependent classes -/

/-- The symbols `U₀, …, Uₙ₋₁` for the additional predicates. Each of them has one argument. -/
inductive UnarySymbol (n : ℕ) : ℕ → Type
  | U (i : Fin n) : UnarySymbol n 1

/-- The language with the unary predicates `U₀, …, Uₙ₋₁` and nothing else. (In Lean a language
consists of the sets of its function symbols and of its relation symbols with a given number of
arguments. `Empty` is the empty set.) So a structure for this language is a set with `n` subsets,
which may be chosen freely. -/
def unaryPredicates (n : ℕ) : Language.{0, 0} := ⟨fun _ => Empty, UnarySymbol n⟩

/-- The class `C` is **monadically independent**: there are a number `n` and a formula `θ(x, y)` in
the language `L` with `n` additional unary predicates such that every finite graph `H` is isomorphic
to an induced subgraph of the following graph, for some structure `M` in `C` and some interpretation
of the predicates by subsets of `M`. Its vertices are the elements of `M`, and two different
elements `a` and `b` are adjacent if `θ(a, b)` or `θ(b, a)` is true. (Dreier, Mählmann and
Toruńczyk, Section 4, for graphs; J. Duron, N. Mählmann and S. Toruńczyk, *Almost linear
neighborhood complexity in monadically dependent classes, via UDTFS*, arXiv:2612.26832v1,
Definition 2.2, for structures.) -/
def IsMonadicallyIndependent (C : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ∃ (n : ℕ) (θ : (L.sum (unaryPredicates n)).Formula (Fin 2)),
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      ∃ (M : Type w) (_ : L.Structure M) (_ : (unaryPredicates n).Structure M),
        C M ∧ H.IsIndContained (SimpleGraph.fromRel fun a b : M => θ.Realize ![a, b])

/-- The class `C` is **monadically dependent** if it is not monadically independent. -/
def IsMonadicallyDependent (C : ∀ (M : Type w) [L.Structure M], Prop) : Prop :=
  ¬ IsMonadicallyIndependent C

/-! ### Types over finite sets -/

/-- The **quantifier rank** of a formula: the depth of nesting of its quantifiers. In Lean formulas
are built from the false formula, equations and atomic formulas with a relation symbol by means of
implications and universal quantifiers. The other connectives and the existential quantifier are
abbreviations: `¬ φ` is `φ → ⊥`, and `∃ x, φ` is `¬ ∀ x, ¬ φ`. (L. Libkin, *Elements of finite model
theory*, Definition 3.8.) `L.BoundedFormula α n` consists of the formulas that may have `n` further
free variables; quantifiers bind them one after the other. -/
def quantifierRank {α : Type u₁} : ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ ψ => max (quantifierRank φ) (quantifierRank ψ)
  | _, .all φ => quantifierRank φ + 1

/-- `tp_q(b/A)`, the **type of quantifier rank `q`** of the tuple `b` over the finite set `A`. It
consists of all formulas with parameters from `A` and of quantifier rank at most `q` that are true
for `b`. In Lean, such a formula has the variables `x₁, …, x_k` for the tuple and one more variable
for each element `a` of `A`, and the value of this variable is `a`. (Dreier, Mählmann and Toruńczyk,
Section 4.) -/
def tp {M : Type w} [L.Structure M] {k : ℕ} (q : ℕ) (A : Finset M) (b : Fin k → M) :
    Set (L.Formula (A ⊕ Fin k)) :=
  {φ | quantifierRank φ ≤ q ∧ φ.Realize (Sum.elim (fun a : A => (a : M)) b)}

variable (L) in
/-- `Types_{k,q}(M/A)`, the set of the types of quantifier rank `q` over `A` that are realized by
`k`-tuples in `M`. (Dreier, Mählmann and Toruńczyk, Section 4.) In Lean `Set.range f` is the set of
all values of the function `f`. -/
def Types {M : Type w} [L.Structure M] (k q : ℕ) (A : Finset M) :
    Set (Set (L.Formula (A ⊕ Fin k))) :=
  Set.range fun b : Fin k → M => tp q A b

/-- The set of the **`φ`-types** over `A` that are realized in `M`. The `φ`-type of a tuple `b` is
the set of all tuples `a` of elements of `A` such that `φ(b; a)` is true. (Dreier, Eleftheriadis,
Mählmann, McCarty, Pilipczuk and Toruńczyk, Conjecture 3, where the two tuples of variables are
exchanged.) -/
def FormulaTypes {M : Type w} [L.Structure M] {k m : ℕ} (φ : L.Formula (Fin k ⊕ Fin m))
    (A : Finset M) : Set (Set (Fin m → A)) :=
  Set.range fun b : Fin k → M => {a | φ.Realize (Sum.elim b fun i => (a i : M))}

/-! ### Monadically NIP theories and the VC-density -/

variable (L) in
/-- The structure `M` has the **independence property**: there is a formula `φ(x; y)` such that for
every `n` there are tuples `b₀, …, bₙ₋₁` with the following property. For every set `I` of numbers
less than `n` there is a tuple `a` such that `φ(a; bᵢ)` is true if and only if `i ∈ I`. -/
def HasIndependenceProperty (M : Type w) [L.Structure M] : Prop :=
  ∃ (k m : ℕ) (φ : L.Formula (Fin k ⊕ Fin m)), ∀ n : ℕ, ∃ b : Fin n → Fin m → M,
    ∀ I : Set (Fin n), ∃ a : Fin k → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The theory `T` is **monadically NIP**: no expansion of a model of `T` by finitely many unary
predicates has the independence property. (A formula contains only finitely many of the predicates.
So it does not matter whether one allows infinitely many. For the origin of the notion see
J. T. Baldwin and S. Shelah, *Second-order quantifiers and the complexity of theories*, 1985.) -/
def IsMonadicallyNIP (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n : ℕ)
    [(unaryPredicates n).Structure M], ¬ HasIndependenceProperty (L.sum (unaryPredicates n)) M

/-- The real number `r` is a possible exponent for the formula `φ(x; y)` in the theory `T`: there is
a constant `c` such that every finite nonempty set `Y` of tuples in a model `M` of `T` has at most
`c |Y| ^ r` subsets of the form `{a ∈ Y | φ(a; b)}`, where `b` is a tuple of elements of `M`. -/
def IsVCExponent (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) (r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (Y : Finset (Fin m → M)),
    Y.Nonempty → ((Set.range fun b : Fin n → M =>
      {a : Fin m → M | a ∈ Y ∧ φ.Realize (Sum.elim a b)}).ncard : ℝ) ≤ c * (Y.card : ℝ) ^ r

/-- The **VC-density** of the formula `φ(x; y)` in the theory `T`: the infimum of all real numbers
`r ≥ 0` that are possible exponents. It is `∞` if there are none. (M. Aschenbrenner, A. Dolich,
D. Haskell, D. Macpherson and S. Starchenko, *Vapnik–Chervonenkis density in some theories without
the independence property, I*, arXiv:1109.5438v1, Section 3.) -/
noncomputable def vcDensity (T : L.Theory) {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : IsVCExponent T φ r), (r : ℝ≥0∞)

/-- `vc^T(n)`, the supremum of the VC-densities of all formulas `φ(x; y)` in which the tuple `y` of
parameters has length `n`. (Aschenbrenner, Dolich, Haskell, Macpherson and Starchenko,
Section 3.2.) -/
noncomputable def vc (T : L.Theory) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), vcDensity T φ

/-! ### The theorems -/

/-- **The conjecture of Dreier, Mählmann and Toruńczyk is true.** Let `C` be a monadically dependent
class of structures in a finite relational language. For all `k` and `q` and every real number
`ε > 0` there is a constant `c` such that for every structure `M` in `C` and every finite nonempty
set `A ⊆ M`, the set `Types_{k,q}(M/A)` is finite and has at most `c |A| ^ (k + ε)` elements. -/
theorem ncard_types_le [L.IsRelational] [Finite L.Symbols]
    (C : ∀ (M : Type w) [L.Structure M], Prop) (hC : IsMonadicallyDependent C) (k q : ℕ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (M : Type w) [L.Structure M], C M → ∀ A : Finset M, A.Nonempty →
      (Types L k q A).Finite ∧ ((Types L k q A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ (k + ε) := by
  sorry

/-- **The types of a single formula.** Let `C` be a monadically dependent class of structures in a
relational language, and let `φ(x; y)` be a formula, where `x` has length `k`. For every real number
`ε > 0` there is a constant `c` such that for every structure `M` in `C` and every finite nonempty
set `A ⊆ M`, at most `c |A| ^ (k + ε)` different `φ`-types over `A` are realized in `M`. -/
theorem ncard_formulaTypes_le [L.IsRelational]
    (C : ∀ (M : Type w) [L.Structure M], Prop) (hC : IsMonadicallyDependent C) {k m : ℕ}
    (φ : L.Formula (Fin k ⊕ Fin m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, ∀ (M : Type w) [L.Structure M], C M → ∀ A : Finset M, A.Nonempty →
      ((FormulaTypes φ A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ (k + ε) := by
  sorry

/-- **The number `ε` cannot be omitted.** There is a class `C` of finite graphs that is monadically
dependent and has the following property. For all `k ≥ 1` and all `q` there is no constant `c` such
that for every graph `M` in `C` and every finite nonempty set `A ⊆ M` the set `Types_{k,q}(M/A)` has
at most `c |A| ^ k` elements. (In Lean a graph is a structure for the language with one relation
symbol with two arguments in which the relation is symmetric and irreflexive.) -/
theorem exists_class_not_ncard_types_le :
    ∃ C : ∀ (M : Type) [Language.graph.Structure M], Prop,
      (∀ (M : Type) [Language.graph.Structure M], C M → Finite M ∧ M ⊨ Theory.simpleGraph) ∧
      IsMonadicallyDependent C ∧
      ∀ k q : ℕ, 1 ≤ k → ¬ ∃ c : ℝ, ∀ (M : Type) [Language.graph.Structure M], C M →
        ∀ A : Finset M, A.Nonempty →
          ((Types Language.graph k q A).ncard : ℝ) ≤ c * (A.card : ℝ) ^ k := by
  sorry

/-- **The VC-density in monadically NIP theories.** Let `T` be a complete monadically NIP theory
without finite models. Then `vc^T(n) = n` for all `n`. So every formula has VC-density at most the
number of its parameter variables. The language of `T` need not be relational. (For `n = 0` both
sides are `0`, because a formula without parameters defines only one subset of `Y`.) -/
theorem vc_eq_of_isMonadicallyNIP {T : L.Theory} (hT : T.IsComplete)
    (hinf : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], Infinite M)
    (hN : IsMonadicallyNIP T) (n : ℕ) : vc T n = n := by
  sorry

end P0153
