module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Graph

/-!
# Simplicity and order properties in NTP₂ theories

Simple theories have neither the strict order property (SOP) nor the tree property of the second
kind (TP₂). The question is whether the converse holds:

*Is there a complete first-order theory that is NSOP and NTP₂, but not simple?*

S. Shelah also defined the strong order properties SOPₙ, for `n ≥ 3`. A theory is NSOPₙ if it does
not have SOPₙ. As SOP implies all of them, SOPₙ₊₁ implies SOPₙ, and simple theories do not have
SOP₃, there are the following inclusions of classes of theories:

simple ⊆ NSOP₃ ⊆ NSOP₄ ⊆ … ⊆ NSOP.

S. Mutchnik, *Conant-independence and generalized free amalgamation*, arXiv:2210.07527v6, Problem
1.2, asks whether they are strict for NTP₂ theories. The question above is a part of this problem.
Another part, on the properties SOPₙ, is Problem 3.16 of A. Chernikov, *Theories without the tree
property of the second kind*, Ann. Pure Appl. Logic 165 (2014). An example for the question above
that Shelah suggests in *Classification theory*, Exercise III.7.12, does not seem to work, as
Chernikov remarks there.

**The answer.** Such a theory exists. But an NTP₂ theory is simple if and only if it is NSOPₙ, for
every `n ≥ 3`. So for NTP₂ theories the properties SOPₙ with `n ≥ 3` are equivalent to each other,
and strictly weaker than SOP.

The theorems are those of the paper [P] = *Simplicity and the strict order property in NTP₂
theories*, hexagon:2612.12983v2. A. Chernikov has also proved the two main theorems, the first two
in the following list, with proofs in Lean (https://github.com/archernikov/ntp2-sop-hierarchy).

* `P0091.exists_nsop_ntp2_not_simple`: Theorem 1.2 of [P]. There is an example in a countable
  language. It has quantifier elimination, and it has the strong order property SOPₙ for every
  `n ≥ 3` (Proposition 4.1 of [P]).
* `P0091.ntp2_simple_iff_nsopn`: Theorem 1.3 of [P]. For every `n ≥ 3`, a complete NTP₂ theory is
  simple if and only if it is NSOPₙ. For `n = 3` this follows from known results of Shelah and of
  Chernikov (*SOP₂ = SOP₃*, arXiv:2608.13291v1).
* `P0091.ntp2_sopm_iff_sopn`: so for all `m, n ≥ 3`, a complete NTP₂ theory has SOPₘ if and only if
  it has SOPₙ.
* `P0091.exists_nsop_ntp2_not_simple_binary`: Corollary 4.5 of [P]. There is an example in the
  language with a single binary relation symbol.
* `P0091.exists_nsop_npm2_not_nsop3`: Corollary 7.2 of [P]. There is a complete theory in a
  countable language that is NSOP and NPM⁽²⁾ and has SOP₃. So the answer to Question 1.1 of
  M. Bailetti, *Toward a new dichotomy in NSOP theories*, arXiv:2611.36324v1, is no.
* `P0091.exists_nsop_ntp2_closed_walks`: Theorem 1.2 with Proposition 7.1 of [P]. In the example, a
  single formula can have the property SOPₙ only for finitely many `n`.
* `P0091.ntp2_resilient`: Theorem A.1 of [P], that NTP₂ theories are resilient. The theorem and its
  proof in Lean are due to A. Chernikov (https://github.com/archernikov/ntp2-resilience).

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* The textbooks define the properties below in a monster model of a complete theory `T`. Here the
  tuples lie in some model of `T`, and the condition that infinitely many formulas are consistent is
  replaced by the condition that any finitely many of them have a common solution. By compactness,
  this gives the same properties of complete theories.
* A theory `T` has one of the properties if some formula `φ(x; y)` in finitely many variables has it
  in some model of `T`.
* A complete theory with a finite model is simple, and it does not have SOP₃. So all models of the
  theories whose existence is stated are infinite.
* In the definitions, `Type (max u v u₁ u₂)` is a bound of Lean for the size of the models, and so
  is `Type` in `exists_nsop_ntp2_closed_walks`. By the theorem of Löwenheim and Skolem this is no
  restriction. The numbers in `Language.{0, 0}` are bounds of the same kind for the size of a
  language, and `Language.{u, v}` stands for languages of any size.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`; `φ ⇔[T] ψ` says that `φ` and `ψ` are
  equivalent in all models of `T`; `ψ.IsQF` says that `ψ` has no quantifiers; `L.card` is the number
  of the symbols of the language `L`. For finite sequences, `s ++ [i]` is `s` with one more entry
  `i`, and `t <+: s` says that `t` is an initial segment of `s`.
-/

@[expose] public section

open Cardinal

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

/-- The tuples `a i`, for `i` in the linear order `I`, form an **indiscernible sequence** over the
set `A` of elements of `M`: for any two increasing sequences `f` and `g` of length `n` in `I`, a
formula with parameters in `A` is true for the tuples with the indices `f 0, …, f (n - 1)` if and
only if it is true for those with the indices `g 0, …, g (n - 1)`. -/
def IsIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
    ∀ (ψ : L[[A]].Formula (Fin n × α)),
      ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {V : Type u₃}

/-! ### Properties of a formula in a structure -/

namespace Formula

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) If `M` is not empty, then the two properties imply `k ≥ 2`. -/
def HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (M. Bailetti, Definition 2.1(4).) If `M` is not empty, then the
two properties imply `k ≥ 2`. In A. Chernikov, Definition 3.1, only `k = 2` is allowed. This gives
the same NTP₂ theories, by the proof of Lemma 3.2 there. -/
def HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the **strict order property** (SOP) in `M`: there are tuples
`b₀, b₁, b₂, …` such that the sets `φ(M; b₀) ⊂ φ(M; b₁) ⊂ φ(M; b₂) ⊂ …` are strictly increasing.
Here `φ(M; b)` is the set of all tuples `a` for which `φ(a; b)` is true. (M. Bailetti,
Definition 2.1(3).) -/
def HasStrictOrderPropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : ℕ → β → M, ∀ i j, i < j →
    {a : α → M | φ.Realize (Sum.elim a (b i))} ⊂ {a : α → M | φ.Realize (Sum.elim a (b j))}

/-- The formula `φ(x; y)`, where `x` and `y` have the same length, has the **`n`-strong order
property** (SOPₙ) in `M`: there are tuples `b₀, b₁, b₂, …` such that `φ(bᵢ; bⱼ)` is true for all
`i < j`, but there are no tuples `a₀, …, aₙ₋₁`, equal or not, such that `φ(a₀; a₁), φ(a₁; a₂), …,
φ(aₙ₋₁; a₀)` are true. Such a closed walk is given here as a sequence `a₀, a₁, …` with `aₙ = a₀`.
(S. Shelah, *Toward classifying unstable theories*, Definition 2.5.) -/
def HasStrongOrderPropertyIn (φ : L.Formula (α ⊕ α)) (n : ℕ) (M : Type w) [L.Structure M] : Prop :=
  (∃ b : ℕ → α → M, ∀ i j, i < j → φ.Realize (Sum.elim (b i) (b j))) ∧
    ¬ ∃ a : ℕ → α → M, a n = a 0 ∧ ∀ i < n, φ.Realize (Sum.elim (a i) (a (i + 1)))

/-- The formula `φ(x; y)` **realizes the graph** `G` in `M`: there are tuples `b v` for the vertices
`v` of `G` such that for every finite clique `W` of `G` some tuple `a` satisfies all formulas
`φ(x; b v)` with `v ∈ W`, but no tuple `a` satisfies both `φ(x; b v)` and `φ(x; b w)` if `v` and `w`
are distinct vertices that are not adjacent. (M. Bailetti, Definition 2.4, where the number `k` is
`2` for graphs.) -/
def RealizesGraphIn (φ : L.Formula (α ⊕ β)) (G : SimpleGraph V) (M : Type w) [L.Structure M] :
    Prop :=
  ∃ b : V → β → M,
    (∀ W : Finset V, G.IsClique W → ∃ a : α → M, ∀ v ∈ W, φ.Realize (Sum.elim a (b v))) ∧
    ∀ v w, v ≠ w → ¬ G.Adj v w →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b v)) ∧ φ.Realize (Sum.elim a (b w))

end Formula

/-! ### Properties of a theory -/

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

/-- The formula `φ(x; y)` has the strict order property in some model of `T`. -/
def HasStrictOrderProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasStrictOrderPropertyIn M

/-- The theory `T` is **NSOP**: no formula `φ(x; y)` in finitely many variables has the strict order
property. -/
def IsNSOP : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasStrictOrderProperty φ

/-- The theory `T` has the **`n`-strong order property** SOPₙ: some formula `φ(x; y)` in finitely
many variables, where `x` and `y` have the same length, has it in some model of `T`. The theorems
below use this property for `n ≥ 3` only. -/
def HasStrongOrderProperty (n : ℕ) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin m)) (M : Type (max u v)) (_ : L.Structure M)
    (_ : Nonempty M) (_ : M ⊨ T), φ.HasStrongOrderPropertyIn n M

/-- The formula `φ(x; y)` realizes the graph `G` in some model of `T`. -/
def RealizesGraph (φ : L.Formula (α ⊕ β)) (G : SimpleGraph V) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.RealizesGraphIn G M

/-- The formula `φ(x; y)` is **PM⁽²⁾** in `T`: it realizes every finite graph. Graphs are undirected
and have no loops. (M. Bailetti, Proposition 2.5; the definition there, 2.3, is by patterns.) -/
def HasPM2 (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), T.RealizesGraph φ G

/-- The theory `T` is **NPM⁽²⁾**: no formula `φ(x; y)` in finitely many variables is PM⁽²⁾ in `T`.
-/
def IsNPM2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasPM2 φ

end Theory

end FirstOrder.Language

/-! ### The theorems -/

open FirstOrder

namespace P0091

/-- **Theorem.** There is a complete theory `T` in a countable language that is NSOP and NTP₂, but
not simple. Moreover, `T` has quantifier elimination, that is, every formula is equivalent in all
models of `T` to a formula without quantifiers in the same variables, and `T` has SOPₙ for every
`n ≥ 3`. -/
theorem exists_nsop_ntp2_not_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple ∧
      (∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      ∀ n, 3 ≤ n → T.HasStrongOrderProperty n := by
  sorry

/-- **Simplicity in NTP₂ theories.** Let `T` be a complete theory that is NTP₂, in a language of any
size, and let `n ≥ 3`. Then `T` is simple if and only if it is NSOPₙ, that is, if it does not have
the property SOPₙ. -/
theorem ntp2_simple_iff_nsopn {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : T.IsNTP2) {n : ℕ} (hn : 3 ≤ n) : T.IsSimple ↔ ¬ T.HasStrongOrderProperty n := by
  sorry

/-- **The strong order properties are equivalent in NTP₂ theories.** Let `T` be a complete theory
that is NTP₂. If it has the property SOPₘ for one number `m ≥ 3`, then it has the property SOPₙ for
all `n ≥ 3`. -/
theorem ntp2_sopm_iff_sopn {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : T.IsNTP2) {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    T.HasStrongOrderProperty m ↔ T.HasStrongOrderProperty n := by
  sorry

/-- **A small language.** There is a complete theory in the language with a single binary relation
symbol that is NSOP and NTP₂, but not simple. (`Language.graph` is the name of this language in
Mathlib. The models of the theory need not be graphs.) -/
theorem exists_nsop_ntp2_not_simple_binary :
    ∃ T : Language.graph.Theory, T.IsComplete ∧ T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple := by
  sorry

/-- **The answer to the question of Bailetti is no.** There is a complete theory in a countable
language that is NSOP and NPM⁽²⁾ and has SOP₃. -/
theorem exists_nsop_npm2_not_nsop3 :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP ∧ T.IsNPM2 ∧
      T.HasStrongOrderProperty 3 := by
  sorry

/-- **Closed walks of all large lengths.** There is a complete theory `T` in a countable language
that is NSOP and NTP₂, but not simple, with the following property. For every formula `φ(x; y; z)`
in which `x` and `y` have the same length there is a number `n₀` such that for every tuple `c` in a
model `M` of `T`: if there are tuples `b₀, b₁, b₂, …` such that `φ(bᵢ; bⱼ; c)` is true for all
`i < j`, then for every `n ≥ n₀` there are tuples `a₀, …, aₙ₋₁` such that `φ(a₀; a₁; c)`,
`φ(a₁; a₂; c)`, …, `φ(aₙ₋₁; a₀; c)` are true. So no formula has the property SOPₙ for infinitely
many `n`, although `T` has it for all `n ≥ 3` by `ntp2_simple_iff_nsopn`. -/
theorem exists_nsop_ntp2_closed_walks :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      T.IsNSOP ∧ T.IsNTP2 ∧ ¬ T.IsSimple ∧
      ∀ (m r : ℕ) (φ : L.Formula ((Fin m ⊕ Fin m) ⊕ Fin r)), ∃ n₀ : ℕ,
        ∀ (M : Type) [L.Structure M] [Nonempty M] [M ⊨ T] (c : Fin r → M),
          (∃ b : ℕ → Fin m → M, ∀ i j, i < j →
            φ.Realize (Sum.elim (Sum.elim (b i) (b j)) c)) →
          ∀ n, n₀ ≤ n → ∃ a : ℕ → Fin m → M, a n = a 0 ∧
            ∀ i < n, φ.Realize (Sum.elim (Sum.elim (a i) (a (i + 1))) c) := by
  sorry

/-- **NTP₂ theories are resilient** (a theorem of A. Chernikov). Let `T` be a complete theory that
is NTP₂, and let `φ(x; y)` be a formula. Let `eᵢ`, for `i ∈ ℤ`, be an indiscernible sequence in a
model of `T`, and let `f₀, f₁, f₂, …` be a sequence with `f₀ = e₀` that is indiscernible over the
set of all entries of the tuples `eᵢ` with `i ≠ 0`. If any finitely many of the formulas `φ(x; eᵢ)`
have a common solution, then so have any finitely many of the formulas `φ(x; fⱼ)`. -/
theorem ntp2_resilient {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete) (h : T.IsNTP2)
    {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {e : ℤ → Fin n → M} {f : ℕ → Fin n → M} (he : L.IsIndiscernibleSeq ∅ e) (h₀ : f 0 = e 0)
    (hf : L.IsIndiscernibleSeq {z | ∃ i, i ≠ 0 ∧ ∃ y, e i y = z} f)
    (hφ : ∀ s : Finset ℤ, ∃ a : Fin m → M, ∀ i ∈ s, φ.Realize (Sum.elim a (e i)))
    (s : Finset ℕ) : ∃ a : Fin m → M, ∀ j ∈ s, φ.Realize (Sum.elim a (f j)) := by
  sorry

end P0091
