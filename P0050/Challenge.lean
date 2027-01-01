module

public import Mathlib.ModelTheory.Graph

/-!
# A dp-minimal theory without a linear bound on the number of types

Let `T` be a complete first-order theory, and let `p(x)` be a partial type, where `x` is a tuple of
variables. For a formula `φ(x; y)` and a finite set `B` of tuples let `S_φ(B) ∩ [p]` be the set of
all types over `B` in the formula `φ` that are consistent with `p`. V. Guingona and C. D. Hill, *On
Vapnik–Chervonenkis density over indiscernible sequences*, Math. Log. Q. 60 (2014),
arXiv:1108.2554v4, say that `φ` has VC-density `≤ ℓ` with respect to `p` if there is a constant `K`
such that `|S_φ(B) ∩ [p]| ≤ K · |B| ^ ℓ` for all finite sets `B`. Their Open Question 1.3 is:

*Fix `n < ω`. Is it true that `p(x)` has dp-rank `≤ n` if and only if, for all formulas `φ(x; y)`,
`φ` has VC-density `≤ n` with respect to `p`? In particular, is it true that `T` is dp-minimal if
and only if the VC-density of any formula `φ(x; y)` is `≤ |x|`?*

Both notions measure the complexity of the families of definable sets in a theory without the
independence property. The dp-rank is defined by infinite patterns of formulas and behaves like a
dimension, and the VC-density counts types over finite sets. The question is whether the two
measures agree. It was known that the condition on the VC-density implies the one on the dp-rank
(Proposition 1.4 there; for dp-minimal theories Proposition 3.2 of A. Dolich, J. Goodrick and
D. Lippel, *Dp-minimality: basic facts and examples*, Notre Dame J. Form. Log. 52 (2011),
arXiv:0910.3189v2). Guingona and Hill also proved the equivalence for the number of types over
finite indiscernible sequences (Theorem 1.7). Dolich, Goodrick and Lippel write that they do not
have an example of a dp-minimal theory in which the bound with the exponent `|x|` fails (Section 3).

The answer is no, already for `n = 1` and for dp-minimal theories.

* `P0050.exists_dpMinimal_not_vcDensityLE_one`: there is a complete dp-minimal theory of graphs in
  which the formula `E(x; y)`, where `x` and `y` are single variables, does not have VC-density
  `≤ 1`.
* `P0050.not_forall_dpRankLE_one_iff`: so the two conditions in the question are not equivalent for
  `n = 1`.
* `P0050.not_forall_dpMinimal_iff`: also the answer to the question on dp-minimal theories is no.
* `P0050.dpRankLE_of_forall_vcDensityLE`: one direction is true for all `n`. This is the known
  Proposition 1.4 of Guingona and Hill, which is proved here, too.

This is the question as it is stated by Guingona and Hill, with the exponent `n` itself and an
arbitrary constant `K`. Other authors define the VC-density as the infimum of the exponents for
which there is such a constant. With this definition the question asks for less, and it is not
answered here. For dp-minimal theories and a single variable `x` it is Question 5.6 of I. Kaplan,
A. Onshuus and A. Usvyatsov, *Additivity of the dp-rank*, Trans. Amer. Math. Soc. 365 (2013),
arXiv:1109.1601v2.

The paper whose results are stated here, https://model-theory.github.io/papers/P0050/, shows that
the two conditions are not equivalent for any `n ≥ 1`. The theorems below state this only for
`n = 1`. For `n = 0` the conditions are equivalent; `Formalized/P0050/Source.lean` has a proof.

The same answer to the question of Guingona and Hill, as they state it, can also be derived from
published results. By Theorem 5(2) of M. Pilipczuk, S. Siebertz and S. Toruńczyk, *On the number of
types in sparse graphs*, arXiv:1705.09336v2, every class of finite graphs that is closed under
subgraphs and has unbounded expansion has a formula `φ(x; y)` in two single variables without a
bound `K · |B|`. There are nowhere dense classes of this kind. J. Dreier et al., arXiv:2607.10941v1,
footnote 1, name a nowhere dense class that has no such bound for the formula `E(x; y)` itself. The
disjoint union of the graphs in a nowhere dense class has a dp-minimal theory. This follows from
Theorem 7 of H. Adler and I. Adler, *Nowhere dense graph classes, stability, and the independence
property*, arXiv:1011.4016v1, and Theorem 1.1 of S. Braunfeld and M. C. Laskowski,
*Characterizations of monadic NIP*, arXiv:2104.12989v3. The introduction of the paper has the
details. The proof in Lean does not use these results.

## Conventions

* `L` is a first-order language, `[L.Structure M]` says that `M` is a structure for `L`, `M ⊨ T`
  says that `M` is a model of `T`, and `T.IsComplete` says that `T` has a model and that every
  sentence or its negation follows from `T`. Mathlib allows empty structures, so `[Nonempty M]` is a
  condition in the definitions.
* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin l ⊕ Fin m` has a tuple
  `x` of length `l` and a tuple `y` of length `m`, and `Fin 1` stands for a single variable.
* A partial type `p(x)` is a set of formulas `χ(x)` without parameters. The empty set `∅` stands for
  the partial type `x = x`. The theory `T` is **dp-minimal** if this partial type, for a single
  variable `x`, has dp-rank at most `1`. A partial type with parameters is a partial type without
  parameters in the language with new constants for the parameters; so nothing is lost, because the
  question is about all complete theories.
* `B : Finset (β → M)` is a finite set of tuples, and `B.card` is the number of its elements.
  `S.ncard` is the number of elements of the set `S`. In Lean it is `0` if `S` is infinite. This
  plays no role here, because there are only finitely many types in one formula over a finite set.
* Guingona and Hill use a monster model of `T`. Here the conditions are about all models of `T` that
  are not too large: `Type (max u v)` is a bound of Lean for their size, and it depends on the size
  of the language, which is given by `u` and `v` in `Language.{u, v}`. For complete theories this is
  the same, by compactness and the theorem of Löwenheim and Skolem. `Formalized/P0050/Source.lean`
  has the definitions of Guingona and Hill, as they stand in their paper, and a proof that they
  agree with those below.
* The numbers in `Language.{0, 0}` are bounds of the same kind for the size of a language. They are
  no restriction for the second and the third theorem, because the language of the counterexample
  has a single symbol.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-! ### Types over a finite set in one formula -/

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The **type of the tuple `a` over the set `B` in the formula `φ(x; y)`**. It is given by the set
of all tuples `b` in `B` for which `φ(a; b)` is true. -/
def typeOver (φ : L.Formula (α ⊕ β)) (B : Set (β → M)) (a : α → M) : Set (β → M) :=
  {b ∈ B | φ.Realize (Sum.elim a b)}

/-- The set `S_φ(B) ∩ [p]` of all **types over the finite set `B` in the formula `φ(x; y)` that are
consistent with the partial type `p(x)`**. Such a type is given by the set `S` of all tuples `b` in
`B` for which it contains the formula `φ(x; b)` and not its negation. It is consistent with `p` if,
for every finite part `p₀` of `p`, some tuple `a` of `M` satisfies all formulas in `p₀` and has the
type `S` over `B`. (Guingona and Hill, Section 1.1.) -/
def typesOver (φ : L.Formula (α ⊕ β)) (p : Set (L.Formula α)) (B : Finset (β → M)) :
    Set (Set (β → M)) :=
  {S | ∀ p₀ : Finset (L.Formula α), ↑p₀ ⊆ p →
    ∃ a : α → M, (∀ χ ∈ p₀, χ.Realize a) ∧ φ.typeOver B a = S}

end Formula

/-! ### VC-density and dp-rank -/

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has **VC-density at most `n` with respect to the partial type `p(x)`** in
the theory `T`: there is a number `K` such that `|S_φ(B) ∩ [p]| ≤ K * |B| ^ n` for every finite
nonempty set `B` of tuples in a model of `T`. (Guingona and Hill, Definition 1.1.)

We have added the word "nonempty", because there is one type over the empty set if `p` is
consistent, while `0 ^ n = 0` for `n ≥ 1`. -/
def HasVCDensityLEOn {α β : Type} (p : Set (L.Formula α)) (φ : L.Formula (α ⊕ β)) (n : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → (φ.typesOver p B).ncard ≤ K * B.card ^ n

/-- The partial type `p(x)` has **dp-rank at most `n`** in the theory `T`: there are no formulas
`φ₀(x; y₀), …, φₙ(x; yₙ)` and tuples `b i j` in a model of `T`, for `i ≤ n` and `j < ω`, with the
following property. For every function `η` from `{0, …, n}` to `ω` there is a realization `a` of `p`
such that, for all `i` and `j`, the formula `φᵢ(a; b i j)` is true if and only if `j = η i`.

This is the usual definition by patterns, which are called ICT-patterns. Guingona and Hill define
the dp-rank by indiscernible sequences and say after their Definition 2.1 that this is equivalent.
For `n = 1`, for a single variable `x` and for the partial type `x = x`, this is the definition of
dp-minimal theories in Dolich, Goodrick and Lippel, Definitions 2.1 and 2.2. -/
def DpRankLE {α : Type} (p : Set (L.Formula α)) (n : ℕ) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m : Fin (n + 1) → ℕ)
    (φ : ∀ i, L.Formula (α ⊕ Fin (m i))) (b : ∀ i, ℕ → Fin (m i) → M),
    ¬ ∀ η : Fin (n + 1) → ℕ, ∃ a : α → M, (∀ χ ∈ p, χ.Realize a) ∧
      ∀ i j, (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0050

/-- The formula `E(x; y)` in the language of graphs. It says that the vertices `x` and `y` are
adjacent. (`Language.graph` is the name in Mathlib of the language with a single binary relation
symbol, and `adj` is the name of this symbol.) -/
def edge : Language.graph.Formula (Fin 1 ⊕ Fin 1) := adj.formula₂ (.var (.inl 0)) (.var (.inr 0))

/-- **The example.** There is a complete theory `T` of graphs that is dp-minimal, but in which the
formula `E(x; y)` does not have VC-density at most `1`: there is no number `K` such that every
finite nonempty set `B` of vertices in a model of `T` has at most `K * |B|` types over it in this
formula. (`Theory.simpleGraph ⊆ T` says that all models of `T` are graphs, without loops and with
undirected edges.) -/
theorem exists_dpMinimal_not_vcDensityLE_one :
    ∃ T : Language.graph.Theory, Theory.simpleGraph ⊆ T ∧ T.IsComplete ∧
      T.DpRankLE (∅ : Set (Language.graph.Formula (Fin 1))) 1 ∧ ¬ T.HasVCDensityLEOn ∅ edge 1 := by
  sorry

/-- **The answer to Open Question 1.3 of Guingona and Hill is no.** For `n = 1` the following two
conditions are not equivalent for all complete theories `T` and all partial types `p(x)`: the
dp-rank of `p` is at most `n`; every formula `φ(x; y)` has VC-density at most `n` with respect to
`p`. -/
theorem not_forall_dpRankLE_one_iff :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      ∀ (l : ℕ) (p : Set (L.Formula (Fin l))),
        T.DpRankLE p 1 ↔ ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn p φ 1 := by
  sorry

/-- **The answer to the question on dp-minimal theories is no.** It is not true that a complete
theory `T` is dp-minimal if and only if every formula `φ(x; y)` has VC-density at most the length
`l` of the tuple `x`. -/
theorem not_forall_dpMinimal_iff :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete →
      (T.DpRankLE (∅ : Set (L.Formula (Fin 1))) 1 ↔
        ∀ (l m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn ∅ φ l) := by
  sorry

/-- **One direction is true.** If every formula `φ(x; y)` has VC-density at most `n` with respect to
the partial type `p(x)`, then `p` has dp-rank at most `n`. This was known (Guingona and Hill,
Proposition 1.4). -/
theorem dpRankLE_of_forall_vcDensityLE (L : Language.{u, v}) (T : L.Theory) (l : ℕ)
    (p : Set (L.Formula (Fin l))) (n : ℕ)
    (h : ∀ (m : ℕ) (φ : L.Formula (Fin l ⊕ Fin m)), T.HasVCDensityLEOn p φ n) : T.DpRankLE p n := by
  sorry

end P0050
