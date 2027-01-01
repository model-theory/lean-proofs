module

public import Mathlib.ModelTheory.Satisfiability

/-!
# Uniform local character over finite sets in NTP₂ theories

A complete theory `T` is simple if and only if dividing has local character: every type in finitely
many variables over a set `B` does not divide over some subset `C` of `B` with at most `|T|`
elements. For finite sets `B` this says nothing, unless the bound for the size of `C` does not
depend on `B`. A. Chernikov and C. Jiang, *Fractional Helly property and combinatorics of forking in
NTP₂ theories*, arXiv:2605.18123v1, Section 9, define such a property. A formula `φ(x; y)` has
*uniform local character over finite sets* (ULCFS) if for every `k` there are a finite set `Δ` of
formulas and a number `n` with the following property. For every finite set `B` and every complete
`φ`-type `p` over `B` there is a subset `C` of `B` with at most `n` elements such that no formula
`φ(x; b)` in `p` divides over `C` inside `B`: there is no `Δ(C)`-indiscernible sequence
`b = b₀, …, bₙ₋₁` in `B` for which any `k` of the formulas `φ(x; bᵢ)` are inconsistent. The formula
has *strong ULCFS* if this is true even for sequences that need not lie in `B`. A theory has one of
these properties if all formulas have it. The question is Conjecture 9.17 there:

*If φ(x, y) is NTP₂ (or even T is NTP₂), then φ(x, y) satisfies ULCFS. If φ(x, y) is resilient (or
even T is resilient), then φ(x, y) satisfies strong ULCFS.*

The NTP₂ theories contain the simple theories and the NIP theories. Resilience was introduced by
I. Ben Yaacov and Chernikov. The conjecture was known for NIP formulas and for formulas without the
tree property (Propositions 9.7 and 9.9 there). So was the converse: formulas with ULCFS are NTP₂,
and formulas with strong ULCFS are resilient (Proposition 9.15). By Proposition 9.23, a theory with
ULCFS has polynomial bounds for the numbers of partial types over finite sets.

The conjecture has a version for theories and a version for single formulas. For theories the answer
is yes, to both statements. For single formulas it is no, to both statements.

* `P0103.tfae_ntp2_resilient_ulcfs`: for complete theories NTP₂, resilience, ULCFS and strong ULCFS
  are equivalent. That NTP₂ theories are resilient is a theorem of Chernikov, and its proof in Lean
  (https://github.com/archernikov/ntp2-resilience) is copied into the proof here.
* `P0103.ntp2_iff_polynomial_bounds`: a complete theory is NTP₂ if and only if the numbers of
  partial types have polynomial bounds whose exponents do not depend on the size of these types.
* `P0103.exists_resilient_formula_not_ulcfs`: some formula does not have ULCFS, although it and all
  formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are resilient.
* `P0103.not_forall_ntp2_formula_ulcfs`, `P0103.not_forall_resilient_formula_strong_ulcfs`: both
  statements of the conjecture are false for single formulas.

## Conventions

* `φ(x; y)` is a formula whose free variables are divided into two tuples `x` and `y`. In Lean it is
  a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`.
  For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. `Fin m` is the set
  `{0, …, m - 1}`. So in a formula with the variables `Fin 1 ⊕ Fin m`, `x` is a single variable.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`.
  `(M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]` stands for a nonempty model `M` of `T`.
* `Finset X` is the set of all finite subsets of `X`, and `B.card` is the number of elements of `B`.
  `sᶜ` is the complement of `s`, and `StrictMono f` says that `f` is strictly increasing.
  `List.TFAE [P, Q, …]` says that the statements in the list are equivalent.
* The sources use a monster model of a complete theory `T`. Here the tuples lie in arbitrary models
  of `T`, and the condition that infinitely many formulas are consistent is replaced by the
  condition that any finitely many of them have a common solution. For complete theories this is the
  same. For ULCFS there is a proof in `Formalized/P0103/OneModel.lean`. It also shows that sets `B`
  and `C` of elements, instead of sets of tuples, give the same notions.
* Theories of finite structures are allowed; they are NTP₂. For `k ≤ 1` every formula has ULCFS and
  strong ULCFS, for trivial reasons.
* The letters and numbers in `Type w` and `Language.{u, v}` are bounds of Lean for the size of the
  models and of the languages. By the theorem of Löwenheim and Skolem they are no restriction.
-/

@[expose] public section

open Set FirstOrder

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

/-! ### Indiscernible sequences -/

/-- The sequence of the tuples `a i`, for `i` in a linear order `I`, is **indiscernible** over the
set `A`: for all `i₁ < … < iₙ` and `j₁ < … < jₙ` the tuples `(a i₁, …, a iₙ)` and `(a j₁, …, a jₙ)`
satisfy the same formulas with parameters from `A`. (Here `L[[A]]` is the language `L` with a new
constant for each element of `A`.) -/
def IsIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M)
    {I : Type u₃} [LinearOrder I] {α : Type u₁} (a : I → α → M) : Prop :=
  ∀ (n : ℕ) (f g : Fin n → I), StrictMono f → StrictMono g →
    ∀ (ψ : L[[A]].Formula (Fin n × α)),
      ψ.Realize (fun p ↦ a (f p.1) p.2) ↔ ψ.Realize (fun p ↦ a (g p.1) p.2)

/-- The set of all entries of the tuples `a i` for `i ∈ s`. -/
def entries {𝕄 : Type w} {I : Type u₃} {γ : Type u₁} (a : I → γ → 𝕄) (s : Set I) : Set 𝕄 :=
  {x | ∃ i ∈ s, ∃ k, a i k = x}

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### NTP₂ -/

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (Chernikov and Jiang, Definition 2.17(3).) -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. Otherwise
the formula `φ(x; y)` is **NTP₂** in `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: all formulas `φ(x; y)` in finitely many variables are NTP₂ in `T`.
-/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

/-! ### Resilience -/

/-- The formula `φ(x; y)` is **resilient** in the theory `T`. Let `(a i)`, for `i ∈ ℤ`, be an
indiscernible sequence of tuples in a model of `T`, and let `(b j)`, for `j ∈ ℕ`, be a sequence with
`b 0 = a 0` that is indiscernible over the entries of all `a i` with `i ≠ 0`. If the set of the
formulas `φ(x; a i)` is consistent, then the set of the formulas `φ(x; b j)` is consistent. Here a
set of formulas is consistent if any finitely many of them have a common solution. (Chernikov and
Jiang, Definition 9.10.) -/
def Theory.IsResilientFor (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
    (a : ℤ → β → M) (b : ℕ → β → M), b 0 = a 0 → L.IsIndiscernibleSeq ∅ a →
      L.IsIndiscernibleSeq (entries a {0}ᶜ) b →
      (∀ s : Finset ℤ, ∃ x : α → M, ∀ i ∈ s, φ.Realize (Sum.elim x (a i))) →
        ∀ s : Finset ℕ, ∃ x : α → M, ∀ j ∈ s, φ.Realize (Sum.elim x (b j))

/-- The theory `T` is **resilient**: all formulas `φ(x; y)` in finitely many variables are resilient
in `T`. -/
def Theory.IsResilient (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsResilientFor φ

/-! ### Dividing for finitely many formulas -/

variable (L β) in
/-- A formula `θ(y₁, …, yᵣ; z₁, …, zₛ)`, where `y₁, …, yᵣ` are tuples of variables that are indexed
by `β`, and `z₁, …, zₛ` are single variables, which stand for parameters. In Lean it is a triple
that consists of `r`, `s` and the formula, and these are called `θ.1`, `θ.2.1` and `θ.2.2`. -/
abbrev SequenceFormula : Type (max u v u₂) :=
  Σ r s : ℕ, L.Formula ((Fin r × β) ⊕ Fin s)

variable {M : Type w} [L.Structure M]

/-- Let `Δ` be a finite set of formulas and `C` a set of parameters. The sequence of the tuples
`b i` is **`Δ(C)`-indiscernible** if for every formula `θ(y₁, …, yᵣ; z)` in `Δ` and all parameters
`c` in `C` the truth value of `θ(b i₁, …, b iᵣ; c)` is the same for all `i₁ < … < iᵣ`. (Chernikov
and Jiang use `Δ(C)` without a definition. Usually it is the set of all formulas that one gets from
formulas in `Δ` if some of the variables are replaced by elements of `C`. Here every formula in `Δ`
says which of its variables are replaced. Since `Δ` can be chosen freely below, this makes no
difference.) -/
def IsIndiscernibleFor (Δ : Finset (SequenceFormula L β)) (C : Set M) {I : Type u₃}
    [LinearOrder I] (b : I → β → M) : Prop :=
  ∀ θ ∈ Δ, ∀ c : Fin θ.2.1 → M, (∀ l, c l ∈ C) →
    ∀ f g : Fin θ.1 → I, StrictMono f → StrictMono g →
      (θ.2.2.Realize (Sum.elim (fun p => b (f p.1) p.2) c) ↔
        θ.2.2.Realize (Sum.elim (fun p => b (g p.1) p.2) c))

/-- The set of all entries of the tuples in `C`. -/
def tupleEntries (C : Set (β → M)) : Set M := {x | ∃ c ∈ C, ∃ l, c l = x}

/-- The formula `φ(x; b)` **`(Δ, n, k)`-divides over `C` inside `B`**: there is a
`Δ(C)`-indiscernible sequence `c₀, …, cₙ₋₁` of tuples in `B` with `c₀ = b` such that no `k` of the
formulas `φ(x; c₀), …, φ(x; cₙ₋₁)` have a common solution. If `B` is the set of all tuples, then
`φ(x; b)` `(Δ, n, k)`-divides over `C`. (Chernikov and Jiang, Definitions 9.1 and 9.2. In Lean the
first member `c₀` of the sequence is `c ⟨0, h⟩`, where `h` is a proof of `0 < n`.) -/
def Formula.DividesInside (φ : L.Formula (α ⊕ β)) (Δ : Finset (SequenceFormula L β)) (n k : ℕ)
    (b : β → M) (C : Set M) (B : Set (β → M)) : Prop :=
  ∃ c : Fin n → β → M, IsIndiscernibleFor Δ C c ∧ (∀ i, c i ∈ B) ∧ (∀ h : 0 < n, c ⟨0, h⟩ = b) ∧
    ∀ s : Finset (Fin n), s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-! ### Uniform local character over finite sets -/

/-- The formula `φ(x; y)` has **ULCFS** (uniform local character over finite sets) for `k` in the
theory `T`: there are a finite set `Δ` of formulas and a number `n ≥ 1` with the following property.
For every finite set `B` of tuples in a model of `T` and every complete `φ`-type `p` over `B`, given
by a realization `a`, there is a subset `C` of `B` with at most `n` elements such that no formula
`φ(x; b)` in `p` `(Δ, n, k)`-divides over `C` inside `B`. (Chernikov and Jiang, Definition 9.4.) -/
def Theory.HasULCFSFor (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
    ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) B

/-- The formula `φ(x; y)` has **strong ULCFS** for `k` in the theory `T`. This is the same property,
but now no formula `φ(x; b)` in `p` `(Δ, n, k)`-divides over `C` at all. (In the last line, the set
`univ` of all tuples stands in the place of `B`.) -/
def Theory.HasStrongULCFSFor (T : L.Theory) (φ : L.Formula (α ⊕ β)) (k : ℕ) : Prop :=
  ∃ (Δ : Finset (SequenceFormula L β)) (n : ℕ), 1 ≤ n ∧
    ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
      (B : Finset (β → M)) (a : α → M), ∃ C ⊆ B, C.card ≤ n ∧
        ∀ b ∈ B, φ.Realize (Sum.elim a b) →
          ¬ φ.DividesInside Δ n k b (tupleEntries (C : Set (β → M))) univ

/-- The theory `T` has **ULCFS**: all formulas `φ(x; y)` in finitely many variables have ULCFS for
all numbers `k`. -/
def Theory.HasULCFS (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ), T.HasULCFSFor φ k

/-- The theory `T` has **strong ULCFS**: all formulas `φ(x; y)` in finitely many variables have
strong ULCFS for all numbers `k`. -/
def Theory.HasStrongULCFS (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (k : ℕ), T.HasStrongULCFSFor φ k

/-! ### Conjunctions, and families of partial types -/

/-- The formula `φ(x; y₁) ∧ … ∧ φ(x; yₜ)`. The tuples `yᵢ` are indexed by a finite set `ι`. (Here
`Formula.iInf` is the conjunction, and `relabel` turns the variable `y` of `φ` into `(i, y)`.) -/
noncomputable def Formula.conjCopies (φ : L.Formula (α ⊕ β)) (ι : Type u₃) [Finite ι] :
    L.Formula (α ⊕ (ι × β)) :=
  Formula.iInf fun i : ι => φ.relabel (Sum.map id fun y => (i, y))

/-- A set `q ⊆ A` of tuples stands for the set of the formulas `φ(x; b)` with `b ∈ q`. The members
of the family `Q` are consistent sets of at most `k` such formulas, and they are pairwise
`1`-inconsistent. (Chernikov and Jiang, Definition 9.18.) -/
structure Formula.IsInconsistentFamily (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M] (k : ℕ)
    (A : Finset (β → M)) (Q : Finset (Finset (β → M))) : Prop where
  /-- The members of `Q` are subsets of `A`. -/
  subset : ∀ q ∈ Q, q ⊆ A
  /-- They have at most `k` elements. -/
  card_le : ∀ q ∈ Q, q.card ≤ k
  /-- For every `q ∈ Q` the formulas `φ(x; b)` with `b ∈ q` have a common solution. -/
  consistent : ∀ q ∈ Q, ∃ x : α → M, ∀ b ∈ q, φ.Realize (Sum.elim x b)
  /-- For any two different members `q` and `q'` there are `b ∈ q` and `b' ∈ q'` such that
  `φ(x; b)` and `φ(x; b')` have no common solution. -/
  inconsistent : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ b ∈ q, ∃ b' ∈ q',
    ¬ ∃ x : α → M, φ.Realize (Sum.elim x b) ∧ φ.Realize (Sum.elim x b')

/-- There is a number `d` such that for every `k` the families `Q` as above over a set `A` with
`ℓ ≥ 1` elements in a model of `T` have at most `c ℓ ^ d` members. Here `c` may depend on `k`, but
`d` does not. (Chernikov and Jiang, Definition 9.18(5), for the function `f_φ(k, ℓ)`.) -/
def Theory.HasPolynomialBound (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ d : ℕ, ∀ k : ℕ, ∃ c : ℕ, ∀ (M : Type (max u v u₁ u₂)) [L.Structure M] [Nonempty M] [M ⊨ T]
    (A : Finset (β → M)) (Q : Finset (Finset (β → M))), A.Nonempty →
      φ.IsInconsistentFamily k A Q → Q.card ≤ c * A.card ^ d

end FirstOrder.Language

/-! ### The theorems -/

namespace P0103

open FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-- **The conjecture for theories is true.** For a complete theory `T` the following are equivalent.
1. `T` is NTP₂.
2. `T` is resilient.
3. `T` has strong ULCFS.
4. `T` has ULCFS.
5. All formulas `φ(x; y)` in which `x` is a single variable have ULCFS for `k = 2`.

That 1 implies 4 and that 2 implies 3 are the two statements of the conjecture for theories. That 5
implies 3 and 4 answers Problem 9.5 of Chernikov and Jiang. -/
theorem tfae_ntp2_resilient_ulcfs (hT : T.IsComplete) :
    List.TFAE [T.IsNTP2, T.IsResilient, T.HasStrongULCFS, T.HasULCFS,
      ∀ (m : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin m)), T.HasULCFSFor φ 2] := by
  sorry

/-- **The number of partial types.** A complete theory is NTP₂ if and only if every formula
`φ(x; y)` in finitely many variables has polynomial bounds for the size of the families of pairwise
`1`-inconsistent consistent sets of at most `k` formulas `φ(x; b)`, with an exponent that does not
depend on `k`. (That NTP₂ theories have these bounds is the last statement of Conjecture 9.25 of
Chernikov and Jiang.) -/
theorem ntp2_iff_polynomial_bounds (hT : T.IsComplete) :
    T.IsNTP2 ↔ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasPolynomialBound φ := by
  sorry

/-- **A resilient formula without ULCFS.** There are a complete theory `T` and a formula `φ(x; y)`,
where `x` and `y` are single variables, that does not have ULCFS for `k = 2`, although `φ(x; y)` and
all formulas `φ(x; y₁) ∧ … ∧ φ(x; yₜ)` are resilient. Moreover, all these formulas have polynomial
bounds as in the theorem before. -/
theorem exists_resilient_formula_not_ulcfs :
    ∃ (L : Language.{0, 0}) (T : L.Theory) (φ : L.Formula (Fin 1 ⊕ Fin 1)), T.IsComplete ∧
      ¬ T.HasULCFSFor φ 2 ∧ T.IsResilientFor φ ∧ ∀ t : ℕ,
        T.IsResilientFor (φ.conjCopies (Fin t)) ∧ T.HasPolynomialBound (φ.conjCopies (Fin t)) := by
  sorry

/-- **The first statement of the conjecture is false for single formulas.** Not every NTP₂ formula
of a complete theory has ULCFS. -/
theorem not_forall_ntp2_formula_ulcfs :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → ¬ T.HasTreePropertyTwo φ → ∀ k, T.HasULCFSFor φ k := by
  sorry

/-- **The second statement of the conjecture is false for single formulas.** Not every resilient
formula of a complete theory has strong ULCFS. -/
theorem not_forall_resilient_formula_strong_ulcfs :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory) (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)),
      T.IsComplete → T.IsResilientFor φ → ∀ k, T.HasStrongULCFSFor φ k := by
  sorry

end P0103
