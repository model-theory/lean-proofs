module

public import Mathlib.ModelTheory.Definability

/-!
# Existence for Kim-forking in NSOP₁ theories

Forking is the basic notion of dependence in stable and simple theories. In these theories no
complete type over a set `A` forks over `A`. The class of NSOP₁ theories is larger than that of
simple theories. In NSOP₁ theories Kim-forking takes the place of forking. It was introduced by
I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22 (2020), for types over models.
For arbitrary sets `A` one uses Morley sequences over `A` in the sense of forking: a formula
`φ(x; b)` Kim-divides over `A` if the formulas `φ(x; c₀), φ(x; c₁), …` are inconsistent for some
Morley sequence `c₀, c₁, …` over `A` that starts with `b`.

J. Dobrowolski, B. Kim and N. Ramsey, *Independence over arbitrary sets in NSOP₁ theories*, Ann.
Pure Appl. Logic 173 (2022), arXiv:1909.08368v1, Question 6.6, ask whether in every NSOP₁ theory no
complete type over a set `A` forks over `A`. This is called the existence axiom. S. Mutchnik, *An
NSOP₁ theory without the existence axiom*, arXiv:2407.13082v1, gives an NSOP₁ theory in which it is
false. The corresponding question for Kim-forking is:

*Is it true in every NSOP₁ theory that no complete type over a set `A` Kim-forks over `A`?*

**The answer** is yes. This is a theorem of B. Kim, J. Kim and H. Lee, *Existence in NSOP₁
theories*, J. Symb. Log. (2025), <https://doi.org/10.1017/jsl.2025.10154>, arXiv:2405.13741v2,
Theorem 3.2.

* `P0063.not_typeKimForks`: no complete type over `A` Kim-forks over `A`.
* `P0063.exists_isKimMorleySequence`: every complete type over `A` contains a Morley sequence over
  `A` in the sense of Kim-forking. This is the second part of Theorem 3.2.

In these theorems the set `A` is arbitrary, and the existence axiom for forking is not assumed.

## Conventions

* As in the literature, everything takes place in a monster model `𝕄` of a complete theory, for a
  cardinal `κ`. A set is *small* if it has fewer than `κ` elements. The set `A` is small.
* `Fin n` is the set `{0, …, n - 1}`, and `a : Fin n → 𝕄` is an `n`-tuple of elements of `𝕄`. Its
  entries are `a 0`, …, `a (n - 1)`.
* A complete type over a small set is given by a tuple that realizes it.
* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `Fin m ⊕ Fin n`, where `m` is the length of `x` and `n`
  is that of `y`. The condition `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true.
* `A.Definable L D` says that the set `D` of tuples is definable by a first-order formula of the
  language `L` with parameters from the set `A`. `A.Definable₁ L D` is the same for a set `D` of
  elements. `⋂₀ 𝓕` is the intersection of all sets in the family `𝓕`.
* `#A` is the number of elements of `A`, and `L.card` is the number of the symbols of the language
  `L`. `𝕄 ≃[L] 𝕄` consists of the automorphisms of `𝕄`.
* The letter `w` in `Type w`, `Language.{w, w}` and `Cardinal.{w}` is a bound of Lean for the size
  of the sets. It is arbitrary.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w

namespace P0063

variable (L : Language.{u, v}) {𝕄 : Type w} [L.Structure 𝕄] {m n : ℕ}

/-! ### Types over a set, and monster models -/

/-- The tuples `a` and `b`, with the same index set `α`, have the **same type over the set `C`**:
they lie in the same sets that are definable with parameters from `C`. In other words, they satisfy
the same formulas with parameters from `C`. -/
def SameTypeOver {α : Type*} (C : Set 𝕄) (a b : α → 𝕄) : Prop :=
  ∀ D : Set (α → 𝕄), C.Definable L D → (a ∈ D ↔ b ∈ D)

/-- The structure `𝕄` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
structure IsMonster (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] : Prop where
  /-- Let `𝓕` be a family of sets of elements that are definable with parameters from a set `A` with
  fewer than `κ` elements. If any finitely many sets in `𝓕` have a common element, then all of them
  have a common element. -/
  saturated (A : Set 𝕄) (𝓕 : Set (Set 𝕄)) : #A < κ → (∀ D ∈ 𝓕, A.Definable₁ L D) →
    (∀ 𝓖 ⊆ 𝓕, 𝓖.Finite → (⋂₀ 𝓖).Nonempty) → (⋂₀ 𝓕).Nonempty
  /-- If two tuples with fewer than `κ` entries have the same type over the empty set, then some
  automorphism maps the first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → 𝕄) : #ι < κ → SameTypeOver L ∅ a b →
    ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-! ### NSOP₁ theories and forking

The definitions are those of B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, with the
numbers of arXiv:2405.13741v2. -/

/-- The theory of `𝕄` is **NSOP₁**: no formula `φ(x; y)` has the property SOP₁. This property says
that there are tuples `bₛ` for all finite sequences `s` of zeros and ones such that for every `s`
some tuple `a` satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`, but no tuple
`a` satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t` extends `s0`. In Lean, `false` stands for zero
and `true` for one, `s ++ [true]` is the sequence `s1`, and `t <+: s` says that `t` is an initial
segment of `s`. (Definition 1.6. There it is required that the formulas `φ(x; bₜ)` for all initial
segments of an infinite sequence are consistent. By compactness this is the same.) -/
def IsNSOP1 (𝕄 : Type w) [L.Structure 𝕄] : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ ∃ b : List Bool → Fin n → 𝕄,
    (∀ s : List Bool, ∃ a : Fin m → 𝕄, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : Fin m → 𝕄, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

/-- The sequence `c₀, c₁, …` of `n`-tuples is **indiscernible over the set `C`**: for all indices
`i₁ < … < iₖ` and `j₁ < … < jₖ`, the tuples `(c i₁, …, c iₖ)` and `(c j₁, …, c jₖ)` have the same
type over `C`. -/
def IsIndiscernible (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  ∀ (k : ℕ) (i j : Fin k → ℕ), StrictMono i → StrictMono j →
    SameTypeOver L C (fun p : Fin k × Fin n => c (i p.1) p.2) fun p => c (j p.1) p.2

/-- The formula `φ(x; b)` **divides** over the set `C`: there is a sequence `c₀, c₁, …` with
`c₀ = b` that is indiscernible over `C` such that no tuple satisfies all formulas `φ(x; cᵢ)`.
(Definition 1.1(1).) -/
def Divides (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ c : ℕ → Fin n → 𝕄, IsIndiscernible L C c ∧ c 0 = b ∧
    ¬ ∃ a : Fin m → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (Definition 1.1(1).) -/
def Forks (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (k : Fin r → ℕ) (ψ : ∀ l, L.Formula (Fin m ⊕ Fin (k l))) (d : ∀ l, Fin (k l) → 𝕄),
    (∀ l, Divides L (ψ l) (d l) C) ∧
    ∀ a : Fin m → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 1.1(1). There it
is required that the type implies such a formula. By compactness this is the same if `B` is
small.) -/
def TypeForks (a : Fin m → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks L φ b C

/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C`**: it is
indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the entries of the tuples
`cⱼ` with `j < i` does not fork over `C`. (Definition 1.1(3).) -/
def IsMorleySequence (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  IsIndiscernible L C c ∧ ∀ i, ¬ TypeForks L (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

/-! ### Kim-forking -/

/-- The formula `φ(x; b)` **Kim-divides** over the set `C`: there is a Morley sequence `c₀, c₁, …`
over `C` with `c₀ = b` such that no tuple satisfies all formulas `φ(x; cᵢ)`. If the type of `b` over
`C` forks over `C`, then there is no such sequence, and so no formula `φ(x; b)` Kim-divides over
`C`. (Definition 1.4(1). If `C` is a model and the theory is NSOP₁, then this is equivalent to the
original definition by I. Kaplan and N. Ramsey, *On Kim-independence*, arXiv:1702.03894v2,
Definition 3.13, by Theorem 7.7 there.) -/
def KimDivides (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ c : ℕ → Fin n → 𝕄, IsMorleySequence L C c ∧ c 0 = b ∧
    ¬ ∃ a : Fin m → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **Kim-forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `C`. (Definition 1.4(1).) -/
def KimForks (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (k : Fin r → ℕ) (ψ : ∀ l, L.Formula (Fin m ⊕ Fin (k l))) (d : ∀ l, Fin (k l) → 𝕄),
    (∀ l, KimDivides L (ψ l) (d l) C) ∧
    ∀ a : Fin m → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

/-- The type of the tuple `a` over the set `B` **Kim-forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `C`. (Definition 1.4(1). There
it is required that the type implies such a formula. By compactness this is the same if `B` is
small.) -/
def TypeKimForks (a : Fin m → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ KimForks L φ b C

/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C` in the sense of
Kim-forking**: it is indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the
entries of the tuples `cⱼ` with `j < i` does not Kim-fork over `C`. (Definition 1.4(3).) -/
def IsKimMorleySequence (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  IsIndiscernible L C c ∧ ∀ i, ¬ TypeKimForks L (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

/-! ### The theorems -/

/-- **Existence for Kim-forking in NSOP₁ theories** (a theorem of B. Kim, J. Kim and H. Lee). Let
`𝕄` be a monster model of an NSOP₁ theory, for an uncountable cardinal `κ` that is larger than the
number of the symbols of the language. Let `A` be a small set. Then no complete type over `A`, the
type of a tuple `a`, Kim-forks over `A`.

It is enough to consider types of finite tuples, because every formula has only finitely many
variables. -/
theorem not_typeKimForks {L : Language.{w, w}} {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] (hκ : ℵ₀ < κ) (hL : L.card < κ) (h𝕄 : IsMonster L κ 𝕄) (hT : IsNSOP1 L 𝕄)
    {A : Set 𝕄} (hA : #A < κ) (a : Fin n → 𝕄) : ¬ TypeKimForks L a A A := by
  sorry

/-- **Morley sequences in the sense of Kim-forking** (the second part of the theorem of B. Kim,
J. Kim and H. Lee). Let `𝕄`, `κ` and `A` be as in the first theorem. Then every complete type over
`A` contains a Morley sequence over `A` in the sense of Kim-forking: every tuple `a` is the first
member of such a sequence. -/
theorem exists_isKimMorleySequence {L : Language.{w, w}} {κ : Cardinal.{w}} {𝕄 : Type w}
    [L.Structure 𝕄] [Nonempty 𝕄] (hκ : ℵ₀ < κ) (hL : L.card < κ) (h𝕄 : IsMonster L κ 𝕄)
    (hT : IsNSOP1 L 𝕄) {A : Set 𝕄} (hA : #A < κ) (a : Fin n → 𝕄) :
    ∃ c : ℕ → Fin n → 𝕄, IsKimMorleySequence L A c ∧ c 0 = a := by
  sorry

end P0063
