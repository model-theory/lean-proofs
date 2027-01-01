module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Types
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# A simple 1-based theory that does not eliminate hyperimaginaries

A *hyperimaginary* is the class `a_E` of a tuple `a`, which may be infinite, modulo an equivalence
relation `E` that is type-definable without parameters. Hyperimaginaries are needed in the general
theory of simple theories, for example as canonical bases, but unlike ordinary imaginaries they
cannot be added to a structure as new elements. D. Palacín and F. O. Wagner, *Elimination of
hyperimaginaries and stable independence in simple CM-trivial theories*, Notre Dame J. Form. Log. 54
(2013), arXiv:1006.5526v5, Section 1, write that it has been asked, and even been conjectured:

*Do all simple theories eliminate hyperimaginaries?*

That is, is every hyperimaginary interdefinable with a sequence of imaginaries? By the same page
the answer is yes for stable theories (A. Pillay and B. Poizat) and for supersimple theories
(S. Buechler, A. Pillay and F. O. Wagner), and "even the question whether all one-based simple
theories eliminate hyperimaginaries is still open".

The answer to both questions is no. A. Chernikov has also proved this, in *A simple theory without
elimination of hyperimaginaries*, arXiv:2612.21280v1 (2026), Theorem 1. The theory in the proof here
is a similar one.

* `P0041.exists_simple_oneBased_not_eliminable`: there is a complete theory in a countable language
  that is simple and 1-based, and in its monster models there is an equivalence relation on single
  elements, type-definable without parameters, such that none of its classes is eliminable.
* `P0041.not_all_simple_eliminate` and `P0041.not_all_oneBased_eliminate` are the answers to the two
  questions.

## Conventions

* `φ(x; y)` is a formula whose free variables are divided into two tuples `x` and `y`. In Lean its
  variables are the elements of `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`,
  and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin n` is the set `{0, …, n - 1}`.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `φ ⇔[T] ψ` says that `φ` and `ψ` are equivalent in all models of `T`; `ψ.IsQF` says that `ψ` has
  no quantifiers; `L.Symbols` is the set of the symbols of `L`; `T.ModelType` consists of the models
  of `T`; `M ≃[L] M` consists of the automorphisms of the structure `M`; `σ ∘ a` is the image of the
  tuple `a` under `σ`, and `f '' A` is the image of the set `A` under the function `f`;
  `A.Definable L X` says that the set `X` of tuples is definable in the structure by a formula of
  `L` with parameters from the set `A`.
* *Small sets.* The letters and numbers in `Type u`, `Language.{0, 0}` and so on are parameters of
  Lean for the size of sets. In this file a set is *small* (`Small.{0}`) if it is in bijection with
  a set in `Type`. The cardinal `κ = univ.{0, 1}` is the number of all cardinals of sets in `Type`.
  It is strongly inaccessible, and a set is small if and only if it has fewer than `κ` elements. The
  monster models lie in `Type 1`, and they are saturated and homogeneous for this `κ`.
* `#X` is the number of elements of `X`, and `𝔠` is the number of real numbers. `Setoid X` consists
  of the equivalence relations on `X`, and `Quotient r` is the set of the classes of `r`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w l u₁ u₂

/-- The set `X` of tuples is **type-definable** over the set `A` in the structure `M`: it is the
intersection of a family of sets that are definable with parameters from `A`. In other words, it is
defined by a set of formulas with parameters from `A`. -/
def Set.TypeDefinable (L : Language.{u, v}) {M : Type w} [L.Structure M] {ι : Type u₁} (A : Set M)
    (X : Set (ι → M)) : Prop :=
  ∃ 𝓕 : Set (Set (ι → M)), (∀ Y ∈ 𝓕, A.Definable L Y) ∧ X = ⋂₀ 𝓕

namespace FirstOrder.Language

/-! ### Simple theories -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) In Lean `s ++ [i]` is `si`, and `t <+: s` says that `t` is an initial
segment of `s`. -/
def Formula.HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def Theory.HasTreeProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def Theory.IsSimple (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-! ### Monster models -/

/-- The structure `M` is **`κ`-saturated**: every complete type in one variable over fewer than `κ`
parameters is realized in `M`. (R. Mennuni, *(Yet) a(nother) course in model theory*, Definition
4.4.3 and Proposition 4.4.5.) Here `a` is the family of the parameters, and `p` is a complete type
of the theory of `M` in the language with a new constant for each of them. -/
structure IsSaturated (L : Language) (κ : Cardinal.{w}) (M : Type*) [L.Structure M] : Prop where
  /-- Every such type `p` is realized in `M`. -/
  realize {ι : Type w} (a : ι → M) (ha : Cardinal.mk ι < κ) :
    letI : (constantsOn ι).Structure M := constantsOn.structure a
    ∀ p : (L[[ι]].completeTheory M).CompleteType Unit, ∃ hM : Nonempty M,
      letI := hM
      p ∈ (L[[ι]].completeTheory M).realizedTypes M Unit

/-- The structure `𝕄` is a **`κ`-monster model**: it is `κ`-saturated and strongly `κ`-homogeneous.
(R. Mennuni, Section 4.6.) -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  /-- It is `κ`-saturated. -/
  isSaturated : L.IsSaturated κ 𝕄
  /-- If two families of fewer than `κ` elements satisfy the same formulas, then some automorphism
  maps the first one to the second one. -/
  exists_equiv {ι : Type w} (a b : ι → 𝕄) (hι : #ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-! ### Hyperimaginaries -/

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A sort of hyperimaginaries: a set of indices for the tuples, and an equivalence relation on the
tuples that is type-definable without parameters. -/
structure HyperSort where
  /-- The set of the indices. -/
  Index : Type l
  /-- The equivalence relation. -/
  rel : Setoid (Index → M)
  /-- The equivalence relation is type-definable without parameters. -/
  typeDefinable : (∅ : Set M).TypeDefinable L
    {x : Index ⊕ Index → M | rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-- A **hyperimaginary** is the class of a tuple of elements of `M` modulo an equivalence relation
that is type-definable without parameters. (E. Casanovas, *Stable and simple theories*, lecture
notes, 2007, Definition 15.1.) -/
structure Hyperimaginary where
  /-- The equivalence relation. -/
  sort : HyperSort.{u, v, w, l} L M
  /-- The class. -/
  cls : Quotient sort.rel

variable {L M}

/-- The class `a_E` of the tuple `a`, where `E` is the equivalence relation of `S`. -/
def Hyperimaginary.of (S : HyperSort L M) (x : S.Index → M) : Hyperimaginary L M :=
  ⟨S, Quotient.mk _ x⟩

/-- An **imaginary** is the class of a finite tuple modulo an equivalence relation that is definable
without parameters. -/
def Hyperimaginary.IsImaginary (e : Hyperimaginary L M) : Prop :=
  Finite e.sort.Index ∧ (∅ : Set M).Definable L
    {x : e.sort.Index ⊕ e.sort.Index → M | e.sort.rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

end FirstOrder.Language

namespace P0041

/-- The hyperimaginaries of a structure `M` in `Type 1` that are given by small tuples. -/
abbrev Hyp (L : Language.{0, 0}) (M : Type 1) [L.Structure M] := Hyperimaginary.{0, 0, 1, 0} L M

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M]

/-- The image of the hyperimaginary `e` under the automorphism `σ`: if `e` is the class of `a`, then
the image is the class of `σ a`. (`Quotient.out` chooses a representative `a` of the class. The
image does not depend on the choice, because automorphisms preserve sets that are type-definable
without parameters.) -/
noncomputable def image (σ : M ≃[L] M) (e : Hyp L M) : Hyp L M :=
  Hyperimaginary.of e.sort (σ ∘ e.cls.out)

/-- The hyperimaginary `e` is **eliminable**: it is interdefinable with a sequence `s` of
imaginaries, that is, an automorphism fixes `e` if and only if it fixes all members of `s`.
(D. Palacín and F. O. Wagner, Definition 2.2.) -/
def IsEliminable (e : Hyp L M) : Prop :=
  ∃ (I : Type) (s : I → Hyp L M), (∀ i, (s i).IsImaginary) ∧
    ∀ σ : M ≃[L] M, image σ e = e ↔ ∀ i, image σ (s i) = s i

/-- The theory `T` **eliminates hyperimaginaries**: in its monster models, all hyperimaginaries are
eliminable. -/
def EliminatesHyperimaginaries (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 → ∀ e : Hyp L 𝕄, IsEliminable e

/-! ### 1-based theories -/

/-- The automorphism `σ` fixes each member of the set `A` of hyperimaginaries. -/
def FixesAll (σ : M ≃[L] M) (A : Set (Hyp L M)) : Prop := ∀ e ∈ A, image σ e = e

/-- The **bounded closure** of the set `A` of hyperimaginaries: all hyperimaginaries that have only
a small number of conjugates over `A`. (E. Casanovas, Definition 15.8.) -/
def bdd (A : Set (Hyp L M)) : Set (Hyp L M) :=
  {e | Small.{0} {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ image σ e = e'}}

/-- The sequence `b₀, b₁, …` of families of hyperimaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. (E. Casanovas, Definition 16.1.) -/
def IndiscernibleOver (S : Set (Hyp L M)) {B : Set (Hyp L M)} (b : ℕ → B → Hyp L M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : M ≃[L] M, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. (E. Casanovas, Definition 16.5, Remark 16.7.) -/
def NotDivides (A S B : Set (Hyp L M)) : Prop :=
  ∀ b : ℕ → B → Hyp L M, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → M ≃[L] M, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. (In simple theories this is the independence of
E. Casanovas, Definition 16.5, because there a type forks if and only if it divides.) -/
def Independent (A S B : Set (Hyp L M)) : Prop :=
  ∀ B' : Set (Hyp L M), Small.{0} B' → B ⊆ B' →
    ∃ σ : M ≃[L] M, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-- The simple theory `T` is **1-based**: in its monster models, any two small sets `A` and `B` of
hyperimaginaries are independent over the intersection of their bounded closures. (For types see
F. O. Wagner, *Some remarks on one-basedness*, J. Symb. Log. 69 (2004), arXiv:1904.06054v1,
Section 1 and Remark 4.) -/
def IsOneBased (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
    ∀ A B : Set (Hyp L 𝕄), Small.{0} A → Small.{0} B → Independent A (bdd A ∩ bdd B) B

/-! ### The theorems -/

/-- **The counterexample.** There is a complete theory `T` in a countable language that is simple
and 1-based and has quantifier elimination: every formula is equivalent in all models of `T` to a
formula without quantifiers in the same variables. It has infinite monster models. In every monster
model there is an equivalence relation `E` on single elements (the set `E.Index` has one element),
type-definable without parameters, that has as many classes as there are real numbers, and for no
element `a` the hyperimaginary `a_E` is eliminable. -/
theorem exists_simple_oneBased_not_eliminable :
    ∃ (L : Language.{0, 0}) (T : L.Theory), Countable L.Symbols ∧ T.IsComplete ∧
      (∀ (n : ℕ) (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      T.IsSimple ∧ IsOneBased T ∧
      (∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, Infinite 𝕄 ∧ L.IsMonster univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
        ∃ E : HyperSort.{0, 0, 1, 0} L 𝕄, Nonempty (Unique E.Index) ∧ #(Quotient E.rel) = 𝔠 ∧
          ∀ a : E.Index → 𝕄, ¬ IsEliminable (Hyperimaginary.of E a) := by
  sorry

/-- **The answer to the first question is no.** Not every simple theory eliminates
hyperimaginaries. -/
theorem not_all_simple_eliminate :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple →
      EliminatesHyperimaginaries T := by
  sorry

/-- **The answer to the second question is no.** Not every simple 1-based theory eliminates
hyperimaginaries. -/
theorem not_all_oneBased_eliminate :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsSimple → IsOneBased T →
      EliminatesHyperimaginaries T := by
  sorry

end P0041
