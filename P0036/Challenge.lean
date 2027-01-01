module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Types

/-!
# A stable theory of finite rank without the canonical base property

Let `T` be a complete stable theory of finite U-rank. We work in `𝕄^eq` for a monster model `𝕄` of
`T`. Let `a` and `b` be finite tuples of imaginaries. Suppose that the type of `a` over `b` is
stationary and that `b` is its *canonical base*, the smallest set of parameters over which the type
is based. For the generic point `a` of an irreducible algebraic variety `V` in characteristic zero,
this is the smallest field of definition of `V`. So one can think of `b` as a code for a member of a
family of varieties, and of `a` as a generic point of this member. The theory `T` has the *canonical
base property* if the type of `b` over `a` is then always almost internal to the family of all types
of U-rank `1`, and if this is also true over all sets of parameters.

The property goes back to results of F. Campana on compact complex spaces. It holds for the
definable sets of finite Morley rank in differentially closed fields of characteristic zero, by a
theorem of A. Pillay and M. Ziegler. The name is due to R. Moosa and A. Pillay, *On canonical bases
and internality criteria*, Illinois J. Math. 52 (2008), 901–917, arXiv:0705.4078. They report the
conjecture that every stable theory of finite rank has the property.

The answer is no. This is a theorem of E. Hrushovski, D. Palacín and A. Pillay, *On the canonical
base property*, Selecta Math. 19 (2013), 865–877, arXiv:1205.5981, Theorem 3.6. M. Loesch and
D. Palacín, *Rings of finite Morley rank without the canonical base property*, J. Math. Log. 25
(2025), 2450016, arXiv:2306.09167, give many examples that are rings or groups. By Corollary 4.3 of
their paper and the remark after it, one of them is the ring `ℂ[x]/(x²)`. This is the example of
this file. The ring `ℂ[x]/(x²)` is the ring `ℂ[ε]` of the *dual numbers*: its elements are `x + yε`
with complex numbers `x` and `y`, and `ε² = 0`. That its theory is categorical in all uncountable
cardinals is a theorem of K.-P. Podewski and J. Reineke, *An ω₁-categorical ring which is not almost
strongly minimal*, J. Symb. Logic 39 (1974), 665–668.

* `P0036.theory_not_hasCanonicalBaseProperty`: the theory of the ring `ℂ[ε]` in the language of
  rings is stable, and even ω-stable and categorical in all uncountable cardinals. Some number
  bounds the U-rank of all elements of its models. The theory does not have the canonical base
  property.
* `P0036.not_all_stable_hasCanonicalBaseProperty`: not every complete stable theory of finite U-rank
  has the canonical base property.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean its variables are the elements of `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`, and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin m` is the set
  `{0, …, m - 1}`, and the elements of `Fin m → M` are the `m`-tuples of elements of `M`.
* `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `M ⊨ T` says that `M` is a model of `T`; `T.ModelType` consists of the models of `T`. Models are
  not empty. `M ↪ₑ[L] N` consists of the elementary embeddings of `M` into `N`, and `M ≃[L] M` of
  the automorphisms of the structure `M`. `σ ∘ a` is the image of the tuple `a` under `σ`, and
  `f '' A` is the image of the set `A` under the function `f`. `A.Definable L X` says that the set
  `X` of tuples is definable in the structure by a formula of `L` with parameters from the set `A`.
  `Setoid X` consists of the equivalence relations on `X`, and `Quotient r` is the set of the
  classes of `r`.
* `κ.Categorical T` says that any two models of `T` with exactly `κ` elements are isomorphic.
* *Small sets and monster models.* In Lean a set is *small* (`Small.{0}`) if it is in bijection with
  a set in `Type`. The cardinal `κ = univ.{0, 1}` is the number of all cardinals of sets in `Type`.
  It is strongly inaccessible, and a set is small if and only if it has fewer than `κ` elements. The
  monster models lie in `Type 1`, and they are saturated and homogeneous for this `κ`.
* *Imaginaries.* An *imaginary* is the class of a finite tuple modulo an equivalence relation that
  is definable without parameters. The set `𝕄^eq` consists of the imaginaries of `𝕄`. A finite tuple
  of imaginaries is given here as the finite set of its entries. In a monster model two small
  families of imaginaries have the same type over a small set `A` if and only if some automorphism
  that fixes the members of `A` maps one family to the other. So the notions for imaginaries are
  defined here by means of automorphisms.
* *Rank.* In a stable theory the SU-rank is the U-rank. The rank is defined twice: for tuples in
  arbitrary models of a theory (`P0036.SURankGE`), and for imaginaries in a monster model
  (`P0036.URankGE`).
* The letters and numbers in `Type u` and `Language.{0, 0}` are parameters of Lean for the size of
  sets. In the definitions, `Type (max u v w)` is a bound for the size of the models. By the theorem
  of Löwenheim and Skolem it is no restriction.

The numbers of definitions without a name are those of E. Casanovas, *Stable and simple theories*,
lecture notes, version of 5 September 2007.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Ring

universe u v w u₁ u₂

namespace FirstOrder.Language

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

/-! ### Imaginaries -/

section Imaginary

variable (L : Language.{u, v}) (M : Type w) [L.Structure M]

/-- A **sort of imaginary elements** of `M`: the classes of the tuples of a given finite length
modulo an equivalence relation that is definable without parameters. -/
structure ImaginarySort where
  /-- The length of the tuples. -/
  arity : ℕ
  /-- The equivalence relation. -/
  rel : Setoid (Fin arity → M)
  /-- The equivalence relation is definable without parameters. -/
  definable : (∅ : Set M).Definable L
    {x : Fin arity ⊕ Fin arity → M | rel (x ∘ Sum.inl) (x ∘ Sum.inr)}

/-- An **imaginary element** of `M`: the class of a finite tuple modulo an equivalence relation that
is definable without parameters. -/
structure Imaginary where
  /-- The equivalence relation. -/
  sort : ImaginarySort L M
  /-- The class. -/
  cls : Quotient sort.rel

end Imaginary

end FirstOrder.Language

namespace P0036

/-! ### Stable and ω-stable theories -/

section Stable

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **order property** in `T`: in some model of `T` there are tuples
`a₀, a₁, a₂, …` and `b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`.
(Definition 2.7.) -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
    (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- The theory `T` is **stable**: no formula `φ(x; y)` in finitely many variables has the order
property in `T`. (Proposition 2.10 and Definition 2.21.) -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty T φ

/-- The theory `T` is **ω-stable**: for every countable set `A` in a model `M` of `T` and every `n`,
there are only countably many complete types over `A` in `n` variables. Here `L[[A]]` is the
language `L` with a constant for each element of `A`, and a complete type over `A` is a complete
type of the theory of `M` in this language, in the sense of Mathlib. -/
def IsOmegaStable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (A : Set M), A.Countable →
    ∀ n : ℕ, Countable ((L[[A]].completeTheory M).CompleteType (Fin n))

end Stable

/-! ### Forking and the rank of tuples in arbitrary models -/

section Rank

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set M) (a b : α → M) : Prop :=
  ∀ φ : L.Formula (α ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : M)) ↔ φ.Realize (Sum.elim b fun c => (c : M))

/-- The formula `φ(x; b)` **divides** over the set `C`: for some number `k` there is, in an
elementary extension of `M`, an infinite sequence `c₀, c₁, …` of tuples with the same type as `b`
over `C` such that no tuple satisfies `k` of the formulas `φ(x; cᵢ)`. (Definition 3.6.) -/
def Divides (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (k : ℕ) (c : ℕ → β → N),
    (∀ i, SameTypeOver L (e '' C) (c i) (e ∘ b)) ∧
      ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → N, ∀ i ∈ s, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: in an elementary extension of `M` it implies a
disjunction of finitely many formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`.
(Definition 4.3.) -/
def Forks (φ : L.Formula (α ⊕ β)) (b : β → M) (C : Set M) : Prop :=
  ∃ (N : Type (max u v w)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (r : ℕ) (n : Fin r → ℕ)
    (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → N),
    (∀ l, Divides (ψ l) (d l) (e '' C)) ∧
      ∀ a : α → N, φ.Realize (Sum.elim a (e ∘ b)) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 4.3 and
Remark 4.4 (3).) -/
def TypeForks (a : α → M) (B C : Set M) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → M),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks φ b C

variable (L) in
/-- The type of the tuple `a` over the set `C` has **SU-rank at least `n`**. This is defined by
recursion on `n`. Every type has rank at least `0`. A type has rank at least `n + 1` if it has a
forking extension of rank at least `n`: in an elementary extension `N` of the model there are a set
`B` that contains `C` and a tuple `a'` with the same type as `a` over `C` such that the type of `a'`
over `B` forks over `C` and has rank at least `n`. (Definition 13.5.) -/
def SURankGE : ℕ → ∀ {M : Type (max u v)} [L.Structure M], (α → M) → Set M → Prop
  | 0, _, _, _, _ => True
  | n + 1, M, _, a, C => ∃ (N : Type (max u v)) (_ : L.Structure N) (e : M ↪ₑ[L] N) (a' : α → N)
      (B : Set N), e '' C ⊆ B ∧ SameTypeOver L (e '' C) a' (e ∘ a) ∧ TypeForks L a' B (e '' C) ∧
        SURankGE n a' B

/-- The theory `T` is **of finite SU-rank**: some number bounds the SU-rank of all elements of
models of `T` over the empty set. Then the rank of the `m`-tuples is bounded as well, for every `m`,
by the Lascar inequalities. -/
def HasBoundedSURank (T : L.Theory) : Prop :=
  ∃ n, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : Fin 1 → M),
    ¬ SURankGE L n a ∅

end Rank

/-! ### Independence of imaginaries in a monster model -/

section Imaginaries

variable {L : Language.{0, 0}} {M : Type 1} [L.Structure M]

/-- The image of the imaginary `e` under the automorphism `σ`: if `e` is the class of the tuple `x`,
then the image is the class of `σ ∘ x`. (`Quotient.out` chooses a representative `x` of the class.
The image does not depend on the choice, because automorphisms preserve definable relations.) -/
noncomputable def image (σ : M ≃[L] M) (e : Imaginary L M) : Imaginary L M :=
  ⟨e.sort, Quotient.mk _ (σ ∘ e.cls.out)⟩

/-- The automorphism `σ` fixes each member of the set `A`. -/
def FixesAll (σ : M ≃[L] M) (A : Set (Imaginary L M)) : Prop := ∀ e ∈ A, image σ e = e

/-- The sequence `b₀, b₁, …` of families of imaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. -/
def IndiscernibleOver (S : Set (Imaginary L M)) {B : Set (Imaginary L M)}
    (b : ℕ → B → Imaginary L M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : M ≃[L] M, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. -/
def NotDivides (A S B : Set (Imaginary L M)) : Prop :=
  ∀ b : ℕ → B → Imaginary L M, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → M ≃[L] M, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. -/
def Independent (A S B : Set (Imaginary L M)) : Prop :=
  ∀ B' : Set (Imaginary L M), Small.{0} B' → B ⊆ B' →
    ∃ σ : M ≃[L] M, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-! ### The canonical base property -/

/-- The **definable closure** of the set `A` in `𝕄^eq`: all imaginaries that are fixed by the
automorphisms over `A`. -/
def dcl (A : Set (Imaginary L M)) : Set (Imaginary L M) :=
  {e | ∀ σ : M ≃[L] M, FixesAll σ A → image σ e = e}

/-- The **algebraic closure** of the set `A` in `𝕄^eq`: all imaginaries that have only finitely many
conjugates over `A`. -/
def acl (A : Set (Imaginary L M)) : Set (Imaginary L M) :=
  {e | {e' | ∃ σ : M ≃[L] M, FixesAll σ A ∧ image σ e = e'}.Finite}

/-- The type of the tuple `a` over the set `B` is **stationary**: it has only one nonforking
extension to every larger set of parameters. Two realizations of the type are the images `σ(a)` and
`τ(a)` under automorphisms over `B`. If both are independent over `B` from the small set `D`, then
they have the same type over `B ∪ D`, that is, some automorphism `ρ` over `B ∪ D` maps one to the
other. -/
def IsStationary (a B : Set (Imaginary L M)) : Prop :=
  ∀ D : Set (Imaginary L M), Small.{0} D → ∀ σ τ : M ≃[L] M, FixesAll σ B → FixesAll τ B →
    Independent (image σ '' a) B D → Independent (image τ '' a) B D →
      ∃ ρ : M ≃[L] M, FixesAll ρ (B ∪ D) ∧ ∀ e ∈ a, image ρ (image σ e) = image τ e

/-- We work over the set `A` of parameters. The type of the tuple `a` over the tuple `b` **is
stationary, and `b` is its canonical base**. The canonical base of a stationary type over a set `B`
is the smallest definably closed subset `C` of `dcl(B)` such that the type does not fork over `C`
and its restriction to `C` is stationary (Hrushovski, Palacín and Pillay, Section 1). So the members
of `b` belong to the definable closure of every set `C ⊆ dcl(A ∪ b)` with these two properties. All
these sets contain `A`, because we work over `A`. -/
structure IsStationaryWithBase (A a b : Set (Imaginary L M)) : Prop where
  /-- The type of `a` over `b` is stationary. -/
  isStationary : IsStationary a (A ∪ b)
  /-- The tuple `b` belongs to the definable closure of every set over which the type is based. -/
  subset_dcl : ∀ C : Set (Imaginary L M), A ⊆ C → C ⊆ dcl (A ∪ b) → Independent a C (A ∪ b) →
    IsStationary a C → b ⊆ dcl C

/-- The type of the tuple `E` of imaginaries over the set `A` has **U-rank at least `n`**. Every
type has rank at least `0`. A type has rank at least `n + 1` if it has a forking extension of rank
at least `n`, that is, if there is a small set `B ⊇ A` such that `E` and `B` are not independent
over `A` and the type of `E` over `B` has rank at least `n`. -/
def URankGE : ℕ → Set (Imaginary L M) → Set (Imaginary L M) → Prop
  | 0, _, _ => True
  | n + 1, E, A => ∃ B : Set (Imaginary L M), Small.{0} B ∧ A ⊆ B ∧ ¬ Independent E A B ∧
      URankGE n E B

/-- The type of the tuple `b` over the set `A` is **almost internal** to the family of all types of
U-rank `1`: there are a small set `S ⊇ A` of parameters, independent from `b` over `A`, and a finite
tuple `C` of imaginaries whose types over `S` have U-rank at most `1`, such that the members of `b`
are algebraic over `S` and `C` (Hrushovski, Palacín and Pillay, Remark 1.5). Imaginaries whose types
over `S` have rank `0` are algebraic over `S`, so it makes no difference that they are allowed. -/
def IsAlmostInternal (b A : Set (Imaginary L M)) : Prop :=
  ∃ S : Set (Imaginary L M), Small.{0} S ∧ A ⊆ S ∧ Independent b A S ∧
    ∃ C : Set (Imaginary L M), C.Finite ∧ (∀ c ∈ C, ¬ URankGE 2 {c} S) ∧ b ⊆ acl (S ∪ C)

end Imaginaries

/-- The theory `T` has the **canonical base property**. Let `𝕄` be a monster model of `T`, let `A`
be a small set of imaginaries, and let `a` and `b` be finite tuples of imaginaries. If the type of
`a` over `A ∪ b` is stationary and `b` is its canonical base over the parameters `A`, then the type
of `b` over `A ∪ a` is almost internal to the family of all types of U-rank `1`. (Hrushovski,
Palacín and Pillay, Definition 1.1.) The notion is used for stable theories of finite U-rank. -/
def HasCanonicalBaseProperty {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 →
    ∀ A a b : Set (Imaginary L 𝕄), Small.{0} A → a.Finite → b.Finite →
      IsStationaryWithBase A a b → IsAlmostInternal b (A ∪ a)

/-! ### The theorems -/

/-- The theory of the ring `ℂ[ε]` of dual numbers in the language of rings, that is, the set of all
sentences that are true in this ring. The ring consists of the elements `x + yε` with complex
numbers `x` and `y`, and `ε² = 0`; it is the ring `ℂ[x]/(x²)`. The symbols `+`, `·`, `-`, `0`, `1`
have their usual meaning (`compatibleRingOfRing`). -/
noncomputable def theory : Language.ring.Theory :=
  letI := compatibleRingOfRing (DualNumber ℂ)
  Language.ring.completeTheory (DualNumber ℂ)

/-- **The ring of dual numbers does not have the canonical base property** (Loesch and Palacín,
Corollary 4.3 and the remark after it). The theory of the ring `ℂ[ε] = ℂ[x]/(x²)` is complete,
stable, ω-stable and categorical in all uncountable cardinals, and it has finite U-rank. It does not
have the canonical base property. -/
theorem theory_not_hasCanonicalBaseProperty :
    theory.IsComplete ∧ IsStable theory ∧ IsOmegaStable theory ∧
      (∀ κ : Cardinal.{0}, ℵ₀ < κ → κ.Categorical theory) ∧ HasBoundedSURank theory ∧
      ¬ HasCanonicalBaseProperty theory := by
  sorry

/-- **Not every stable theory of finite U-rank has the canonical base property** (Hrushovski,
Palacín and Pillay, Theorem 3.6). -/
theorem not_all_stable_hasCanonicalBaseProperty :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → IsStable T → HasBoundedSURank T →
      HasCanonicalBaseProperty T := by
  sorry

end P0036
