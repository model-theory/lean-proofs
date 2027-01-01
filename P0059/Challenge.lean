module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Types

/-!
# A rosy NSOP₁ theory that is not simple

In simple theories forking gives a notion of independence with good properties. Two larger classes
of theories keep a part of this. In *rosy* theories there is thorn-forking (A. Onshuus, *Properties
and consequences of thorn-independence*, J. Symb. Log. 71 (2006), arXiv:math/0205004v2), and in
*NSOP₁ theories* there is Kim-forking over models (I. Kaplan and N. Ramsey, *On Kim-independence*,
J. Eur. Math. Soc. 22 (2020), arXiv:1702.03894v2). Every simple theory is rosy and NSOP₁. The
question is whether the converse is true. B. Kim and C. d'Elbée asked it independently of each
other. A. Miguel-Gómez, *On stable Kim-forking and rosy theories*, J. Symb. Log. (2025),
arXiv:2503.23936v1, reports this and states the question as follows (Question 1.1):

*Is there an NSOP₁ rosy theory which is not simple?*

It is also a part of Question 2 in Section 3.4 of C. d'Elbée, *Forking, imaginaries, and other
features of ACFG*, J. Symb. Log. 86 (2021), arXiv:1812.09378v2. That version, from 2019, says that
specialists had been asking the question for two or three years.

Several NSOP₁ theories that are not simple were known not to be rosy, for example the generic theory
of parametrized equivalence relations (Miguel-Gómez, Example 3.4) and the theory of `ω`-free PAC
fields (d'Elbée, Section 3.4). The *stable Kim-forking conjecture* says that in every NSOP₁ theory
Kim-forking over models comes from stable formulas (Miguel-Gómez, Conjecture 3.2; the property was
introduced by Y. Bossut, *A note on stable Kim-forking*, arXiv:2510.27347v1, Definition 3.2).
Miguel-Gómez proved that the answer to the question is no if this conjecture is true (Corollary
4.7). So the first theorem below also shows that the conjecture is false, and the third theorem
shows this directly. It can also be derived from the results of J. Freitag and S. Mutchnik, *A
counterexample to the stable forking conjecture*, arXiv:2609.00436v2, who found a simple theory
without stable forking (Theorem 1.3).

The answer is yes, there is such a theory.

* `P0059.exists_nsop1_rosy_not_simple`: there is an example in a countable language. It even has the
  tree property of the second kind.
* `P0059.not_forall_nsop1_rosy_simple`: in other words, it is not true that every complete theory
  that is NSOP₁ and rosy is simple.
* `P0059.exists_nsop1_rosy_not_hasStableKimForking`: all properties of the example together. It is
  complete, NSOP₁ and rosy, and it has the tree property of the second kind. It also has quantifier
  elimination and weak elimination of imaginaries, and no monster model of it has stable Kim-forking
  over models.
* `P0059.nsop1_and_rosy_of_simple`: the other direction is true. Every simple theory is NSOP₁ and
  rosy. This was known (M. Džamonja and S. Shelah, *On ◁\*-maximality*, Ann. Pure Appl. Logic 125
  (2004), arXiv:math/0009087v2, Claim 2.5; Onshuus, Section 5.1).

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* The literature defines the tree properties and SOP₁ in a monster model of a complete theory `T`.
  Here the tuples lie in some model of `T`, and the condition that infinitely many formulas are
  consistent is replaced by the condition that any finitely many of them have a common solution. By
  compactness, this gives the same properties of complete theories.
* A complete theory with a finite model is simple. So the theories in the first and the third
  theorem have only infinite models.
* *Monster models.* In the third theorem, Kim-forking is defined in a monster model `𝕄`, that is, in
  a `κ`-saturated and strongly `κ`-homogeneous model of `T`, for a large cardinal `κ`. The models
  `M` and the sets `B` have fewer than `κ` elements, and `M` is an elementary substructure of `𝕄`.
  The conventions about `κ` differ. The theorem holds for every uncountable `κ` and for every such
  `𝕄`, so it does not depend on the conventions.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`; `L.card` is the number of the symbols
  of the language `L`, so `L.card ≤ ℵ₀` says that `L` is countable, and `#X` is the number of the
  elements of the set `X`. `φ.IsQF` says that the formula `φ` has no quantifiers, and `φ ⇔[T] ψ`
  that `φ` and `ψ` are equivalent in all models of `T`; `φ.not` is the negation of `φ`.
  `L.ElementarySubstructure 𝕄` consists of the elementary substructures of `𝕄`, and `𝕄 ≃[L] 𝕄` of
  the automorphisms of `𝕄`. `Finset X` consists of the finite subsets of `X`, and `s.card` is the
  number of the elements of `s`. For finite sequences, `s ++ [i]` is `s` with one more entry `i`,
  and `t <+: s` says that `t` is an initial segment of `s`.
* `Type (max u v u₁ u₂)`, `Type (max u v)`, `Type w` and `Cardinal.{w}` have bounds of Lean for the
  size of sets. For the size of the models in the definitions of the properties of theories they are
  no restriction, by the theorem of Löwenheim and Skolem. The numbers in `Language.{0, 0}` are
  bounds of the same kind for the size of a language.

## Rosy theories

Onshuus defines rosy theories by *local thorn-ranks* (arXiv:math/0205004v2, Definition 3.1 and
Section 4). For a formula in the variables `x`, finite sets `Φ` and `Ψ` of formulas and a number `k`
this rank is a natural number or infinite, and a theory is rosy if all these ranks are finite. It is
equivalent that thorn-forking has local character (A. Onshuus, *Th-forking, algebraic independence
and examples of rosy theories*, arXiv:math/0306003v1, Theorem 2.1.1). Miguel-Gómez takes this as
the definition.

In this theory all variables and parameters may stand for *imaginary elements*, that is, for classes
of tuples with respect to an equivalence relation that is definable without parameters. In the
definition below this is so only for the variable `y`. It gives the same rosy theories:

* A finite tuple of imaginary elements corresponds to one class of the product of the equivalence
  relations. So `y` may be a single variable for the classes of one relation `E`.
* If `x` stands for classes, then replace every set of classes by the set of all representatives.
  This set is empty if and only if the set of classes is empty. So the ranks do not change.
* A parameter that is a class can be replaced by one of its representatives.
* The formula `x = x` has the largest rank of all formulas in the variables `x`. So it is enough to
  consider the set of all tuples.
* Onshuus computes the ranks in a monster model. By compactness, the rank of `x = x` is finite there
  if and only if there is one bound for the ranks in all models of `T`.

## Weak elimination of imaginaries

A theory has *weak elimination of imaginaries* if for every imaginary element `e` there is a finite
tuple `c` of elements such that `e` is definable over `c` and the entries of `c` are algebraic over
`e` (G. Conant, *A remark on strict independence relations*, Arch. Math. Logic 55 (2016),
arXiv:1511.02379v2, Definition 2.1). In the definition below, `e` is the class `X` of a tuple, and
the condition is that `X = φ(M; c)` for a formula `φ(x; z)` and for a number of tuples `c` that is
finite, but not zero. This is the same:

* If there are only finitely many `c` with `X = φ(M; c)`, then the set of these tuples is definable
  over `e`. So they are algebraic over `e`, and `e` is definable over each of them.
* Conversely, let `e` be definable over `c`, and let `c` be algebraic over `e`. Then `X = ψ(M; c)`
  for a formula `ψ(x; z)`, and there is a formula `χ(z; x)` such that `χ(M; a')` is for all `a'` in
  `X` the same finite set, which contains `c`. The formula `ψ(x; z) ∧ χ(z; x)` is as required.

## Stable Kim-forking over models

The third theorem says that the theory `T` itself does not have stable Kim-forking over models. The
paper also says this for the theory `T^eq` of the imaginary elements. This follows. Let the type of
a tuple `a` over `B` be as in the definition below: it Kim-forks over the model `M ⊆ B`, but not
because of a stable formula. Every element of `M^eq ∪ B` is given by representatives in `B`, and the
elements of `M^eq` by representatives in `M`. So every formula of `T^eq` with parameters from
`M^eq ∪ B` that belongs to the type of `a` is also a formula of `T` with parameters from `B`. If it
is an instance of a stable formula in `T^eq`, then also in `T`, and in an NSOP₁ theory it Kim-forks
over `M` in `T^eq` if and only if it does so in `T`. The theory `T^eq` is NSOP₁ as well, because a
formula of `T^eq` with SOP₁ gives a formula of `T` with SOP₁ in variables for the representatives.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

/-! ### Quantifier elimination -/

section

universe w u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- The formula `φ` is equivalent in all models of `T` to a formula without quantifiers in the same
variables. -/
def IsQFEquivalent (T : L.Theory) {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) : Prop :=
  ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ)

/-- The theory `T` has **quantifier elimination**: every formula is equivalent in all models of `T`
to a formula without quantifiers. -/
def HasQuantifierElimination (T : L.Theory) : Prop :=
  ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ

end FirstOrder.Language.Theory

end

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

/-! ### Simple theories, NTP₂ and NSOP₁ -/

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) -/
def HasTreePropertyIn : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`.

In A. Chernikov, *Theories without the tree property of the second kind*, Ann. Pure Appl. Logic 165
(2014), arXiv:1204.0832v3, Definition 3.1, only `k = 2` is allowed. This gives the same NTP₂
theories, by the proof of Lemma 3.2 there. -/
def HasTreePropertyTwoIn : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the property **SOP₁** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones such that for every `s` some tuple satisfies the formulas `φ(x; bₜ)`
for all initial segments `t` of `s`, but no tuple satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t`
is `s0` or a sequence that begins with `s0`. Here `false` stands for zero and `true` for one.
(M. Džamonja and S. Shelah, Definition 2.2.) -/
def HasSOPOneIn : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

end Formula

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the tree property in some model of `T`. -/
def HasTreeProperty (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyIn M

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def HasTreePropertyTwo (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The formula `φ(x; y)` has the property SOP₁ in some model of `T`. -/
def HasSOPOne (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPOneIn M

/-- The theory `T` is **simple**: no formula `φ(x; y)` in finitely many variables has the tree
property. -/
def IsSimple : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreeProperty φ

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. -/
def IsNTP2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

/-- The theory `T` is **NSOP₁**: no formula `φ(x; y)` in finitely many variables has the property
SOP₁. -/
def IsNSOP1 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPOne φ

end Theory

/-! ### Rosy theories -/

/-- The set of the **imaginary elements** that belong to a formula `E(y, y')`. If `E` defines an
equivalence relation on the tuples `y` of elements of `M`, then these are its classes. (`Quot` is
the sign of Lean for the set of the classes. Other formulas `E` play no role below.) -/
abbrev Formula.ImaginarySort (E : L.Formula (β ⊕ β)) (M : Type w) [L.Structure M] :
    Type (max w u₂) :=
  Quot fun b b' : β → M => E.Realize (Sum.elim b b')

/-- The formula `φ(x; y)` at a tuple `a` and an imaginary element `q`: some tuple `b` in the class
`q` satisfies `φ(a; b)`. In this way the formulas of `L` give all formulas in `x` and a variable for
the imaginary elements that belong to `E`. (`Quot.mk _ b` is the class of `b`.) -/
def Formula.RealizeAt (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M] {E : L.Formula (β ⊕ β)}
    (a : α → M) (q : E.ImaginarySort M) : Prop :=
  ∃ b : β → M, Quot.mk _ b = q ∧ φ.Realize (Sum.elim a b)

/-- The **local thorn-rank** of the set `X` of tuples with respect to `Φ`, `Ψ` and `k` is at least
`n`. Here `Φ` is a finite set of formulas `φ(x; y)`, `Ψ` is a finite set of formulas `ψ(z; y)`, and
`y` is a variable for the imaginary elements that belong to `E`. The definition is by recursion.

The rank is at least `0` if `X` is not empty. The rank is at least `n + 1` if there are `φ ∈ Φ`,
`ψ ∈ Ψ` and parameters `c` such that the following two conditions hold.

* There are infinitely many imaginary elements `q` such that `ψ(c; q)` is true and the set of all
  `a ∈ X` with `φ(a; q)` has rank at least `n`.
* No tuple `a` satisfies `φ(x; q)` for `k` different elements `q` for which `ψ(c; q)` is true.

(Onshuus, Definition 3.1. There `Φ` and `Ψ` are called `Δ` and `Π`, and `ψ(z; y)` is written
`π(y; z)`.) -/
def ThornRankGE {M : Type w} [L.Structure M] (E : L.Formula (β ⊕ β))
    (Φ : Finset (L.Formula (α ⊕ β))) (Ψ : Finset (L.Formula (γ ⊕ β))) (k : ℕ) :
    ℕ → Set (α → M) → Prop
  | 0, X => X.Nonempty
  | n + 1, X => ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ c : γ → M,
      {q : E.ImaginarySort M | ψ.RealizeAt c q ∧
        ThornRankGE E Φ Ψ k n {a ∈ X | φ.RealizeAt a q}}.Infinite ∧
      ∀ s : Finset (E.ImaginarySort M), s.card = k → (∀ q ∈ s, ψ.RealizeAt c q) →
        ¬∃ a : α → M, ∀ q ∈ s, φ.RealizeAt a q

/-- The formula `E(y, y')` defines an equivalence relation in all models of `T`. -/
def Theory.IsEquivalence (T : L.Theory) (E : L.Formula (β ⊕ β)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
    Equivalence fun b b' : β → M => E.Realize (Sum.elim b b')

/-- The theory `T` is **rosy**: for every formula `E` that defines an equivalence relation, for all
finite sets `Φ` of formulas `φ(x; y)` and `Ψ` of formulas `ψ(z; y)` and for every number `k`, there
is a number `r` such that in all models of `T` the local thorn-rank of the set of all tuples is
smaller than `r`. (Onshuus, Section 4. The explanations at the beginning of this file say why only
`y` has to be a variable for imaginary elements.) -/
def Theory.IsRosy (T : L.Theory) : Prop :=
  ∀ (l m n k : ℕ) (E : L.Formula (Fin n ⊕ Fin n)) (Φ : Finset (L.Formula (Fin m ⊕ Fin n)))
    (Ψ : Finset (L.Formula (Fin l ⊕ Fin n))), T.IsEquivalence E →
      ∃ r : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
        ¬ThornRankGE E Φ Ψ k r (Set.univ : Set (Fin m → M))

end FirstOrder.Language

namespace FirstOrder.Language

/-! ### Weak elimination of imaginaries -/

/-- The theory `T` has **weak elimination of imaginaries**. Let `M` be a model of `T`, let
`E(x, y)` be a formula that defines an equivalence relation on the `n`-tuples of `M`, and let `a` be
an `n`-tuple. Then there is a formula `φ(x; z)` such that the class of `a` is the set `φ(M; c)` for
at least one tuple `c` of elements of `M`, but only for finitely many. (The explanations at the
beginning of this file say why this is the usual definition.) -/
def Theory.HasWeakEliminationOfImaginaries {L : Language.{u, v}} (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (n : ℕ)
    (E : L.Formula (Fin n ⊕ Fin n)),
    (Equivalence fun a b : Fin n → M => E.Realize (Sum.elim a b)) → ∀ a : Fin n → M,
      ∃ (k : ℕ) (φ : L.Formula (Fin n ⊕ Fin k)),
        {c : Fin k → M | {x : Fin n → M | φ.Realize (Sum.elim x c)} =
          {x : Fin n → M | E.Realize (Sum.elim a x)}}.Nonempty ∧
        {c : Fin k → M | {x : Fin n → M | φ.Realize (Sum.elim x c)} =
          {x : Fin n → M | E.Realize (Sum.elim a x)}}.Finite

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
(R. Mennuni, Section 4.6. By Corollary 4.6.10 there, every structure has such an elementary
extension.) -/
structure IsMonster (L : Language.{u, v}) (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] :
    Prop where
  /-- It is `κ`-saturated. -/
  isSaturated : L.IsSaturated κ 𝕄
  /-- If two families of fewer than `κ` elements satisfy the same formulas, then some automorphism
  maps the first one to the second one. -/
  exists_equiv {ι : Type w} (a b : ι → 𝕄) (hι : #ι < κ)
    (hab : ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) : ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-! ### Global types, invariant types and Morley sequences -/

section

variable (L : Language.{u, v}) {ι ι' M N : Type*} [L.Structure M] [L.Structure N]

/-- Two families `a` and `b` of elements of structures, with the same set of indices, have the
**same type** if they satisfy the same formulas. -/
def SameType (a : ι → M) (b : ι → N) : Prop :=
  ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b

end

/-- The tuples `a` and `b` have the **same type over the set `C`**: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (L : Language.{u, v}) {α : Type u₁} {M : Type w} [L.Structure M] (C : Set M)
    (a b : α → M) : Prop :=
  L.SameType (Sum.elim a fun c : C => (c : M)) (Sum.elim b fun c : C => (c : M))

/-- A **global type** over the structure `U` in the variables `α`: a complete type with parameters
from `U`. Its formulas have the variables in `α` and one more variable for each element of `U`. -/
structure GlobalType (L : Language.{u, v}) (U : Type w) [L.Structure U] (α : Type u₁) where
  /-- The formulas that belong to the type. -/
  formulas : Set (L.Formula (α ⊕ U))
  /-- Any finitely many formulas of the type are satisfied by some tuple. -/
  exists_realize : ∀ s : Finset (L.Formula (α ⊕ U)), (s : Set (L.Formula (α ⊕ U))) ⊆ formulas →
    ∃ a : α → U, ∀ φ ∈ s, φ.Realize (Sum.elim a id)
  /-- The type contains every formula or its negation. -/
  mem_or_not_mem : ∀ φ, φ ∈ formulas ∨ φ.not ∈ formulas

namespace GlobalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {α : Type u₁} {β : Type u₂}
  (p : L.GlobalType U α)

/-- The formula `φ(x; b)` belongs to the type `p`. In Lean it is `φ.relabel (Sum.map id b)`: the
variables `y` of `φ(x; y)` are replaced by the variables for the elements `b` of `U`. -/
def Contains (φ : L.Formula (α ⊕ β)) (b : β → U) : Prop :=
  φ.relabel (Sum.map id b) ∈ p.formulas

/-- The tuple `a` **realizes** the restriction `p|_A` of the global type `p` to the set `A`: it
satisfies all formulas in `p` whose parameters belong to `A`. -/
def Realizes (A : Set U) (a : α → U) : Prop :=
  ∀ φ : L.Formula (α ⊕ A), p.Contains φ (fun c => (c : U)) →
    φ.Realize (Sum.elim a fun c => (c : U))

/-- The global type `p` is **invariant** over the set `A`: if the tuples `b` and `c` have the same
type over `A`, then `p` contains `φ(x; b)` if and only if it contains `φ(x; c)`. (I. Kaplan and
N. Ramsey, Definition 3.1.) -/
def IsInvariant (A : Set U) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → U),
    L.SameTypeOver A b c → (p.Contains φ b ↔ p.Contains φ c)

/-- The sequence `a₀, a₁, a₂, …` is a **Morley sequence** of the global type `p` over the set `A`:
every `aᵢ` realizes the restriction of `p` to the set that consists of `A` and the entries of the
tuples `aⱼ` with `j < i`. (I. Kaplan and N. Ramsey, Definition 3.3.) -/
def IsMorleySequence (A : Set U) (a : ℕ → α → U) : Prop :=
  ∀ i, p.Realizes (A ∪ {x | ∃ j < i, ∃ k, x = a j k}) (a i)

end GlobalType

/-! ### Kim-forking -/

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃} {𝕄 : Type w}
  [L.Structure 𝕄]

/-- The formula `φ(x; b)` **Kim-divides** over `M`: there are a global type `q` that is invariant
over `M` and extends the type of `b` over `M`, and a Morley sequence `c₀, c₁, c₂, …` of `q` over `M`
such that no tuple satisfies all formulas `φ(x; cᵢ)`. (I. Kaplan and N. Ramsey, Definitions 3.11 and
3.13. A. Miguel-Gómez, Definition 2.4, asks in addition that `c₀` is `b`. This is the same, because
an automorphism of `𝕄` over `M` maps `c₀` to `b`.) -/
def Formula.KimDivides (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ q : L.GlobalType 𝕄 β, q.IsInvariant M ∧ q.Realizes M b ∧
    ∃ c : ℕ → β → 𝕄, q.IsMorleySequence M c ∧ ¬∃ a : α → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **Kim-forks** over `M`: it implies a disjunction of finitely many formulas
`ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `M`. (I. Kaplan and N. Ramsey,
Definition 3.13.) -/
def Formula.KimForks (φ : L.Formula (α ⊕ β)) (b : β → 𝕄) (M : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (n : Fin r → ℕ) (ψ : ∀ l, L.Formula (α ⊕ Fin (n l))) (d : ∀ l, Fin (n l) → 𝕄),
    (∀ l, (ψ l).KimDivides (d l) M) ∧
    ∀ a : α → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

variable (L) in
/-- The type of the tuple `a` over the set `B` **Kim-forks** over `M`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `M`. (A. Miguel-Gómez,
Definition 2.4.) -/
def TypeKimForks (a : α → 𝕄) (B M : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (α ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ φ.KimForks b M

/-! ### Stable Kim-forking -/

/-- The formula `φ(x; y, c)` with the parameters `c` is **stable**: there are no tuples `a₀, a₁, …`
and `b₀, b₁, …` such that `φ(aᵢ; bⱼ, c)` is true if and only if `i < j`. (A. Miguel-Gómez,
Section 1.) -/
def Formula.IsStableAt (φ : L.Formula (α ⊕ (β ⊕ γ))) (c : γ → 𝕄) : Prop :=
  ¬∃ (a : ℕ → α → 𝕄) (b : ℕ → β → 𝕄),
    ∀ i j, φ.Realize (Sum.elim (a i) (Sum.elim (b j) c)) ↔ i < j

variable (L 𝕄) in
/-- The `κ`-monster model `𝕄` has **stable Kim-forking over models**. Let `M` be an elementary
submodel of `𝕄`, let `B` be a set that contains `M` and has fewer than `κ` elements, and let `a` be
a finite tuple whose type over `B` Kim-forks over `M`. Then this type contains a formula
`φ(x; b, c)` that Kim-forks over `M`, with finite tuples `b` from `B` and `c` from `M`, such that
`φ(x; y, c)` is stable. Every type over `B` is the type of such a tuple `a`, because `𝕄` is
saturated. (A. Miguel-Gómez, Definition 3.1. Y. Bossut, Definition 3.2, calls this property *weak*
stable Kim-forking, because the stable formula may contain parameters from `M`.) -/
def HasStableKimForkingIn (κ : Cardinal.{w}) : Prop :=
  ∀ (M : L.ElementarySubstructure 𝕄) (B : Set 𝕄), (M : Set 𝕄) ⊆ B → #B < κ →
    ∀ (m : ℕ) (a : Fin m → 𝕄), L.TypeKimForks a B M →
      ∃ (n l : ℕ) (φ : L.Formula (Fin m ⊕ (Fin n ⊕ Fin l))) (b : Fin n → 𝕄) (c : Fin l → 𝕄),
        (∀ i, b i ∈ B) ∧ (∀ i, c i ∈ M) ∧ φ.IsStableAt c ∧
          φ.Realize (Sum.elim a (Sum.elim b c)) ∧ φ.KimForks (Sum.elim b c) M

end FirstOrder.Language

/-! ### The theorems -/

namespace P0059

/-- **Theorem.** There is a complete theory `T` in a countable language that is NSOP₁ and rosy, but
not simple. Moreover, `T` has the tree property of the second kind. (The last clause follows from
the one before it: an array for TP₂ gives a tree for the same formula.) -/
theorem exists_nsop1_rosy_not_simple :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ¬ T.IsNTP2 ∧ ¬ T.IsSimple := by
  sorry

/-- **The same answer in other words.** It is not true that every complete theory that is NSOP₁ and
rosy is simple. -/
theorem not_forall_nsop1_rosy_simple :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsNSOP1 → T.IsRosy →
      T.IsSimple := by
  sorry

/-- **Theorem.** There is a complete theory `T` as in the first theorem that has quantifier
elimination and weak elimination of imaginaries, but does not have stable Kim-forking over models:
for every uncountable cardinal `κ` there are `κ`-monster models of `T`, and none of them has stable
Kim-forking over models. So the stable Kim-forking conjecture is false. (In Lean the theory is
allowed to depend on the bound `w` for the size of `κ`. In the proof it does not. The `0` in
`Theory.HasQuantifierElimination.{0}` is a bound for the size of the set of the variables. It is no
restriction, because a formula has only finitely many variables.) -/
theorem exists_nsop1_rosy_not_hasStableKimForking :
    ∃ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ ∧ T.IsComplete ∧
      Theory.HasQuantifierElimination.{0} T ∧ T.HasWeakEliminationOfImaginaries ∧
      ¬ T.IsNTP2 ∧ ¬ T.IsSimple ∧ T.IsNSOP1 ∧ T.IsRosy ∧
      ∀ κ : Cardinal.{w}, ℵ₀ < κ →
        (∃ (𝕄 : Type w) (_ : L.Structure 𝕄) (_ : Nonempty 𝕄) (_ : 𝕄 ⊨ T), L.IsMonster κ 𝕄) ∧
        ∀ (𝕄 : Type w) [L.Structure 𝕄] [Nonempty 𝕄] [𝕄 ⊨ T], L.IsMonster κ 𝕄 →
          ¬ L.HasStableKimForkingIn 𝕄 κ := by
  sorry

/-- **The other direction is true.** Every simple theory is NSOP₁ and rosy. This was known. -/
theorem nsop1_and_rosy_of_simple (L : Language.{u, v}) (T : L.Theory) (h : T.IsSimple) :
    T.IsNSOP1 ∧ T.IsRosy := by
  sorry

end P0059
