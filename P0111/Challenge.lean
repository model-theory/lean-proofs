module

public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Types

/-!
# A countably categorical simple theory that is not low

Let `T` be a complete theory. A formula `φ(x; y)` is *low* in `T` if there is a number `k` such that
the following holds for every infinite indiscernible sequence `b₀, b₁, …` in a model of `T`: if the
set of the formulas `φ(x; b₀), φ(x; b₁), …` is inconsistent, then any `k` of these formulas are
inconsistent. The theory is *low* if all its formulas are low. This notion goes back to S. Buechler
and Z. Shami. In a simple theory it is a uniformity property of forking: `φ(x; y)` is low if and
only if the condition "`φ(x; b)` divides over `c`" on `b` and `c` is type-definable, where `c` may
be infinite (I. Ben-Yaacov, A. Pillay and E. Vassiliev, *Lovely pairs of models*, Ann. Pure Appl.
Logic 122 (2003), Lemma 2.3). In a countably categorical theory this condition is definable for all
finite `c`.

E. Casanovas and F. O. Wagner asked whether this is enough (*Local supersimplicity and related
concepts*, J. Symb. Log. 67 (2002), Question 2). In the words of D. Palacín, *On ω-categorical
simple theories*, Arch. Math. Logic 51 (2012), arXiv:1102.3631v2, Section 1, they asked:

*Is every ω-categorical simple theory low?*

There are simple theories that are not low, by examples of Casanovas and of Casanovas and B. Kim,
but these are not countably categorical. The answer is yes for supersimple theories (Casanovas and
Wagner), and for CM-trivial theories and theories with strong stable forking (Palacín). G. Day and
S. Mutchnik, *On the notion of a patterning property in model theory*, arXiv:2606.18533v2, state the
question again as Question 2. They add in footnote 19 that it is not even known whether every
countably categorical NSOP₁ theory is low, or whether every countably categorical NTP₂ theory is
low. All simple theories are NSOP₁ and NTP₂.

The answer to the three questions is no.

The example also answers a question on canonical bases. Let `a` be a tuple and `B` a set in a
monster model of a simple theory. The *canonical base* `Cb(a/B)` is the smallest definably closed
subset `C` of the bounded closure `bdd(B)` such that `a` is independent from `B` over `C` and all
realizations of the type of `a` over `C` have the same Lascar strong type over `C`. Palacín's proof
for CM-trivial theories uses only one consequence of CM-triviality: for every finite tuple `b` in
`B` there is a hyperimaginary `b'` in `bdd(B)` that is bounded over a finite tuple, such that
`b ∈ bdd(b')` and `Cb(a/b') ⊆ bdd(Cb(a/B))`. The question at the end of Section 4 of Palacín's paper
is whether this property holds in general. In a slightly different form, this question is already in
D. Palacín and F. O. Wagner, *Elimination of hyperimaginaries and stable independence in simple
CM-trivial theories*, Notre Dame J. Form. Log. 54 (2013), arXiv:1006.5526v5, Section 3. The answer
is no.

CM-trivial theories are the simple theories that are not `2`-ample. So countably categorical simple
theories that are not `2`-ample are low. The theory in the example is not `3`-ample, and it
eliminates hyperimaginaries.

* `P0111.exists_graph`: there is a graph on the natural numbers whose complete theory is countably
  categorical and simple, but not low. For arbitrarily large `k` there is an indiscernible sequence
  of vertices such that any `k` of them have a common neighbour, but no `k + 1` of them do. So the
  formula "`x` and `y` are adjacent" is not low.
* `P0111.not_all_simple_isLow`: not every countably categorical simple theory is low.
* `P0111.not_all_nsop1_isLow` and `P0111.not_all_ntp2_isLow`: the same for NSOP₁ theories and for
  NTP₂ theories.
* `P0111.exists_graph_all`: one graph with all properties. It is as in the first theorem. In every
  monster model of its theory there are `a`, `b` and `B` for which the property of canonical bases
  fails, and canonical bases over small sets exist. The theory is not `3`-ample, and it eliminates
  hyperimaginaries.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean its variables are the elements of `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`, and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin m` is the set
  `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple `x` of length `m` and
  a tuple `y` of length `n`.
* The textbooks define the properties below in a monster model of a complete theory `T`. Here the
  tuples lie in some model of `T`, and the condition that infinitely many formulas are consistent is
  replaced by the condition that any finitely many of them have a common solution. By compactness,
  this gives the same properties of complete theories.
* A graph `G` on the set `ℕ` is a symmetric relation `G.Adj` without loops. `Language.graph` is the
  language with one binary relation symbol, and by `letI := G.structure` the set `ℕ` with the graph
  `G` becomes a structure for this language. `Language.graph.completeTheory ℕ` is the theory of the
  graph, that is, the set of all sentences that are true in it.
* `aleph0.Categorical T` says that any two models of `T` with exactly `ℵ₀` elements are isomorphic.
  The three answers are about theories with infinite models: a complete theory with a finite model
  is low, because an indiscernible sequence in a finite structure is constant.
  `T.IsComplete` says that `T` has a model and that every sentence or its negation follows from `T`;
  `M ⊨ T` says that `M` is a model of `T`; `L.card` is the number of the symbols of the language
  `L`.
* The letters and numbers in `Type u` and `Language.{0, 0}` are parameters of Lean for the size of
  sets. In the definitions, `Type (max u v u₁ u₂)` is a bound for the size of the models. By the
  theorem of Löwenheim and Skolem it is no restriction.
* The last theorem is about monster models. In Lean a set is *small* (`Small.{0}`) if it is in
  bijection with a set in `Type`. The cardinal `κ = univ.{0, 1}` is the number of all cardinals of
  sets in `Type`. It is strongly inaccessible, and a set is small if and only if it has fewer than
  `κ` elements. The monster models lie in `Type 1`, and they are saturated and homogeneous for this
  `κ`. `T.ModelType` consists of the models of `T`; `M ≃[L] M` consists of the automorphisms of the
  structure `M`; `σ ∘ a` is the image of the tuple `a` under `σ`, and `f '' A` is the image of the
  set `A` under the function `f`; `A.Definable L X` says that the set `X` of tuples is definable in
  the structure by a formula of `L` with parameters from the set `A`. `Setoid X` consists of the
  equivalence relations on `X`, and `Quotient r` is the set of the classes of `r`.
* `StrictMono i` says that the sequence `i` is strictly increasing. A `Finset ℕ` is a finite set `s`
  of numbers, and `s.card` is the number of its elements. For finite sequences, `s ++ [i]` is `s`
  with one more entry `i`, and `t <+: s` says that `t` is an initial segment of `s`.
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

/-! ### Simple theories, NTP₂ theories and NSOP₁ theories -/

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property** in `M`: there are a number `k` and tuples `bₛ`
for all finite sequences `s` of natural numbers with the following two properties, where `si` is the
sequence `s` with one more entry `i`. For every `s`, no tuple `a` satisfies `k` of the formulas
`φ(x; bₛ₀)`, `φ(x; bₛ₁)`, `φ(x; bₛ₂)`, … For every `s`, some tuple `a` satisfies the formulas
`φ(x; bₜ)` for all nonempty initial segments `t` of `s`. (K. Tent and M. Ziegler, *A course in model
theory*, Definition 7.2.1.) -/
def Formula.HasTreePropertyIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : List ℕ → β → M),
    (∀ (s : List ℕ) (I : Finset ℕ), I.card = k →
      ¬ ∃ a : α → M, ∀ i ∈ I, φ.Realize (Sum.elim a (b (s ++ [i])))) ∧
    ∀ s : List ℕ, ∃ a : α → M, ∀ t, t <+: s → t ≠ [] → φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (A. Chernikov, *Theories without the tree property of the second
kind*, Ann. Pure Appl. Logic 165 (2014), Definition 3.1, with `k = 2`. This gives the same NTP₂
theories, by the proof of Lemma 3.2 there.) -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the property **SOP₁** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones with the following two properties. For every `s`, some tuple `a`
satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`. If `t` begins with `s0`, then
no tuple `a` satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)`. In Lean zero and one are `false` and `true`.
(I. Kaplan and N. Ramsey, *On Kim-independence*, J. Eur. Math. Soc. 22 (2020), Definition 2.1, after
M. Džamonja and S. Shelah.) -/
def Formula.HasSOPOneIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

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

namespace P0111

/-! ### Low theories -/

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u₁} {β : Type u₂}

variable (L) in
/-- The sequence `b₀, b₁, …` of tuples in `M` is **indiscernible** (over the empty set): for all
numbers `i₁ < … < iₙ` and `j₁ < … < jₙ`, the tuple that consists of `b_{i₁}, …, b_{iₙ}` and the
tuple that consists of `b_{j₁}, …, b_{jₙ}` satisfy the same formulas without parameters. In Lean `q`
is a pair of the number `q.1` of a term and the index `q.2` of an entry of this term. -/
def IsIndiscernible (b : ℕ → β → M) : Prop :=
  ∀ (n : ℕ) (i j : Fin n → ℕ), StrictMono i → StrictMono j → ∀ φ : L.Formula (Fin n × β),
    φ.Realize (fun q => b (i q.1) q.2) ↔ φ.Realize (fun q => b (j q.1) q.2)

/-- The set of the formulas `φ(x; b₀), φ(x; b₁), …` is **consistent**: any finitely many of them
have a common solution in `M`. By compactness this is the case if and only if all of them have a
common solution in some elementary extension of `M`. -/
def IsConsistent (φ : L.Formula (α ⊕ β)) (b : ℕ → β → M) : Prop :=
  ∀ s : Finset ℕ, ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- The set of the formulas `φ(x; b₀), φ(x; b₁), …` is **`k`-inconsistent**: no `k` of them have a
common solution in `M`. -/
def IsKInconsistent (k : ℕ) (φ : L.Formula (α ⊕ β)) (b : ℕ → β → M) : Prop :=
  ∀ s : Finset ℕ, s.card = k → ¬ ∃ a : α → M, ∀ i ∈ s, φ.Realize (Sum.elim a (b i))

/-- The theory `T` is **low**: for every formula `φ(x; y)` in finitely many variables there is a
number `k` such that, for every indiscernible sequence `b₀, b₁, …` in a model of `T`, the set of the
formulas `φ(x; b₀), φ(x; b₁), …` is `k`-inconsistent if it is not consistent. (I. Ben-Yaacov,
A. Pillay and E. Vassiliev, Definition 2.1.) -/
def IsLow (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ∃ k : ℕ,
    ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (b : ℕ → Fin n → M),
      IsIndiscernible L b → ¬ IsConsistent φ b → IsKInconsistent k φ b

/-! ### Hyperimaginaries in monster models -/

section Hyperimaginaries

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
(D. Palacín and F. O. Wagner, arXiv:1006.5526v5, Definition 2.2.) -/
def IsEliminable (e : Hyp L M) : Prop :=
  ∃ (I : Type) (s : I → Hyp L M), (∀ i, (s i).IsImaginary) ∧
    ∀ σ : M ≃[L] M, image σ e = e ↔ ∀ i, image σ (s i) = s i

/-- The theory `T` **eliminates hyperimaginaries**: in its monster models, all hyperimaginaries are
eliminable. -/
def EliminatesHyperimaginaries (T : L.Theory) : Prop :=
  ∀ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 → ∀ e : Hyp L 𝕄, IsEliminable e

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

/-! ### Ample theories -/

/-- The simple theory `T` is **`n`-ample**: some monster model of `T` contains a small set `A` and
small tuples `a₀, …, aₙ` of hyperimaginaries with the following properties.

* `aₙ` and `a₀` are not independent over `A`.
* For `1 ≤ i < n`, `aₙ` is independent from `a₀, …, aᵢ₋₁` over `A, aᵢ`.
* For `i < n`, the intersection of `bdd (A, a₀, …, aᵢ₋₁, aᵢ)` and `bdd (A, a₀, …, aᵢ₋₁, aᵢ₊₁)` is
  `bdd (A, a₀, …, aᵢ₋₁)`.

Only the set of the members of a tuple matters here. So the tuples `aᵢ` are sets, and only the sets
`aᵢ` with `i ≤ n` are used. (This is the definition of A. Pillay, as it is explained in D. Palacín
and F. O. Wagner, *Ample thoughts*, J. Symb. Log. 78 (2013), arXiv:1104.0179v5, Remark 4.2. In the
variant that is used there, Definition 4.1, the second condition is stronger. So a theory that is
not `n`-ample here is not `n`-ample in that sense either.) -/
def IsAmple (T : L.Theory) (n : ℕ) : Prop :=
  ∃ 𝕄 : Theory.ModelType.{0, 0, 1} T, L.IsMonster univ.{0, 1} 𝕄 ∧
    ∃ (A : Set (Hyp L 𝕄)) (a : ℕ → Set (Hyp L 𝕄)), Small.{0} A ∧ (∀ i, Small.{0} (a i)) ∧
      ¬ Independent (a n) A (a 0) ∧
      (∀ i, 1 ≤ i → i < n → Independent (a n) (A ∪ a i) (⋃ j < i, a j)) ∧
      ∀ i < n, bdd ((A ∪ ⋃ j < i, a j) ∪ a i) ∩ bdd ((A ∪ ⋃ j < i, a j) ∪ a (i + 1)) =
        bdd (A ∪ ⋃ j < i, a j)

/-! ### Canonical bases -/

variable (L M) in
/-- The sort of the elements of `M`: tuples with one entry, modulo equality. The last field is a
proof that equality is type-definable: it is defined by one formula. -/
def elementSort : HyperSort.{0, 0, 1, 0} L M where
  Index := PUnit
  rel := ⟨Eq, eq_equivalence⟩
  typeDefinable := by
    refine ⟨{_}, fun Y hY => ?_, (Set.sInter_singleton _).symm⟩
    rw [Set.mem_singleton_iff.1 hY, Set.empty_definable_iff]
    refine ⟨(Term.var (Sum.inl PUnit.unit)).equal (Term.var (Sum.inr PUnit.unit)), ?_⟩
    ext x
    refine Iff.trans ?_ (Formula.realize_equal ..).symm
    exact ⟨fun h => congrFun h PUnit.unit, fun h => funext fun _ => h⟩

/-- The element `x`, regarded as a hyperimaginary. -/
def element (x : M) : Hyp L M := Hyperimaginary.of (elementSort L M) fun _ => x

/-- The set `C` of hyperimaginaries is **definably closed**: it contains all hyperimaginaries that
are fixed by all automorphisms over `C`. -/
def IsDefinablyClosed (C : Set (Hyp L M)) : Prop :=
  ∀ e : Hyp L M, (∀ σ : M ≃[L] M, FixesAll σ C → image σ e = e) → e ∈ C

/-- The tuples `x` and `y` have the same **Lascar strong type** over the set `C` of
hyperimaginaries: they are equivalent with respect to every equivalence relation on tuples that is
invariant under the automorphisms over `C` and has only a small number of classes. -/
def SameLascarType (C : Set (Hyp L M)) (x y : α → M) : Prop :=
  ∀ E : Setoid (α → M), (∀ σ : M ≃[L] M, FixesAll σ C → ∀ x y, E x y → E (σ ∘ x) (σ ∘ y)) →
    Small.{0} (Quotient E) → E x y

/-- The set `C` of hyperimaginaries has the properties that are required of the canonical base of
the tuple `a` over the set `B`, apart from minimality: it is a definably closed subset of `bdd B`,
`a` is independent from `B` over `C`, and all realizations of the type of `a` over `C` have the same
Lascar strong type over `C`. -/
structure IsBase (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) : Prop where
  /-- It is a subset of the bounded closure of `B`. -/
  subset_bdd : C ⊆ bdd B
  /-- It is definably closed. -/
  isDefinablyClosed : IsDefinablyClosed C
  /-- The tuple `a` is independent from `B` over `C`. -/
  independent : Independent (element '' Set.range a) C B
  /-- The type of `a` over `C` is a Lascar strong type. -/
  sameLascarType : ∀ σ : M ≃[L] M, FixesAll σ C → SameLascarType C a (σ ∘ a)

/-- The set `C` is the **canonical base** `Cb(a/B)`: it is the smallest set with the properties in
`P0111.IsBase`. (D. Palacín and F. O. Wagner, arXiv:1006.5526v5, Section 3.) -/
structure IsCanonicalBase (C : Set (Hyp L M)) (a : α → M) (B : Set (Hyp L M)) : Prop
    extends IsBase C a B where
  /-- It is contained in every other set with these properties. -/
  subset_of_isBase : ∀ C' : Set (Hyp L M), IsBase C' a B → C ⊆ C'

/-- A hyperimaginary is **quasi-finitary** if it is bounded over a finite set of elements. -/
def IsQuasiFinitary (e : Hyp L M) : Prop := ∃ F : Set M, F.Finite ∧ e ∈ bdd (element '' F)

end Hyperimaginaries

/-! ### The theorems -/

/-- **The example.** There is a graph `G` on the natural numbers whose theory is countably
categorical and simple, but not low, for the following reason. For every `k₀` there are `k ≥ k₀` and
an indiscernible sequence `y₀, y₁, …` of pairwise different vertices such that any `k` of them have
a common neighbour, but no `k + 1` of them do. The vertices `yⱼ` are regarded as tuples of length
`1`. -/
theorem exists_graph : ∃ G : SimpleGraph ℕ, letI := G.structure
    aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧ ¬ IsLow (Language.graph.completeTheory ℕ) ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j) := by
  sorry

/-- **The answer to the question of Casanovas and Wagner is no.** Not all complete, countably
categorical, simple theories in countable languages are low. -/
theorem not_all_simple_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsSimple → IsLow T := by
  sorry

/-- **The answer to the first question in footnote 19 of Day and Mutchnik is no.** Not all complete,
countably categorical NSOP₁ theories in countable languages are low. -/
theorem not_all_nsop1_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsNSOP1 → IsLow T := by
  sorry

/-- **The answer to the second question in footnote 19 of Day and Mutchnik is no.** Not all
complete, countably categorical NTP₂ theories in countable languages are low. -/
theorem not_all_ntp2_isLow :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), L.card ≤ ℵ₀ → T.IsComplete →
      aleph0.{0}.Categorical T → T.IsNTP2 → IsLow T := by
  sorry

/-- **Canonical bases, ampleness and hyperimaginaries.** There is a graph `G` on the natural numbers
with the following properties. Let `T` be its theory.

* `T` and `G` have all properties in the theorem `P0111.exists_graph`.
* `T` has monster models, and in every monster model there are elements `a` and `b` and a countable
  set `B` with `b ∈ B` such that no quasi-finitary hyperimaginary `b' ∈ bdd B` with `b ∈ bdd b'`
  satisfies `Cb(a/b') ⊆ bdd (Cb(a/B))`. Moreover, the canonical base `Cb(a/B)` exists for every
  element `a` and every small set `B` of hyperimaginaries.
* `T` is not `3`-ample, and it eliminates hyperimaginaries. -/
theorem exists_graph_all : ∃ G : SimpleGraph ℕ, letI := G.structure
    (aleph0.{0}.Categorical (Language.graph.completeTheory ℕ) ∧
      (Language.graph.completeTheory ℕ).IsSimple ∧ ¬ IsLow (Language.graph.completeTheory ℕ) ∧
      ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y : ℕ → ℕ, Function.Injective y ∧
        IsIndiscernible Language.graph (fun j (_ : Fin 1) => y j) ∧
        (∀ s : Finset ℕ, s.card = k → ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
        ∀ s : Finset ℕ, s.card = k + 1 → ¬ ∃ x, ∀ j ∈ s, G.Adj x (y j)) ∧
    ((∃ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster univ.{0, 1} 𝕄) ∧
      ∀ 𝕄 : (Language.graph.completeTheory ℕ).ModelType.{0, 0, 1},
        Language.graph.IsMonster univ.{0, 1} 𝕄 →
          (∃ (a b : 𝕄) (B : Set 𝕄), B.Countable ∧ b ∈ B ∧
            ∀ b' : Hyp Language.graph 𝕄, IsQuasiFinitary b' → b' ∈ bdd (element '' B) →
              element b ∈ bdd {b'} → ∀ C C', IsCanonicalBase C (fun _ : Fin 1 => a) {b'} →
                IsCanonicalBase C' (fun _ : Fin 1 => a) (element '' B) → ¬ C ⊆ bdd C') ∧
          ∀ (a : 𝕄) (B : Set (Hyp Language.graph 𝕄)), Small.{0} B →
            ∃ C, IsCanonicalBase C (fun _ : Fin 1 => a) B) ∧
    ¬ IsAmple (Language.graph.completeTheory ℕ) 3 ∧
      EliminatesHyperimaginaries (Language.graph.completeTheory ℕ) := by
  sorry

end P0111
