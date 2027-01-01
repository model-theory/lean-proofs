module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Kim's pseudolinearity conjecture for simple theories

Let `D` be the set of realizations of a Lascar strong type of SU-rank `1` over `∅`, in a monster
model of a simple theory. If `a` and `b` belong to `D` and the type of the pair `(a, b)` over a set
`B` has SU-rank `1`, then we think of `(a, b)` as a generic point of a curve in the plane `D²` that
is defined over `B`. The canonical base of the strong type of `(a, b)` over `B` takes the place of
the coefficients of the curve, and its SU-rank is the dimension of the family of all conjugates of
the curve. B. Kim, *The group configuration theorem and its applications*, RIMS Kôkyûroku 1555
(2007), 61–69, Definition 3.2, calls `D` *`k`-linear* if all these canonical bases have SU-rank at
most `k`, and *linear* if it is `1`-linear. For example, an algebraically closed field is not
`k`-linear for any `k`, because there are polynomials of all degrees. Conjecture 3.4 there, the
*pseudolinearity conjecture*, is:

*If `D` is `k`-linear, then it is linear.*

For strongly minimal sets this is a theorem of S. Buechler. It was known for all stable theories,
for ω-categorical simple theories (I. Tomašić and F. O. Wagner), and for `k ≤ 3` in all simple
theories (D. Arras). The proofs in the last three cases use groups that act on a set of rank `1`.
In general the conjecture was open (J. Baldwin, J. Freitag and S. Mutchnik, *Simple homogeneous
structures and indiscernible sequence invariants*, arXiv:2405.08211v3, Conjecture 4.1). For
supersimple theories of finite rank it is equivalent to a positive answer to Question 4.14 of the
same paper, on indiscernible sequences (Theorem 4.2 there).

The conjecture is true for all simple theories, if the members of `D` are tuples of elements.

* `P0112b.pseudolinearity_conjecture`: if `D` is `k`-linear for some `k`, then `D` is `1`-linear.
* `P0112b.suRank_canonicalBase_eq_one`: a more general theorem, on the curves on one type of pairs
  over a set `A`.
* `P0112b.exists_isCanonicalBase`: canonical bases exist, and their SU-rank does not depend on the
  choice. So the conjecture is about all pairs `(a, b)` and all sets `B` as above.

In Kim's paper the members of `D` and of `B` may be hyperimaginaries. For `B` this makes no
difference, because one can replace `B` by a set of elements that represent its members and are
independent from `(a, b)` over `B`. The case that the members of `D` are hyperimaginaries, and not
tuples of elements, is not covered here. Tuples of imaginary elements are covered, if one applies
the theorem to `T^eq`, regarded as a theory with one sort.

## Conventions

* *Small sets.* The letter `l` in `Type l`, `Language.{l, l}` and so on is a parameter of Lean for
  the size of sets. A set is *small* (`Small.{l}`) if it is in bijection with a set in `Type l`. The
  monster models lie in the next level `Type (l + 1)`. Tuples are indexed by sets `γ` in `Type l`,
  so they are finite or infinite, but small.
* `φ(x; y)` is a formula whose free variables are divided into two tuples `x` and `y`. In Lean its
  variables are the elements of `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`,
  and `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. If `β` is a set `C` of elements, then
  this is a formula with parameters from `C`. For tuples `a` and `b`, `Sum.elim a b` is also the
  pair `(a, b)`. `Fin n` is the set `{0, …, n - 1}`.
* `𝕄 ⊨ T` says that `𝕄` is a model of `T`; `𝕄 ≃[L] 𝕄` consists of the automorphisms of `𝕄`, and
  `σ ∘ a` is the image of the tuple `a` under `σ`; `f '' A` is the image of the set `A` under the
  function `f`, and `Set.range a` is the set of the entries of the tuple `a`; `A.Definable L X` says
  that the set `X` of tuples is definable by a formula with parameters from the set `A`.
* `Setoid X` consists of the equivalence relations on `X`, and `⊥` is equality. `Quotient r` is the
  set of the classes of `r`. `ℕ∞` consists of the natural numbers and `∞`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u v w l u₁ u₂

/-- The set `X` of tuples is **type-definable** over the set `A` in the structure `M`: it is the
intersection of a family of sets that are definable with parameters from `A`. In other words, it is
defined by a set of formulas with parameters from `A`. -/
def Set.TypeDefinable (L : Language.{u, v}) {M : Type w} [L.Structure M] {ι : Type u₁} (A : Set M)
    (X : Set (ι → M)) : Prop :=
  ∃ 𝓕 : Set (Set (ι → M)), (∀ Y ∈ 𝓕, A.Definable L Y) ∧ X = ⋂₀ 𝓕

namespace FirstOrder.Language

/-! ### Simple theories -/

section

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

end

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
notes, version of 5 September 2007, Definition 15.1.) -/
structure Hyperimaginary where
  /-- The equivalence relation. -/
  sort : HyperSort.{u, v, w, l} L M
  /-- The class. -/
  cls : Quotient sort.rel

variable {L M}

/-- The class `a_E` of the tuple `a`, where `E` is the equivalence relation of `S`. -/
def Hyperimaginary.of (S : HyperSort L M) (x : S.Index → M) : Hyperimaginary L M :=
  ⟨S, Quotient.mk _ x⟩

end FirstOrder.Language

/-! The numbers of the definitions below are those of the lecture notes of E. Casanovas. -/

namespace P0112b

variable (L : Language.{l, l}) (𝕄 : Type (l + 1)) [L.Structure 𝕄]

/-- The structure `𝕄` is a **monster model**: it is saturated and strongly homogeneous for small
sets. Every theory with an infinite model has an infinite monster model of this kind; there is a
proof in `Solution.lean` (`P0112b.exists_isMonster`). -/
structure IsMonster : Prop where
  /-- Let `S` be a set of formulas in a single variable with parameters from a small set `A`. If any
  finitely many formulas in `S` have a common solution, then all of them have a common solution. -/
  saturated (A : Set 𝕄) (S : Set (L.Formula (Fin 1 ⊕ A))) : Small.{l} A →
    (∀ s : Finset (L.Formula (Fin 1 ⊕ A)), (s : Set (L.Formula (Fin 1 ⊕ A))) ⊆ S →
      ∃ a : Fin 1 → 𝕄, ∀ φ ∈ s, φ.Realize (Sum.elim a fun c => (c : 𝕄))) →
    ∃ a : Fin 1 → 𝕄, ∀ φ ∈ S, φ.Realize (Sum.elim a fun c => (c : 𝕄))
  /-- If two small tuples satisfy the same formulas, then some automorphism maps the first one to
  the second one. -/
  homogeneous {ι : Type l} (a b : ι → 𝕄) : (∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b) →
    ∃ σ : 𝕄 ≃[L] 𝕄, σ ∘ a = b

/-- The hyperimaginaries of `𝕄` that are given by small tuples. -/
abbrev Hyp := Hyperimaginary.{l, l, l + 1, l} L 𝕄

/-- The sort of the elements of `𝕄`: tuples with one entry, modulo equality. The last field is a
proof that equality is type-definable: it is defined by one formula. -/
def elementSort : HyperSort.{l, l, l + 1, l} L 𝕄 where
  Index := PUnit
  rel := ⊥
  typeDefinable := by
    refine ⟨{_}, fun Y hY => ?_, (Set.sInter_singleton _).symm⟩
    rw [Set.mem_singleton_iff.1 hY, Set.empty_definable_iff]
    refine ⟨(Term.var (Sum.inl PUnit.unit)).equal (Term.var (Sum.inr PUnit.unit)), ?_⟩
    ext x
    refine Iff.trans ?_ (Formula.realize_equal ..).symm
    exact ⟨fun h => congrFun h PUnit.unit, fun h => funext fun _ => h⟩

variable {L 𝕄}

/-! ### Independence -/

/-- The elements of the set `A`, regarded as hyperimaginaries. -/
def elements (A : Set 𝕄) : Set (Hyp L 𝕄) :=
  (fun x => Hyperimaginary.of (elementSort L 𝕄) fun _ => x) '' A

/-- The image of the hyperimaginary `e` under the automorphism `σ`: if `e` is the class of `a`, then
the image is the class of `σ a`. (`Quotient.out` chooses a representative `a` of the class. The
image does not depend on the choice, because automorphisms preserve sets that are type-definable
without parameters.) -/
noncomputable def image (σ : 𝕄 ≃[L] 𝕄) (e : Hyp L 𝕄) : Hyp L 𝕄 :=
  Hyperimaginary.of e.sort (σ ∘ e.cls.out)

/-- The automorphism `σ` fixes each member of the set `A` of hyperimaginaries. -/
def FixesAll (σ : 𝕄 ≃[L] 𝕄) (A : Set (Hyp L 𝕄)) : Prop := ∀ e ∈ A, image σ e = e

/-- The sequence `b₀, b₁, …` of families of hyperimaginaries is **indiscernible** over `S`: any two
finite subsequences `b_{i₁}, …, b_{iₙ}` and `b_{j₁}, …, b_{jₙ}`, with increasing indices, are
conjugate by an automorphism over `S`. (Definition 16.1.) -/
def IndiscernibleOver (S : Set (Hyp L 𝕄)) {B : Set (Hyp L 𝕄)} (b : ℕ → B → Hyp L 𝕄) : Prop :=
  ∀ (n : ℕ) (i j : Fin n ↪o ℕ),
    ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ S ∧ ∀ m x, image σ (b (i m) x) = b (j m) x

/-- The type of `A` over `S ∪ B` **does not divide** over `S`: for each sequence `b` that is
indiscernible over `S` and starts with `B` there is a set `A'` such that `A'` together with any
member of the sequence has the same type over `S` as `A` together with `B`. Here the automorphism
`τ n` over `S` maps `A` to `A'` and `B` to `bₙ`. (Definition 16.5, Remark 16.7.) -/
def NotDivides (A S B : Set (Hyp L 𝕄)) : Prop :=
  ∀ b : ℕ → B → Hyp L 𝕄, (∀ e, b 0 e = e) → IndiscernibleOver S b →
    ∃ τ : ℕ → 𝕄 ≃[L] 𝕄, ∀ n, FixesAll (τ n) S ∧ (∀ e : B, image (τ n) e = b n e) ∧
      ∀ e ∈ A, image (τ n) e = image (τ 0) e

/-- `A` and `B` are **independent** over `S`: the type of `A` over `S ∪ B` does not fork over `S`.
That is, for each small set `B' ⊇ B` there is a set with the same type over `S ∪ B` as `A` whose
type over `S ∪ B'` does not divide over `S`. (In simple theories this is the independence of
Definition 16.5, because there a type forks if and only if it divides.) -/
def Independent (A S B : Set (Hyp L 𝕄)) : Prop :=
  ∀ B' : Set (Hyp L 𝕄), Small.{l} B' → B ⊆ B' →
    ∃ σ : 𝕄 ≃[L] 𝕄, FixesAll σ (S ∪ B) ∧ NotDivides (image σ '' A) S B'

/-! ### The SU-rank -/

/-- The type of `E` over `A` has **SU-rank at least `n`**. This is always true for `n = 0`. The rank
is at least `n + 1` if there is a small set `B ⊇ A` such that the type of `E` over `B` forks over
`A` and has rank at least `n`. (Definition 13.5, for types of finite tuples of elements over sets of
elements. The definition there speaks of all forking extensions of the type. They are the types of
conjugates of `E` over `A`, and an automorphism over `A` maps such a conjugate to `E`.) -/
def SURankGE : ℕ → Set (Hyp L 𝕄) → Set (Hyp L 𝕄) → Prop
  | 0, _, _ => True
  | n + 1, E, A => ∃ B : Set (Hyp L 𝕄),
      Small.{l} B ∧ A ⊆ B ∧ ¬ Independent E A B ∧ SURankGE n E B

/-- The **SU-rank** of the type of `E` over `A`, as an element of `ℕ∞`: the least upper bound of the
numbers `n` such that the rank is at least `n`. All infinite ranks have the value `∞` here. -/
noncomputable def suRank (E A : Set (Hyp L 𝕄)) : ℕ∞ :=
  ⨆ n ∈ {n : ℕ | SURankGE n E A}, (n : ℕ∞)

/-! ### Strong types and canonical bases -/

variable {γ δ : Type l}

variable (L) in
/-- The tuples `a` and `b` have the **same type** over the set `C`: they satisfy the same formulas
with parameters from `C`. -/
def SameTypeOver (C : Set 𝕄) (a b : γ → 𝕄) : Prop :=
  ∀ φ : L.Formula (γ ⊕ C),
    φ.Realize (Sum.elim a fun c => (c : 𝕄)) ↔ φ.Realize (Sum.elim b fun c => (c : 𝕄))

variable (L) in
/-- The tuples `a` and `b` have the **same Lascar strong type** over the set `B`: there is a finite
chain of tuples from `a` to `b` such that any two neighbours have the same type over some elementary
substructure of `𝕄` that contains `B`. (Definition 9.5 and Proposition 9.11.) -/
def SameLascarType (B : Set 𝕄) : (γ → 𝕄) → (γ → 𝕄) → Prop :=
  Relation.EqvGen fun a b =>
    ∃ N : L.ElementarySubstructure 𝕄, B ⊆ N ∧ SameTypeOver L (N : Set 𝕄) a b

variable (L) in
/-- The strong type of `a` over `B`, given by the pair `p = (a, B)`, and that of `a'` over `B'`,
given by `q = (a', B')`, have a **common nonforking extension**: some tuple `d` realizes both of
them and is independent from `B'` over `B` and from `B` over `B'`. -/
def HaveCommonExtension (p q : (γ → 𝕄) × Set 𝕄) : Prop :=
  ∃ d : γ → 𝕄, SameLascarType L p.2 p.1 d ∧ SameLascarType L q.2 q.1 d ∧
    Independent (L := L) (elements (Set.range d)) (elements p.2) (elements q.2) ∧
    Independent (L := L) (elements (Set.range d)) (elements q.2) (elements p.2)

variable (L) in
/-- Two strong types over small sets are **parallel**: there is a finite chain of strong types over
small sets from the first one to the second one such that any two neighbours have a common
nonforking extension. (Definition 17.1, where this is called the amalgamation class. There the chain
may also contain types over hyperimaginaries. This gives the same relation, because one can pass to
nonforking extensions over models.) -/
def Parallel : (γ → 𝕄) × Set 𝕄 → (γ → 𝕄) × Set 𝕄 → Prop :=
  Relation.TransGen fun p q => Small.{l} p.2 ∧ Small.{l} q.2 ∧ HaveCommonExtension L p q

/-- The hyperimaginary `e` is a **canonical base** of the strong type of `a` over `B`: an
automorphism fixes `e` if and only if it maps this strong type to a parallel one. (Definitions 17.8
and 17.13.) -/
def IsCanonicalBase (e : Hyp L 𝕄) (a : γ → 𝕄) (B : Set 𝕄) : Prop :=
  ∀ σ : 𝕄 ≃[L] 𝕄, image σ e = e ↔ Parallel L (σ ∘ a, σ '' B) (a, B)

/-! ### Curves and linearity -/

variable (L) in
/-- The set `D` of tuples is **`k`-linear**: if `a` and `b` belong to `D`, and `B` is a small set
such that the type of the pair `(a, b)` over `B` has SU-rank `1`, then the canonical base of the
strong type of `(a, b)` over `B` has SU-rank at most `k` over `∅`. (B. Kim, Definition 3.2, for
`k ≥ 1`.) -/
def IsLinear (k : ℕ) (D : Set (γ → 𝕄)) : Prop :=
  ∀ a ∈ D, ∀ b ∈ D, ∀ B : Set 𝕄, Small.{l} B →
    suRank (L := L) (elements (Set.range (Sum.elim a b))) (elements B) = 1 →
      ∀ e : Hyp L 𝕄, IsCanonicalBase e (Sum.elim a b) B → suRank {e} ∅ ≤ k

variable (L) in
/-- The strong type of `c` over `B` is a **curve** on the type of the tuple `p` over `A`: `B` is a
small set that contains `A`, the tuple `c` has the same type over `A` as `p`, and the type of `c`
over `B` has SU-rank `1`. -/
def IsCurve (A : Set 𝕄) (p c : γ → 𝕄) (B : Set 𝕄) : Prop :=
  Small.{l} B ∧ A ⊆ B ∧ SameTypeOver L A p c ∧
    suRank (L := L) (elements (Set.range c)) (elements B) = 1

/-! ### The theorems -/

variable {T : L.Theory} [Nonempty 𝕄] [𝕄 ⊨ T]

/-- **Kim's pseudolinearity conjecture.** Let `𝕄` be a monster model of a simple theory, and let `D`
be the set of all tuples with the same Lascar strong type over `∅` as the tuple `d`. If the type of
`d` over `∅` has SU-rank `1` and `D` is `k`-linear for some `k`, then `D` is `1`-linear. -/
theorem pseudolinearity_conjecture (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (d : γ → 𝕄)
    (hd : suRank (L := L) (elements (Set.range d)) ∅ = 1) (k : ℕ)
    (h : IsLinear L k {a | SameLascarType L ∅ d a}) :
    IsLinear L 1 {a | SameLascarType L ∅ d a} := by
  sorry

/-- **Curves on one type of pairs.** Let `𝕄` be a monster model of a simple theory, let `a` and `b`
be independent over the small set `A`, and let their types over `A` have SU-rank `1`. If the
SU-ranks over `A` of the canonical bases of all curves on the type of `(a, b)` over `A` have a
finite upper bound, then all of them are equal to `1`. -/
theorem suRank_canonicalBase_eq_one (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (A : Set 𝕄)
    (hA : Small.{l} A) (a : γ → 𝕄) (b : δ → 𝕄)
    (hab : Independent (L := L) (elements (Set.range a)) (elements A) (elements (Set.range b)))
    (ha : suRank (L := L) (elements (Set.range a)) (elements A) = 1)
    (hb : suRank (L := L) (elements (Set.range b)) (elements A) = 1)
    (h : ∃ k : ℕ, ∀ c B, IsCurve L A (Sum.elim a b) c B → ∀ e : Hyp L 𝕄, IsCanonicalBase e c B →
      suRank {e} (elements A) ≤ k) :
    ∀ c B, IsCurve L A (Sum.elim a b) c B → ∀ e : Hyp L 𝕄, IsCanonicalBase e c B →
      suRank {e} (elements A) = 1 := by
  sorry

/-- **Canonical bases exist** in simple theories, for strong types of small tuples over small sets,
and their SU-rank over a set `S` does not depend on the choice. (Theorem 17.9, due to B. Hart,
B. Kim and A. Pillay.) -/
theorem exists_isCanonicalBase (hT : T.IsSimple) (h𝕄 : IsMonster L 𝕄) (a : γ → 𝕄) (B : Set 𝕄)
    (hB : Small.{l} B) : ∃ e : Hyp L 𝕄, IsCanonicalBase e a B ∧
      ∀ e' : Hyp L 𝕄, IsCanonicalBase e' a B → ∀ S, suRank {e'} S = suRank {e} S := by
  sorry

end P0112b
