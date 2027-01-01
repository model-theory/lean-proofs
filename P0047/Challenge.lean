module

public import Mathlib.GroupTheory.Index
public import Mathlib.ModelTheory.Satisfiability

/-!
# The chain condition for uniformly definable subgroups in NTP₂ theories does not need normality

Let `G` be a group that is definable in a model of an NTP₂ theory, and let `H₀, H₁, H₂, …` be a
uniformly definable family of subgroups of `G`: the subgroup `Hᵢ` is defined by the formula
`φ(x; aᵢ)`, where only the tuple `aᵢ` depends on `i`. Let `H` be the intersection of all `Hᵢ`, and
let `K_j` be the intersection of all `Hᵢ` with `i ≠ j`. A. Chernikov, I. Kaplan and P. Simon,
*Groups and fields with NTP₂*, Proc. Amer. Math. Soc. 143 (2015), arXiv:1212.6213v2, Lemma 2.1,
proved that there is some `j` such that the index `[K_j : H]` is finite if all `Hᵢ` are normal
subgroups of `G`. Then they ask (Problem 2.2):

*Is the same result true without the normality assumption?*

Such chain conditions are a basic tool for definable groups and fields. Chernikov, Kaplan and Simon
use theirs to show that an infinite field of positive characteristic that is definable in an NTP₂
theory has only finitely many Artin–Schreier extensions (Theorem 3.1). The NTP₂ theories include all
NIP theories and all simple theories, and for these the answer was known to be yes. It follows from
a theorem of J. T. Baldwin and J. Saxl for NIP theories (see I. Kaplan and S. Shelah, *Chain
conditions in dependent groups*, arXiv:1112.0807v2, Lemma 1.3), and from F. O. Wagner, *Groups in
simple theories*, arXiv:math/9704233v1, Theorem 1.9, for simple theories. Chernikov, Kaplan and
Simon show it for strong² theories, another subclass, in the proof of their Theorem 4.12.

The answer is yes for all NTP₂ theories.

* `P0047.exists_finite_index` is the answer to the question.
* `P0047.finite_setOf_infinite_index`: the index `[K_j : H]` is finite for all but finitely many
  `j`. The set of indices is arbitrary.
* `P0047.exists_uniform_bound`: there is a number `n`, which depends only on the theory and on the
  formulas that define the group and the subgroups, such that `[K_j : H] < n` for all but fewer than
  `n` indices `j`.
* `P0047.exists_small_subfamily`: in every finite family there are fewer than `n` members such that
  their intersection `K` satisfies `[K : K ∩ Hᵢ] < n` for all members `Hᵢ` of the family. Again `n`
  depends only on the theory and on the formulas.
* `P0047.not_hasIndependenceProperty_of_inter_closed`: suppose that all formulas `φ(x; a)` define
  subgroups of `G`, and that the intersection of any two of these subgroups is again one of them.
  Then `φ` does not have the independence property. T. Clausen, *Dp-minimal profinite groups and
  valuations on the integers*, arXiv:2008.08797v1, proved this for normal subgroups and for single
  variables `x` and `y` (Proposition 6.13) and asks (Question 6.14): *Does Proposition 6.13 hold
  even without any normality assumption?* So the answer is yes.

The first theorem is about groups that are definable in the model `M`, that is, about definable sets
of tuples with a definable group operation. The others are also about groups that are definable in
`M^eq`. There the elements of the group are classes of tuples under a definable equivalence
relation.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`. In the same way
  `Sum.elim (Sum.elim (Sum.elim x y) z) c` puts four tuples `x`, `y`, `z` and `c` together.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin q` has a tuple
  `x` of length `m` and a tuple `y` of length `q`. If `G : Set (Fin m → M)` is a set of `m`-tuples
  and `x : G` is one of its elements, then `x.1` is this element, regarded as a tuple.
* `M ⊨ T` says that `M` is a model of `T`. The theory `T` need not be complete. `L.completeTheory M`
  is the set of all sentences that are true in `M`.
* The sources define the properties below in a monster model of a complete theory. Here the tuples
  lie in some model of the theory, and the condition that infinitely many formulas are consistent is
  replaced by the condition that any finitely many of them have a common solution. By compactness,
  this gives the same properties of complete theories.
* `⨅ i, H i` is the intersection of all subgroups `H i`, `⨅ i ≠ j, H i` is the intersection of all
  `H i` with `i ≠ j`, and `⨅ i ∈ t, H i` is that of all `H i` with `i ∈ t`. The intersection of an
  empty family is the whole group. `K ⊓ K'` is the intersection of two subgroups. These
  intersections need not be definable.
* `K.relIndex K'` is the index `[K' : K ∩ K']` if it is finite. If it is infinite, then
  `K.relIndex K'` is `0`. So `K.relIndex K' ≠ 0` says that the index is finite.
* `S.encard` is the number of elements of the set `S`, and it is `∞` if `S` is infinite.
  `t : Finset I` is a finite subset of `I`, and `t.card` is the number of its elements.
* The letters in `Language.{u, v}`, `Type w`, `Type w'` and `Type w''` are bounds of Lean for the
  sizes of the language, the model, the group and the set of indices. They are arbitrary. In the
  third and the fourth theorem Lean allows that `n` depends on them. By the theorem of Löwenheim and
  Skolem one number is enough for all sizes. The bound `Type (max u v u₁ u₂)` in the definitions is
  no restriction either, by the same theorem.
-/

@[expose] public section

open FirstOrder Set

/-! ### NTP₂ theories -/

section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- The formula `φ(x; y)` has the **tree property of the second kind** (TP₂) in `M`: there are a
number `k` and an array of tuples `b i j` with the following two properties. In every row `i`, no
tuple `a` satisfies `k` of the formulas `φ(x; b i 0)`, `φ(x; b i 1)`, `φ(x; b i 2)`, … For every
choice `f` of one column in each row and for every `m`, some tuple `a` satisfies the formulas
`φ(x; b i (f i))` for all `i < m`. (Chernikov, Kaplan and Simon, Definition 1.5.)

If `M` is not empty, then the two properties imply `k ≥ 2`. -/
def Formula.HasTreePropertyTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ (k : ℕ) (b : ℕ → ℕ → β → M),
    (∀ (i : ℕ) (J : Finset ℕ), J.card = k →
      ¬ ∃ a : α → M, ∀ j ∈ J, φ.Realize (Sum.elim a (b i j))) ∧
    ∀ (f : ℕ → ℕ) (m : ℕ), ∃ a : α → M, ∀ i < m, φ.Realize (Sum.elim a (b i (f i)))

/-- The formula `φ(x; y)` has the tree property of the second kind in some model of `T`. -/
def Theory.HasTreePropertyTwo (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasTreePropertyTwoIn M

/-- The theory `T` is **NTP₂**: no formula `φ(x; y)` in finitely many variables has the tree
property of the second kind. (Chernikov, Kaplan and Simon, Definition 1.5.) -/
def Theory.IsNTP2 (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasTreePropertyTwo φ

end FirstOrder.Language

end

/-! ### The independence property -/

section

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b₁, …, bₙ` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]
    (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- The formula `φ(x; y)` has the **independence property** in the theory `T`: for every `n` there
are tuples `b₁, …, bₙ` in some model of `T` such that every set of indices has the form
`{i | φ(a; bᵢ)}` for some tuple `a`. (P. Simon, *A guide to NIP theories*, author's version of 2015,
Definition 2.1 and Remark 2.3, with `x` and `y` exchanged. This makes no difference, by Lemma 2.5
there.) -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

end FirstOrder.Language

end

/-! ### Groups that are definable in `M` or in `M^eq` -/

section

universe u v w w'

namespace FirstOrder.Language

/-- **Formulas for a group.** The variables `x`, `y`, `z` are tuples with the index set `κ`, and `w`
is a tuple of parameters with the index set `π`. For a group that is definable in `M` one takes the
formula `x = y` for `eq`. -/
structure GroupFormulas (L : Language.{u, v}) (κ π : Type*) where
  /-- The formula `γ(x; w)`: the tuple `x` represents an element of the group. -/
  carrier : L.Formula (κ ⊕ π)
  /-- The formula `ε(x, y; w)`: the tuples `x` and `y` represent the same element. -/
  eq : L.Formula ((κ ⊕ κ) ⊕ π)
  /-- The formula `μ(x, y, z; w)`: the product of the elements that are represented by `x` and `y`
  is represented by `z`. -/
  mul : L.Formula (((κ ⊕ κ) ⊕ κ) ⊕ π)

/-- The formulas `F` with the parameters `c` **define the group** `Γ` in the structure `M`. The map
`proj` sends a tuple `x` for which `γ(x; c)` is true to the element of `Γ` that it represents. (The
values of `proj` at other tuples do not matter.) So `Γ` is a copy of the quotient of the definable
set `γ(M; c)` by the definable equivalence relation `ε(x, y; c)`, and its multiplication is
definable. These are the groups that are definable in `M^eq`. If every element is represented by a
single tuple, then `Γ` is a copy of a group that is definable in `M`. -/
structure GroupFormulas.Defines {L : Language.{u, v}} {M : Type w} [L.Structure M] {κ π : Type*}
    {Γ : Type w'} [Group Γ] (F : L.GroupFormulas κ π) (c : π → M) (proj : (κ → M) → Γ) : Prop where
  /-- Every element of the group is represented by a tuple. -/
  exists_proj_eq : ∀ g : Γ, ∃ x, F.carrier.Realize (Sum.elim x c) ∧ proj x = g
  /-- The formula `ε(x, y; c)` expresses the equality of elements. -/
  realize_eq_iff : ∀ x y, F.carrier.Realize (Sum.elim x c) → F.carrier.Realize (Sum.elim y c) →
    (F.eq.Realize (Sum.elim (Sum.elim x y) c) ↔ proj x = proj y)
  /-- The formula `μ(x, y, z; c)` expresses the multiplication. -/
  realize_mul_iff : ∀ x y z, F.carrier.Realize (Sum.elim x c) →
    F.carrier.Realize (Sum.elim y c) → F.carrier.Realize (Sum.elim z c) →
      (F.mul.Realize (Sum.elim (Sum.elim (Sum.elim x y) z) c) ↔ proj x * proj y = proj z)

end FirstOrder.Language

end

/-! ### The theorems -/

universe u v w w' w''

open FirstOrder.Language

namespace P0047

variable {L : Language.{u, v}} {T : L.Theory}

/-- **The answer to the question: the subgroups need not be normal.** Let `M` be a model of an NTP₂
theory, and let `G` be a definable group: a set of `m`-tuples from `M` that is defined by a formula
`γ(x; c)`, with a group operation whose graph is defined by a formula `μ(x, y, z; c)`. Let
`H 0, H 1, H 2, …` be subgroups of `G` that are defined by formulas `φ(x; a i)`. Then there is an
index `j` such that the intersection of all `H i` has finite index in the intersection of all `H i`
with `i ≠ j`. -/
theorem exists_finite_index (hT : T.IsNTP2) {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {m p q : ℕ} (G : Set (Fin m → M)) [Group G] (c : Fin p → M)
    (γ : L.Formula (Fin m ⊕ Fin p)) (hγ : ∀ x, x ∈ G ↔ γ.Realize (Sum.elim x c))
    (μ : L.Formula (((Fin m ⊕ Fin m) ⊕ Fin m) ⊕ Fin p))
    (hμ : ∀ x y z : G, x * y = z ↔ μ.Realize (Sum.elim (Sum.elim (Sum.elim x.1 y.1) z.1) c))
    (φ : L.Formula (Fin m ⊕ Fin q)) (a : ℕ → Fin q → M) (H : ℕ → Subgroup G)
    (hH : ∀ i, ∀ x : G, x ∈ H i ↔ φ.Realize (Sum.elim x.1 (a i))) :
    ∃ j, (⨅ i, H i).relIndex (⨅ i ≠ j, H i) ≠ 0 := by
  sorry

/-- **All but finitely many indices.** Let `Γ` be a group that is definable in a model `M` of an
NTP₂ theory, or in `M^eq`. Let `H i`, for `i ∈ I`, be subgroups of `Γ` that are defined by formulas
`φ(x; a i)`: an element that is represented by the tuple `x` belongs to `H i` if and only if
`φ(x; a i)` is true. Then there are only finitely many `j` such that the intersection of all `H i`
has infinite index in the intersection of all `H i` with `i ≠ j`. -/
theorem finite_setOf_infinite_index (hT : T.IsNTP2) {M : Type w} [L.Structure M] [Nonempty M]
    [M ⊨ T] {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p)) (c : Fin p → M) {Γ : Type w'}
    [Group Γ] (proj : (Fin m → M) → Γ) (hF : F.Defines c proj) (φ : L.Formula (Fin m ⊕ Fin q))
    {I : Type w''} (a : I → Fin q → M) (H : I → Subgroup Γ)
    (hH : ∀ i x, F.carrier.Realize (Sum.elim x c) →
      (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) :
    {j | (⨅ i, H i).relIndex (⨅ i ≠ j, H i) = 0}.Finite := by
  sorry

/-- **A uniform bound.** Let `T` be an NTP₂ theory, let `F` be formulas for a group, and let
`φ(x; y)` be a formula. Then there is a number `n ≥ 2` with the following property. Let `Γ` be a
group that is defined by the formulas `F` with some parameters `c` in a model `M` of `T`, and let
`H i`, for `i ∈ I`, be subgroups of `Γ` that are defined by formulas `φ(x; a i)`. Then there are
fewer than `n` indices `j` such that the index of the intersection of all `H i` in the intersection
of all `H i` with `i ≠ j` is infinite or at least `n`. -/
theorem exists_uniform_bound (hT : T.IsNTP2) {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p))
    (φ : L.Formula (Fin m ⊕ Fin q)) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : Fin p → M)
      (Γ : Type w') [Group Γ] (proj : (Fin m → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → Fin q → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        {j | (⨅ i, H i).relIndex (⨅ i ≠ j, H i) = 0 ∨
          n ≤ (⨅ i, H i).relIndex (⨅ i ≠ j, H i)}.encard < n := by
  sorry

/-- **Finite families.** Let `T` be an NTP₂ theory, let `F` be formulas for a group, and let
`φ(x; y)` be a formula. Then there is a number `n` with the following property. Let `Γ` be a group
that is defined by the formulas `F` with some parameters `c` in a model `M` of `T`, and let `H i`,
for `i ∈ I`, be subgroups of `Γ` that are defined by formulas `φ(x; a i)`. Then every finite set `s`
of indices has a subset `t` with fewer than `n` elements such that the intersection `K` of all `H j`
with `j ∈ t` satisfies `[K : K ∩ H i] < n` for all `i ∈ s`. Moreover, the intersection of all `H i`
with `i ∈ s` has finite index in `K`, and this index is at most `n ^ |s|`. -/
theorem exists_small_subfamily (hT : T.IsNTP2) {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p))
    (φ : L.Formula (Fin m ⊕ Fin q)) :
    ∃ n : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (c : Fin p → M)
      (Γ : Type w') [Group Γ] (proj : (Fin m → M) → Γ), F.Defines c proj →
      ∀ (I : Type w'') (a : I → Fin q → M) (H : I → Subgroup Γ),
        (∀ i x, F.carrier.Realize (Sum.elim x c) →
          (proj x ∈ H i ↔ φ.Realize (Sum.elim x (a i)))) →
        ∀ s : Finset I, ∃ t ⊆ s, t.card < n ∧
          (∀ i ∈ s, (H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧ (H i).relIndex (⨅ j ∈ t, H j) < n) ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≠ 0 ∧
          (⨅ i ∈ s, H i).relIndex (⨅ j ∈ t, H j) ≤ n ^ s.card := by
  sorry

/-- **The answer to the question of Clausen is yes: the subgroups need not be normal.** Let `Γ` be a
group that is definable in a model `M` of an NTP₂ theory, or in `M^eq`. Let `φ(x; y)` be a formula
such that for every tuple `a` the formula `φ(x; a)` defines a subgroup `H a` of `Γ`: it is true for
a tuple `x` if and only if `x` represents an element of `Γ` that belongs to `H a`. Suppose that the
intersection of any two of these subgroups is again one of them. Then `φ` does not have the
independence property in the theory of `M`. -/
theorem not_hasIndependenceProperty_of_inter_closed (hT : T.IsNTP2) {M : Type w} [L.Structure M]
    [Nonempty M] [M ⊨ T] {m p q : ℕ} (F : L.GroupFormulas (Fin m) (Fin p)) (c : Fin p → M)
    {Γ : Type w'} [Group Γ] (proj : (Fin m → M) → Γ) (hF : F.Defines c proj)
    (φ : L.Formula (Fin m ⊕ Fin q)) (H : (Fin q → M) → Subgroup Γ)
    (hH : ∀ a x, φ.Realize (Sum.elim x a) ↔ F.carrier.Realize (Sum.elim x c) ∧ proj x ∈ H a)
    (hinter : ∀ a b, ∃ d, H d = H a ⊓ H b) :
    ¬ (L.completeTheory M).HasIndependenceProperty φ := by
  sorry

end P0047
