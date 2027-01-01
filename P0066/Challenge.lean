module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.ModelTheory.Definability
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.Basic

/-!
# Torsion-free abelian groups definable in o-minimal structures need not split

A structure `M` with a linear order is o-minimal if every definable subset of `M` is a finite union
of points and intervals. A group is definable in `M` if it is a definable set of tuples from `M` and
its operation is definable, too. Definable sets in o-minimal structures have a dimension, and so
have definable groups. A. Conversano, *Nilpotent groups, o-minimal Euler characteristic, and linear
algebraic groups*, J. Algebra 587 (2021), 295–309, arXiv:1904.09738v2, states as Conjecture 4.1:
"Every abelian 2-dimensional torsion-free group definable in an o-minimal structure M is the product
of two definable 1-dimensional subgroups." In that paper it is assumed that `M` expands a real
closed field. So the question is:

*Is every abelian torsion-free group of dimension two that is definable in an o-minimal expansion of
a real closed field the product of two definable subgroups of dimension one?*

The question goes back to Y. Peterzil and C. Steinhorn (1999), as Y. Peterzil and S. Starchenko say
in *On torsion-free groups in o-minimal structures*, Illinois J. Math. 49 (2005), 1299–1321. If the
answer were yes, then every abelian torsion-free definable group would be a direct sum of definable
subgroups of dimension one (Claim 2.10 there). The answer is yes for the groups that are definable
in the field of real numbers itself (Corollary 4.11 there), and for many other structures.

In general the answer is no, even for expansions of the field of real numbers. Peterzil and
Starchenko conjectured that the answer is yes if the structure is polynomially bounded, that is, if
every definable function of one variable is bounded by a power `x ^ m` for large `x` (Conjecture 1
there). This is not true either.

* `P0066.not_forall_torsionFree_split`: the answer to the question.
* `P0066.exists_polynomiallyBounded_group`: there is a function `F` of two variables such that the
  expansion of the field of real numbers by `F` is o-minimal and polynomially bounded, and the set
  of all pairs `(x, s)` of real numbers with `x > 0` is an abelian torsion-free group with the
  operation `(x, s) * (y, t) = (x * y, s + t + F (x, y))`. This group is definable and has dimension
  two, and its only definable subgroup of dimension one is `{1} × ℝ`.
* `P0066.exists_cocycle_not_coboundary`: in some o-minimal expansion of the field of real numbers
  there is a definable 2-cocycle for the additive group of real numbers that is not the coboundary
  of a definable function. A. Conversano, *Ring theory in o-minimal structures*, arXiv:2503.02215v1,
  writes in Example 3.6: "we do not know whether there is a definable 2-cocycle that is not
  definably coboundary".

## Conventions

* `Fin n` is the set `{0, …, n - 1}`, and `Fin n → M` is the set `M ^ n` of all tuples
  `v = (v 0, …, v (n - 1))` of elements of `M`. For `z` in `M ^ (n + 1)`, `Fin.init z` consists of
  the first `n` entries of `z`, and `z (Fin.last n)` is the last entry.
* `[L.Structure M]` says that `M` is a structure for the first-order language `L`. `A.Definable L S`
  says that the set `S` of tuples is definable in the structure `M` by a formula of `L` with
  parameters from the set `A`. So `(∅ : Set M).Definable L S` means definable without parameters,
  and `(univ : Set M).Definable L S` means definable with arbitrary parameters. `A.Definable₁ L S`
  is the same for a set `S` of elements of `M`. As in the paper of Conversano, groups are definable
  with parameters.
* `IsRealClosed M` says that the field `M` is real closed. `[LinearOrder M] [IsStrictOrderedRing M]`
  says that `M` is an ordered field, and `[TopologicalSpace M] [OrderTopology M]` says that the
  topology on `M` is that of the order. The topology on `M ^ n` is the product topology.
* `[CommGroup G]` is a structure of an abelian group, written as a multiplication, on the elements
  of the set `G`, and `Subgroup G` consists of the subgroups of this group.
* `IsGreatest E d` says that `d` is the greatest element of the set `E`. `Finset X` consists of the
  finite subsets of `X`, and `f '' S` is the image of the set `S` under the function `f`. For a
  subset `G` of `M ^ n` and a set `H` of elements of `G`, `Subtype.val '' H` is `H` as a subset of
  `M ^ n`. For a function `F` of two variables, `Function.uncurry F` is the same function on the
  pairs.
* `![a, b]` is the pair `(a, b)`. An element `g` of the group `G ⊆ ℝ ^ 2` has the coordinates
  `g.1 0` and `g.1 1`. `letI := M; P` is the statement `P` for the structure `M`.
* `Type` and `Language.{0, 0}` have bounds of Lean for the size of the structures and of the
  languages. They make the theorems only stronger.
-/

@[expose] public section

/-! ### Definitions -/

section

open Set FirstOrder FirstOrder.Language

namespace P0066.Source

section Definitions

/-- The set `M ∪ {-∞, ∞}`, in which `-∞` is the least element `⊥` and `∞` is the greatest element
`⊤`. For `x` in `M`, `(x : Extended M)` is the element `x` of this set. -/
abbrev Extended (M : Type*) : Type _ := WithBot (WithTop M)

/-- The interval `(a, b) = {x ∈ M | a < x < b}`, where `a` and `b` belong to `M ∪ {-∞, ∞}`. -/
def interval {M : Type*} [LT M] (a b : Extended M) : Set M :=
  {x | a < (x : Extended M) ∧ (x : Extended M) < b}

variable (L : Language) (M : Type*) [L.Structure M] [LinearOrder M]

/-- The structure `M` is **o-minimal**: every subset of `M` that is definable with parameters is the
union of a finite set `P` of points and of finitely many intervals. The intervals are given by the
finite set `I` of the pairs of their end points (D. Macpherson, *Notes on o-minimality and
variations*, MSRI Publ. 39 (2000), 97–130, Definition 2.0.1). -/
def IsOMinimal : Prop :=
  ∀ S : Set M, (univ : Set M).Definable₁ L S →
    ∃ (P : Finset M) (I : Finset (Extended M × Extended M)),
      S = (P : Set M) ∪ ⋃ J ∈ I, interval J.1 J.2

/-- The structure `M` **expands the ordered field** `M`: the order, the addition and the
multiplication are definable without parameters. If one adds symbols for them to the language, then
the definable sets remain the same. -/
structure ExpandsField [Field M] : Prop where
  lt : (∅ : Set M).Definable L {v : Fin 2 → M | v 0 < v 1}
  add : (∅ : Set M).Definable L {v : Fin 3 → M | v 0 + v 1 = v 2}
  mul : (∅ : Set M).Definable L {v : Fin 3 → M | v 0 * v 1 = v 2}

variable {M} [TopologicalSpace M] {n : ℕ}

/-- The set `C(X)` of all definable continuous functions `f : X → M`, where `X ⊆ M ^ n`. In Lean the
functions are defined on `M ^ n`, but only their values on `X` matter: the graph of `f` on `X` is
definable, and `f` is continuous on `X`. -/
def IsContDefinable (X : Set (Fin n → M)) (f : (Fin n → M) → M) : Prop :=
  (univ : Set M).Definable L
    {z : Fin (n + 1) → M | Fin.init z ∈ X ∧ z (Fin.last n) = f (Fin.init z)} ∧ ContinuousOn f X

/-- The set `C(X) ∪ {-∞, ∞}`: the definable continuous functions on `X`, and the two constant
functions on `X` with the values `-∞` and `∞`. -/
def IsBound (X : Set (Fin n → M)) (f : (Fin n → M) → Extended M) : Prop :=
  (∃ g, IsContDefinable L X g ∧ ∀ x ∈ X, f x = (g x : Extended M)) ∨
    (∀ x ∈ X, f x = ⊥) ∨ ∀ x ∈ X, f x = ⊤

/-- **Cells.** The condition `IsCell L d C` says that the set `C ⊆ M ^ n` is a cell of dimension
`d`. In the notation of Macpherson, Definition 2.1.1, it is an `(i₁, …, iₙ)`-cell with
`i₁ + ⋯ + iₙ = d`. Macpherson begins with the points and the intervals in `M`. The induction here
begins with `M ^ 0`, and this gives the same cells in `M`. -/
inductive IsCell : {n : ℕ} → ℕ → Set (Fin n → M) → Prop
  /-- The set `M ^ 0`, whose only element is the empty tuple, is a cell of dimension `0`. -/
  | point : IsCell 0 (univ : Set (Fin 0 → M))
  /-- Let `X` be a cell of dimension `d`, and let `f` be a definable continuous function on `X`.
  Then the graph of `f` is a cell of dimension `d`. -/
  | graph {n d : ℕ} {X : Set (Fin n → M)} {f : (Fin n → M) → M} :
      IsCell d X → IsContDefinable L X f →
        IsCell d {z : Fin (n + 1) → M | Fin.init z ∈ X ∧ z (Fin.last n) = f (Fin.init z)}
  /-- Let `X` be a cell of dimension `d`, and let `f < g` be functions in `C(X) ∪ {-∞, ∞}`. Then
  the set of all `(x, t)` with `x ∈ X` and `f x < t < g x` is a cell of dimension `d + 1`. -/
  | band {n d : ℕ} {X : Set (Fin n → M)} {f g : (Fin n → M) → Extended M} :
      IsCell d X → IsBound L X f → IsBound L X g → (∀ x ∈ X, f x < g x) →
        IsCell (d + 1) {z : Fin (n + 1) → M |
          Fin.init z ∈ X ∧ z (Fin.last n) ∈ interval (f (Fin.init z)) (g (Fin.init z))}

/-- **Dimension.** The dimension of a nonempty definable set `S ⊆ M ^ n` is the largest dimension
`d` of a cell that is contained in `S`. (A. Conversano and A. Onshuus, *Lie groups and
o-minimality*, preprint of a book, 24 July 2026, Section 1.1.1, take the cells of a decomposition of
`S` into finitely many cells. This gives the same number, because the dimension of a definable
subset of `S` is not larger than that of `S`.) -/
def HasDim (S : Set (Fin n → M)) (d : ℕ) : Prop :=
  IsGreatest {e | ∃ C, IsCell L e C ∧ C ⊆ S} d

omit [LinearOrder M] [TopologicalSpace M] in
/-- **Definable groups.** The set `G ⊆ M ^ n` is a group, and `G` and the graph of the group
operation `G × G → G` are definable with parameters. The graph is a set of triples `(x, y, x * y)`
of `n`-tuples. In Lean such a triple is the tuple `Sum.elim (Sum.elim x y) (x * y)`. -/
def IsDefinableGroup (G : Set (Fin n → M)) [Group G] : Prop :=
  (univ : Set M).Definable L G ∧
    (univ : Set M).Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → M |
      ∃ x y : G, z = Sum.elim (Sum.elim x y) ((x * y : G) : Fin n → M)}

/-- The subgroup `H` of the group `G ⊆ M ^ n` is definable with parameters and has dimension `d`. -/
def IsDefinableSubgroup {G : Set (Fin n → M)} [Group G] (H : Subgroup G) (d : ℕ) : Prop :=
  (univ : Set M).Definable L (Subtype.val '' (H : Set G)) ∧
    HasDim L (Subtype.val '' (H : Set G)) d

end Definitions

end P0066.Source

end

/-! ### Expansions of the field of real numbers by one function -/

section

open Set

universe u v

namespace FirstOrder.Language

/-- The function symbols `+`, `·` and a new one for a function of `m` variables. -/
inductive RealFieldFun (m : ℕ) : ℕ → Type
  /-- The addition. -/
  | add : RealFieldFun m 2
  /-- The multiplication. -/
  | mul : RealFieldFun m 2
  /-- The additional function of `m` variables. -/
  | new : RealFieldFun m m

/-- The only relation symbol is `≤`. -/
inductive RealFieldRel : ℕ → Type
  /-- The order. -/
  | le : RealFieldRel 2

/-- The language with the symbols `≤`, `+`, `·` and a new symbol for a function of `m`
variables. -/
def realFieldLang (m : ℕ) : Language.{0, 0} := ⟨RealFieldFun m, RealFieldRel⟩

/-- **The structure `(ℝ, ≤, +, ·, F)`** for a function `F` of `m` real variables. -/
@[reducible] def realFieldWith {m : ℕ} (F : (Fin m → ℝ) → ℝ) : (realFieldLang m).Structure ℝ where
  funMap f := match f with
    | .add => fun v => v 0 + v 1
    | .mul => fun v => v 0 * v 1
    | .new => F
  RelMap r := match r with
    | .le => fun v => v 0 ≤ v 1

/-- A structure on the real numbers is **polynomially bounded** if for every function `g : ℝ → ℝ`
that is definable with parameters there is a natural number `m` such that `|g x| ≤ x ^ m` for all
sufficiently large `x`. -/
def IsPolynomiallyBounded (L : Language.{u, v}) [L.Structure ℝ] : Prop :=
  ∀ g : ℝ → ℝ, (univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 1 = g (v 0)} →
    ∃ m : ℕ, ∀ᶠ x in Filter.atTop, |g x| ≤ x ^ m

end FirstOrder.Language

end

/-! ### The theorems -/

open FirstOrder P0066.Source

/-- **The answer to the question.** It is not true that the following holds for every real closed
field `M`, for every o-minimal structure on `M` that expands the field `M`, and for every abelian
group `G ⊆ M ^ n` that is definable in this structure, has dimension two and is torsion-free: there
are definable subgroups `H` and `A` of `G` of dimension one such that every element of `G` is a
product `h * a` with `h ∈ H` and `a ∈ A`. So `G` need not be the product of two definable subgroups
of dimension one, and in particular not their direct product. -/
theorem P0066.not_forall_torsionFree_split :
    ¬ ∀ (M : Type) [Field M] [LinearOrder M] [IsStrictOrderedRing M] [IsRealClosed M]
        [TopologicalSpace M] [OrderTopology M] (L : Language.{0, 0}) [L.Structure M],
        ExpandsField L M → IsOMinimal L M →
        ∀ (n : ℕ) (G : Set (Fin n → M)) [CommGroup G], IsDefinableGroup L G → HasDim L G 2 →
          (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) →
          ∃ H A : Subgroup G, IsDefinableSubgroup L H 1 ∧ IsDefinableSubgroup L A 1 ∧
            ∀ g : G, ∃ h ∈ H, ∃ a ∈ A, h * a = g := by
  sorry

/-- **The counterexample.** Let `G` be the set of all pairs `(x, s)` of real numbers with `x > 0`.
There is a function `F : ℝ × ℝ → ℝ` with the following properties.

* The structure `(ℝ, ≤, +, ·, F)` is o-minimal and polynomially bounded.
* With the operation `(x, s) * (y, t) = (x * y, s + t + F (x, y))` the set `G` is an abelian group.
  This group is definable in the structure, has dimension two and is torsion-free.
* The line `{1} × ℝ` is the only definable subgroup of `G` of dimension one: a subgroup `H` of `G`
  is definable and has dimension one if and only if its elements are the pairs `(1, s)`. -/
theorem P0066.exists_polynomiallyBounded_group :
    let G : Set (Fin 2 → ℝ) := {v | 0 < v 0}
    ∃ F : ℝ → ℝ → ℝ, letI := Language.realFieldWith fun v : Fin 2 → ℝ => F (v 0) (v 1);
      IsOMinimal (Language.realFieldLang 2) ℝ ∧
      (Language.realFieldLang 2).IsPolynomiallyBounded ∧
      ∃ _ : CommGroup G,
        (∀ g h : G, (g * h).1 = ![g.1 0 * h.1 0, g.1 1 + h.1 1 + F (g.1 0) (h.1 0)]) ∧
        IsDefinableGroup (Language.realFieldLang 2) G ∧ HasDim (Language.realFieldLang 2) G 2 ∧
        (∀ g : G, ∀ k : ℕ, k ≠ 0 → g ^ k = 1 → g = 1) ∧
        ∀ H : Subgroup G,
          IsDefinableSubgroup (Language.realFieldLang 2) H 1 ↔ ∀ g, g ∈ H ↔ g.1 0 = 1 := by
  sorry

/-- **A definable cocycle that is not the coboundary of a definable function.** There are an
o-minimal expansion of the field of real numbers and a continuous function `F` of two variables,
definable in it without parameters, with the following properties. `F` is a symmetric 2-cocycle:
`F x y = F y x` and `F x y + F (x + y) z = F x (y + z) + F y z` for all `x`, `y` and `z`. But there
is no definable function `b` such that `F x y = b (x + y) - b x - b y` for all `x` and `y`. -/
theorem P0066.exists_cocycle_not_coboundary :
    ∃ (L : Language.{0, 0}) (_ : L.Structure ℝ) (F : ℝ → ℝ → ℝ),
      ExpandsField L ℝ ∧ IsOMinimal L ℝ ∧ Continuous (Function.uncurry F) ∧
      (∅ : Set ℝ).Definable L {v : Fin 3 → ℝ | F (v 0) (v 1) = v 2} ∧
      (∀ x y, F x y = F y x) ∧ (∀ x y z, F x y + F (x + y) z = F x (y + z) + F y z) ∧
      ¬ ∃ b : ℝ → ℝ, (Set.univ : Set ℝ).Definable L {v : Fin 2 → ℝ | v 1 = b (v 0)} ∧
        ∀ x y, F x y = b (x + y) - b x - b y := by
  sorry
