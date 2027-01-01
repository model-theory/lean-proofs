module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.BooleanSubalgebra

/-!
# Dense cyclic orders are not weakly VC-minimal

Let `T` be a complete first-order theory. Formulas have no parameters here, but their instances may
use any. A formula `φ(x; y)` in a single variable `x` has *independence dimension at most one* if,
for any two of its instances `A` and `B` in a model `M` of `T`, one of the four sets `A ∩ B`,
`A \ B`, `B \ A` and `M \ (A ∪ B)` is empty. The theory `T` is *weakly VC-minimal* if every
definable set in one variable is a Boolean combination of instances of such formulas.

**The questions.** V. Guingona and M. C. Laskowski, *On VC-minimal theories and variants*, Arch.
Math. Logic 52 (2013), arXiv:1110.4274v1, introduce this notion, and in Section 4 they ask:

* *If T is dp-minimal or of low VC-density, then is T a weakly VC-minimal theory?*
* *If T is convexly orderable, then is T the reduct of a VC-minimal theory? Is it weakly
  VC-minimal?* (Here only the second one of these two questions is answered.)

The question on dp-minimal theories is also in V. Guingona, *On definability of types in dependent
theories*, thesis, University of Maryland, 2011, Section 4.3.2.

**What was known.** The notion is a weak form of VC-minimality, which was introduced by H. Adler.
Every VC-minimal theory is weakly VC-minimal, and every weakly VC-minimal theory is dependent (NIP).
Theories with low VC-density and convexly orderable theories are dp-minimal, and dp-minimal theories
are dependent. Guingona and Laskowski have an example of a dependent theory that is not weakly
VC-minimal (Example 3.8), but it is not dp-minimal. Adler observed that the theory of dense cyclic
orders is not VC-minimal, although it becomes o-minimal when a point is named.

**Why it matters.** Guingona and Laskowski proved that every weakly VC-minimal theory is stable or
interprets an infinite linear order (Theorem 3.5). So such theories satisfy Kueker's conjecture: if
the language is countable and every uncountable model is `ℵ₀`-saturated, then the theory is
categorical in some infinite cardinal (Corollary 3.6). If all dp-minimal theories were weakly
VC-minimal, then the same would hold for them.

**The answer is no**, for dp-minimal theories, for theories of low VC-density and for convexly
orderable theories. The theory of dense cyclic orders is a counterexample for all three.

* `P0076.exists_theory_of_denseCyclicOrders`: there is a theory whose models are the dense cyclic
  orders. It is complete, has low VC-density, is dp-minimal and convexly orderable, but it is not
  weakly VC-minimal.
* `P0076.not_forall_isDpMinimal_isWeaklyVCMinimal`: so not every complete dp-minimal theory is
  weakly VC-minimal.
* `P0076.not_forall_hasLowVCDensity_isWeaklyVCMinimal`: not every complete theory with low
  VC-density is weakly VC-minimal.
* `P0076.not_forall_isConvexlyOrderable_isWeaklyVCMinimal`: not every complete convexly orderable
  theory is weakly VC-minimal.

## Conventions

* `L` is a first-order language, `[L.Structure M]` says that `M` is a structure for `L`, `M ⊨ T`
  says that `M` is a model of `T`, and `T.IsComplete` says that `T` has a model and that every
  sentence or its negation follows from `T`. Mathlib allows empty structures, so `[Nonempty M]` is a
  condition in the definitions.
* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `Fin m ⊕ Fin n`, where `m` is the length of `x` and `n`
  is that of `y`, and `Fin m` is the set `{0, …, m - 1}`. For tuples `a : Fin m → M` and
  `b : Fin n → M` of elements of a structure `M`, the condition `φ.Realize (Sum.elim a b)` says that
  `φ(a; b)` is true in `M`. If `x` is a single variable, then `m = 1`, and `![a]` is the tuple with
  the single entry `a`.
* Guingona and Laskowski define weak VC-minimality and VC-density in a monster model of a complete
  theory. Here all models of `T` are considered that are not too large: `Type (max u v)` is a bound
  of Lean for their size, and it depends on the size of the language `L`, which is given by `u` and
  `v` in `Language.{u, v}`. For complete theories this gives the same properties, by compactness and
  the theorem of Löwenheim and Skolem. `Formalized/Common/VCMinimalMonster.lean` has a proof of
  this, also for dp-minimality. The numbers in `Language.{0, 0}` are bounds of the same kind for the
  size of a language. For the last three theorems they are no restriction, because the language of
  the counterexample has a single symbol.
* `(Set.univ : Set M).Definable₁ L D` says that the subset `D` of `M` is definable by a formula of
  `L` with arbitrary parameters from `M`. `BooleanSubalgebra.closure S` is the set of all Boolean
  combinations of finitely many members of `S`, where `S` is a set of subsets of `M`.
* `Aᶜ` is the complement of the set `A`, and `A.Nonempty` says that `A` is not empty.
  `B : Finset (Fin n → M)` is a finite set of `n`-tuples, and `B.card` is the number of its
  elements. `Set.range f` is the image of the function `f`, and `S.ncard` is the number of elements
  of the set `S`. In Lean it is `0` if `S` is infinite. This plays no role here, because there are
  only finitely many types in one formula over a finite set.
* `C.OrdConnected` says that the subset `C` of a linear order is convex: if it contains two points,
  then it contains all points between them.
-/

@[expose] public section

universe u v w

/-! ### Independent sets, and types in one formula -/

namespace Set

variable {X : Type w}

/-- Two subsets `A` and `B` of a set are **independent** if none of the four sets `A ∩ B`, `A \ B`,
`B \ A` and `(A ∪ B)ᶜ` is empty. (V. Guingona and M. C. Laskowski, Section 1, define this for any
number of subsets; compare H. Adler, *Theories controlled by formulas of Vapnik–Chervonenkis
codimension 1*, 2008, Remark 1.) -/
def Crosses (A B : Set X) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

end Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

namespace Formula

variable {α β : Type*} {M : Type w} [L.Structure M]

/-- The **instance** `φ(M; b)` of the formula `φ(x; y)`, where `x` is a single variable: the set of
all elements `a` of the structure `M` for which `φ(a; b)` is true. -/
def unarySet (φ : L.Formula (Fin 1 ⊕ β)) (b : β → M) : Set M := {a | φ.Realize (Sum.elim ![a] b)}

/-- The **type of the tuple `a` over the set `B` in the formula `φ(x; y)`**. It is given by the set
of all tuples `b` in `B` for which `φ(a; b)` is true. -/
def typeOver (φ : L.Formula (α ⊕ β)) (B : Set (β → M)) (a : α → M) : Set (β → M) :=
  {b ∈ B | φ.Realize (Sum.elim a b)}

end Formula

/-! ### Properties of a theory -/

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)`, where `x` is a single variable, has **independence dimension at most
one** in the theory `T`: no two of its instances in a model of `T` are independent. (V. Guingona and
M. C. Laskowski, Section 1.) -/
def IndependenceDimensionLEOne {n : ℕ} (φ : L.Formula (Fin 1 ⊕ Fin n)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (b c : Fin n → M),
    ¬ (φ.unarySet b).Crosses (φ.unarySet c)

/-- The theory `T` is **weakly VC-minimal**: in every model of `T`, every definable set in one
variable is a Boolean combination of instances of formulas with independence dimension at most one.
(V. Guingona and M. C. Laskowski, Definition 3.1.) -/
def IsWeaklyVCMinimal : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (D : Set M),
    (Set.univ : Set M).Definable₁ L D →
      D ∈ BooleanSubalgebra.closure {A | ∃ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)),
        T.IndependenceDimensionLEOne φ ∧ ∃ b : Fin n → M, A = φ.unarySet b}

/-- The formula `φ(x; y)` has **VC-density at most `d`** in the theory `T`: there is a number `K`
such that in every model of `T` there are at most `K * |B| ^ d` types over `B` in the formula `φ`,
for every finite nonempty set `B` of tuples. (V. Guingona and M. C. Laskowski, Definition 2.7. All
types over a finite set in one formula are realized in the model.)

The empty set `B` is left out, because there is one type over it, but `0 ^ d = 0` for `d ≥ 1`. Other
authors only ask that the infimum of the exponents with this property is at most `d`. This is a
weaker condition. -/
def HasVCDensityLE {α β : Type} (φ : L.Formula (α ⊕ β)) (d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (B : Finset (β → M)),
    B.Nonempty → (Set.range (φ.typeOver (M := M) B)).ncard ≤ K * B.card ^ d

/-- The theory `T` has **low VC-density**: every formula `φ(x; y)` has VC-density at most the length
`m` of the tuple `x`. (V. Guingona and M. C. Laskowski, Section 3.) -/
def HasLowVCDensity : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.HasVCDensityLE φ m

/-- The theory `T` is **dp-minimal**: there are no formulas `φ(x; y)` and `ψ(x; z)`, where `x` is a
single variable, and no tuples `b₀, b₁, b₂, …` and `c₀, c₁, c₂, …` in a model of `T` with the
following property. For all `i` and `j` there is an element that satisfies `φ(x; bₖ)` exactly for
`k = i`, and `ψ(x; cₗ)` exactly for `l = j`. (A. Dolich, J. Goodrick and D. Lippel, *Dp-minimality:
basic facts and examples*, Notre Dame J. Form. Log. 52 (2011), arXiv:0910.3189v2, Definitions 2.1
and 2.2. There the element may lie in an elementary extension of the model. By compactness, this
gives the same theories.) -/
def IsDpMinimal : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T] (m n : ℕ)
    (φ : L.Formula (Fin 1 ⊕ Fin m)) (ψ : L.Formula (Fin 1 ⊕ Fin n))
    (b : ℕ → Fin m → M) (c : ℕ → Fin n → M),
    ¬ ∀ i j, ∃ a : M, (∀ k, a ∈ φ.unarySet (b k) ↔ k = i) ∧ ∀ l, a ∈ ψ.unarySet (c l) ↔ l = j

end Theory

/-- The structure `M` is **convexly orderable**: it has a linear order, which need not be definable,
with the following property. For every formula `φ(x; y)`, where `x` is a single variable, there is a
number `K` such that every instance `φ(M; b)` is the union of at most `K` convex sets. (V. Guingona
and M. C. Laskowski, Definition 2.1.) -/
def IsConvexlyOrderable (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ _ : LinearOrder M, ∀ (n : ℕ) (φ : L.Formula (Fin 1 ⊕ Fin n)), ∃ K : ℕ, ∀ b : Fin n → M,
    ∃ 𝒞 : Finset (Set M), 𝒞.card ≤ K ∧ (∀ C ∈ 𝒞, C.OrdConnected) ∧ φ.unarySet b = ⋃ C ∈ 𝒞, C

/-- The theory `T` is **convexly orderable** if all its models are. (V. Guingona and M. C.
Laskowski, Definition 2.1. By their Proposition 2.3, one model is enough if `T` is complete.) -/
def Theory.IsConvexlyOrderable (T : L.Theory) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T], L.IsConvexlyOrderable M

end FirstOrder.Language

/-! ### Dense cyclic orders -/

open FirstOrder FirstOrder.Language

namespace P0076

/-- The relation `C` is a **dense cyclic order** on the set `X`. The relation `C x y z` is read as
follows: on the way around the circle that starts at `x`, one meets `y` before `z`. For `x ≠ y`, the
*arc* from `x` to `y` is the set of all `z` with `C x z y`. (A. Chernikov and A. Mennen,
*Semi-equational theories*, J. Symb. Log. 90 (2025), arXiv:2204.13790v2, Section 3.3. There `X` has
to be infinite. This follows from the conditions here.) -/
structure IsDenseCyclicOrder {X : Type*} (C : X → X → X → Prop) : Prop where
  /-- The relation does not change when the three points are rotated. -/
  rotate {x y z : X} : C x y z → C y z x
  /-- The relation does not hold in both directions. -/
  asymm {x y z : X} : C x y z → ¬ C z y x
  /-- For fixed `x`, the relation `C x y z` between `y` and `z` is transitive. -/
  trans {x y z w : X} : C x y z → C x z w → C x y w
  /-- Three distinct points are related in one of the two directions. -/
  total {x y z : X} : x ≠ y → y ≠ z → x ≠ z → C x y z ∨ C z y x
  /-- There are at least two points. -/
  exists_ne : ∃ x y : X, x ≠ y
  /-- No arc is empty. -/
  dense {x y : X} : x ≠ y → ∃ z, C x z y

/-- The relation symbols of the language of cyclic orders: one ternary symbol `C`. -/
inductive CyclicRel : ℕ → Type
  | C : CyclicRel 3

/-- The language of cyclic orders. It has the ternary relation symbol `C` and no other symbols: the
first entry gives the function symbols and the constants, of which there are none, and the second
entry gives the relation symbols. -/
def cyclicLang : Language.{0, 0} := ⟨fun _ => Empty, CyclicRel⟩

/-- The relation symbol `C` of the language of cyclic orders. -/
def symbC : cyclicLang.Relations 3 := CyclicRel.C

/-- The relation on a structure `M` for the language of cyclic orders that belongs to the symbol
`C`. In Mathlib, `Structure.RelMap R v` says that the relation of the symbol `R` holds for the tuple
`v`, and `![x, y, z]` is the tuple with these three entries. -/
def C {M : Type*} [cyclicLang.Structure M] (x y z : M) : Prop :=
  Structure.RelMap symbC ![x, y, z]

/-! ### The theorems -/

/-- **Theorem.** There is a theory in the language with one ternary relation symbol whose models are
the dense cyclic orders. This theory is complete, has low VC-density, is dp-minimal and is convexly
orderable. But it is not weakly VC-minimal. -/
theorem exists_theory_of_denseCyclicOrders :
    ∃ T : cyclicLang.Theory,
      (∀ (M : Type) [cyclicLang.Structure M],
        M ⊨ T ↔ IsDenseCyclicOrder (C : M → M → M → Prop)) ∧
      T.IsComplete ∧ T.HasLowVCDensity ∧ T.IsDpMinimal ∧ T.IsConvexlyOrderable ∧
      ¬ T.IsWeaklyVCMinimal := by
  sorry

/-- **The answer to the question on dp-minimal theories is no.** It is not true that every complete
dp-minimal theory is weakly VC-minimal. -/
theorem not_forall_isDpMinimal_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.IsDpMinimal → T.IsWeaklyVCMinimal := by
  sorry

/-- **The answer to the question on theories with low VC-density is no.** It is not true that every
complete theory with low VC-density is weakly VC-minimal. -/
theorem not_forall_hasLowVCDensity_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.HasLowVCDensity → T.IsWeaklyVCMinimal := by
  sorry

/-- **The answer to the question on convexly orderable theories is no.** It is not true that every
complete convexly orderable theory is weakly VC-minimal. -/
theorem not_forall_isConvexlyOrderable_isWeaklyVCMinimal :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory),
      T.IsComplete → T.IsConvexlyOrderable → T.IsWeaklyVCMinimal := by
  sorry

end P0076
