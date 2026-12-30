module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Noncommutative groups with a homogeneous pregeometry

In a vector space there are a notion of closure, the linear span, and bases and a dimension that
belong to it. There is also much symmetry: if two vectors `x` and `y` are outside of the span of a
finite set `A`, then some automorphism of the space fixes every element of `A` and maps `x` to `y`.
A notion of closure with bases and a dimension is called a *pregeometry*. An infinite group is
*non-classical* if it is not abelian and has a pregeometry with this symmetry whose dimension is the
cardinality of the group. T. Hyttinen, O. Lessmann and S. Shelah asked (*Interpreting groups and
fields in some nonelementary classes*, J. Math. Log. 5 (2005), 1–47, Question 1.12):

*Are there non-classical groups? And if there are, can they arise in the model-theoretic contexts we
consider in this paper?*

**Yes, there are non-classical groups, and they exist in every infinite cardinality.** The second
question is about stable homogeneous models and excellent classes. It is open, and this file says
nothing about it. The theorems are those of the paper [P] = *Noncommutative groups with a
homogeneous pregeometry*, hexagon:2612.12377v1.

* `P0038.exists_group_with_homogeneous_pregeometry`: the main theorem of [P], Theorem 1.2.
* `P0038.exists_nonclassical`: the answer to the first question.

To understand these two theorems, read the file up to them. The other three are about first-order
model theory.

* `P0038.extensions_of_nonclassical`: Theorem 1.3 of [P]. Every countable non-classical group has an
  elementary extension that is a quasi-minimal group, and all its sufficiently saturated elementary
  extensions are regular groups.
* `P0038.exists_quasiMinimal_not_comm`: quasi-minimal groups need not be abelian. H. Maesono
  wondered whether they are (*On quasi-minimal ω-stable groups*, RIMS Kôkyûroku 1555 (2007), p. 70),
  and T. Gogacz and K. Krupiński conjectured it (*On regular groups and fields*, J. Symb. Log. 79
  (2014), 826–844, Conjecture 1).
* `P0038.exists_regular_not_comm`: regular groups need not be abelian. This answers a question of
  A. Pillay and P. Tanović (*Generic stability, regularity, and quasiminimality*, in: Models,
  logics, and higher-dimensional categories, CRM Proc. Lecture Notes 53 (2011), Section 3).

## How to read the signs of Lean

* `G : Type u` with `[Group G]` is a group, and `∃ (G : Type u) (_ : Group G), …` says that there is
  a group `G` with the property `…`. The letter `u` is a parameter of Lean for the size of sets, and
  the theorems hold for every `u`. `#G` is the cardinality of `G`, and `ℵ₀` and `ℵ₁` are the first
  two infinite cardinals.
* `Set G` is the set of all subsets of `G`. So `cl : Set G → Set G` maps every subset of `G` to a
  subset of `G`. The set of all elements is `univ`, `A \ B` is a difference of sets, and `Aᶜ` is the
  complement of `A`.
* `σ : G ≃* G` is an automorphism of the group `G`, and `σ '' S` is the image of the set `S`.
-/

@[expose] public section

universe u

open FirstOrder Set
open scoped Cardinal

/-! ### Pregeometries, and the main theorem -/

namespace P0038

/-- A **pregeometry** on the set `X` is a map `cl` from the subsets of `X` to the subsets of `X`
that has the following properties of the linear span ([P], Section 1.2). -/
structure IsPregeometry {X : Type u} (cl : Set X → Set X) : Prop where
  /-- `A ⊆ cl(A)`. -/
  subset_cl : ∀ A, A ⊆ cl A
  /-- `cl(cl(A)) = cl(A)`. -/
  cl_cl : ∀ A, cl (cl A) = cl A
  /-- **Finite character**: `cl(A)` is the union of the sets `cl(A₀)`, where `A₀` runs through the
  finite subsets of `A`. -/
  cl_eq_iUnion : ∀ A, cl A = ⋃ A₀ ∈ {A₀ : Set X | A₀ ⊆ A ∧ A₀.Finite}, cl A₀
  /-- **Exchange**: if `x` is in `cl(A ∪ {y})`, but not in `cl(A)`, then `y` is in `cl(A ∪ {x})`. -/
  exchange : ∀ (A : Set X) (x y : X), x ∈ cl (A ∪ {y}) \ cl A → y ∈ cl (A ∪ {x})

/-- The set `B` is a **basis**: it is independent, that is, no element `b` of `B` is in the closure
of `B \ {b}`, and the closure of `B` is the whole set `X`. -/
def IsBasis {X : Type u} (cl : Set X → Set X) (B : Set X) : Prop :=
  (∀ b ∈ B, b ∉ cl (B \ {b})) ∧ cl B = univ

/-- The **dimension** of `X` is `κ`: there is a basis, and every basis has the cardinality `κ`. -/
def HasDimension {X : Type u} (cl : Set X → Set X) (κ : Cardinal.{u}) : Prop :=
  (∃ B, IsBasis cl B) ∧ ∀ B, IsBasis cl B → #B = κ

/-- **The main theorem** (Theorem 1.2 of [P]). Let `κ` be an infinite cardinal, for example `ℵ₀`.
There are a group `G` of cardinality `κ` that is not abelian and a pregeometry `cl` on `G` of
dimension `κ` with the following properties.

(i) For every finite set `A ⊆ G` and all `x` and `y` outside of `cl(A)` there is an automorphism of
`G` that fixes `A` pointwise and maps `x` to `y`.

(ii) Every automorphism of `G` preserves `cl`.

(iii) We have `cl(∅) = {1}`, and any two elements of `G` other than `1` are conjugate. Moreover, `G`
is simple, torsion-free and divisible. -/
theorem exists_group_with_homogeneous_pregeometry (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G) (cl : Set G → Set G),
      (∃ a b : G, a * b ≠ b * a) ∧ #G = κ ∧ IsPregeometry cl ∧ HasDimension cl κ ∧
      -- (i)
      (∀ A : Set G, A.Finite → ∀ x ∉ cl A, ∀ y ∉ cl A,
        ∃ σ : G ≃* G, (∀ a ∈ A, σ a = a) ∧ σ x = y) ∧
      -- (ii)
      (∀ (σ : G ≃* G) (S : Set G), σ '' cl S = cl (σ '' S)) ∧
      -- (iii)
      cl ∅ = {1} ∧ (∀ a b : G, a ≠ 1 → b ≠ 1 → ∃ c : G, c * a * c⁻¹ = b) ∧
      IsSimpleGroup G ∧ (∀ (a : G) (n : ℕ), 0 < n → a ^ n = 1 → a = 1) ∧
      ∀ (a : G) (n : ℕ), 0 < n → ∃ b : G, b ^ n = a := by
  sorry

/-- The group `G` is **non-classical** ([P], Definition 1.1; Hyttinen, Lessmann and Shelah,
Definitions 1.1 and 1.11): it is infinite and not abelian, and there is a pregeometry `cl` on `G`
whose dimension is the cardinality of `G` such that, for every finite set `A ⊆ G` and all `x` and
`y` outside of `cl(A)`, some automorphism of the group `G` preserves `cl`, fixes `A` pointwise and
maps `x` to `y`. -/
def Nonclassical (G : Type u) [Group G] : Prop :=
  Infinite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    ∃ cl : Set G → Set G, IsPregeometry cl ∧ HasDimension cl #G ∧
      ∀ A : Set G, A.Finite → ∀ x ∉ cl A, ∀ y ∉ cl A,
        ∃ σ : G ≃* G, (∀ S : Set G, σ '' cl S = cl (σ '' S)) ∧ (∀ a ∈ A, σ a = a) ∧ σ x = y

/-- **There are non-classical groups**, for every infinite cardinal `κ` one of cardinality `κ`. This
answers the first question of Hyttinen, Lessmann and Shelah. -/
theorem exists_nonclassical (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G), Nonclassical G ∧ #G = κ := by
  sorry

end P0038

/-! ### Formulas in the language of groups

All formulas in the rest of this file are first-order formulas in the language of groups. The next
two definitions are those of the library TauCeti. -/

/-- The symbols of the language of groups: the element `1`, the inverse and the product. -/
inductive TauCeti.groupFunc : ℕ → Type
  | one : groupFunc 0
  | inv : groupFunc 1
  | mul : groupFunc 2

/-- The **language of groups**. It has no relation symbols besides `=`. -/
def FirstOrder.Language.group : Language where
  Functions := TauCeti.groupFunc
  Relations := fun _ => Empty

/-- Every group is a structure for this language: the symbols have their usual meaning. -/
instance P0038.groupStructure (G : Type u) [Group G] : Language.group.Structure G where
  funMap
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .mul, x => x 0 * x 1
  RelMap := nofun

/-! ### Quasi-minimal groups and regular groups

* Let `B` and `X` be subsets of a group `C`. That `X` is definable with parameters from `B` means
  that `X` is the set of all `x` in `C` for which `φ(x, b₁, …, bₙ)` is true in `C`, for some formula
  `φ` and some elements `b₁, …, bₙ` of `B`. In Lean this is `B.Definable₁ Language.group X`.
* `Language.group.Formula ι` is the set of all formulas whose free variables are indexed by the set
  `ι`. For a family `a : ι → C` of elements, `φ.Realize a` says that `φ(a)` is true in `C`.
* `⋂₀ 𝒮` is the intersection of all sets that belong to `𝒮`. -/

namespace P0038

/-- The group `M` is **quasi-minimal**: it is uncountable, and every subset that is definable with
parameters from `M` is countable or has a countable complement ([P], Section 1.1). -/
def QuasiMinimal (M : Type u) [Group M] : Prop :=
  Uncountable M ∧ ∀ X : Set M, (univ : Set M).Definable₁ Language.group X →
    X.Countable ∨ Xᶜ.Countable

variable {C : Type u} [Group C]

/-- The group `C` is **`μ`-saturated and strongly `μ`-homogeneous** ([P], Section 2.3). -/
structure Saturated (μ : Cardinal.{u}) (C : Type u) [Group C] : Prop where
  /-- Let `B` be a set with fewer than `μ` elements, and let `𝒮` be a set of subsets of `C` that are
  definable with parameters from `B`. If any finitely many sets in `𝒮` have a common element, then
  all sets in `𝒮` have a common element. -/
  sInter_nonempty : ∀ (B : Set C) (𝒮 : Set (Set C)), #B < μ →
    (∀ X ∈ 𝒮, B.Definable₁ Language.group X) →
    (∀ 𝒯 ⊆ 𝒮, 𝒯.Finite → (⋂₀ 𝒯).Nonempty) → (⋂₀ 𝒮).Nonempty
  /-- If two families `a` and `b` with fewer than `μ` entries satisfy the same formulas, then some
  automorphism of `C` maps `a` to `b`. -/
  exists_mulEquiv : ∀ (ι : Type u) (a b : ι → C), #ι < μ →
    (∀ φ : Language.group.Formula ι, φ.Realize a ↔ φ.Realize b) → ∃ σ : C ≃* C, ∀ i, σ (a i) = b i

/-- The set `p` is a **global type** of `C`, that is, a complete type over `C` in one variable `x`.
Here a formula `φ(x)` with parameters from `C` is given by the set of all elements that satisfy it,
so that the type is a set of definable sets. -/
structure IsGlobalType (p : Set (Set C)) : Prop where
  /-- The sets in `p` are definable with parameters from `C`. -/
  definable : ∀ X ∈ p, (univ : Set C).Definable₁ Language.group X
  /-- Any finitely many sets in `p` have a common element. -/
  consistent : ∀ 𝒯 ⊆ p, 𝒯.Finite → (⋂₀ 𝒯).Nonempty
  /-- Every formula or its negation belongs to `p`. -/
  complete : ∀ X : Set C, (univ : Set C).Definable₁ Language.group X → X ∈ p ∨ Xᶜ ∈ p

/-- The element `a` **realizes** `p|_B`: it satisfies all formulas in `p` with parameters from `B`.
-/
def Realizes (p : Set (Set C)) (B : Set C) (a : C) : Prop :=
  ∀ X ∈ p, B.Definable₁ Language.group X → a ∈ X

/-- Let `C` be `μ`-saturated and strongly `μ`-homogeneous. The global type `p` is a **generic type**
of `C`; in other words, the pair `(p(x), x = x)` is *strongly regular* ([P], Definition 2.4). -/
structure IsGenericType (μ : Cardinal.{u}) (p : Set (Set C)) : Prop extends IsGlobalType p where
  /-- The formula `x ≠ c` belongs to `p` for every `c`. -/
  compl_singleton_mem : ∀ c : C, {c}ᶜ ∈ p
  /-- The type `p` is invariant under all automorphisms of `C`. -/
  image_mem : ∀ (σ : C ≃* C), ∀ X ∈ p, σ '' X ∈ p
  /-- For every set `B` with fewer than `μ` elements and every element `a`, either `a` realizes
  `p|_B`, or `p|_B ⊢ p|_{B ∪ {a}}`, which means that every formula in `p` with parameters from
  `B ∪ {a}` follows from a formula in `p` with parameters from `B`. -/
  realizes_or : ∀ (B : Set C) (a : C), #B < μ → Realizes p B a ∨
    ∀ X ∈ p, (B ∪ {a}).Definable₁ Language.group X →
      ∃ Y ∈ p, B.Definable₁ Language.group Y ∧ Y ⊆ X

/-- The group `C` is **regular**, with respect to the uncountable cardinal `μ`: it is `μ`-saturated
and strongly `μ`-homogeneous, and it has a generic type ([P], Definition 2.4). -/
def Regular (μ : Cardinal.{u}) (C : Type u) [Group C] : Prop :=
  ℵ₀ < μ ∧ Saturated μ C ∧ ∃ p : Set (Set C), IsGenericType μ p

/-- The type `p` is **definable over the empty set**: for every formula `φ(x, y₁, …, yₙ)` without
parameters there is a formula `δ(y₁, …, yₙ)` without parameters such that, for all `b` in `Cⁿ`, the
formula `φ(x, b)` belongs to `p` if and only if `δ(b)` is true. (The variables of `φ` are indexed by
a set `Unit` with one element, for `x`, and by `Fin n = {0, …, n - 1}`.) -/
def DefinableOverEmpty (p : Set (Set C)) : Prop :=
  ∀ (n : ℕ) (φ : Language.group.Formula (Unit ⊕ Fin n)), ∃ δ : Language.group.Formula (Fin n),
    ∀ b : Fin n → C, {x : C | φ.Realize (Sum.elim (fun _ => x) b)} ∈ p ↔ δ.Realize b

/-- The type `p` is **generically stable**: for every formula `φ(x)` with parameters from `C` there
is a number `n` such that, for every *Morley sequence* `a₀, a₁, a₂, …` in `p` over `∅`, at most `n`
of the elements `aᵢ` satisfy `φ(x)`, or at most `n` of them do not satisfy `φ(x)`. That it is a
Morley sequence means that `aᵢ` realizes `p|_{a₀, …, aᵢ₋₁}` for all `i`. -/
def GenericallyStable (p : Set (Set C)) : Prop :=
  ∀ X : Set C, (univ : Set C).Definable₁ Language.group X → ∃ n : ℕ,
    ∀ a : ℕ → C, (∀ i, Realizes p (a '' {j | j < i}) (a i)) →
      {i | a i ∈ X}.encard ≤ n ∨ {i | a i ∉ X}.encard ≤ n

/-- **Theorem 1.3 of [P].** Let `G` be a countable non-classical group.

(a) `G` has an elementary extension `M` of cardinality `ℵ₁` that is a quasi-minimal group.

(b) Every sufficiently saturated elementary extension `C` of `G` is a regular group. It has only one
generic type, and this type is definable over the empty set and generically stable.

That there is an elementary embedding of `G` into `M` is written `Nonempty (G ↪ₑ[Language.group] M)`
in Lean. The groups `M` and `C` are not abelian, because they contain a copy of `G`. -/
theorem extensions_of_nonclassical (G : Type u) [Group G] [Countable G] (hG : Nonclassical G) :
    -- (a)
    (∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      QuasiMinimal M) ∧
    -- (b)
    ∀ (C : Type u) [Group C] (μ : Cardinal.{u}), Nonempty (G ↪ₑ[Language.group] C) → ℵ₀ < μ →
      Saturated μ C → Regular μ C ∧ ∃ p : Set (Set C), IsGenericType μ p ∧
        (∀ q, IsGenericType μ q → q = p) ∧ DefinableOverEmpty p ∧ GenericallyStable p := by
  sorry

/-- **Quasi-minimal groups need not be abelian.** So the conjecture of Gogacz and Krupiński is
false. -/
theorem exists_quasiMinimal_not_comm :
    ∃ (M : Type u) (_ : Group M), QuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a := by
  sorry

/-- **Regular groups need not be abelian**, whatever the uncountable cardinal `μ` is. So the answer
to the question of Pillay and Tanović is no. -/
theorem exists_regular_not_comm (μ : Cardinal.{u}) (hμ : ℵ₀ < μ) :
    ∃ (C : Type u) (_ : Group C), Regular μ C ∧ ∃ a b : C, a * b ≠ b * a := by
  sorry

end P0038
