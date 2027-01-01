module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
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

To understand these two theorems, read the file up to them. The next three are about first-order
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

The last three theorems are about the constructions in [P].

* `P0038.gGroup_elementaryEmbedding`: Theorem 1.4 of [P]. For every set `S` a group `G(S)` is
  constructed, and if `S` is an infinite subset of `T`, then `G(S)` is an elementary subgroup of
  `G(T)`.
* `P0038.gGroup_not_quasiMinimal`: Proposition 4.8 of [P]. If `T` is uncountable, then `G(T)` is not
  quasi-minimal.
* `P0038.subgroup_rigid`: Theorem 1.5 of [P]. Every locally indicable group is `L²`-subgroup rigid.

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

/-! ### Hughes-free division rings, derivations and the closure

The last three theorems are about the constructions of [P] themselves. The definitions in this part
are those of Sections 3.2 and 3.3 of [P].

* The group algebra `ℚ[G]` is `MonoidAlgebra ℚ G` in Lean, and `MonoidAlgebra.of ℚ G g` is the
  element `g` of `G` as an element of `ℚ[G]`.
* `R →+* R'` is the set of all ring homomorphisms from `R` to `R'`, and `G →* H` is the set of all
  homomorphisms from the group `G` to the group `H`.
* For a subset `X` of a division ring, `Subfield.closure X` is the smallest division subring that
  contains `X`. For a subgroup `H`, that `H.FG` holds means that `H` is finitely generated. -/

namespace P0038

universe v w

/-- The group `G` is **locally indicable**: every nontrivial finitely generated subgroup has an
infinite cyclic quotient. -/
def LocallyIndicable (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ

section Closure

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]

/-- The homomorphism from the group `G` to the multiplicative monoid of `D` that belongs to a ring
homomorphism from `ℚ[G]` to `D`. -/
noncomputable def groupHom (γ : MonoidAlgebra ℚ G →+* D) : G →* D :=
  (γ : MonoidAlgebra ℚ G →* D).comp (MonoidAlgebra.of ℚ G)

/-- The division ring `D`, with the ring homomorphism `γ : ℚ[G] → D`, is a **Hughes-free division
ring** of `ℚ[G]` ([P], Fact 3.1). -/
structure IsHughesFree (γ : MonoidAlgebra ℚ G →+* D) : Prop where
  /-- `D` contains `ℚ[G]`. -/
  injective : Function.Injective γ
  /-- `D` is generated by `ℚ[G]` as a division ring. -/
  closure_range : Subfield.closure (Set.range γ) = ⊤
  /-- If `H` is a finitely generated subgroup of `G` and `N` is a normal subgroup of `H` such that
  `H / N` is infinite cyclic and generated by `t N`, then the powers of `t` are left linearly
  independent over the division subring of `D` that is generated by `N`. -/
  linearIndependent : ∀ (H N : Subgroup G) (t : G), H.FG → N ≤ H → (N.subgroupOf H).Normal →
    t ∈ H → (∀ h ∈ H, ∃ k : ℤ, t ^ k * h ∈ N) → (∀ k : ℤ, t ^ k ∈ N → k = 0) →
    LinearIndependent (Subfield.closure (groupHom γ '' N)) fun k : ℤ => groupHom γ (t ^ k)

/-- A **derivation** on `G` with values in the left vector space `W` over `D`. -/
def IsDerivation (γ : MonoidAlgebra ℚ G →+* D) {W : Type w} [AddCommGroup W] [Module D W]
    (δ : G → W) : Prop :=
  ∀ g h, δ (g * h) = δ g + groupHom γ g • δ h

/-- The **closure** of the subset `A` of the group `G` ([P], Definition 3.2): the set of all `g` in
`G` such that every derivation that vanishes on `A` vanishes at `g`. Here the derivations have
values in left vector spaces over a Hughes-free division ring of `ℚ[G]`.

A locally indicable group has exactly one Hughes-free division ring, up to isomorphism ([P], Fact
3.1), and [P] defines the closure for these groups. The definition here makes sense for every group
`G`, because it speaks about all Hughes-free division rings of `ℚ[G]`. By [P], Section 4.4, the
groups `Q_n(S)` and `G(S)` below are locally indicable. The theorems here do not depend on this, and
it is not proved here. (If a group has no Hughes-free division ring, then the closure of every
subset is the whole group, and there are no triples as in the definition of `Q⁺`. By [P] this does
not happen for the groups below.) -/
def hughesClosure (A : Set G) : Set G :=
  {g | ∀ (D : Type u) [DivisionRing D] (γ : MonoidAlgebra ℚ G →+* D), IsHughesFree γ →
    ∀ (W : Type u) [AddCommGroup W] [Module D W] (δ : G → W), IsDerivation γ δ →
      (∀ a ∈ A, δ a = 0) → δ g = 0}

end Closure

/-! ### The groups `G(S)`

The definitions in this part are those of Sections 4.3 and 4.4 of [P]. -/

/-- The **triples** `(A, x, y)` in the group `Q`: `A` is a finite subset of `Q`, and `x` and `y` are
elements of `Q` outside of the closure of `A`. -/
structure Triple (Q : Type u) [Group Q] where
  /-- the finite set -/
  A : Set Q
  /-- the first element -/
  x : Q
  /-- the second element -/
  y : Q
  finite : A.Finite
  hx : x ∉ hughesClosure A
  hy : y ∉ hughesClosure A

section Plus

variable (Q : Type u) [Group Q]

open FreeGroup in
/-- The relations of the group `Q⁺`, which is defined below. The generators are the pairs `(u, q)`,
written `q_u` in the text, with `u` in the free group on the set of all triples and `q` in `Q`. -/
inductive PlusRel : FreeGroup (FreeGroup (Triple Q) × Q) → Prop
  /-- the relations of the group `Q`: `q_u q'_u = (q q')_u` -/
  | mul (u : FreeGroup (Triple Q)) (q q' : Q) :
      PlusRel (of (u, q) * of (u, q') * (of (u, q * q'))⁻¹)
  /-- `f_u = f_{u l}` for `l = (A, x, y)` and all `f` in the closure of `A` -/
  | closure (u : FreeGroup (Triple Q)) (l : Triple Q) (f : Q) (hf : f ∈ hughesClosure l.A) :
      PlusRel (of (u, f) * (of (u * of l, f))⁻¹)
  /-- `y_u = x_{u l}` for `l = (A, x, y)` -/
  | edge (u : FreeGroup (Triple Q)) (l : Triple Q) :
      PlusRel (of (u, l.y) * (of (u * of l, l.x))⁻¹)

/-- The group **`Q⁺`**. Copies `Q_u` of the group `Q` are glued together, one for
every element `u` of the free group on the set of all triples. For a triple `l = (A, x, y)` the
copies `Q_u` and `Q_{u l}` are glued along the closure of `A`, and the element `y` of `Q_u` is
identified with the element `x` of `Q_{u l}`. -/
def Plus : Type u := PresentedGroup {r | PlusRel Q r}

/-- `Q⁺` is a group. -/
instance : Group (Plus Q) := inferInstanceAs (Group (PresentedGroup _))

variable {Q}

/-- The homomorphism `q ↦ q_u` from `Q` to `Q⁺`. -/
def Plus.copy (u : FreeGroup (Triple Q)) : Q →* Plus Q :=
  MonoidHom.mk' (fun q => (PresentedGroup.of (u, q) : PresentedGroup {r | PlusRel Q r})) fun q q' =>
    (mul_inv_eq_one.1 (PresentedGroup.one_of_mem (PlusRel.mul u q q'))).symm

end Plus

/-- The groups `Q_n(S)`, as pairs of a type and a group structure on it. -/
def qGroupAux (S : Type u) : ℕ → (Q : Type u) × Group Q
  | 0 => ⟨FreeGroup S, inferInstance⟩
  | n + 1 => let := (qGroupAux S n).2; ⟨Plus (qGroupAux S n).1, inferInstance⟩

/-- The group **`Q_n(S)`**: `Q_0(S)` is the free group with the basis `S`, and
`Q_{n+1}(S) = Q_n(S)⁺`. -/
def QGroup (S : Type u) (n : ℕ) : Type u := (qGroupAux S n).1

/-- `Q_n(S)` is a group. -/
instance (S : Type u) (n : ℕ) : Group (QGroup S n) := (qGroupAux S n).2

namespace QGroup

variable {S : Type u}

/-- The homomorphism `q ↦ q_1` from `Q_n(S)` to `Q_{n+1}(S)`. -/
def succ (n : ℕ) : QGroup S n →* QGroup S (n + 1) :=
  Plus.copy (1 : FreeGroup (Triple (QGroup S n)))

/-- The homomorphism from `Q_m(S)` to `Q_n(S)`, for `m ≤ n`, that is composed of the maps
`q ↦ q_1`. -/
def map {m n : ℕ} (h : m ≤ n) : QGroup S m →* QGroup S n :=
  Nat.leRec (motive := fun n _ => QGroup S m →* QGroup S n) (MonoidHom.id _)
    (fun n _ f => (succ n).comp f) h

/-- For `m = n` this is the identity. -/
protected theorem map_self {n : ℕ} (h : n ≤ n) : map (S := S) h = MonoidHom.id _ :=
  Nat.leRec_self ..

/-- The homomorphism to `Q_{n+1}(S)` is the composition of the one to `Q_n(S)` and `q ↦ q_1`. -/
protected theorem map_succ {m n : ℕ} (h : m ≤ n) (h' : m ≤ n + 1) :
    map (S := S) h' = (succ n).comp (map h) := Nat.leRec_succ ..

/-- The homomorphisms between the groups `Q_n(S)` are compatible. -/
protected theorem map_map {m n l : ℕ} (h : m ≤ n) (h' : n ≤ l) (q : QGroup S m) :
    map h' (map h q) = map (h.trans h') q := by
  induction h' with
  | refl => rw [QGroup.map_self]; rfl
  | step h' ih =>
    rw [QGroup.map_succ h', QGroup.map_succ (h.trans h'), MonoidHom.comp_apply, ih]; rfl

/-- The groups `Q_n(S)` form a directed system. -/
instance : DirectedSystem (QGroup S) fun _ _ h => map h where
  map_self _ x := by rw [QGroup.map_self]; rfl
  map_map _ _ _ h h' x := QGroup.map_map h h' x

end QGroup

/-- The group **`G(S)`**: the union of the chain of groups `Q_0(S)`, `Q_1(S)`, …,
where `Q_n(S)` is embedded into `Q_{n+1}(S)` by the map `q ↦ q_1`. In Lean it is a direct limit. -/
def GGroup (S : Type u) : Type u := DirectLimit (QGroup S) fun _ _ h => QGroup.map h

/-- `G(S)` is a group. -/
noncomputable instance (S : Type u) : Group (GGroup S) :=
  inferInstanceAs (Group (DirectLimit (QGroup S) fun _ _ h => QGroup.map h))

/-- The homomorphism from `Q_n(S)` to `G(S)`. -/
noncomputable def GGroup.of {S : Type u} (n : ℕ) : QGroup S n →* GGroup S where
  toFun q := (⟦⟨n, q⟩⟧ : DirectLimit (QGroup S) fun _ _ h => QGroup.map h)
  map_one' := (DirectLimit.one_def n).symm
  map_mul' q q' := (DirectLimit.mul_def n q q').symm

/-- **Theorem 1.4 of [P].** Let `f` be an injection of an infinite set `S` into a set `T`, for
example the inclusion of a subset. Then `G(S)` is, in a natural way, an elementary subgroup of
`G(T)`.

In detail: there are embeddings `F n` of `Q_n(S)` into `Q_n(T)` with the following properties. The
embedding `F 0` is the homomorphism of the free groups that maps `s` to `f s`. Let `φ n` be the map
from the triples in `Q_n(S)` to the triples in `Q_n(T)` that maps `(A, x, y)` to
`(F n A, F n x, F n y)`, and let it act on the free groups on the triples. Then `F (n + 1)` maps
`q_u` to `(F n q)_{φ n u}`. The union of the embeddings `F n` is an elementary embedding `j` of
`G(S)` into `G(T)`, in the language of groups. The closure is not a part of the language. -/
theorem gGroup_elementaryEmbedding {S T : Type u} [Infinite S] (f : S ↪ T) :
    ∃ (F : ∀ n, QGroup S n →* QGroup T n) (φ : ∀ n, Triple (QGroup S n) → Triple (QGroup T n)),
      (∀ s, F 0 (FreeGroup.of s : FreeGroup S) = (FreeGroup.of (f s) : FreeGroup T)) ∧
      (∀ n, Function.Injective (F n)) ∧
      (∀ n l, (φ n l).A = F n '' l.A ∧ (φ n l).x = F n l.x ∧ (φ n l).y = F n l.y) ∧
      (∀ n u q, F (n + 1) (Plus.copy u q : Plus (QGroup S n)) =
        (Plus.copy (FreeGroup.map (φ n) u) (F n q) : Plus (QGroup T n))) ∧
      ∃ j : GGroup S ↪ₑ[Language.group] GGroup T,
        ∀ n q, j (GGroup.of n q) = GGroup.of n (F n q) := by
  sorry

/-- **Proposition 4.8 of [P].** Let `T` be an uncountable set. Then the closure of every nontrivial
element of `G(T)` has the cardinality of `T`, and `G(T)` is not quasi-minimal. -/
theorem gGroup_not_quasiMinimal (T : Type u) [Uncountable T] :
    (∀ g : GGroup T, g ≠ 1 → #(hughesClosure {g}) = #T) ∧ ¬ QuasiMinimal (GGroup T) := by
  sorry

/-! ### Subgroup rigidity

See [P], Section 1.7. -/

section Rigidity

open scoped TensorProduct

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]

/-- The element `n` of the `ℚ[G]`-module `N` is a **torsion element** with respect to
`γ : ℚ[G] → D`: it belongs to the kernel of the map `n ↦ 1 ⊗ n` from `N` to `D ⊗ N`, where the
tensor product is taken over `ℚ[G]`. This tensor product is the quotient of the tensor product over
`ℤ` by the subgroup that is generated by the elements `d r ⊗ m - d ⊗ r m`. -/
def IsTorsion (γ : MonoidAlgebra ℚ G →+* D) {N : Type w} [AddCommGroup N]
    [Module (MonoidAlgebra ℚ G) N] (n : N) : Prop :=
  (1 : D) ⊗ₜ[ℤ] n ∈ AddSubgroup.closure {z : D ⊗[ℤ] N | ∃ (d : D) (r : MonoidAlgebra ℚ G) (m : N),
    z = (d * γ r) ⊗ₜ m - d ⊗ₜ (r • m)}

/-- The left ideal `ℚ[G] I_H` of `ℚ[G]`, where `I_H` is the augmentation ideal of `ℚ[H]`: it is
generated by the elements `h - 1` with `h` in `H`. For `H = G`, which is `⊤` in Lean, it is the
augmentation ideal `I_G` of `ℚ[G]`. -/
noncomputable def augIdeal (H : Subgroup G) : Submodule (MonoidAlgebra ℚ G) (MonoidAlgebra ℚ G) :=
  Submodule.span _ {r | ∃ h ∈ H, r = MonoidAlgebra.of ℚ G h - 1}

end Rigidity

/-- **Theorem 1.5 of [P]: every locally indicable group is `L²`-subgroup rigid.** This was a
conjecture of A. Jaikin-Zapirain (*Free groups are `L²`-subgroup rigid*, J. Eur. Math. Soc., 2026,
arXiv:2403.09515v2, Conjecture 4), for finitely generated subgroups `H`. It was known for free
groups, for finitely generated torsion-free virtually free-by-cyclic groups and, under an assumption
on Hughes-free division rings, for locally indicable groups that have a free normal subgroup with an
amenable quotient; see [P], Section 1.7.

Let `G` be a locally indicable group, `D` a Hughes-free division ring of `ℚ[G]`, and `H` a subgroup
of `G`. Let `H'` be the closure of `H`; it is a subgroup of `G`. Then the torsion of the
`ℚ[G]`-module `I_G / ℚ[G] I_H` with respect to `D` is `ℚ[G] I_{H'} / ℚ[G] I_H`. In other words, for
every element `m` of `I_G` the class of `m` is a torsion element if and only if `m` is in
`ℚ[G] I_{H'}`. -/
theorem subgroup_rigid {G : Type u} [Group G] (hG : LocallyIndicable G) {D : Type u}
    [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D} (hγ : IsHughesFree γ) (H : Subgroup G) :
    ∃ H' : Subgroup G, (H' : Set G) = hughesClosure (H : Set G) ∧
      ∀ m : augIdeal (⊤ : Subgroup G),
        IsTorsion γ (((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ m) ↔
          (m : MonoidAlgebra ℚ G) ∈ augIdeal H' := by
  sorry

end P0038
