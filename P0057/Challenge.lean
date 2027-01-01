module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.ModelTheory.Types
public import Mathlib.Order.Minimal
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Topology.Order

/-!
# The Ellis group of a definably amenable NIP group

Let `U` be a monster model of an NIP theory, `X` a group that is definable in `U`, and `M` a small
elementary substructure of `U` over which `X` is defined. Let `X(M)` be the group of the elements of
`X` all of whose coordinates are in `M`. A subset of `X(M)` is *externally definable* if it is the
intersection of `X(M)` with a set that is definable with parameters from `U`. The ultrafilters on
the Boolean algebra of these sets are the *external types* on `X` over `M`. They form a compact
space `S`, and `X(M)` acts on it by left translation. The space `S` is a semigroup: a set `A`
belongs to the product `p * q` if the set of all `g ∈ X(M)` with `g⁻¹A ∈ q` belongs to `p`.

Let `F` be a *minimal flow*, that is, a nonempty closed subset of `S` that is invariant under `X(M)`
and contains no smaller one. It contains an idempotent `e`, and `eF = {e * q | q ∈ F}` is a group,
the **Ellis group**. Let `X⁰⁰` be the smallest type-definable subgroup of bounded index of `X`. The
map `π` that sends the type of `g ∈ X` to the coset `gX⁰⁰` is a homomorphism from the Ellis group
onto `X/X⁰⁰`. L. Newelski, *Topological dynamics of definable group actions*, J. Symb. Log. 74
(2009), 50–72, suggested to compare the two groups. A. Chernikov, A. Pillay and P. Simon, [CPS] =
*External definability and groups in NIP theories*, J. Lond. Math. Soc. 90 (2014),
arXiv:1307.4794v1, conjecture in Section 5.3 that `π` is an isomorphism, for all `F` and `e`, if `X`
is *definably amenable*: there is a finitely additive probability measure on the definable subsets
of `X` that is invariant under left translation.

**This is true.** It is a theorem of A. Chernikov and P. Simon, [CS] = *Definably amenable NIP
groups*, J. Amer. Math. Soc. 31 (2018), arXiv:1502.04365v3, Theorems 1.5 and 5.7. So, up to
isomorphism, the Ellis group does not depend on `F`, `e` and `M`: they do not occur in `X⁰⁰`.

* `P0057.ellisGroup_isomorphic`: the theorem.
* `P0057.realization_and_product`: every external type is realized by an element of `X`, and any two
  external types have exactly one product. So the isomorphism in the theorem is determined.
* `P0057.minimalFlow_and_idempotent`: minimal flows exist, and each of them has an idempotent.
* `P0057.smallest_subgroup`: the intersection of all type-definable subgroups of bounded index (this
  is how `X⁰⁰` is defined below) is itself type-definable and of bounded index.

## Conventions

* *Monster models.* As in [CS], Section 2.2, `U` is a `κ`-saturated and strongly `κ`-homogeneous
  model for a strong limit cardinal `κ`. Here `κ` is uncountable and larger than the language.
  *Small* means: with fewer than `κ` elements. The index of a subgroup is *bounded* if it is smaller
  than `κ`. The theory `T` is NIP, and `U` is a model of it; `T` need not be complete.
* *External types.* In [CPS] and [CS] they are the complete types over the structure `M^ext`, in
  which all externally definable sets are added to `M`. By a theorem of S. Shelah ([CS], Fact 5.4)
  the definable sets of `M^ext` are exactly the externally definable ones if `T` is NIP. So these
  types are the ultrafilters that are used here. The choice of `U` does not matter, because every
  set that is definable in an elementary extension of `M` has the same trace on `M` as one of `U`.
* `Fin n` is the set `{0, …, n - 1}`, and `a : Fin n → U` is an `n`-tuple of elements of `U`. The
  group `X` is a set of `n`-tuples with a group structure. If `S` is a subset of `X`, then
  `Subtype.val '' S` is `S` as a set of `n`-tuples, and `(g * ·) '' S` is the set `gS`.
* `A.Definable L S` says that the set `S` of tuples is definable by a formula of the language `L`
  with parameters from `A`. Here `univ` is the set of all elements of `U`, and `(M : Set U)` is `M`.
* `φ(x; y)` is a formula whose variables are divided into two tuples `x` and `y`. In Lean it has the
  variables `α ⊕ β`, where `α` is the index set of `x` and `β` is that of `y`. The condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true.
* `X ⧸ H` is the set of the left cosets `gH`; if `H` is normal, it is a group. `sInf` is the
  intersection of a set of subgroups, and `⋂₀ 𝓕` that of the members of a family `𝓕` of sets.
  `Minimal P F` says that `F` has the property `P` and that no smaller set has it. `A ≃ B` consists
  of the bijections from `A` to `B`. For an element `p` of the Ellis group, `p.1` is the type.
* `L.card` is the number of the symbols of `L`, `#A` that of the elements of `A`. A *strong limit
  cardinal* `κ` is not zero, and `μ < κ` implies `2^μ < κ`. `U ≃[L] U` consists of the automorphisms
  of `U`, and `L.ElementarySubstructure U` of the elementary substructures.
* The letters in `Language.{u, v}`, `Cardinal.{w}` and `Type w` are bounds of Lean for the sizes of
  the languages and of the models. The theorems hold for all of them, and `lift` only compares
  cardinal numbers with different bounds.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language Set

/-! ### NIP theories and monster models -/

namespace FirstOrder.Language

section

universe u v u₁ u₂ w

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
there.) `Type (max u v u₁ u₂)` is a bound of Lean for the size of the models. By the theorem of
Löwenheim and Skolem it is no restriction. -/
def Theory.HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**: no formula `φ(x; y)` in finitely many variables has the independence
property in `T`. (Simon, Definition 2.10.) -/
def Theory.IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end

universe u v w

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

end FirstOrder.Language

namespace P0057

universe u v w

/-! ### Definable groups -/

section Group

variable (L : Language.{u, v}) {U : Type w} [L.Structure U] {n : ℕ}

/-- The subset `S` of `X ⊆ Uⁿ` is definable with parameters from `A`. -/
def IsDefinableSubset {X : Set (Fin n → U)} (A : Set U) (S : Set X) : Prop :=
  A.Definable L (Subtype.val '' S)

variable (X : Set (Fin n → U)) [Group X]

/-- The set `X ⊆ Uⁿ` with the given multiplication is a **definable group** over `A`: the set `X`
and the graph of the multiplication, which is the set of all triples `(a, b, ab)`, are definable
with parameters from `A`. In Lean such a triple is one tuple `z` with three parts of length `n`. -/
def IsDefinableGroup (A : Set U) : Prop :=
  A.Definable L X ∧
    A.Definable L {z : (Fin n ⊕ Fin n) ⊕ Fin n → U | ∃ a b : X,
      z ∘ Sum.inl ∘ Sum.inl = a ∧ z ∘ Sum.inl ∘ Sum.inr = b ∧ z ∘ Sum.inr = (a * b : X)}

/-- The definable group `X` is **definably amenable**: there is a finitely additive probability
measure `μ` on the definable subsets of `X`, a *Keisler measure*, that is invariant under left
translation. In Lean `μ` also has values for the other subsets, but nothing is said about them. -/
def IsDefinablyAmenable : Prop :=
  ∃ μ : Set X → ℝ, μ univ = 1 ∧ (∀ S, IsDefinableSubset L univ S → 0 ≤ μ S) ∧
    (∀ S S', IsDefinableSubset L univ S → IsDefinableSubset L univ S' → Disjoint S S' →
      μ (S ∪ S') = μ S + μ S') ∧
    ∀ (g : X) (S : Set X), IsDefinableSubset L univ S → μ ((g * ·) '' S) = μ S

/-- The subset `S` of `X` is **type-definable**: it is the intersection of fewer than `κ` definable
sets. A definable set has finitely many parameters, so they are definable over one small set. -/
def IsTypeDefinable (κ : Cardinal.{w}) (S : Set X) : Prop :=
  ∃ 𝓕 : Set (Set X), #𝓕 < κ ∧ (∀ S' ∈ 𝓕, IsDefinableSubset L univ S') ∧ ⋂₀ 𝓕 = S

/-- The group **`X⁰⁰`**: the intersection of all type-definable subgroups of bounded index ([CS],
Section 2.4). The index is *bounded* if it is smaller than `κ`. -/
def connectedComponent (κ : Cardinal.{w}) : Subgroup X :=
  sInf {H | IsTypeDefinable L X κ (H : Set X) ∧ #(X ⧸ H) < κ}

end Group

/-! ### External types -/

section ExternalType

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {n : ℕ} (X : Set (Fin n → U))
  (M : L.ElementarySubstructure U)

/-- The set `X(M)` of the elements of `X` all of whose coordinates are in `M`. -/
def points : Set X := {g | ∀ i, (g : Fin n → U) i ∈ M}

/-- The subset `A` of `X(M)` is **externally definable**: it is the intersection of `X(M)` with a
subset of `X` that is definable with parameters from the monster model `U`. -/
def IsExternallyDefinable (A : Set X) : Prop :=
  ∃ S : Set X, IsDefinableSubset L univ S ∧ S ∩ points X M = A

/-- The **external types** on `X` over `M`: the ultrafilters on the Boolean algebra of the
externally definable subsets of `X(M)`. ([CPS], Section 5.1, case (b): the types over `M^ext`.) -/
structure ExternalType where
  /-- The externally definable sets that belong to the type. -/
  sets : Set (Set X)
  isExternallyDefinable : ∀ {A}, A ∈ sets → IsExternallyDefinable X M A
  empty_notMem : ∅ ∉ sets
  inter_mem : ∀ {A B}, A ∈ sets → B ∈ sets → A ∩ B ∈ sets
  mem_of_superset : ∀ {A B}, A ∈ sets → A ⊆ B → IsExternallyDefinable X M B → B ∈ sets
  mem_or_diff_mem : ∀ {A}, IsExternallyDefinable X M A → A ∈ sets ∨ points X M \ A ∈ sets

/-- The topology on the space of the external types. The sets `{p | A ∈ p}` are a basis of it. -/
instance : TopologicalSpace (ExternalType X M) :=
  TopologicalSpace.generateFrom (range fun A : Set X => {p | A ∈ p.sets})

variable {X M}

/-- The element `g` of `X` **realizes the restriction of `p` to `M`**: for every subset `S` of `X`
that is definable with parameters from `M`, the element `g` belongs to `S` if and only if `S ∩ X(M)`
belongs to `p`. The natural map `π` sends `p` to the coset `gX⁰⁰` of such an element. -/
def Realizes (g : X) (p : ExternalType X M) : Prop :=
  ∀ S : Set X, IsDefinableSubset L (M : Set U) S → (g ∈ S ↔ S ∩ points X M ∈ p.sets)

variable [Group X]

/-- `q` is the left translate `gp`: `A` belongs to `q` iff `g⁻¹A = {h | gh ∈ A}` belongs to `p`. -/
def IsTranslate (g : X) (p q : ExternalType X M) : Prop :=
  ∀ A, IsExternallyDefinable X M A → (A ∈ q.sets ↔ {h | h ∈ points X M ∧ g * h ∈ A} ∈ p.sets)

/-- The external type `r` is the **product** `p * q`: a set `A` belongs to `r` if and only if the
set of all `g ∈ X(M)` such that `g⁻¹A = {h | gh ∈ A}` belongs to `q` is a member of `p`. ([CPS],
Fact 5.1 (2): the type of `ab`, where `b` realizes `q` and `a` the coheir of `p` over `M, b`.) -/
def IsProduct (p q r : ExternalType X M) : Prop :=
  ∀ A, IsExternallyDefinable X M A →
    (A ∈ r.sets ↔ {g | g ∈ points X M ∧ {h | h ∈ points X M ∧ g * h ∈ A} ∈ q.sets} ∈ p.sets)

/-- A **subflow**: a nonempty closed set that is invariant under left translation by `X(M)`. -/
def IsSubflow (F : Set (ExternalType X M)) : Prop :=
  F.Nonempty ∧ IsClosed F ∧ ∀ g ∈ points X M, ∀ p ∈ F, ∀ q, IsTranslate g p q → q ∈ F

/-- A **minimal flow**: a subflow that does not contain a smaller one. -/
def IsMinimalFlow (F : Set (ExternalType X M)) : Prop := Minimal IsSubflow F

/-- The **Ellis group** `uF` of a minimal flow `F` and an idempotent `u` of `F`: the set of all
products `u * q` with `q ∈ F`. ([CPS], Fact 5.1 (5).) -/
def ellisGroup (F : Set (ExternalType X M)) (u : ExternalType X M) : Set (ExternalType X M) :=
  {p | ∃ q ∈ F, IsProduct u q p}

end ExternalType

/-! ### The theorems -/

variable {L : Language.{u, v}} {T : L.Theory} {κ : Cardinal.{w}} {U : Type w} [L.Structure U]
  {n : ℕ} {X : Set (Fin n → U)} [Group X] {M : L.ElementarySubstructure U}

/-- **The Ellis group of a definably amenable NIP group is `X/X⁰⁰`** (A. Chernikov and P. Simon,
[CS], Theorems 1.5 and 5.7). Let `U` be a `κ`-monster model of the NIP theory `T`, where `κ` is an
uncountable strong limit cardinal that is larger than the language. Let `M` be an elementary
substructure of `U` with fewer than `κ` elements, and let `X` be a group that is definable in `U`
with parameters from `M` and definably amenable. Let `F` be a minimal flow in the space of the
external types on `X` over `M`, and let `e` be an idempotent in `F`: `e * e = e`. Then `X⁰⁰` is a
normal subgroup, and there is a bijection `π` from the Ellis group `eF` onto the group `X/X⁰⁰` such
that `π(p) = gX⁰⁰` if `g` realizes the restriction of `p` to `M`, and `π(r) = π(p) π(q)` if
`r = p * q`. In Lean the first `∃` says that `X⁰⁰` is normal, and this makes `X/X⁰⁰` a group. -/
theorem ellisGroup_isomorphic (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hκ : κ.IsStrongLimit)
    (hκ' : ℵ₀ < κ) (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsMonster κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (hX' : IsDefinablyAmenable L X)
    {F : Set (ExternalType X M)} (hF : IsMinimalFlow F) {e : ExternalType X M} (he : e ∈ F)
    (hee : IsProduct e e e) :
    ∃ _ : (connectedComponent L X κ).Normal, ∃ π : ellisGroup F e ≃ X ⧸ connectedComponent L X κ,
      (∀ p g, Realizes g p.1 → π p = g) ∧
        ∀ p q r, IsProduct p.1 q.1 r.1 → π r = π p * π q := by
  sorry

/-- **Realizations and products.** Every external type is realized by an element of `X`, and any two
external types `p` and `q` have exactly one product `r`. If `p` and `q` belong to the Ellis group
`eF`, then so does `r`. This is true for all definable groups, in every theory. -/
theorem realization_and_product (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (p q : ExternalType X M) :
    (∃ g, Realizes g p) ∧ ∃ r, IsProduct p q r ∧ (∀ r', IsProduct p q r' → r' = r) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∀ e, p ∈ ellisGroup F e →
        q ∈ ellisGroup F e → r ∈ ellisGroup F e := by
  sorry

/-- **Minimal flows and idempotents.** There is a minimal flow, and every minimal flow contains an
idempotent. This is true for all definable groups, in every theory. -/
theorem minimalFlow_and_idempotent (hκ : ℵ₀ ≤ κ) (hU : L.IsSaturated κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) :
    (∃ F : Set (ExternalType X M), IsMinimalFlow F) ∧
      ∀ F : Set (ExternalType X M), IsMinimalFlow F → ∃ e ∈ F, IsProduct e e e := by
  sorry

/-- **`X⁰⁰` is the smallest type-definable subgroup of bounded index**, under the hypotheses of the
first theorem: it is itself type-definable and of bounded index. -/
theorem smallest_subgroup (hT : T.IsNIP) [Nonempty U] [U ⊨ T] (hκ : κ.IsStrongLimit) (hκ' : ℵ₀ < κ)
    (hL : lift.{w} L.card < lift.{max u v} κ) (hU : L.IsMonster κ U) (hM : #M < κ)
    (hX : IsDefinableGroup L X (M : Set U)) (hX' : IsDefinablyAmenable L X) :
    IsTypeDefinable L X κ (connectedComponent L X κ : Set X) ∧
      #(X ⧸ connectedComponent L X κ) < κ := by
  sorry

end P0057
