module

public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Short limit models can be isomorphic without tameness

J. Beard and M. Mazari-Armida, *On the spectrum of limit models*, Ann. Pure Appl. Logic 176 (2025),
103647, arXiv:2503.11605v3, Problem 4.15, ask:

*Is Theorem 4.1 true without the tameness assumption?*

Their Theorem 4.1 is about an abstract elementary class `K` and a cardinal `λ ≥ LS(K)` such that `K`
is stable in `λ` and the models of cardinality `λ` have amalgamation, joint embedding and no maximal
models. For these models there is an independence relation, similar to non-forking in stable
theories, with uniqueness, extension, universal continuity and local character. Let `κ_*` be the
local character cardinal of this relation. A `(λ, δ)`-*limit model* is the union of a continuous
chain of length `δ` of models of cardinality `λ` in which every model is universal over the one
before it. The theorem says: if `K` is also `ℵ₀`-tame, `cf(δ₁) < κ_*` and `cf(δ₁) ≠ cf(δ₂)`, then
the `(λ, δ₁)`-limit model is not isomorphic to the `(λ, δ₂)`-limit model. Here `ℵ₀`-tame means that
two Galois types over a model are equal if all their restrictions to countable sets are equal.

Limit models take the place of saturated models in abstract elementary classes. Under the hypotheses
above there are limit models of all lengths, and up to isomorphism they depend only on `cf(δ)`
(Facts 2.6 and 2.7 of the article). So one asks for which cofinalities the limit models are
isomorphic. The long ones, with `cf(δ) ≥ κ_*`, are isomorphic to each other if the relation also has
non-forking amalgamation, and this does not need tameness (Theorem 3.1). The problem asks whether
tameness is needed in the theorem on the short ones, with `cf(δ) < κ_*`.

The answer is no: Theorem 4.1 is not true without the tameness assumption. The first four theorems
of this file say for which `λ` and which lengths it fails. Let `μ` be a regular cardinal.

* `P0083.exists_limitModels_all_isomorphic`: if `λ ^ μ = λ`, then there is a class that satisfies
  all the hypotheses except tameness, such that `κ_* = μ⁺` and all limit models of cardinality `λ`
  are isomorphic.
* `P0083.not_forall_short_limitModels_not_isomorphic`: so the statement of Theorem 4.1 without
  tameness is false. It fails for `λ = 2 ^ ℵ₀` and the lengths `ω` and `ω₁`.
* `P0083.power_eq_self_of_lt_localCharacterCardinal`: if some class satisfies all the hypotheses
  except tameness, and `μ < κ_*`, then `λ ^ μ = λ`.
* `P0083.exists_isomorphic_short_limitModels_iff`: so a short `(λ, δ₁)`-limit model can be
  isomorphic to a `(λ, δ₂)`-limit model if and only if `λ ^ cf(δ₁) = λ`.

The same classes answer a question of W. Boney and S. Vasey, *A survey on tame abstract elementary
classes*, arXiv:1512.00060v4, Question 2.3.4. Let `K` be stable in `λ`, and let its models of
cardinality `λ` have amalgamation, joint embedding and no maximal models. The class has *uniqueness
of limit models* in `λ` if any two limit models that begin with the same model `M` are isomorphic
over `M`. It is *superstable* in `λ` if no type over the union of a chain as above splits over all
members of the chain. Are these two properties equivalent? The answer is no.

* `P0083.exists_uniqueLimitModels_not_isSuperstable`: if `λ ^ μ = λ`, then some class of this kind
  has uniqueness of limit models in `λ`, but is not superstable in `λ`. All its limit models of
  cardinality `λ` are isomorphic, but types can split over all members of a chain of length `μ`, and
  the cardinal `κ*_λ(K)`, which measures this, is `μ⁺`. In Conjecture 1.1 of W. Boney and
  M. M. VanDieren, *Limit models in strictly stable abstract elementary classes*,
  arXiv:1508.04717v6, it is the least regular `α` such that the `(λ, α)`-limit models are isomorphic
  to the `(λ, λ)`-limit models.
* `P0083.not_forall_uniqueLimitModels_iff_isSuperstable`: the answer to the question.

## Conventions

* "The article" is that of Beard and Mazari-Armida, and "Shelah" is the book that is cited at the
  definition of abstract elementary classes. "Boney and Vasey" and "Boney and VanDieren" are the two
  articles that are cited above.
* The letter `λ` has another meaning in Lean. From here on, the cardinal `λ` of the article is
  called `κ`, and the cardinal `κ` in its Hypothesis 4.2 is called `χ`.
* `f : M ↪[L] N` is an embedding of the structure `M` into the structure `N`, and `⇑f` is `f` as a
  function. `N₁ ≃[L] N₂` is the set of all isomorphisms from `N₁` onto `N₂`. So
  `Nonempty (N₁ ≃[L] N₂)` says that `N₁` and `N₂` are isomorphic, and `IsEmpty (N₁ ≃[L] N₂)` says
  that they are not.
* `S : L.Substructure N` is a substructure of `N`. The structure `N` itself is `⊤`, and `S ≤ T` says
  that `S` is contained in `T`. In this case `S.comap T.subtype.toHom` is `S` as a substructure of
  `T`. For a substructure `S` of `T`, `S.map T.subtype.toHom` is `S` as a substructure of `N`. In
  general `S.map f` is the image of `S` under `f`, and `f.toHom.range` is the image of `f`. The
  union of a chain of substructures `S i` is `⨆ i, S i`. Structures may be empty, but the models in
  the theorems are infinite.
* `#X` is the cardinality of `X`, and `L.card` is the number of symbols of the language `L`. The
  successor cardinal `κ⁺` is `Order.succ κ`, and `κ.ord` is the cardinal `κ` as an ordinal.
  `Order.IsSuccLimit δ` says that `δ` is a limit ordinal; `0` is not one. `δ.cof` is the cofinality
  of `δ`, and `Set.Iio δ` is the set of all ordinals less than `δ`. Regular cardinals are infinite.
  If `C` is a nonempty set of cardinals, then `sInf C` is its least element.
* A sequence `S : Ordinal → L.Substructure N` is defined for all ordinals. If it is regarded as a
  chain of length `γ`, then only its members `S α` with `α < γ` matter.
* The letter `u` in `Type u`, `Cardinal.{u}`, `Ordinal.{u}` and `Language.{u, u}` is a common bound
  of Lean for the size of the sets. It is arbitrary. The sets with this bound are closed under the
  operations of set theory, and they take the place of all sets. The next larger bound is `u + 1`,
  and `Cardinal.lift` changes only the bound of a cardinal, and not its size.
* A Galois type over a model `M` is the type of an element `c` of a strong extension `N` of `M`.
  Whether it forks over `B` does not depend on the choice of `N` and `c`, by invariance and
  monotonicity (Remark 2.14 of the article). So the properties of independence relations, which the
  article states for types over `M`, are stated here for elements `c` of strong extensions of `M`.
  `Formalized/P0083/Source.lean` has the definitions for types, as they stand in the article, and a
  proof that the statement in the second theorem is equivalent to the one with these definitions.
  The same holds for splitting; see `Formalized/P0083/SourceSplitting.lean`.
* The article requires universal continuity and local character for chains of all regular lengths
  `θ`, and here they are required for `θ ≤ κ`. This is the same. Since there are no maximal models,
  the members of a universal chain are different from each other. So a model of cardinality `κ`
  contains no universal chain of a regular length greater than `κ`.
-/

@[expose] public section

universe u

open Cardinal

/-! ### Abstract elementary classes -/

namespace FirstOrder.Language

/-- An **abstract elementary class** in the language `L` consists of a class of `L`-structures and a
relation between structures `N` and their substructures. If `S` stands in this relation to `N`, then
`S` is a *strong substructure* of `N`, and `N` is a *strong extension* of `S`. The axioms are those
of S. Shelah, *Classification theory for abstract elementary classes*, vol. 1, 2009, Definitions
I.1.2 and II.1.4 (arXiv:0705.4137v1 and arXiv:math/0011215v2). There the two axioms on chains are
stated for continuous chains of regular length. They imply those for all chains, by induction on the
length. -/
structure AEC (L : Language.{u, u}) where
  /-- The structure `M` belongs to the class. -/
  Mem : ∀ (M : Type u) [L.Structure M], Prop
  /-- The substructure `S` of `N` is a strong substructure of `N`. -/
  Strong : ∀ {N : Type u} [L.Structure N], L.Substructure N → Prop
  /-- The class is closed under isomorphisms. -/
  mem_of_equiv : ∀ {M N : Type u} [L.Structure M] [L.Structure N], (M ≃[L] N) → Mem M → Mem N
  /-- Isomorphisms preserve the relation. -/
  strong_map_equiv : ∀ {M N : Type u} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    {S : L.Substructure M}, Strong S → Strong (S.map e.toHom)
  /-- If `S` is a strong substructure of `N`, then `N` and `S` belong to the class. -/
  mem_of_strong : ∀ {N : Type u} [L.Structure N] {S : L.Substructure N}, Strong S → Mem N
  mem_coe_of_strong : ∀ {N : Type u} [L.Structure N] {S : L.Substructure N}, Strong S → Mem S
  /-- The relation is reflexive. -/
  strong_top : ∀ {N : Type u} [L.Structure N], Mem N → Strong (⊤ : L.Substructure N)
  /-- The relation is transitive. -/
  strong_trans : ∀ {N : Type u} [L.Structure N] {T : L.Substructure N} {S : L.Substructure T},
    Strong S → Strong T → Strong (S.map T.subtype.toHom)
  /-- Coherence: if `S ⊆ T` and both are strong in `N`, then `S` is strong in `T`. -/
  coherence : ∀ {N : Type u} [L.Structure N] {S T : L.Substructure N}, S ≤ T →
    Strong S → Strong T → Strong (S.comap T.subtype.toHom)
  /-- The union `N` of a chain in which every member is strong in all later ones belongs to the
  class, and all members of the chain are strong in `N`. The index set `ι` is well-ordered. -/
  strong_of_chain : ∀ {N : Type u} [L.Structure N] {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι] (S : ι → L.Substructure N), Monotone S →
    (∀ i j, i ≤ j → Strong ((S i).comap (S j).subtype.toHom)) → ⨆ i, S i = ⊤ → ∀ i, Strong (S i)
  /-- If all members of a chain are strong in `N`, then so is their union. -/
  iSup_strong : ∀ {N : Type u} [L.Structure N] {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι] (S : ι → L.Substructure N), Monotone S → (∀ i, Strong (S i)) → Strong (⨆ i, S i)
  /-- The Löwenheim–Skolem axiom. -/
  exists_lowenheimSkolem : ∃ χ : Cardinal.{u}, ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
    ∀ (N : Type u) [L.Structure N], Mem N → ∀ Z : Set N,
      ∃ S : L.Substructure N, Z ⊆ S ∧ Strong S ∧ #S ≤ #Z + χ

namespace AEC

variable {L : Language.{u, u}} (K : L.AEC) (κ : Cardinal.{u})

/-- The **Löwenheim–Skolem number** `LS(K)`: the least infinite cardinal `χ`, not smaller than the
number of symbols of the language, such that every subset `Z` of a model lies in a strong
substructure with at most `|Z| + χ` elements. (Shelah, Definition I.1.2. There this is required only
for sets `Z` with at most `χ` elements. By Claim II.1.8 (3) it gives the same number.) -/
noncomputable def LS : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
    ∀ (N : Type u) [L.Structure N], K.Mem N → ∀ Z : Set N,
      ∃ S : L.Substructure N, Z ⊆ S ∧ K.Strong S ∧ #S ≤ #Z + χ}

/-- The embedding `f` is **strong**: its image is a strong substructure of `N`. (Shelah, Definition
I.1.3.) -/
def IsStrong {M N : Type u} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  K.Strong f.toHom.range

/-- A **model** of cardinality `κ` is a structure of cardinality `κ` in the class. -/
structure Model where
  /-- The set of the elements. -/
  carrier : Type u
  [str : L.Structure carrier]
  mem : K.Mem carrier
  card_eq : #carrier = κ

-- A model is regarded as a structure.
attribute [instance] Model.str

/-- The set of the elements of a model is denoted by the same letter as the model. -/
instance : CoeSort (K.Model κ) (Type u) := ⟨Model.carrier⟩

/-- **Amalgamation**: any two strong extensions `N₁` and `N₂` of `M` have strong embeddings over `M`
into one model `N`. All models here and below have cardinality `κ`. (Shelah, Definition II.1.9.) -/
def Amalgamation : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂), K.IsStrong f₁ → K.IsStrong f₂ →
    ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N),
      K.IsStrong g₁ ∧ K.IsStrong g₂ ∧ ∀ m, g₁ (f₁ m) = g₂ (f₂ m)

/-- **Joint embedding**: any two models have strong embeddings into one model. (Shelah, Definition
II.1.9.) -/
def JointEmbedding : Prop :=
  ∀ N₁ N₂ : K.Model κ, ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N),
    K.IsStrong g₁ ∧ K.IsStrong g₂

/-- **No maximal models**: every model has a proper strong extension. (The article, Section 2.1.) -/
def NoMaximalModels : Prop :=
  ∀ M : K.Model κ, ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsStrong f ∧ ¬ Function.Surjective f

/-! ### Galois types and stability -/

/-- The elements `c₁` of `N₁` and `c₂` of `N₂` have the **same Galois type** over `Z`: there are
strong embeddings of `N₁` and `N₂` into one model of cardinality `κ` that agree on `Z` and map `c₁`
and `c₂` to the same element. Here `Z` is a set, for example a model, that is mapped to `N₁` by `f₁`
and to `N₂` by `f₂`. (Shelah, Definition II.1.9.) -/
def SameType {Z : Type*} {N₁ N₂ : Type u} [L.Structure N₁] [L.Structure N₂]
    (f₁ : Z → N₁) (c₁ : N₁) (f₂ : Z → N₂) (c₂ : N₂) : Prop :=
  ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N), K.IsStrong g₁ ∧ K.IsStrong g₂ ∧
    (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧ g₁ c₁ = g₂ c₂

/-- A strong extension `N` of the model `M`, given by a strong embedding of `M` into `N`, together
with an element of `N`. -/
structure PointedExt (M : K.Model κ) where
  /-- The strong extension. -/
  N : K.Model κ
  /-- The embedding of `M`. -/
  emb : M ↪[L] N
  strong : K.IsStrong emb
  /-- The element of `N`. -/
  pt : N

/-- The set of all **Galois types** of single elements over the model `M`. A type is a class of
strong extensions of `M` with an element, for the equivalence relation that is generated by "the
elements have the same Galois type over `M`". With amalgamation this is an equivalence relation
itself. (Shelah, Definition II.1.9 and Observation II.1.11.) -/
def GaloisType (M : K.Model κ) : Type (u + 1) :=
  Quot fun p q : K.PointedExt κ M => K.SameType κ (⇑p.emb) p.pt (⇑q.emb) q.pt

/-- The class is **stable** in `κ`: there are at most `κ` Galois types over every model of
cardinality `κ`. (Shelah, Definition II.1.9.) -/
def Stable : Prop := ∀ M : K.Model κ, #(K.GaloisType κ M) ≤ Cardinal.lift.{u + 1} κ

/-! ### Limit models -/

/-- Let `S ≤ T` be substructures of `N`. The model `T` is **universal** over the model `S`: both
have cardinality `κ`, `T` is a strong extension of `S`, and every strong extension `P` of `S` of
cardinality `κ` has a strong embedding into `T` over `S`. (The article, Definition 2.2.) -/
def UniversalOver {N : Type u} [L.Structure N] (S T : L.Substructure N) : Prop :=
  S ≤ T ∧ K.Strong (S.comap T.subtype.toHom) ∧ #S = κ ∧ #T = κ ∧
    ∀ (P : K.Model κ) (f : S ↪[L] P), K.IsStrong f →
      ∃ g : P ↪[L] T, K.IsStrong g ∧ ∀ s : S, (g (f s) : N) = s

/-- The sequence `(S α)_{α < γ}` of strong substructures of `N` is a **universal chain** of models
of cardinality `κ`: every member is universal over the one before it. (The article, Definition
2.2.) -/
structure IsUniversalChain {N : Type u} [L.Structure N] (γ : Ordinal.{u})
    (S : Ordinal.{u} → L.Substructure N) : Prop where
  strong : ∀ α < γ, K.Strong (S α)
  card_eq : ∀ α < γ, #(S α) = κ
  mono : ∀ α β, α ≤ β → β < γ → S α ≤ S β
  universal : ∀ α, α + 1 < γ → K.UniversalOver κ (S α) (S (α + 1))

/-- The chain `(S α)_{α < γ}` is **continuous**: for every limit ordinal `β < γ`, the member `S β`
is the union of those before it. (The article, Definition 2.2.) -/
def IsContinuousChain {N : Type u} [L.Structure N] (γ : Ordinal.{u})
    (S : Ordinal.{u} → L.Substructure N) : Prop :=
  ∀ β < γ, Order.IsSuccLimit β → S β = ⨆ α : Set.Iio β, S α

/-- The structure `N` is a `(κ, δ)`-**limit model**: it is the last member of a continuous universal
chain `(S α)_{α ≤ δ}` of models of cardinality `κ`. (The article, Definition 2.4, where `δ` is a
limit ordinal less than `κ⁺`.) -/
def IsLimitModel (δ : Ordinal.{u}) (N : Type u) [L.Structure N] : Prop :=
  ∃ S : Ordinal.{u} → L.Substructure N,
    K.IsUniversalChain κ (δ + 1) S ∧ IsContinuousChain (δ + 1) S ∧ S δ = ⊤

/-- Let `f` be an embedding of `M` into `N`. The structure `N` is a `(κ, δ)`-**limit model over**
`M`: it is the last member of a continuous universal chain `(S α)_{α ≤ δ}` of models of cardinality
`κ` whose first member is the image of `M`. (The article, Definition 2.4.) -/
def IsLimitModelOver (δ : Ordinal.{u}) {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) : Prop :=
  ∃ S : Ordinal.{u} → L.Substructure N,
    K.IsUniversalChain κ (δ + 1) S ∧ IsContinuousChain (δ + 1) S ∧ S 0 = f.toHom.range ∧ S δ = ⊤

/-- **Uniqueness of limit models** in `κ`: any two limit models `N₁` and `N₂` over the same model
`M` are isomorphic over `M`, whatever their lengths `δ₁` and `δ₂` are. (Boney and Vasey, Definition
2.3.3 (2).) -/
def UniqueLimitModels : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂) (δ₁ δ₂ : Ordinal.{u}),
    Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
    δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
    K.IsLimitModelOver κ δ₁ f₁ → K.IsLimitModelOver κ δ₂ f₂ →
    ∃ e : N₁ ≃[L] N₂, ∀ m, e (f₁ m) = f₂ m

/-! ### Tameness -/

variable {κ} in
/-- The set of all Galois types of single elements over a subset `Z` of the model `M`. Such a type
is given by an element of a strong extension of `M`, as for `AEC.GaloisType`, but two elements
define the same type if they have the same Galois type over `Z`. -/
def TypeOver (M : K.Model κ) (Z : Set M) : Type (u + 1) :=
  Quot fun p q : K.PointedExt κ M =>
    K.SameType κ (fun z : Z => p.emb z) p.pt (fun z : Z => q.emb z) q.pt

variable {K κ} in
/-- The restriction `p ↾ Z` of a type `p` over `M` to a subset `Z` of `M`. -/
def GaloisType.restrict {M : K.Model κ} (p : K.GaloisType κ M) (Z : Set M) : K.TypeOver M Z :=
  Quot.map id (fun _ _ ⟨N, g₁, g₂, h₁, h₂, h, hc⟩ => ⟨N, g₁, g₂, h₁, h₂, fun z => h z, hc⟩) p

/-- The class is **`θ`-tame**: two types over a model `M` are equal if their restrictions to all
subsets of `M` of cardinality at most `θ` are equal. Here this is required only for models `M` of
cardinality `χ ≥ LS(K)`. (The article, Definition 2.1.) -/
def IsTame (θ : Cardinal.{u}) : Prop :=
  ∀ χ : Cardinal.{u}, K.LS ≤ χ → ∀ (M : K.Model χ) (p q : K.GaloisType χ M),
    (∀ Z : Set M, #Z ≤ θ → p.restrict Z = q.restrict Z) → p = q

/-! ### Splitting and superstability -/

/-- Let `B ≤ M` be strong substructures of `N`, and let `p` be the type of the element `c` of `N`
over `M`. The type `p` **`κ`-splits over** `B`: there are models `N₁` and `N₂` of cardinality `κ`
with `B ≤ N₁ ≤ M` and `B ≤ N₂ ≤ M` and an isomorphism `f` from `N₁` onto `N₂` over `B` such that
`f(p ↾ N₁) ≠ p ↾ N₂`. (The article, Definition 2.22.)

The type `f(p ↾ N₁)` over `N₂` is the type of `c` if `N₂` is embedded in `N` by the inverse of `f`.
So it is equal to `p ↾ N₂` if and only if there are strong embeddings `g₁` and `g₂` of `N` into one
model such that `g₁ x = g₂ (f x)` for all `x ∈ N₁` and `g₁ c = g₂ c`. -/
def Splits {N : Type u} [L.Structure N] (B M : L.Substructure N) (c : N) : Prop :=
  ∃ (N₁ N₂ : L.Substructure N) (f : N₁ ≃[L] N₂),
    (B ≤ N₁ ∧ N₁ ≤ M ∧ K.Strong N₁ ∧ #N₁ = κ) ∧ (B ≤ N₂ ∧ N₂ ≤ M ∧ K.Strong N₂ ∧ #N₂ = κ) ∧
    (∀ x : N₁, (x : N) ∈ B → (f x : N) = x) ∧
    ¬ K.SameType κ (fun x : N₁ => (x : N)) c (fun x : N₁ => (f x : N)) c

/-- The class is **superstable** in `κ`. (Boney and Vasey, Definition 2.3.1.) -/
structure IsSuperstable : Prop where
  LS_le : K.LS ≤ κ
  nonempty : Nonempty (K.Model κ)
  amalgamation : K.Amalgamation κ
  jointEmbedding : K.JointEmbedding κ
  noMaximalModels : K.NoMaximalModels κ
  stable : K.Stable κ
  /-- Let `(S α)_{α ≤ δ}` be a continuous universal chain of models of cardinality `κ`, where
  `δ < κ⁺` is a limit ordinal. For every type over `S δ` there is some `α < δ` such that the type
  does not `κ`-split over `S α`. -/
  exists_not_splits : ∀ δ : Ordinal.{u}, Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
    ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
      K.IsUniversalChain κ (δ + 1) S → IsContinuousChain (δ + 1) S →
      ∃ α < δ, ¬ K.Splits κ (S α) (S δ) c

/-- The **universal local character cardinal** `κ*_κ(K)` of non-splitting: the least regular
cardinal `χ ≤ κ` with the following property. Let `θ` be regular with `χ ≤ θ ≤ κ`, let
`(S α)_{α ≤ θ}` be a continuous universal chain, and let `p` be a type over `S θ` that is not
realized in `S θ`. Then there is some `α < θ` such that `p` does not `κ`-split over `S α`. (Boney
and VanDieren, Definition 2.1. They set the cardinal to `∞` if there is no such `χ`, and here it is
`0` in this case.) -/
noncomputable def splittingCardinal : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | χ.IsRegular ∧ χ ≤ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
      ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
        K.IsUniversalChain κ (θ.ord + 1) S → IsContinuousChain (θ.ord + 1) S → c ∉ S θ.ord →
        ∃ α < θ.ord, ¬ K.Splits κ (S α) (S θ.ord) c}

/-! ### Independence relations -/

/-- The substructures `B ≤ M` of `N` are strong, and `B`, `M` and `N` have cardinality `κ`. -/
structure IsTriple {N : Type u} [L.Structure N] (B M : L.Substructure N) : Prop where
  card_top : #N = κ
  le : B ≤ M
  strong_base : K.Strong B
  card_base : #B = κ
  strong : K.Strong M
  card_eq : #M = κ

/-- An **independence relation** on the models of cardinality `κ` is a relation between strong
substructures `B ≤ M` of `N` and elements `c` of `N`, all models of cardinality `κ`, with the
properties below. In the article it is written `c ⫝^N_B M`. (The article, Definition 2.12.) For
other `B`, `M` and `N` it does not matter whether `Indep B M c` is true. -/
structure IndependenceRelation where
  /-- The element `c` of `N` is independent from `M` over `B`. -/
  Indep : ∀ {N : Type u} [L.Structure N], L.Substructure N → L.Substructure N → N → Prop
  /-- Invariance under isomorphisms, and monotonicity in `N`: one can pass from `N` to a strong
  extension `N'` of `N`, and back. -/
  indep_map_iff : ∀ {N N' : Type u} [L.Structure N] [L.Structure N'] (f : N ↪[L] N')
    {B M : L.Substructure N} (c : N), K.IsStrong f → #N' = κ → K.IsTriple κ B M →
    (Indep (B.map f.toHom) (M.map f.toHom) (f c) ↔ Indep B M c)
  /-- Monotonicity in `M`. -/
  mono : ∀ {N : Type u} [L.Structure N] {B M M' : L.Substructure N} {c : N},
    K.IsTriple κ B M → K.IsTriple κ B M' → M' ≤ M → Indep B M c → Indep B M' c
  /-- Base monotonicity. -/
  base_mono : ∀ {N : Type u} [L.Structure N] {B B' M : L.Substructure N} {c : N},
    K.IsTriple κ B M → K.IsTriple κ B' M → B ≤ B' → Indep B M c → Indep B' M c

namespace IndependenceRelation

variable {K κ} (I : K.IndependenceRelation κ)

/-- **Uniqueness**: let `B ≤ M`. If two types over `M` do not fork over `B` and have the same
restriction to `B`, then they are equal. The two types are given by the elements `c₁` and `c₂` of
strong extensions `N₁` and `N₂` of `M`. (The article, Definition 2.15 (1).) -/
def Uniqueness : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂) (B : L.Substructure M)
    (c₁ : N₁) (c₂ : N₂), K.IsStrong f₁ → K.IsStrong f₂ → K.Strong B → #B = κ →
    I.Indep (B.map f₁.toHom) f₁.toHom.range c₁ → I.Indep (B.map f₂.toHom) f₂.toHom.range c₂ →
    K.SameType κ (fun b : B => f₁ b) c₁ (fun b : B => f₂ b) c₂ → K.SameType κ (⇑f₁) c₁ (⇑f₂) c₂

/-- **Extension**: let `B ≤ M ≤ M'`. Every type over `M` that does not fork over `B` extends to a
type over `M'` that does not fork over `B`. The first type is given by the element `c` of `N`, and
the second one by the element `c'` of `N'`. (The article, Definition 2.15 (2).) -/
def Extension : Prop :=
  ∀ (M M' N : K.Model κ) (i : M ↪[L] M') (f : M ↪[L] N) (B : L.Substructure M) (c : N),
    K.IsStrong i → K.IsStrong f → K.Strong B → #B = κ →
    I.Indep (B.map f.toHom) f.toHom.range c →
    ∃ (N' : K.Model κ) (g : M' ↪[L] N') (c' : N'), K.IsStrong g ∧
      K.SameType κ (⇑f) c (fun m => g (i m)) c' ∧
      I.Indep (B.map (g.comp i).toHom) g.toHom.range c'

/-- **Universal continuity**: let `(S α)_{α < θ}` be a universal chain of regular length `θ`. If the
restriction of a type over the union to `S α` does not fork over `S 0` for all `α < θ`, then the
type does not fork over `S 0`. (The article, Definition 2.15 (9) to (11).) -/
def UniversalContinuity : Prop :=
  ∀ θ : Cardinal.{u}, θ.IsRegular → θ ≤ κ →
    ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
      K.IsUniversalChain κ θ.ord S → (∀ α < θ.ord, I.Indep (S 0) (S α) c) →
      I.Indep (S 0) (⨆ α : Set.Iio θ.ord, S α) c

/-- **`θ`-local character**: let `(S α)_{α < θ}` be a universal chain. For every type over its union
there is some `α < θ` such that the type does not fork over `S α`. (The article, Definition
2.15 (5).) -/
def LocalCharacter (θ : Cardinal.{u}) : Prop :=
  ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N), K.IsUniversalChain κ θ.ord S →
    ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c

/-- **Non-forking amalgamation**: let `N₁` and `N₂` be strong extensions of `M`, and let `c₁ ∈ N₁`
and `c₂ ∈ N₂`. There are strong embeddings `f₁` and `f₂` over `M` of `N₁` and `N₂` into one model
such that `f₁ c₁` is independent from `f₂ [N₂]` over `M`, and `f₂ c₂` is independent from `f₁ [N₁]`
over `M`. (The article, Definition 2.15 (12).) -/
def NonforkingAmalgamation : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (i₁ : M ↪[L] N₁) (i₂ : M ↪[L] N₂) (c₁ : N₁) (c₂ : N₂),
    K.IsStrong i₁ → K.IsStrong i₂ →
    ∃ (N : K.Model κ) (f₁ : N₁ ↪[L] N) (f₂ : N₂ ↪[L] N), K.IsStrong f₁ ∧ K.IsStrong f₂ ∧
      (∀ m, f₁ (i₁ m) = f₂ (i₂ m)) ∧
      I.Indep (f₁.comp i₁).toHom.range f₂.toHom.range (f₁ c₁) ∧
      I.Indep (f₂.comp i₂).toHom.range f₁.toHom.range (f₂ c₂)

/-- **Hypothesis (H)**: the assumptions of Theorem 4.1 of the article on the class and on the
independence relation, without tameness. (The article, Hypothesis 4.2. It also contains the
condition `LS(K) ≤ κ`, which is a separate clause in the theorems below.) -/
structure SatisfiesH : Prop where
  stable : K.Stable κ
  amalgamation : K.Amalgamation κ
  jointEmbedding : K.JointEmbedding κ
  noMaximalModels : K.NoMaximalModels κ
  uniqueness : I.Uniqueness
  extension : I.Extension
  universalContinuity : I.UniversalContinuity
  /-- There is a regular `χ < κ⁺` such that the relation has `θ`-local character for all regular
  `θ` with `χ ≤ θ < κ⁺`. -/
  localCharacter : ∃ χ : Cardinal.{u}, χ.IsRegular ∧ χ ≤ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ → I.LocalCharacter θ

/-- The **local character cardinal** `κ_*`: the least infinite cardinal `χ ≤ κ` with the following
property. Let `θ` be regular with `χ ≤ θ < κ⁺`, and let `(S α)_{α < θ}` be a continuous universal
chain. For every type over its union there is some `α < θ` such that the type does not fork over
`S α`. Under Hypothesis (H) there is such a cardinal. (The article, Definition 2.36 (3).) -/
noncomputable def localCharacterCardinal : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ χ ≤ κ ∧ ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
    ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
      K.IsUniversalChain κ θ.ord S → IsContinuousChain θ.ord S →
      ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c}

end IndependenceRelation

end AEC

end FirstOrder.Language

/-! ### The theorems -/

open FirstOrder FirstOrder.Language Cardinal Ordinal

namespace P0083

/-- **A class in which all limit models are isomorphic.** Let `μ` be a regular cardinal, and let `κ`
be an infinite cardinal with `κ ^ μ = κ`. There are an abstract elementary class `K` with
Löwenheim–Skolem number `κ` and an independence relation `I` on its models of cardinality `κ` with
the following properties.

1. There are models of cardinality `κ`, Hypothesis (H) holds, and `I` has non-forking amalgamation.
2. The local character cardinal of `I` is `μ⁺`.
3. Over every model `M` of cardinality `κ` there is a `(κ, δ)`-limit model for every limit ordinal
   `δ < κ⁺`. Any two limit models over the same model `M` are isomorphic over `M`.
4. Any two limit models of cardinality `κ` are isomorphic, whatever their lengths `δ₁` and `δ₂` are.
5. The class is not `θ`-tame for any cardinal `θ < κ`. -/
theorem exists_limitModels_all_isomorphic (μ κ : Cardinal.{u}) (hμ : μ.IsRegular) (h0 : ℵ₀ ≤ κ)
    (hκ : κ ^ μ = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
      K.LS = κ ∧ Nonempty (K.Model κ) ∧ I.SatisfiesH ∧ I.NonforkingAmalgamation ∧
      I.localCharacterCardinal = Order.succ μ ∧
      (∀ (M : K.Model κ) (δ : Ordinal.{u}), Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f) ∧
      K.UniqueLimitModels κ ∧
      (∀ (δ₁ δ₂ : Ordinal.{u}) (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
        Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
        K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → Nonempty (N₁ ≃[L] N₂)) ∧
      ∀ θ < κ, ¬ K.IsTame θ := by
  sorry

/-- **The answer to Problem 4.15 is no.** The following statement is false. Let `K` be an abstract
elementary class, let `κ ≥ LS(K)`, and let `I` be an independence relation on the models of
cardinality `κ` such that Hypothesis (H) holds. Let `δ₁` and `δ₂` be limit ordinals less than `κ⁺`
such that `cf(δ₁)` is less than the local character cardinal of `I` and different from `cf(δ₂)`.
Then no `(κ, δ₁)`-limit model is isomorphic to a `(κ, δ₂)`-limit model.

This follows from the first theorem with `μ = ℵ₀`, `κ = 2 ^ ℵ₀`, `δ₁ = ω` and `δ₂ = ω₁`. -/
theorem not_forall_short_limitModels_not_isomorphic :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
        K.LS ≤ κ → I.SatisfiesH →
        ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
          δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
          δ₁.cof < I.localCharacterCardinal → δ₁.cof ≠ δ₂.cof →
          ∀ (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
            K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → IsEmpty (N₁ ≃[L] N₂) := by
  sorry

/-- **The hypothesis on `κ` in the first theorem is necessary.** Let `I` be an independence relation
on the models of cardinality `κ` of an abstract elementary class such that Hypothesis (H) holds. Let
`μ` be a regular cardinal less than the local character cardinal of `I`. Then `κ ^ μ = κ`. (The
condition `LS(K) ≤ κ` is not needed.) -/
theorem power_eq_self_of_lt_localCharacterCardinal {L : Language.{u, u}} {K : L.AEC}
    {κ : Cardinal.{u}} {I : K.IndependenceRelation κ} (hI : I.SatisfiesH) {μ : Cardinal.{u}}
    (hμ : μ.IsRegular) (h : μ < I.localCharacterCardinal) : κ ^ μ = κ := by
  sorry

/-- **For which lengths there is a counterexample.** Let `κ` be an infinite cardinal, and let `δ₁`
and `δ₂` be limit ordinals less than `κ⁺`. The following are equivalent.

1. There are an abstract elementary class `K` with `LS(K) ≤ κ` and an independence relation on its
   models of cardinality `κ` such that Hypothesis (H) holds, `cf(δ₁)` is less than the local
   character cardinal, and some `(κ, δ₁)`-limit model is isomorphic to some `(κ, δ₂)`-limit model.
2. `κ ^ cf(δ₁) = κ`.

If `cf(δ₁) ≠ cf(δ₂)`, then such a class is a counterexample to the statement in the second
theorem. -/
theorem exists_isomorphic_short_limitModels_iff {κ : Cardinal.{u}} (h0 : ℵ₀ ≤ κ)
    {δ₁ δ₂ : Ordinal.{u}} (h₁ : Order.IsSuccLimit δ₁) (h₂ : Order.IsSuccLimit δ₂)
    (h₁' : δ₁ < (Order.succ κ).ord) (h₂' : δ₂ < (Order.succ κ).ord) :
    (∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ) (N₁ N₂ : K.Model κ),
      K.LS ≤ κ ∧ I.SatisfiesH ∧ δ₁.cof < I.localCharacterCardinal ∧
      K.IsLimitModel κ δ₁ N₁ ∧ K.IsLimitModel κ δ₂ N₂ ∧ Nonempty (N₁ ≃[L] N₂)) ↔
      κ ^ δ₁.cof = κ := by
  sorry

/-- **Uniqueness of limit models without superstability.** Let `μ` be a regular cardinal, and let
`κ` be an infinite cardinal with `κ ^ μ = κ`. There is an abstract elementary class `K` with
Löwenheim–Skolem number `κ` that is stable in `κ`, and whose models of cardinality `κ` exist and
have amalgamation, joint embedding and no maximal models, with the following properties.

1. Over every model `M` of cardinality `κ` there is a `(κ, δ)`-limit model for every limit ordinal
   `δ < κ⁺`. The class has uniqueness of limit models in `κ`, but it is not superstable in `κ`.
2. For every regular `α ≤ κ`, the `(κ, α)`-limit models are isomorphic to the `(κ, κ)`-limit models.
   But the universal local character cardinal `κ*_κ(K)` of non-splitting is `μ⁺`. -/
theorem exists_uniqueLimitModels_not_isSuperstable (μ κ : Cardinal.{u}) (hμ : μ.IsRegular)
    (h0 : ℵ₀ ≤ κ) (hκ : κ ^ μ = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC), K.LS = κ ∧ K.Stable κ ∧ Nonempty (K.Model κ) ∧
      K.Amalgamation κ ∧ K.JointEmbedding κ ∧ K.NoMaximalModels κ ∧
      (∀ (M : K.Model κ) (δ : Ordinal.{u}), Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f) ∧
      K.UniqueLimitModels κ ∧ ¬ K.IsSuperstable κ ∧
      (∀ α : Cardinal.{u}, α.IsRegular → α ≤ κ → ∀ N₁ N₂ : K.Model κ,
        K.IsLimitModel κ α.ord N₁ → K.IsLimitModel κ κ.ord N₂ → Nonempty (N₁ ≃[L] N₂)) ∧
      K.splittingCardinal κ = Order.succ μ := by
  sorry

/-- **The answer to the question of Boney and Vasey is no.** The following statement is false. Let
`K` be an abstract elementary class, and let `κ ≥ LS(K)`. Suppose that the class of models of
cardinality `κ` is not empty and has amalgamation, joint embedding and no maximal models, and that
`K` is stable in `κ`. Then `K` has uniqueness of limit models in `κ` if and only if `K` is
superstable in `κ`. -/
theorem not_forall_uniqueLimitModels_iff_isSuperstable :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC), K.LS ≤ κ → Nonempty (K.Model κ) →
      K.Amalgamation κ → K.JointEmbedding κ → K.NoMaximalModels κ → K.Stable κ →
      (K.UniqueLimitModels κ ↔ K.IsSuperstable κ) := by
  sorry

end P0083
