module

public import Mathlib.ModelTheory.Substructures
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Abstract elementary classes

Abstract elementary classes, Galois types of single elements, limit models, and independence
relations on the models of one cardinality `κ`, as in Beard and Mazari-Armida, *On the spectrum of
limit models* (arXiv:2503.11605).

## Definitions

* `FirstOrder.Language.AEC L`: an abstract elementary class (Shelah) of `L`-structures. All
  structures live in one universe. The relation "`S` is a strong substructure of `N`" is a predicate
  `K.Strong S` on the substructures `S` of a structure `N`. So chains are chains of substructures of
  one structure, and no direct limits are needed.
* `AEC.LS`: the Löwenheim–Skolem number.
* `AEC.IsStrong f`: the embedding `f` is strong.
* `AEC.Model κ`: the models of cardinality `κ` in the class.
* `AEC.Amalgamation κ`, `AEC.JointEmbedding κ`, `AEC.NoMaximalModels κ`, `AEC.Stable κ`: the usual
  properties of the class of models of cardinality `κ`.
* `AEC.SameType κ f₁ c₁ f₂ c₂`: the elements `c₁` and `c₂` have the same Galois type over a set `Z`
  that is mapped to the two models by `f₁` and `f₂`.
* `AEC.IsUniversalChain`, `AEC.IsContinuousChain`, `AEC.IsLimitModel κ δ N`: the structure `N` is a
  `(κ, δ)`-limit model.
* `AEC.IndependenceRelation κ`: an independence relation on the models of cardinality `κ`, with the
  properties `Uniqueness`, `Extension`, `UniversalContinuity`, `LocalCharacter θ`.
* `AEC.IndependenceRelation.SatisfiesH`: Hypothesis 4.2 of Beard and Mazari-Armida, without the
  condition `κ ≥ LS(K)`.
* `AEC.IndependenceRelation.localCharacterCardinal`: the universal local character cardinal `κ_*`.

A Galois type over `M` is the type of an element `c` of some strong extension `N` of `M`. Whether
the type of `c` over `M` forks over `B` does not depend on the choice of `N` and `c`, by invariance
and monotonicity (`AEC.IndependenceRelation.indep_iff_of_sameType`). So all properties of
independence relations are stated for `N` and `c`.

The form of three definitions differs from the usual one. The two axioms on chains are stated for
all chains, not only for continuous chains; this follows from the usual axioms by induction on the
length. Galois types are compared in common extensions of cardinality `κ`, which is no restriction
if `κ ≥ LS(K)`. Universal continuity and local character are required only for regular lengths
`θ ≤ κ`; if `K` has no maximal models in `κ`, then a model of cardinality `κ` contains no universal
chain of greater length.
-/

@[expose] public section

universe u

open Cardinal

namespace FirstOrder.Language

/-- An *abstract elementary class* (Shelah): a class of `L`-structures, closed under isomorphisms,
together with a relation of strong substructure. -/
structure AEC (L : Language.{u, u}) where
  /-- The structure `M` belongs to the class. -/
  Mem : ∀ (M : Type u) [L.Structure M], Prop
  /-- The substructure `S` of `N` is a strong substructure of `N`. -/
  Strong : ∀ {N : Type u} [L.Structure N], L.Substructure N → Prop
  mem_of_equiv : ∀ {M N : Type u} [L.Structure M] [L.Structure N], (M ≃[L] N) → Mem M → Mem N
  strong_map_equiv : ∀ {M N : Type u} [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    {S : L.Substructure M}, Strong S → Strong (S.map e.toHom)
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
  /-- The union `N` of a chain of models is in the class, and it is a strong extension of all
  members of the chain. -/
  strong_of_chain : ∀ {N : Type u} [L.Structure N] {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι] (S : ι → L.Substructure N), Monotone S →
    (∀ i j, i ≤ j → Strong ((S i).comap (S j).subtype.toHom)) → ⨆ i, S i = ⊤ → ∀ i, Strong (S i)
  /-- Smoothness: if all members of a chain are strong in `N`, then so is the union. -/
  iSup_strong : ∀ {N : Type u} [L.Structure N] {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    [Nonempty ι] (S : ι → L.Substructure N), Monotone S → (∀ i, Strong (S i)) → Strong (⨆ i, S i)
  /-- The Löwenheim–Skolem axiom. -/
  exists_lowenheimSkolem : ∃ χ : Cardinal.{u}, ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
    ∀ (N : Type u) [L.Structure N], Mem N → ∀ Z : Set N,
      ∃ S : L.Substructure N, Z ⊆ S ∧ Strong S ∧ #S ≤ #Z + χ

namespace AEC

variable {L : Language.{u, u}} (K : L.AEC) (κ : Cardinal.{u})

/-- The *Löwenheim–Skolem number* of the class: the least infinite cardinal `χ`, not smaller than
the cardinality of the vocabulary, such that every subset `Z` of a model lies in a strong
substructure with at most `|Z| + χ` elements. -/
noncomputable def LS : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
    ∀ (N : Type u) [L.Structure N], K.Mem N → ∀ Z : Set N,
      ∃ S : L.Substructure N, Z ⊆ S ∧ K.Strong S ∧ #S ≤ #Z + χ}

/-- A *strong embedding*: an isomorphism onto a strong substructure. -/
def IsStrong {M N : Type u} [L.Structure M] [L.Structure N] (f : M ↪[L] N) : Prop :=
  K.Strong f.toHom.range

/-- The models of cardinality `κ` in the class. -/
structure Model where
  /-- The underlying set. -/
  carrier : Type u
  [str : L.Structure carrier]
  mem : K.Mem carrier
  card_eq : #carrier = κ

attribute [instance] Model.str

instance : CoeSort (K.Model κ) (Type u) := ⟨Model.carrier⟩

/-- Amalgamation in `κ`. -/
def Amalgamation : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂), K.IsStrong f₁ → K.IsStrong f₂ →
    ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N),
      K.IsStrong g₁ ∧ K.IsStrong g₂ ∧ ∀ m, g₁ (f₁ m) = g₂ (f₂ m)

/-- Joint embedding in `κ`. -/
def JointEmbedding : Prop :=
  ∀ N₁ N₂ : K.Model κ, ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N),
    K.IsStrong g₁ ∧ K.IsStrong g₂

/-- Every model of cardinality `κ` has a proper strong extension of cardinality `κ`. -/
def NoMaximalModels : Prop :=
  ∀ M : K.Model κ, ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsStrong f ∧ ¬ Function.Surjective f

/-- The elements `c₁ ∈ N₁` and `c₂ ∈ N₂` have the same *Galois type* over `Z`, where `Z` is mapped
to `N₁` and `N₂` by `f₁` and `f₂`: there are strong embeddings of `N₁` and `N₂` into one model of
cardinality `κ` that agree on `Z` and map `c₁` and `c₂` to the same element. -/
def SameType {Z : Type*} {N₁ N₂ : Type u} [L.Structure N₁] [L.Structure N₂]
    (f₁ : Z → N₁) (c₁ : N₁) (f₂ : Z → N₂) (c₂ : N₂) : Prop :=
  ∃ (N : K.Model κ) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N), K.IsStrong g₁ ∧ K.IsStrong g₂ ∧
    (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧ g₁ c₁ = g₂ c₂

/-- A strong extension of `M` of cardinality `κ` with a distinguished element. -/
structure PointedExt (M : K.Model κ) where
  /-- The strong extension. -/
  N : K.Model κ
  /-- The embedding of `M`. -/
  emb : M ↪[L] N
  strong : K.IsStrong emb
  /-- The distinguished element. -/
  pt : N

/-- The *Galois types* over `M` of single elements. If the class has amalgamation in `κ`, then
"having the same type" is an equivalence relation, and so two elements define the same Galois type
if and only if they have the same type (`AEC.galoisType_mk_eq_iff`). -/
def GaloisType (M : K.Model κ) : Type (u + 1) :=
  Quot fun p q : K.PointedExt κ M => K.SameType κ (⇑p.emb) p.pt (⇑q.emb) q.pt

/-- The class is *stable* in `κ` (for Galois types): there are at most `κ` types over every model of
cardinality `κ`. -/
def Stable : Prop := ∀ M : K.Model κ, #(K.GaloisType κ M) ≤ Cardinal.lift.{u + 1} κ

/-- For substructures `S` and `T` of `N`: both are models of cardinality `κ`, `T` is a strong
extension of `S`, and `T` is *universal* over `S`, that is, every strong extension `P` of `S` of
cardinality `κ` has a strong embedding into `T` over `S`. -/
def UniversalOver {N : Type u} [L.Structure N] (S T : L.Substructure N) : Prop :=
  S ≤ T ∧ K.Strong (S.comap T.subtype.toHom) ∧ #S = κ ∧ #T = κ ∧
    ∀ (P : K.Model κ) (f : S ↪[L] P), K.IsStrong f →
      ∃ g : P ↪[L] T, K.IsStrong g ∧ ∀ s : S, (g (f s) : N) = s

/-- The sequence `(S α)_{α < γ}` is a *universal chain* of models of cardinality `κ`. Its members
are strong substructures of `N`. -/
structure IsUniversalChain {N : Type u} [L.Structure N] (γ : Ordinal.{u})
    (S : Ordinal.{u} → L.Substructure N) : Prop where
  strong : ∀ α < γ, K.Strong (S α)
  card_eq : ∀ α < γ, #(S α) = κ
  mono : ∀ α β, α ≤ β → β < γ → S α ≤ S β
  universal : ∀ α, α + 1 < γ → K.UniversalOver κ (S α) (S (α + 1))

/-- The chain `(S α)_{α < γ}` is *continuous*. -/
def IsContinuousChain {N : Type u} [L.Structure N] (γ : Ordinal.{u})
    (S : Ordinal.{u} → L.Substructure N) : Prop :=
  ∀ β < γ, Order.IsSuccLimit β → S β = ⨆ α : Set.Iio β, S α

/-- The structure `N` is a `(κ, δ)`-*limit model*: it is the last member of a continuous universal
chain `(S α)_{α ≤ δ}` of models of cardinality `κ`. -/
def IsLimitModel (δ : Ordinal.{u}) (N : Type u) [L.Structure N] : Prop :=
  ∃ S : Ordinal.{u} → L.Substructure N,
    K.IsUniversalChain κ (δ + 1) S ∧ IsContinuousChain (δ + 1) S ∧ S δ = ⊤

/-- The substructures `B ≤ M` of `N` are strong, and `B`, `M`, `N` are models of cardinality `κ`. -/
structure IsTriple {N : Type u} [L.Structure N] (B M : L.Substructure N) : Prop where
  card_top : #N = κ
  le : B ≤ M
  strong_base : K.Strong B
  card_base : #B = κ
  strong : K.Strong M
  card_eq : #M = κ

/-- An *independence relation* on the models of cardinality `κ` (Beard and Mazari-Armida, Definition
2.12). The proposition `Indep B M c`, for substructures `B ≤ M` of `N` and `c ∈ N`, is `c ⫝^N_B M`.
Its value matters only if `B`, `M`, `N` are models of cardinality `κ` and `B`, `M` are strong in
`N`. -/
structure IndependenceRelation where
  /-- The element `c` of `N` is independent from `M` over `B`. -/
  Indep : ∀ {N : Type u} [L.Structure N], L.Substructure N → L.Substructure N → N → Prop
  /-- Invariance under isomorphisms, and monotonicity in `N` in both directions. -/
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

/-- *Uniqueness*: if two types over `M` do not fork over `B` and have the same restriction to `B`,
then they are equal. -/
def Uniqueness : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂) (B : L.Substructure M)
    (c₁ : N₁) (c₂ : N₂), K.IsStrong f₁ → K.IsStrong f₂ → K.Strong B → #B = κ →
    I.Indep (B.map f₁.toHom) f₁.toHom.range c₁ → I.Indep (B.map f₂.toHom) f₂.toHom.range c₂ →
    K.SameType κ (fun b : B => f₁ b) c₁ (fun b : B => f₂ b) c₂ → K.SameType κ (⇑f₁) c₁ (⇑f₂) c₂

/-- *Extension*: for `B ≤ M ≤ M'`, every type over `M` that does not fork over `B` extends to a type
over `M'` that does not fork over `B`. -/
def Extension : Prop :=
  ∀ (M M' N : K.Model κ) (i : M ↪[L] M') (f : M ↪[L] N) (B : L.Substructure M) (c : N),
    K.IsStrong i → K.IsStrong f → K.Strong B → #B = κ →
    I.Indep (B.map f.toHom) f.toHom.range c →
    ∃ (N' : K.Model κ) (g : M' ↪[L] N') (c' : N'), K.IsStrong g ∧
      K.SameType κ (⇑f) c (fun m => g (i m)) c' ∧
      I.Indep (B.map (g.comp i).toHom) g.toHom.range c'

/-- *Universal continuity*: let `(S α)_{α < θ}` be a universal chain of regular length `θ < κ⁺`. If
the restrictions of a type over the union to all members of the chain do not fork over `S 0`, then
the type does not fork over `S 0`. -/
def UniversalContinuity : Prop :=
  ∀ θ : Cardinal.{u}, θ.IsRegular → θ ≤ κ →
    ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
      K.IsUniversalChain κ θ.ord S → (∀ α < θ.ord, I.Indep (S 0) (S α) c) →
      I.Indep (S 0) (⨆ α : Set.Iio θ.ord, S α) c

/-- `θ`-*local character*: every type over the union of a universal chain `(S α)_{α < θ}` does not
fork over some member of the chain. -/
def LocalCharacter (θ : Cardinal.{u}) : Prop :=
  ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N), K.IsUniversalChain κ θ.ord S →
    ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c

/-- Hypothesis 4.2 of Beard and Mazari-Armida, called (H) in the paper on P0083, without the
condition `κ ≥ LS(K)`, which is a separate hypothesis of the theorems. -/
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

/-- The *universal local character cardinal* `κ_*` (Beard and Mazari-Armida, Definition 2.36): the
least infinite cardinal `χ ≤ κ` such that, for all regular `θ` with `χ ≤ θ < κ⁺`, every type over
the union of a continuous universal chain of length `θ` does not fork over some member of the chain.
Under Hypothesis (H) there is such a cardinal (`SatisfiesH.localCharacterCardinal_spec`). -/
noncomputable def localCharacterCardinal : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ χ ≤ κ ∧ ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
    ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
      K.IsUniversalChain κ θ.ord S → IsContinuousChain θ.ord S →
      ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c}

variable {I} in
/-- Under Hypothesis (H) the cardinal `κ_*` is infinite and at most `κ`, and it has the property in
its definition. -/
theorem SatisfiesH.localCharacterCardinal_spec (h : I.SatisfiesH) :
    ℵ₀ ≤ I.localCharacterCardinal ∧ I.localCharacterCardinal ≤ κ ∧
      ∀ θ : Cardinal.{u}, θ.IsRegular → I.localCharacterCardinal ≤ θ → θ ≤ κ →
        ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
          K.IsUniversalChain κ θ.ord S → IsContinuousChain θ.ord S →
          ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c := by
  obtain ⟨χ, hχ, hχκ, hl⟩ := h.localCharacter
  exact csInf_mem (s := {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ χ ≤ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
      ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
        K.IsUniversalChain κ θ.ord S → IsContinuousChain θ.ord S →
        ∃ α < θ.ord, I.Indep (S α) (⨆ β : Set.Iio θ.ord, S β) c})
    ⟨χ, hχ.aleph0_le, hχκ, fun θ hθ h1 h2 N S c hS _ => hl θ hθ h1 h2 N S c hS⟩

end IndependenceRelation

/-! ### Basic lemmas -/

section Lemmas

variable {K κ} {M N P : Type u} [L.Structure M] [L.Structure N] [L.Structure P]

theorem aleph0_le_LS : ℵ₀ ≤ K.LS :=
  (csInf_mem (s := {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
    ∀ (N : Type u) [L.Structure N], K.Mem N → ∀ Z : Set N,
      ∃ S : L.Substructure N, Z ⊆ S ∧ K.Strong S ∧ #S ≤ #Z + χ}) K.exists_lowenheimSkolem).1

theorem isStrong_subtype_iff {S : L.Substructure N} : K.IsStrong S.subtype ↔ K.Strong S := by
  rw [IsStrong, Substructure.range_subtype]

theorem isStrong_equiv (e : M ≃[L] N) (h : K.Mem M) : K.IsStrong e.toEmbedding := by
  have : e.toEmbedding.toHom.range = ⊤ := by
    ext x
    simp
  rw [IsStrong, this]
  exact K.strong_top (K.mem_of_equiv e h)

theorem IsStrong.mem_right {f : M ↪[L] N} (h : K.IsStrong f) : K.Mem N := K.mem_of_strong h

theorem IsStrong.mem_left {f : M ↪[L] N} (h : K.IsStrong f) : K.Mem M :=
  K.mem_of_equiv f.equivRange.symm (K.mem_coe_of_strong h)

theorem IsStrong.comp {g : N ↪[L] P} {f : M ↪[L] N} (hg : K.IsStrong g) (hf : K.IsStrong f) :
    K.IsStrong (g.comp f) := by
  have h := K.strong_trans (K.strong_map_equiv g.equivRange hf) hg
  have : (f.toHom.range.map g.equivRange.toHom).map g.toHom.range.subtype.toHom =
      (g.comp f).toHom.range := by
    ext x
    simp [Substructure.mem_map]
  rwa [this] at h

theorem IsStrong.of_comp {g : N ↪[L] P} {f : M ↪[L] N} (hg : K.IsStrong g)
    (h : K.IsStrong (g.comp f)) : K.IsStrong f := by
  have hle : (g.comp f).toHom.range ≤ g.toHom.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩
  have h' := K.strong_map_equiv g.equivRange.symm (K.coherence hle h hg)
  have : ((g.comp f).toHom.range.comap g.toHom.range.subtype.toHom).map g.equivRange.symm.toHom =
      f.toHom.range := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz⟩, rfl⟩
      have : y = g.equivRange (f z) := Subtype.ext hz.symm
      exact ⟨z, by simp [this]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨g.equivRange (f z), ⟨z, rfl⟩, by simp⟩
  rwa [this] at h'

theorem isStrong_comp_iff {g : N ↪[L] P} {f : M ↪[L] N} (hg : K.IsStrong g) :
    K.IsStrong (g.comp f) ↔ K.IsStrong f :=
  ⟨hg.of_comp, hg.comp⟩

/-- For a strong embedding `f`, a substructure is strong if and only if its image is strong. -/
theorem strong_map_iff {f : M ↪[L] N} (hf : K.IsStrong f) {S : L.Substructure M} :
    K.Strong (S.map f.toHom) ↔ K.Strong S := by
  have : S.map f.toHom = (f.comp S.subtype).toHom.range := by
    ext x
    simp [Substructure.mem_map]
  rw [this, ← isStrong_subtype_iff (S := S), ← isStrong_comp_iff hf, IsStrong]

theorem IsStrong.codRestrict {f : M ↪[L] N} (hf : K.IsStrong f) {T : L.Substructure N}
    (hT : K.Strong T) (h : ∀ c, f c ∈ T) : K.IsStrong (f.codRestrict T h) := by
  refine IsStrong.of_comp (isStrong_subtype_iff.2 hT) ?_
  rwa [Embedding.subtype_comp_codRestrict]

theorem SameType.refl {Z : Type*} {N : K.Model κ} (f : Z → N) (c : N) :
    K.SameType κ f c f c :=
  have h := isStrong_equiv (Equiv.refl L N) N.mem
  ⟨N, _, _, h, h, fun _ => rfl, rfl⟩

theorem SameType.symm {Z : Type*} {f₁ : Z → M} {c₁ : M} {f₂ : Z → N} {c₂ : N}
    (h : K.SameType κ f₁ c₁ f₂ c₂) : K.SameType κ f₂ c₂ f₁ c₁ := by
  obtain ⟨W, g₁, g₂, h₁, h₂, hz, hc⟩ := h
  exact ⟨W, g₂, g₁, h₂, h₁, fun z => (hz z).symm, hc.symm⟩

/-- If the images of two elements under strong embeddings have the same type, then so have the
elements. -/
theorem SameType.of_comp {Z : Type*} {N₁ N₂ V₁ V₂ : Type u} [L.Structure N₁] [L.Structure N₂]
    [L.Structure V₁] [L.Structure V₂] {f₁ : Z → N₁} {c₁ : N₁} {f₂ : Z → N₂} {c₂ : N₂}
    {h₁ : N₁ ↪[L] V₁} {h₂ : N₂ ↪[L] V₂} (hh₁ : K.IsStrong h₁) (hh₂ : K.IsStrong h₂)
    (h : K.SameType κ (fun z => h₁ (f₁ z)) (h₁ c₁) (fun z => h₂ (f₂ z)) (h₂ c₂)) :
    K.SameType κ f₁ c₁ f₂ c₂ := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩ := h
  exact ⟨W, g₁.comp h₁, g₂.comp h₂, hg₁.comp hh₁, hg₂.comp hh₂, hz, hc⟩

/-- With amalgamation, having the same type is preserved by strong embeddings. -/
theorem SameType.comp (hAP : K.Amalgamation κ) {Z : Type*} {N₁ N₂ V₁ V₂ : K.Model κ}
    {f₁ : Z → N₁} {c₁ : N₁} {f₂ : Z → N₂} {c₂ : N₂} {h₁ : N₁ ↪[L] V₁} {h₂ : N₂ ↪[L] V₂}
    (hh₁ : K.IsStrong h₁) (hh₂ : K.IsStrong h₂) (h : K.SameType κ f₁ c₁ f₂ c₂) :
    K.SameType κ (fun z => h₁ (f₁ z)) (h₁ c₁) (fun z => h₂ (f₂ z)) (h₂ c₂) := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩ := h
  obtain ⟨W₁, p, q, hp, hq, hpq⟩ := hAP N₁ W V₁ g₁ h₁ hg₁ hh₁
  obtain ⟨W₂, p', q', hp', hq', hpq'⟩ := hAP N₂ W₁ V₂ (p.comp g₂) h₂ (hp.comp hg₂) hh₂
  refine ⟨W₂, p'.comp q, q', hp'.comp hq, hq', fun z => ?_, ?_⟩
  · rw [Embedding.comp_apply, ← hpq, hz, ← hpq', Embedding.comp_apply]
  · rw [Embedding.comp_apply, ← hpq, hc, ← hpq', Embedding.comp_apply]

/-- With amalgamation, "having the same type" is a transitive relation. -/
theorem SameType.trans (hAP : K.Amalgamation κ) {Z : Type*} {N₁ N₂ N₃ : K.Model κ} {f₁ : Z → N₁}
    {c₁ : N₁} {f₂ : Z → N₂} {c₂ : N₂} {f₃ : Z → N₃} {c₃ : N₃} (h : K.SameType κ f₁ c₁ f₂ c₂)
    (h' : K.SameType κ f₂ c₂ f₃ c₃) : K.SameType κ f₁ c₁ f₃ c₃ := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩ := h
  obtain ⟨W', g₂', g₃, hg₂', hg₃, hz', hc'⟩ := h'
  obtain ⟨V, p, q, hp, hq, hpq⟩ := hAP N₂ W W' g₂ g₂' hg₂ hg₂'
  refine ⟨V, p.comp g₁, q.comp g₃, hp.comp hg₁, hq.comp hg₃, fun z => ?_, ?_⟩
  · rw [Embedding.comp_apply, Embedding.comp_apply, hz, hpq, hz']
  · rw [Embedding.comp_apply, Embedding.comp_apply, hc, hpq, hc']

/-- With amalgamation, two elements of strong extensions of `M` define the same Galois type if and
only if they have the same type over `M` in the sense of `AEC.SameType`. -/
theorem galoisType_mk_eq_iff (hAP : K.Amalgamation κ) {M : K.Model κ} {p q : K.PointedExt κ M} :
    (Quot.mk _ p : K.GaloisType κ M) = Quot.mk _ q ↔
      K.SameType κ (⇑p.emb) p.pt (⇑q.emb) q.pt := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | rel _ _ h => exact h
  | refl p => exact .refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans hAP ih'

/-- Whether the type of an element over `M` forks over `B` depends only on the type. -/
theorem IndependenceRelation.indep_iff_of_sameType (I : K.IndependenceRelation κ)
    {M N₁ N₂ : K.Model κ} {f₁ : M ↪[L] N₁} {f₂ : M ↪[L] N₂} (hf₁ : K.IsStrong f₁)
    (hf₂ : K.IsStrong f₂) {B : L.Substructure M} (hB : K.Strong B) (hB' : #B = κ) {c₁ : N₁}
    {c₂ : N₂} (h : K.SameType κ (⇑f₁) c₁ (⇑f₂) c₂) :
    I.Indep (B.map f₁.toHom) f₁.toHom.range c₁ ↔ I.Indep (B.map f₂.toHom) f₂.toHom.range c₂ := by
  obtain ⟨W, g₁, g₂, hg₁, hg₂, hz, hc⟩ := h
  have key : ∀ {N : K.Model κ} {f : M ↪[L] N}, K.IsStrong f →
      K.IsTriple κ (B.map f.toHom) f.toHom.range := fun {N f} hf =>
    { card_top := N.card_eq
      le := by
        rintro _ ⟨x, -, rfl⟩
        exact ⟨x, rfl⟩
      strong_base := (strong_map_iff hf).2 hB
      card_base := (Cardinal.mk_congr (f.substructureEquivMap B).toEquiv).symm.trans hB'
      strong := hf
      card_eq := (Cardinal.mk_congr f.equivRange.toEquiv).symm.trans M.card_eq }
  rw [← I.indep_map_iff g₁ c₁ hg₁ W.card_eq (key hf₁),
    ← I.indep_map_iff g₂ c₂ hg₂ W.card_eq (key hf₂), hc]
  have h1 : (B.map f₁.toHom).map g₁.toHom = (B.map f₂.toHom).map g₂.toHom := by
    ext x
    simp only [Substructure.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, hm, rfl⟩, (hz m).symm⟩
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, hm, rfl⟩, hz m⟩
  have h2 : f₁.toHom.range.map g₁.toHom = f₂.toHom.range.map g₂.toHom := by
    ext x
    simp only [Substructure.mem_map]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, (hz m).symm⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨_, ⟨m, rfl⟩, hz m⟩
  rw [h1, h2]

theorem mem_iSup_Iio {S : Ordinal.{u} → L.Substructure N} {β : Ordinal.{u}} (h0 : β ≠ 0)
    (mono : ∀ α γ, α ≤ γ → γ < β → S α ≤ S γ) {x : N} :
    x ∈ (⨆ α : Set.Iio β, S α) ↔ ∃ α < β, x ∈ S α := by
  have : Nonempty (Set.Iio β) := ⟨⟨0, pos_iff_ne_zero.2 h0⟩⟩
  have hd : Directed (· ≤ ·) fun α : Set.Iio β => S α :=
    Monotone.directed_le fun α γ h => mono α γ h γ.2
  rw [Substructure.mem_iSup_of_directed hd]
  exact ⟨fun ⟨α, h⟩ => ⟨α, α.2, h⟩, fun ⟨α, hα, h⟩ => ⟨⟨α, hα⟩, h⟩⟩

/-- Smoothness for chains that are indexed by ordinals. -/
theorem strong_iSup_Iio {S : Ordinal.{u} → L.Substructure N} {β : Ordinal.{u}} (h0 : β ≠ 0)
    (mono : ∀ α γ, α ≤ γ → γ < β → S α ≤ S γ) (h : ∀ α < β, K.Strong (S α)) :
    K.Strong (⨆ α : Set.Iio β, S α) := by
  let e : Set.Iio β ≃o β.ToType := Ordinal.ToType.mk
  have hsup : (⨆ α : Set.Iio β, S α) = ⨆ i : β.ToType, S (e.symm i) :=
    (e.symm.toEquiv.iSup_comp (g := fun α : Set.Iio β => S α)).symm
  have : Nonempty β.ToType := ⟨e ⟨0, pos_iff_ne_zero.2 h0⟩⟩
  rw [hsup]
  exact K.iSup_strong _ (fun i j hij => mono _ _ (e.symm.monotone hij) (e.symm j).2)
    fun i => h _ (e.symm i).2

theorem IsUniversalChain.mono_length {γ γ' : Ordinal.{u}} {S : Ordinal.{u} → L.Substructure N}
    (h : K.IsUniversalChain κ γ S) (hγ : γ' ≤ γ) : K.IsUniversalChain κ γ' S where
  strong α hα := h.strong α (hα.trans_le hγ)
  card_eq α hα := h.card_eq α (hα.trans_le hγ)
  mono α β hαβ hβ := h.mono α β hαβ (hβ.trans_le hγ)
  universal α hα := h.universal α (hα.trans_le hγ)

theorem UniversalOver.map {f : M ↪[L] N} {S T : L.Substructure M} (h : K.UniversalOver κ S T) :
    K.UniversalOver κ (S.map f.toHom) (T.map f.toHom) := by
  obtain ⟨hle, hs, hS, hT, hu⟩ := h
  let eS := f.substructureEquivMap S
  let eT := f.substructureEquivMap T
  refine ⟨Substructure.monotone_map hle, ?_, ?_, ?_, fun P g hg => ?_⟩
  · have h := K.strong_map_equiv eT hs
    have : (S.map f.toHom).comap (T.map f.toHom).subtype.toHom =
        (S.comap T.subtype.toHom).map eT.toHom := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨⟨y, hle hy⟩, hy, Subtype.ext hyx⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
    rwa [this]
  · rw [← hS]
    exact (Cardinal.mk_congr eS.toEquiv).symm
  · rw [← hT]
    exact (Cardinal.mk_congr eT.toEquiv).symm
  · have hMS : K.Mem S := K.mem_of_equiv eS.symm hg.mem_left
    obtain ⟨k, hk, hkS⟩ := hu P (g.comp eS.toEmbedding) (hg.comp (isStrong_equiv eS hMS))
    refine ⟨eT.toEmbedding.comp k, (isStrong_equiv eT hk.mem_right).comp hk, fun s => ?_⟩
    obtain ⟨s, rfl⟩ := eS.surjective s
    exact congrArg f (hkS s)

theorem IsUniversalChain.map {f : M ↪[L] N} (hf : K.IsStrong f) {γ : Ordinal.{u}}
    {S : Ordinal.{u} → L.Substructure M} (h : K.IsUniversalChain κ γ S) :
    K.IsUniversalChain κ γ fun α => (S α).map f.toHom where
  strong α hα := (strong_map_iff hf).2 (h.strong α hα)
  card_eq α hα := by
    rw [← h.card_eq α hα]
    exact (Cardinal.mk_congr (f.substructureEquivMap (S α)).toEquiv).symm
  mono α β hαβ hβ := Substructure.monotone_map (h.mono α β hαβ hβ)
  universal α hα := (h.universal α hα).map

end Lemmas

end AEC

end FirstOrder.Language
