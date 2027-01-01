module

public import Formalized.Common.AEC

/-!
# Abstract elementary classes: uniqueness of limit models, superstability, tameness

Further notions for an abstract elementary class `K` and a cardinal `κ`. As in
`Formalized.Common.AEC`, a Galois type over a model `M` is given by an element `c` of a strong
extension `N` of `M`.

## Definitions

* `AEC.IsLimitModelOver κ δ f`: the structure `N` is a `(κ, δ)`-limit model over `M`, where `M` is
  embedded in `N` by `f`.
* `AEC.UniqueLimitModels κ`: any two limit models over the same model `M` are isomorphic over `M`.
* `AEC.Splits κ B M c`: the type of `c` over `M` `κ`-splits over `B`.
* `AEC.IsSuperstable κ`: the class is superstable in `κ`, in the sense of Boney and Vasey, *A
  survey on tame abstract elementary classes* (arXiv:1512.00060v4), Definition 2.3.1.
* `AEC.splittingCardinal κ`: the cardinal `κ*_κ(K)` of Boney and VanDieren, *Limit models in
  strictly stable abstract elementary classes* (arXiv:1508.04717v6), Definition 2.1.
* `AEC.IsTame θ`: types over models are equal if their restrictions to all sets of cardinality at
  most `θ` are equal.
* `AEC.IndependenceRelation.NonforkingAmalgamation`: Definition 2.15 (12) of Beard and
  Mazari-Armida, *On the spectrum of limit models* (arXiv:2503.11605v3).

## Main result

* `AEC.IndependenceRelation.not_splits`: let `I` be an independence relation with uniqueness. If the
  type of `c` over `M` does not fork over `B`, then it does not `κ`-split over `B`.
-/

@[expose] public section

universe u

open Cardinal

namespace FirstOrder.Language.AEC

variable {L : Language.{u, u}} (K : L.AEC) (κ : Cardinal.{u})

/-! ### Limit models over a given model -/

/-- Let `f` be an embedding of `M` into `N`. The structure `N` is a `(κ, δ)`-*limit model over* `M`:
it is the last member of a continuous universal chain `(S α)_{α ≤ δ}` of models of cardinality `κ`
that begins with the image of `M`. -/
def IsLimitModelOver (δ : Ordinal.{u}) {M N : Type u} [L.Structure M] [L.Structure N]
    (f : M ↪[L] N) : Prop :=
  ∃ S : Ordinal.{u} → L.Substructure N,
    K.IsUniversalChain κ (δ + 1) S ∧ IsContinuousChain (δ + 1) S ∧ S 0 = f.toHom.range ∧ S δ = ⊤

variable {K κ} in
theorem IsLimitModelOver.isLimitModel {δ : Ordinal.{u}} {M N : Type u} [L.Structure M]
    [L.Structure N] {f : M ↪[L] N} (h : K.IsLimitModelOver κ δ f) : K.IsLimitModel κ δ N :=
  h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩

/-- *Uniqueness of limit models* in `κ`: any two limit models over the same model `M` are isomorphic
over `M`, whatever their lengths are. -/
def UniqueLimitModels : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (f₁ : M ↪[L] N₁) (f₂ : M ↪[L] N₂) (δ₁ δ₂ : Ordinal.{u}),
    Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
    δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
    K.IsLimitModelOver κ δ₁ f₁ → K.IsLimitModelOver κ δ₂ f₂ →
    ∃ e : N₁ ≃[L] N₂, ∀ m, e (f₁ m) = f₂ m

/-! ### Splitting and superstability -/

/-- Let `B ≤ M` be strong substructures of `N`, and let `p` be the type of `c ∈ N` over `M`. The
type `p` `κ`-*splits over* `B`: there are models `N₁` and `N₂` of cardinality `κ` between `B` and
`M` and an isomorphism `f` from `N₁` onto `N₂` over `B` such that `f (p ↾ N₁) ≠ p ↾ N₂`.

The type `f (p ↾ N₁)` over `N₂` is the type of `c` if `N₂` is embedded in `N` by the inverse of `f`.
So it is equal to `p ↾ N₂` if and only if there are strong embeddings `g₁` and `g₂` of `N` into one
model with `g₁ x = g₂ (f x)` for all `x ∈ N₁` and `g₁ c = g₂ c`. -/
def Splits {N : Type u} [L.Structure N] (B M : L.Substructure N) (c : N) : Prop :=
  ∃ (N₁ N₂ : L.Substructure N) (f : N₁ ≃[L] N₂),
    (B ≤ N₁ ∧ N₁ ≤ M ∧ K.Strong N₁ ∧ #N₁ = κ) ∧ (B ≤ N₂ ∧ N₂ ≤ M ∧ K.Strong N₂ ∧ #N₂ = κ) ∧
    (∀ x : N₁, (x : N) ∈ B → (f x : N) = x) ∧
    ¬ K.SameType κ (fun x : N₁ => (x : N)) c (fun x : N₁ => (f x : N)) c

/-- The class is *superstable* in `κ`. -/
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

/-- The *universal local character cardinal* `κ*_κ(K)` of non-splitting: the least regular cardinal
`χ ≤ κ` with the following property. Let `θ` be regular with `χ ≤ θ < κ⁺`, let `(S α)_{α ≤ θ}` be a
continuous universal chain, and let `p` be a type over `S θ` that is not realized in `S θ`. Then
there is some `α < θ` such that `p` does not `κ`-split over `S α`. -/
noncomputable def splittingCardinal : Cardinal.{u} :=
  sInf {χ : Cardinal.{u} | χ.IsRegular ∧ χ ≤ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
      ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
        K.IsUniversalChain κ (θ.ord + 1) S → IsContinuousChain (θ.ord + 1) S → c ∉ S θ.ord →
        ∃ α < θ.ord, ¬ K.Splits κ (S α) (S θ.ord) c}

/-! ### Tameness -/

variable {κ} in
/-- The Galois types over a subset `Z` of the model `M`. -/
def TypeOver (M : K.Model κ) (Z : Set M) : Type (u + 1) :=
  Quot fun p q : K.PointedExt κ M =>
    K.SameType κ (fun z : Z => p.emb z) p.pt (fun z : Z => q.emb z) q.pt

variable {K κ} in
/-- The restriction of a type over `M` to a subset `Z` of `M`. -/
def GaloisType.restrict {M : K.Model κ} (p : K.GaloisType κ M) (Z : Set M) : K.TypeOver M Z :=
  Quot.map id (fun _ _ ⟨N, g₁, g₂, h₁, h₂, h, hc⟩ => ⟨N, g₁, g₂, h₁, h₂, fun z => h z, hc⟩) p

/-- The class is `θ`-*tame*: two types over a model `M` are equal if their restrictions to all
subsets of `M` of cardinality at most `θ` are equal. Only models `M` of cardinality at least `LS(K)`
are considered. -/
def IsTame (θ : Cardinal.{u}) : Prop :=
  ∀ χ : Cardinal.{u}, K.LS ≤ χ → ∀ (M : K.Model χ) (p q : K.GaloisType χ M),
    (∀ Z : Set M, #Z ≤ θ → p.restrict Z = q.restrict Z) → p = q

/-! ### Independence relations -/

namespace IndependenceRelation

variable {K κ} (I : K.IndependenceRelation κ)

/-- *Non-forking amalgamation*: let `N₁` and `N₂` be strong extensions of `M`, and let `c₁ ∈ N₁` and
`c₂ ∈ N₂`. There are strong embeddings `f₁` and `f₂` over `M` of `N₁` and `N₂` into one model such
that `f₁ c₁` is independent from `f₂ [N₂]` over `M`, and `f₂ c₂` is independent from `f₁ [N₁]` over
`M`. -/
def NonforkingAmalgamation : Prop :=
  ∀ (M N₁ N₂ : K.Model κ) (i₁ : M ↪[L] N₁) (i₂ : M ↪[L] N₂) (c₁ : N₁) (c₂ : N₂),
    K.IsStrong i₁ → K.IsStrong i₂ →
    ∃ (N : K.Model κ) (f₁ : N₁ ↪[L] N) (f₂ : N₂ ↪[L] N), K.IsStrong f₁ ∧ K.IsStrong f₂ ∧
      (∀ m, f₁ (i₁ m) = f₂ (i₂ m)) ∧
      I.Indep (f₁.comp i₁).toHom.range f₂.toHom.range (f₁ c₁) ∧
      I.Indep (f₂.comp i₂).toHom.range f₁.toHom.range (f₂ c₂)

variable {I} in
/-- **Non-forking implies non-splitting.** Let `I` have uniqueness. If the type of `c` over `M` does
not fork over `B`, then it does not `κ`-split over `B`: the types `f (p ↾ N₁)` and `p ↾ N₂` do not
fork over `B`, and they have the same restriction to `B`. (Beard and Mazari-Armida, Fact 4.4.) -/
theorem not_splits (hI : I.Uniqueness) {N : K.Model κ} {B M : L.Substructure N} {c : N}
    (ht : K.IsTriple κ B M) (h : I.Indep B M c) : ¬ K.Splits κ B M c := by
  rintro ⟨N₁, N₂, f, ⟨hB₁, hM₁, hs₁, hc₁⟩, ⟨hB₂, hM₂, hs₂, hc₂⟩, hf, hne⟩
  refine hne ?_
  have hmap : (B.comap N₁.subtype.toHom).map N₁.subtype.toHom = B :=
    le_antisymm Substructure.map_comap_le fun x hx => ⟨⟨x, hB₁ hx⟩, hx, rfl⟩
  have hmap' : (B.comap N₁.subtype.toHom).map (N₂.subtype.comp f.toEmbedding).toHom = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change (f y : N) ∈ B
      rw [hf y hy]
      exact hy
    · intro hx
      exact ⟨⟨x, hB₁ hx⟩, hx, hf ⟨x, hB₁ hx⟩ hx⟩
  have hr : (N₂.subtype.comp f.toEmbedding).toHom.range = N₂ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (f y).2
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
  have hsB : K.Strong (B.comap N₁.subtype.toHom) := K.coherence hB₁ ht.strong_base hs₁
  have hcB : #(B.comap N₁.subtype.toHom) = κ :=
    (Cardinal.mk_congr (N₁.subtype.substructureEquivMap _).toEquiv).trans
      ((congrArg (fun S : L.Substructure N => #S) hmap).trans ht.card_base)
  have hs : K.IsStrong (N₂.subtype.comp f.toEmbedding) := by rwa [IsStrong, hr]
  have ht₁ : K.IsTriple κ B N₁ := ⟨N.card_eq, hB₁, ht.strong_base, ht.card_base, hs₁, hc₁⟩
  have ht₂ : K.IsTriple κ B N₂ := ⟨N.card_eq, hB₂, ht.strong_base, ht.card_base, hs₂, hc₂⟩
  refine hI ⟨N₁, K.mem_coe_of_strong hs₁, hc₁⟩ N N N₁.subtype (N₂.subtype.comp f.toEmbedding)
    (B.comap N₁.subtype.toHom) c c (isStrong_subtype_iff.2 hs₁) hs hsB hcB ?_ ?_ ?_
  · rw [hmap, Substructure.range_subtype]
    exact I.mono ht ht₁ hM₁ h
  · rw [hmap', hr]
    exact I.mono ht ht₂ hM₂ h
  · have : (fun b : B.comap N₁.subtype.toHom => (N₂.subtype.comp f.toEmbedding) (b : N₁)) =
        fun b : B.comap N₁.subtype.toHom => N₁.subtype (b : N₁) :=
      funext fun b => hf b b.2
    rw [this]
    exact .refl _ _

end IndependenceRelation

end FirstOrder.Language.AEC
