module

public import Formalized.P0083.Source

/-!
# P0083: splitting and superstability in terms of Galois types

In `Formalized.Common.AECSuperstable` splitting is defined for the type of an element `c` of a
strong extension `N` of `M`. Usually it is defined for Galois types over `M`. In this file we write
down the usual definitions, prove that they agree with those in `Formalized.Common.AECSuperstable`,
and state the answer to the question of Boney and Vasey in these terms.

## The definitions

* `P0083.Source.mapEquiv f p`: the image `f(p)` of a type `p` under an isomorphism `f`.
* `P0083.Source.Splits p B`: the type `p` over `M` `κ`-splits over `B ≤ M`. This is Definition 2.22
  of J. Beard and M. Mazari-Armida, *On the spectrum of limit models*, arXiv:2503.11605v3.
* `P0083.Source.IsSuperstable K κ`: the class is superstable in `κ`. This is Definition 2.3.1 of
  W. Boney and S. Vasey, *A survey on tame abstract elementary classes*, arXiv:1512.00060v4.
* `P0083.Source.IsSplittingCardinal K κ μ`: the cardinal `μ` is `κ*_κ(K)`. This is Definition 2.1 of
  W. Boney and M. M. VanDieren, *Limit models in strictly stable abstract elementary classes*,
  arXiv:1508.04717v6.

## Main results

* `P0083.Source.splits_gtp_iff`, `P0083.Source.isSuperstable_iff`,
  `P0083.Source.isSplittingCardinal_iff`: the definitions agree with those in
  `Formalized.Common.AECSuperstable`.
* `P0083.Source.question_2_3_4`: the answer to Question 2.3.4 of Boney and Vasey is no.
-/

@[expose] public section

universe u

open Cardinal Ordinal FirstOrder FirstOrder.Language FirstOrder.Language.AEC

namespace P0083.Source

variable {L : Language.{u, u}} {K : L.AEC} {κ : Cardinal.{u}}

/-! ### The definitions -/

/-- The image `f(p)` of a type `p` over `M` under an isomorphism `f` from `M` onto `M'`. If `p` is
the type of an element `c` of a strong extension `N` of `M`, then `f(p)` is the type of `c` over
`M'`, where `M'` is embedded in `N` by the inverse of `f`. -/
def mapEquiv {M M' : K.Model κ} (f : M ≃[L] M') (p : K.GaloisType κ M) : K.GaloisType κ M' :=
  restrict f.symm.toEmbedding (isStrong_equiv f.symm M'.mem) p

/-- Let `p` be a type over `M`, and let `B ≤ M`. The type `p` `κ`-*splits over* `B` if there are
models `N₁` and `N₂` of cardinality `κ` with `B ≤ N₁ ≤ M` and `B ≤ N₂ ≤ M`, and an isomorphism `f`
from `N₁` onto `N₂` over `B`, such that `f (p ↾ N₁) ≠ p ↾ N₂`. -/
def Splits {M : K.Model κ} (p : K.GaloisType κ M) (B : L.Substructure M) : Prop :=
  ∃ (N₁ N₂ : L.Substructure M) (h₁ : K.Strong N₁) (h₂ : K.Strong N₂) (c₁ : #N₁ = κ) (c₂ : #N₂ = κ)
    (f : subModel K N₁ h₁ c₁ ≃[L] subModel K N₂ h₂ c₂), B ≤ N₁ ∧ B ≤ N₂ ∧
    (∀ x : N₁, (x : M) ∈ B → ((f x : N₂) : M) = x) ∧
    mapEquiv f (restrictTo p N₁ h₁ c₁) ≠ restrictTo p N₂ h₂ c₂

variable (K κ) in
/-- The class `K` is *superstable* in `κ`: the cardinal `κ` is at least `LS(K)`, the class of models
of cardinality `κ` is not empty and has amalgamation, joint embedding and no maximal models, `K` is
stable in `κ`, and for every continuous universal chain `(S i)_{i ≤ δ}` of models of cardinality
`κ`, where `δ < κ⁺` is a limit ordinal, and every type `p` over the last member `M`, there is some
`i < δ` such that `p` does not `κ`-split over `S i`. -/
structure IsSuperstable : Prop where
  LS_le : K.LS ≤ κ
  nonempty : Nonempty (K.Model κ)
  amalgamation : K.Amalgamation κ
  jointEmbedding : K.JointEmbedding κ
  noMaximalModels : K.NoMaximalModels κ
  stable : K.Stable κ
  exists_not_splits : ∀ δ : Ordinal.{u}, Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
    ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M),
      K.IsUniversalChain κ (δ + 1) S → IsContinuousChain (δ + 1) S → S δ = ⊤ →
      ∀ p : K.GaloisType κ M, ∃ i < δ, ¬ Splits p (S i)

/-- The type `p` over `M` is *algebraic*: it is the type of an element of `M`. -/
def IsAlgebraic {M : K.Model κ} (p : K.GaloisType κ M) : Prop :=
  ∃ c : M, p = gtp (.refl L M) (isStrong_equiv (.refl L M) M.mem) c

variable (K κ) in
/-- The cardinal `μ` is the *universal local character cardinal* `κ*_κ(K)` of non-splitting: the
least regular cardinal `χ < κ⁺` such that, for every regular `θ ≥ χ`, every continuous universal
chain `(S i)_{i ≤ θ}` of models of cardinality `κ` and every type `p` over the last member `M` that
is not algebraic, there is some `i < θ` such that `p` does not `κ`-split over `S i`. -/
def IsSplittingCardinal (μ : Cardinal.{u}) : Prop :=
  IsLeast {χ : Cardinal.{u} | χ.IsRegular ∧ χ < Order.succ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ →
      ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M),
        K.IsUniversalChain κ (θ.ord + 1) S → IsContinuousChain (θ.ord + 1) S → S θ.ord = ⊤ →
        ∀ p : K.GaloisType κ M, ¬ IsAlgebraic p → ∃ i < θ.ord, ¬ Splits p (S i)} μ

/-! ### Types and splitting -/

theorem sameType_comp_equiv {Z Z' : Type*} (e : Z ≃ Z') {N₁ N₂ : K.Model κ} {f₁ : Z' → N₁}
    {c₁ : N₁} {f₂ : Z' → N₂} {c₂ : N₂} :
    K.SameType κ (fun z => f₁ (e z)) c₁ (fun z => f₂ (e z)) c₂ ↔ K.SameType κ f₁ c₁ f₂ c₂ := by
  constructor
  · rintro ⟨W, g₁, g₂, h₁, h₂, h, hc⟩
    exact ⟨W, g₁, g₂, h₁, h₂, fun z => by simpa using h (e.symm z), hc⟩
  · rintro ⟨W, g₁, g₂, h₁, h₂, h, hc⟩
    exact ⟨W, g₁, g₂, h₁, h₂, fun z => h (e z), hc⟩

/-- The types `f (p ↾ N₁)` and `p ↾ N₂`, where `p` is the type of `c`. -/
theorem mapEquiv_restrictTo_eq_iff (hAP : K.Amalgamation κ) {M N : K.Model κ} {g : M ↪[L] N}
    (hg : K.IsStrong g) {c : N} {N₁ N₂ : L.Substructure M} (h₁ : K.Strong N₁) (h₂ : K.Strong N₂)
    (c₁ : #N₁ = κ) (c₂ : #N₂ = κ) (f : subModel K N₁ h₁ c₁ ≃[L] subModel K N₂ h₂ c₂) :
    mapEquiv f (restrictTo (gtp g hg c) N₁ h₁ c₁) = restrictTo (gtp g hg c) N₂ h₂ c₂ ↔
      K.SameType κ (fun x : N₁ => g (x : M)) c (fun x : N₁ => g ((f x : N₂) : M)) c := by
  have h (x : N₁) : f.symm (f x) = x := f.symm_apply_apply x
  refine (galoisType_mk_eq_iff hAP).trans ?_
  rw [← sameType_comp_equiv f.toEquiv]
  change K.SameType κ (fun x : N₁ => g ((f.symm (f x) : N₁) : M)) c
    (fun x : N₁ => g ((f x : N₂) : M)) c ↔ _
  simp only [h]

/-- **The definitions of splitting agree.** -/
theorem splits_gtp_iff (hAP : K.Amalgamation κ) {M N : K.Model κ} {g : M ↪[L] N}
    (hg : K.IsStrong g) {c : N} {B : L.Substructure M} :
    Splits (gtp g hg c) B ↔ K.Splits κ (B.map g.toHom) g.toHom.range c := by
  have hle (S : L.Substructure M) : S.map g.toHom ≤ g.toHom.range := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  constructor
  · rintro ⟨N₁, N₂, h₁, h₂, c₁, c₂, f, hB₁, hB₂, hf, hne⟩
    rw [Ne, mapEquiv_restrictTo_eq_iff hAP] at hne
    let e₁ := g.substructureEquivMap N₁
    let e₂ := g.substructureEquivMap N₂
    have he (x : N₁) : e₁.symm (e₁ x) = x := e₁.symm_apply_apply x
    refine ⟨N₁.map g.toHom, N₂.map g.toHom, (e₂.comp f).comp e₁.symm,
      ⟨Substructure.monotone_map hB₁, hle _, (strong_map_iff hg).2 h₁,
        (mk_congr e₁.toEquiv).symm.trans c₁⟩,
      ⟨Substructure.monotone_map hB₂, hle _, (strong_map_iff hg).2 h₂,
        (mk_congr e₂.toEquiv).symm.trans c₂⟩, fun x hx => ?_, fun H => hne ?_⟩
    · obtain ⟨y, rfl⟩ := e₁.surjective x
      have hy : (y : M) ∈ B := by
        obtain ⟨z, hz, hzy⟩ := hx
        have h1 : z = (y : M) := g.injective hzy
        exact h1 ▸ hz
      change g ((f (e₁.symm (e₁ y)) : N₂) : M) = g y
      rw [he, hf y hy]
    · have H1 := (sameType_comp_equiv e₁.toEquiv).2 H
      change K.SameType κ (fun x : N₁ => g (x : M)) c
        (fun x : N₁ => g ((f (e₁.symm (e₁ x)) : N₂) : M)) c at H1
      simpa only [he] using H1
  · rintro ⟨N₁', N₂', f', ⟨hB₁, hM₁, h₁, c₁⟩, ⟨hB₂, hM₂, h₂, c₂⟩, hf, hne⟩
    have hmap {S : L.Substructure N} (hS : S ≤ g.toHom.range) : (S.comap g.toHom).map g.toHom = S :=
      le_antisymm Substructure.map_comap_le fun x hx => by
        obtain ⟨y, rfl⟩ := hS hx
        exact ⟨y, hx, rfl⟩
    obtain ⟨N₁, rfl⟩ : ∃ S : L.Substructure M, S.map g.toHom = N₁' := ⟨_, hmap hM₁⟩
    obtain ⟨N₂, rfl⟩ : ∃ S : L.Substructure M, S.map g.toHom = N₂' := ⟨_, hmap hM₂⟩
    let e₁ := g.substructureEquivMap N₁
    let e₂ := g.substructureEquivMap N₂
    have he (x : N₁) : g ((e₂.symm (f' (e₁ x)) : N₂) : M) = f' (e₁ x) :=
      congrArg Subtype.val (e₂.apply_symm_apply (f' (e₁ x)))
    have hle' {S T : L.Substructure M} (h : S.map g.toHom ≤ T.map g.toHom) : S ≤ T :=
      (Substructure.map_le_map_iff_of_injective g.injective).1 h
    refine ⟨N₁, N₂, (strong_map_iff hg).1 h₁, (strong_map_iff hg).1 h₂,
      (mk_congr e₁.toEquiv).trans c₁, (mk_congr e₂.toEquiv).trans c₂, (e₂.symm.comp f').comp e₁,
      hle' hB₁, hle' hB₂, fun x hx => g.injective ((he x).trans (hf (e₁ x) ⟨x, hx, rfl⟩)),
      fun H => hne ?_⟩
    have H1 := (mapEquiv_restrictTo_eq_iff hAP hg ..).1 H
    refine (sameType_comp_equiv e₁.toEquiv).1 ?_
    change K.SameType κ (fun x : N₁ => g (x : M)) c (fun x : N₁ => (f' (e₁ x) : N)) c
    change K.SameType κ (fun x : N₁ => g (x : M)) c
      (fun x : N₁ => g ((e₂.symm (f' (e₁ x)) : N₂) : M)) c at H1
    simpa only [he] using H1

/-! ### Superstability -/

/-- The last member of a chain `(S i)_{i ≤ δ}` in `N`, as a model of its own, and the chain in this
model. -/
theorem exists_last {N : K.Model κ} {δ : Ordinal.{u}} {S : Ordinal.{u} → L.Substructure N}
    (hS : K.IsUniversalChain κ (δ + 1) S) (hc : IsContinuousChain (δ + 1) S) :
    ∃ (M : K.Model κ) (g : M ↪[L] N) (S' : Ordinal.{u} → L.Substructure M), K.IsStrong g ∧
      g.toHom.range = S δ ∧ (∀ i ≤ δ, (S' i).map g.toHom = S i) ∧
      K.IsUniversalChain κ (δ + 1) S' ∧ IsContinuousChain (δ + 1) S' ∧ S' δ = ⊤ := by
  have hδ : δ < δ + 1 := by simp
  have hm (i) (hi : i < δ + 1) : ((S i).comap (S δ).subtype.toHom).map (S δ).subtype.toHom = S i :=
    map_comap_subtype (hS.mono i δ (Order.lt_add_one_iff.1 hi) hδ)
  have hinj := Substructure.map_injective_of_injective (f := (S δ).subtype.toHom)
    (S δ).subtype.injective
  refine ⟨subModel K (S δ) (hS.strong δ hδ) (hS.card_eq δ hδ), (S δ).subtype,
    fun i => (S i).comap (S δ).subtype.toHom, isStrong_subtype_iff.2 (hS.strong δ hδ),
    Substructure.range_subtype _, fun i hi => hm i (Order.lt_add_one_iff.2 hi),
    ⟨fun i hi => K.coherence (hS.mono i δ (Order.lt_add_one_iff.1 hi) hδ) (hS.strong i hi)
      (hS.strong δ hδ), fun i hi => ?_, fun i j hij hj =>
        Substructure.monotone_comap (hS.mono i j hij hj), fun i hi => ?_⟩, fun i hi hl => ?_, ?_⟩
  · rw [mk_congr ((S δ).subtype.substructureEquivMap _).toEquiv, hm i hi]
    exact hS.card_eq i hi
  · refine universalOver_of_map (f := (S δ).subtype) ?_
    rw [hm i ((lt_add_one i).trans hi), hm (i + 1) hi]
    exact hS.universal i hi
  · refine hinj ?_
    rw [hm i hi, Substructure.map_iSup, hc i hi hl]
    exact iSup_congr fun j => (hm j (j.2.trans hi)).symm
  · refine hinj ?_
    rw [hm δ hδ, ← Hom.range_eq_map, Substructure.range_subtype]

theorem isContinuousChain_map {M N : Type u} [L.Structure M] [L.Structure N] (g : M ↪[L] N)
    {γ : Ordinal.{u}} {S : Ordinal.{u} → L.Substructure M} (hc : IsContinuousChain γ S) :
    IsContinuousChain γ fun i => (S i).map g.toHom := fun β hβ hl => by
  change (S β).map g.toHom = _
  rw [hc β hβ hl, Substructure.map_iSup]

/-- **The definitions of superstability agree.** -/
theorem isSuperstable_iff : IsSuperstable K κ ↔ K.IsSuperstable κ := by
  constructor
  · rintro ⟨h1, h2, hAP, h4, h5, h6, h⟩
    refine ⟨h1, h2, hAP, h4, h5, h6, fun δ hl hδ N S c hS hc => ?_⟩
    obtain ⟨M, g, S', hg, hr, hm, hS', hc', ht⟩ := exists_last hS hc
    obtain ⟨i, hi, h⟩ := h δ hl hδ M S' hS' hc' ht (gtp g hg c)
    rw [splits_gtp_iff hAP, hm i hi.le, hr] at h
    exact ⟨i, hi, h⟩
  · rintro ⟨h1, h2, hAP, h4, h5, h6, h⟩
    refine ⟨h1, h2, hAP, h4, h5, h6, fun δ hl hδ M S hS hc ht p => ?_⟩
    obtain ⟨⟨N, g, hg, c⟩, rfl⟩ := Quot.exists_rep p
    obtain ⟨i, hi, h⟩ := h δ hl hδ N (fun i => (S i).map g.toHom) c (hS.map hg)
      (isContinuousChain_map g hc)
    rw [ht, ← Hom.range_eq_map] at h
    exact ⟨i, hi, fun H => h ((splits_gtp_iff hAP hg).1 H)⟩

/-- The type of `c` over `M` is algebraic if and only if `c` is in `M`. -/
theorem isAlgebraic_gtp_iff (hAP : K.Amalgamation κ) {M N : K.Model κ} {g : M ↪[L] N}
    (hg : K.IsStrong g) {c : N} : IsAlgebraic (gtp g hg c) ↔ c ∈ g.toHom.range := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨W, k₁, k₂, -, -, h, hc⟩ := (galoisType_mk_eq_iff hAP).1 hd
    exact ⟨d, k₁.injective ((h d).trans hc.symm)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨d, (galoisType_mk_eq_iff hAP).2 ⟨N, .refl L N, g,
      isStrong_equiv (.refl L N) N.mem, hg, fun _ => rfl, rfl⟩⟩

/-- **The definitions of the cardinal `κ*_κ(K)` agree.** In `Formalized.Common.AECSuperstable` only
chains of length `θ ≤ κ` are considered. If there are no maximal models, then there are no longer
chains. If there is no cardinal as in the definition, then `K.splittingCardinal κ = 0`. -/
theorem isSplittingCardinal_iff (hAP : K.Amalgamation κ) (hN : K.NoMaximalModels κ)
    {μ : Cardinal.{u}} : IsSplittingCardinal K κ μ ↔ μ ≠ 0 ∧ K.splittingCardinal κ = μ := by
  have hset : {χ : Cardinal.{u} | χ.IsRegular ∧ χ < Order.succ κ ∧
      ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ →
        ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M),
          K.IsUniversalChain κ (θ.ord + 1) S → IsContinuousChain (θ.ord + 1) S → S θ.ord = ⊤ →
          ∀ p : K.GaloisType κ M, ¬ IsAlgebraic p → ∃ i < θ.ord, ¬ Splits p (S i)} =
      {χ : Cardinal.{u} | χ.IsRegular ∧ χ ≤ κ ∧
        ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → θ ≤ κ →
          ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N) (c : N),
            K.IsUniversalChain κ (θ.ord + 1) S → IsContinuousChain (θ.ord + 1) S →
            c ∉ S θ.ord → ∃ α < θ.ord, ¬ K.Splits κ (S α) (S θ.ord) c} := by
    ext χ
    refine and_congr_right fun _ => and_congr Order.lt_succ_iff
      (forall_congr' fun θ => forall_congr' fun hθ => forall_congr' fun _ => ?_)
    constructor
    · intro h _ N S c hS hc hcS
      obtain ⟨M, g, S', hg, hr, hm, hS', hc', ht⟩ := exists_last hS hc
      obtain ⟨i, hi, h⟩ := h M S' hS' hc' ht (gtp g hg c)
        (by rwa [isAlgebraic_gtp_iff hAP hg, hr])
      rw [splits_gtp_iff hAP, hm i hi.le, hr] at h
      exact ⟨i, hi, h⟩
    · intro h M S hS hc ht p hp
      obtain ⟨⟨N, g, hg, c⟩, rfl⟩ := Quot.exists_rep p
      have h1 : (S θ.ord).map g.toHom = g.toHom.range := by rw [ht, ← Hom.range_eq_map]
      obtain ⟨i, hi, h⟩ := h (le_of_isUniversalChain hN hθ (hS.mono_length le_self_add)) N
        (fun i => (S i).map g.toHom) c (hS.map hg) (isContinuousChain_map g hc)
        (by rw [h1]; exact fun h2 => hp ((isAlgebraic_gtp_iff hAP hg).2 h2))
      rw [h1] at h
      exact ⟨i, hi, fun H => h ((splits_gtp_iff hAP hg).1 H)⟩
  rw [IsSplittingCardinal, hset]
  constructor
  · intro h
    exact ⟨h.1.1.ne_zero, h.csInf_eq⟩
  · rintro ⟨h0, rfl⟩
    refine ⟨csInf_mem (Set.ne_empty_iff_nonempty.1 fun h => h0 ?_), fun χ hχ => csInf_le' hχ⟩
    rw [AEC.splittingCardinal, h, Cardinal.sInf_empty]

/-! ### The question of Boney and Vasey -/

/-- **Question 2.3.4 of Boney and Vasey: the answer is no.** The following statement is false. Let
`K` be an abstract elementary class, and let `κ ≥ LS(K)`. Suppose that the class of models of
cardinality `κ` is not empty and has amalgamation, joint embedding and no maximal models, and that
`K` is stable in `κ`. Then `K` has uniqueness of limit models in `κ` if and only if `K` is
superstable in `κ`. -/
theorem question_2_3_4 :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC), K.LS ≤ κ → Nonempty (K.Model κ) →
      K.Amalgamation κ → K.JointEmbedding κ → K.NoMaximalModels κ → K.Stable κ →
      (K.UniqueLimitModels κ ↔ IsSuperstable K κ) := by
  simpa only [isSuperstable_iff] using P0083.question_2_3_4

end P0083.Source
