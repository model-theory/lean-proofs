module

public import Formalized.P0083

/-!
# P0083: the question and the answer in the terms of Beard and Mazari-Armida

The file `Formalized.P0083` answers Problem 4.15 of J. Beard and M. Mazari-Armida, *On the spectrum
of limit models*, Ann. Pure Appl. Logic 176 (2025), 103647, arXiv:2503.11605. It uses the
definitions in `Formalized.Common.AEC`. There the properties of an independence relation are stated
for elements `c` of a strong extension `N` of `M`, and the chains consist of substructures of `N`.
Beard and Mazari-Armida state these properties for Galois types over `M`, and for chains whose union
is `M`. In this file we write down the definitions as in their article, we prove that they agree
with those in `Formalized.Common.AEC`, and we state the answer in the terms of the article.

## The definitions

Let `K` be an abstract elementary class, let `κ` be a cardinal (it is called `λ` in the article),
and let `I` be an independence relation on the models of cardinality `κ`.

* `P0083.Source.gtp f hf c`: the Galois type `gtp(c/M, N)` of `c ∈ N`, where `f : M → N` is a strong
  embedding. `P0083.Source.restrict i hi p`: the restriction to `M` of a type `p` over `N`, where
  `i : M → N` is a strong embedding.
* `P0083.Source.DoesNotFork I p B`: the type `p` over `M` does not fork over `B ≤ M`. This is
  Definition 2.13 of the article.
* `P0083.Source.Uniqueness I`, `P0083.Source.Extension I`, `P0083.Source.LocalCharacter I θ`,
  `P0083.Source.UniversalContinuity I θ`: Definition 2.15 (1), (2), (5) and (9).
* `P0083.Source.Hypothesis42 I`: Hypothesis 4.2.
* `P0083.Source.localCharacterSet I` and `P0083.Source.IsLocalCharacterCardinal I μ`: the set and
  the cardinal in Definition 2.36 (1) and (3).
* `P0083.Source.Statement κ`: the statement of Theorem 4.1 for the cardinal `κ`, but without the
  assumption that the class is tame. Problem 4.15 asks whether this is true for all `κ`.

The other notions are those of `Formalized.Common.AEC`. Their form differs from the article in the
following points.

* *Abstract elementary classes.* The two axioms on unions are stated for all chains, while usually
  they are stated for continuous chains. So a class in our sense satisfies the usual axioms, and
  this is what is needed for a counterexample. The converse is also true, by induction on the length
  of the chain.
* *Galois types.* All extensions in the definition of a type have cardinality `κ`. For `κ ≥ LS(K)`
  this is no restriction, by the Löwenheim–Skolem axiom. In particular, two elements have the same
  type if they are identified in a common extension of any cardinality
  (`P0083.Source.sameType_iff`).
* *Chains.* In a universal chain the model with the number `i + 1` is universal over the model with
  the number `i`. In Definitions 2.15 and 2.36 the article requires this for every pair of models
  in the chain, which is equivalent (`P0083.Source.isUniversalChain_iff`).
* *Independence relations.* The conditions in Definition 2.12 are equivalent to those in
  `AEC.IndependenceRelation` (`P0083.Source.isIndependenceRelation_iff`).

## Main results

* `P0083.Source.hypothesis42_iff`: Hypothesis 4.2 agrees with the hypothesis in `Formalized.P0083`.
* `P0083.Source.isLocalCharacterCardinal_iff`: under this hypothesis the cardinal in Definition 2.36
  exists, and it is equal to `I.localCharacterCardinal`.
* `P0083.Source.statement_iff`: for every `κ`, the statement of the article is equivalent to the
  statement that is refuted in `Formalized.P0083`.
* `P0083.Source.problem_4_15`: the answer to Problem 4.15 is no.
* `P0083.Source.not_statement`: the statement fails for every infinite `κ` with `κ ^ ℵ₀ = κ`.

## The proofs

*Types.* By invariance and monotonicity it depends only on the type of `c` over `M` whether
`c ⫝^N_B M` holds (Remark 2.14 of the article). So a property of all types over `M` is a property of
all elements of strong extensions of `M`.

*Chains.* The image of a universal chain with the union `M` in a strong extension `N` of `M` is a
universal chain. Conversely, the union `M` of a universal chain in a model `N` of cardinality `κ` is
a strong substructure of `N` of cardinality `κ`, and the chain is also a universal chain in `M`
(`P0083.Source.exists_union`).

*Lengths.* In `Formalized.Common.AEC` local character and universal continuity are required only for
regular lengths `θ ≤ κ`. Under Hypothesis 4.2 there are no universal chains of regular length
`θ > κ` in a model of cardinality `κ`. The reason is that there are no maximal models of cardinality
`κ`, so the members of a universal chain are pairwise different
(`P0083.Source.le_of_isUniversalChain`).
-/

@[expose] public section

universe u

open Cardinal Ordinal FirstOrder FirstOrder.Language FirstOrder.Language.AEC

namespace P0083.Source

variable {L : Language.{u, u}} {K : L.AEC} {κ : Cardinal.{u}}

/-! ### The definitions of the article -/

section Definitions

variable (K) in
/-- A strong substructure `S` of cardinality `κ`, as a model of its own. -/
abbrev subModel {N : Type u} [L.Structure N] (S : L.Substructure N) (hS : K.Strong S)
    (hc : #S = κ) : K.Model κ :=
  ⟨S, K.mem_coe_of_strong hS, hc⟩

/-- The Galois type `gtp(c/M, N)` of an element `c` of a strong extension `N` of `M`. The strong
extension is given by the embedding `f : M → N`. -/
def gtp {M N : K.Model κ} (f : M ↪[L] N) (hf : K.IsStrong f) (c : N) : K.GaloisType κ M :=
  Quot.mk _ ⟨N, f, hf, c⟩

/-- The restriction to `M` of a type over `N`, where `M ≤ N` is given by the embedding `i`. -/
def restrict {M N : K.Model κ} (i : M ↪[L] N) (hi : K.IsStrong i) :
    K.GaloisType κ N → K.GaloisType κ M :=
  Quot.map (fun r => ⟨r.N, r.emb.comp i, r.strong.comp hi, r.pt⟩)
    fun _ _ ⟨W, g₁, g₂, h₁, h₂, h, hc⟩ => ⟨W, g₁, g₂, h₁, h₂, fun m => h (i m), hc⟩

/-- The restriction `p ↾ M` of a type `p` over `N` to a strong substructure `M` of `N`. -/
abbrev restrictTo {N : K.Model κ} (p : K.GaloisType κ N) (M : L.Substructure N) (hM : K.Strong M)
    (hc : #M = κ) : K.GaloisType κ (subModel K M hM hc) :=
  restrict (M := subModel K M hM hc) M.subtype (isStrong_subtype_iff.2 hM) p

variable (K κ) in
/-- **Definitions 2.11 and 2.12.** An *independence relation* on the models of cardinality `κ` is a
relation `c ⫝^N_B M` between models `B ≤ M ≤ N` of cardinality `κ` and elements `c` of `N` that has
the following properties: invariance, monotonicity and base monotonicity. -/
structure IsIndependenceRelation (Indep : ∀ {N : Type u} [L.Structure N], L.Substructure N →
    L.Substructure N → N → Prop) : Prop where
  /-- This is a relation for models `B ≤ M ≤ N` of cardinality `κ`. -/
  isTriple : ∀ {N : Type u} [L.Structure N] {B M : L.Substructure N} {c : N},
    Indep B M c → K.IsTriple κ B M
  /-- Invariance under isomorphisms. -/
  invariance : ∀ {N N' : Type u} [L.Structure N] [L.Structure N'] (e : N ≃[L] N')
    {B M : L.Substructure N} {c : N}, Indep B M c → Indep (B.map e.toHom) (M.map e.toHom) (e c)
  /-- Monotonicity: we can shrink `M`. -/
  mono : ∀ {N : Type u} [L.Structure N] {B M M' : L.Substructure N} {c : N},
    Indep B M c → K.IsTriple κ B M' → M' ≤ M → Indep B M' c
  /-- Monotonicity: we can shrink `N` to `N₀`, and we can enlarge `N₀` to `N`. -/
  mono_top : ∀ {N : Type u} [L.Structure N] {N₀ : L.Substructure N} {B M : L.Substructure N₀}
    {c : N₀}, K.Strong N₀ → #N = κ → #N₀ = κ →
    (Indep (B.map N₀.subtype.toHom) (M.map N₀.subtype.toHom) (c : N) ↔ Indep B M c)
  /-- Base monotonicity. -/
  base_mono : ∀ {N : Type u} [L.Structure N] {B B' M : L.Substructure N} {c : N},
    Indep B M c → K.IsTriple κ B' M → B ≤ B' → Indep B' M c

variable (I : K.IndependenceRelation κ)

/-- **Definition 2.13.** The type `p` over `M` *does not fork over* `B ≤ M` if there are a strong
extension `N` of `M` and an element `c` of `N` such that `p = gtp(c/M, N)` and `c ⫝^N_B M`. -/
def DoesNotFork {M : K.Model κ} (p : K.GaloisType κ M) (B : L.Substructure M) : Prop :=
  ∃ (N : K.Model κ) (f : M ↪[L] N) (hf : K.IsStrong f) (c : N),
    p = gtp f hf c ∧ I.Indep (B.map f.toHom) f.toHom.range c

/-- **Definition 2.15 (1).** *Uniqueness*: let `M ≤ N`. If two types over `N` do not fork over `M`
and have the same restriction to `M`, then they are equal. -/
def Uniqueness : Prop :=
  ∀ (N : K.Model κ) (M : L.Substructure N) (hM : K.Strong M) (hc : #M = κ)
    (q₁ q₂ : K.GaloisType κ N), restrictTo q₁ M hM hc = restrictTo q₂ M hM hc →
    DoesNotFork I q₁ M → DoesNotFork I q₂ M → q₁ = q₂

/-- **Definition 2.15 (2).** *Extension*: let `B ≤ M ≤ N`. If a type `p` over `M` does not fork over
`B`, then some type over `N` extends `p` and does not fork over `B`. -/
def Extension : Prop :=
  ∀ (M N : K.Model κ) (i : M ↪[L] N) (hi : K.IsStrong i) (B : L.Substructure M),
    K.Strong B → #B = κ → ∀ p : K.GaloisType κ M, DoesNotFork I p B →
      ∃ q : K.GaloisType κ N, restrict i hi q = p ∧ DoesNotFork I q (B.map i.toHom)

/-- **Definition 2.15 (5).** `θ`-*local character*: let `(S i)_{i < θ}` be a universal chain whose
union `M` is a model of cardinality `κ`. Then for every type `p` over `M` there is `i < θ` such that
`p` does not fork over `S i`. -/
def LocalCharacter (θ : Cardinal.{u}) : Prop :=
  ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M), K.IsUniversalChain κ θ.ord S →
    ⨆ i : Set.Iio θ.ord, S i = ⊤ → ∀ p : K.GaloisType κ M, ∃ i < θ.ord, DoesNotFork I p (S i)

/-- **Definition 2.15 (9).** `θ`-*universal continuity*: let `(S i)_{i < θ}` be a universal chain
whose union `M` is a model of cardinality `κ`, and let `p` be a type over `M`. If `p ↾ S i` does not
fork over `S 0` for all `i < θ`, then `p` does not fork over `S 0`. -/
def UniversalContinuity (θ : Cardinal.{u}) : Prop :=
  ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M) (hS : K.IsUniversalChain κ θ.ord S),
    ⨆ i : Set.Iio θ.ord, S i = ⊤ → ∀ p : K.GaloisType κ M,
      (∀ (i : Ordinal.{u}) (hi : i < θ.ord),
        DoesNotFork I (restrictTo p (S i) (hS.strong i hi) (hS.card_eq i hi))
          ((S 0).comap (S i).subtype.toHom)) →
      DoesNotFork I p (S 0)

/-- **Hypothesis 4.2.** The class `K` is stable in `κ ≥ LS(K)`, its models of cardinality `κ` have
amalgamation, joint embedding and no maximal models, and `I` is an independence relation on these
models that has uniqueness, extension, `(≥ χ)`-local character for some regular `χ < κ⁺`, and
universal continuity. -/
structure Hypothesis42 : Prop where
  LS_le : K.LS ≤ κ
  stable : K.Stable κ
  amalgamation : K.Amalgamation κ
  jointEmbedding : K.JointEmbedding κ
  noMaximalModels : K.NoMaximalModels κ
  uniqueness : Uniqueness I
  extension : Extension I
  localCharacter : ∃ χ : Cardinal.{u}, χ.IsRegular ∧ χ < Order.succ κ ∧
    ∀ θ : Cardinal.{u}, θ.IsRegular → χ ≤ θ → LocalCharacter I θ
  universalContinuity : ∀ θ : Cardinal.{u}, θ.IsRegular → UniversalContinuity I θ

/-- **Definition 2.36 (1).** The set of all ordinals `δ < κ⁺` with the following property: whenever
`(S i)_{i ≤ δ}` is a continuous universal chain of models of cardinality `κ`, and `p` is a type over
its last member `M`, then there is `i < δ` such that `p` does not fork over `S i`. -/
def localCharacterSet : Set Ordinal.{u} :=
  {δ | δ < (Order.succ κ).ord ∧ ∀ (M : K.Model κ) (S : Ordinal.{u} → L.Substructure M),
    K.IsUniversalChain κ (δ + 1) S → IsContinuousChain (δ + 1) S → S δ = ⊤ →
    ∀ p : K.GaloisType κ M, ∃ i < δ, DoesNotFork I p (S i)}

/-- **Definition 2.36 (3).** The cardinal `μ` is the *local character cardinal* `κ_*`: the least
infinite cardinal `χ ≤ κ` such that all regular cardinals in the interval `[χ, κ⁺)` belong to the
set in Definition 2.36 (1). If there is no such `χ`, then the article sets `κ_* = ∞`. This does not
occur under Hypothesis 4.2, by `P0083.Source.isLocalCharacterCardinal_iff`. -/
def IsLocalCharacterCardinal (μ : Cardinal.{u}) : Prop :=
  IsLeast {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ χ ≤ κ ∧ ∀ θ : Cardinal.{u}, θ.IsRegular →
    χ ≤ θ → θ < Order.succ κ → θ.ord ∈ localCharacterSet I} μ

end Definitions

/-- **Theorem 4.1 without tameness**, for the cardinal `κ`. Suppose that Hypothesis 4.2 holds, and
let `δ₁` and `δ₂` be limit ordinals less than `κ⁺` such that `cf(δ₁) < κ_*` and `cf(δ₁) ≠ cf(δ₂)`.
Then no `(κ, δ₁)`-limit model is isomorphic to a `(κ, δ₂)`-limit model.

The article speaks of *the* limit model of a given length. If Hypothesis 4.2 holds and there is a
model of cardinality `κ`, then limit models of all lengths exist, and any two of the same length are
isomorphic (Facts 2.6 and 2.7 of the article). -/
def Statement (κ : Cardinal.{u}) : Prop :=
  ∀ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ), Hypothesis42 I →
    ∀ μ : Cardinal.{u}, IsLocalCharacterCardinal I μ →
    ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
      δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord → δ₁.cof < μ → δ₁.cof ≠ δ₂.cof →
      ∀ N₁ N₂ : K.Model κ, K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ →
        ¬ Nonempty (N₁ ≃[L] N₂)

/-! ### The notions of `Formalized.Common.AEC` -/

section Notions

/-- **Galois types.** If `κ ≥ LS(K)`, then it does not matter for the types over models of
cardinality `κ` whether the common extension `N` has cardinality `κ` or is an arbitrary model. -/
theorem sameType_iff (hκ : K.LS ≤ κ) {Z : Type*} {N₁ N₂ : K.Model κ} {f₁ : Z → N₁} {c₁ : N₁}
    {f₂ : Z → N₂} {c₂ : N₂} : K.SameType κ f₁ c₁ f₂ c₂ ↔
      ∃ (N : Type u) (_ : L.Structure N) (g₁ : N₁ ↪[L] N) (g₂ : N₂ ↪[L] N), K.IsStrong g₁ ∧
        K.IsStrong g₂ ∧ (∀ z, g₁ (f₁ z) = g₂ (f₂ z)) ∧ g₁ c₁ = g₂ c₂ := by
  constructor
  · rintro ⟨N, g₁, g₂, h₁, h₂, h, hc⟩
    exact ⟨N, inferInstance, g₁, g₂, h₁, h₂, h, hc⟩
  · rintro ⟨N, _, g₁, g₂, h₁, h₂, h, hc⟩
    -- the images of `N₁` and `N₂` lie in a strong substructure of cardinality `κ`
    obtain ⟨-, -, hLS⟩ := csInf_mem (s := {χ : Cardinal.{u} | ℵ₀ ≤ χ ∧ L.card ≤ χ ∧
      ∀ (N : Type u) [L.Structure N], K.Mem N → ∀ Z : Set N,
        ∃ S : L.Substructure N, Z ⊆ S ∧ K.Strong S ∧ #S ≤ #Z + χ}) K.exists_lowenheimSkolem
    obtain ⟨S, hZ, hS, hle⟩ := hLS N h₁.mem_right (Set.range g₁ ∪ Set.range g₂)
    have h0 : ℵ₀ ≤ κ := aleph0_le_LS.trans hκ
    have hc₁ : #(Set.range g₁) = κ := (mk_range_eq _ g₁.injective).trans N₁.card_eq
    have hc₂ : #(Set.range g₂) = κ := (mk_range_eq _ g₂.injective).trans N₂.card_eq
    have hSc : #S = κ := (hle.trans (add_le_of_le h0 ((mk_union_le _ _).trans
      (add_le_of_le h0 hc₁.le hc₂.le)) hκ)).antisymm
        (hc₁ ▸ mk_le_mk_of_subset (Set.subset_union_left.trans hZ))
    exact ⟨subModel K S hS hSc, g₁.codRestrict S fun c => hZ (.inl ⟨c, rfl⟩),
      g₂.codRestrict S fun c => hZ (.inr ⟨c, rfl⟩), h₁.codRestrict hS _, h₂.codRestrict hS _,
      fun z => Subtype.ext (h z), Subtype.ext hc⟩

theorem map_comap_subtype {N : Type u} [L.Structure N] {B M : L.Substructure N} (h : B ≤ M) :
    (B.comap M.subtype.toHom).map M.subtype.toHom = B :=
  le_antisymm Substructure.map_comap_le fun x hx => ⟨⟨x, h hx⟩, hx, rfl⟩

/-- **Chains.** Let `(S i)_{i < γ}` be a sequence of substructures of `M` whose union is `M`, where
`γ > 1`. It is a universal chain in the sense of `AEC.IsUniversalChain` if and only if it is
increasing for the relation `≤ᵘ` of the article, that is, `S j` is universal over `S i` for all
`i < j < γ`. In particular, all members of such a sequence are strong substructures of `M`. -/
theorem isUniversalChain_iff {M : Type u} [L.Structure M] {γ : Ordinal.{u}} (hγ : 1 < γ)
    {S : Ordinal.{u} → L.Substructure M} (hU : ⨆ i : Set.Iio γ, S i = ⊤) :
    K.IsUniversalChain κ γ S ↔ ∀ i j, i < j → j < γ → K.UniversalOver κ (S i) (S j) := by
  constructor
  · intro h i j hij hj
    have hj' : i + 1 ≤ j := Order.add_one_le_of_lt hij
    have hi := h.strong i (hij.trans hj)
    refine ⟨h.mono i j hij.le hj, K.coherence (h.mono i j hij.le hj) hi (h.strong j hj),
      h.card_eq i (hij.trans hj), h.card_eq j hj, fun P f hf => ?_⟩
    obtain ⟨g, hg, hgf⟩ := (h.universal i (hj'.trans_lt hj)).2.2.2.2 P f hf
    refine ⟨(Substructure.inclusion (h.mono _ j hj' hj)).comp g, .comp ?_ hg, hgf⟩
    exact .of_comp (isStrong_subtype_iff.2 (h.strong j hj))
      (isStrong_subtype_iff.2 (h.strong _ (hj'.trans_lt hj)))
  · intro h
    -- all members are models of cardinality `κ`
    have h0 : ∀ i < γ, K.Mem (S i) ∧ #(S i) = κ := fun i hi => by
      rcases eq_or_ne i 0 with rfl | hi0
      · obtain ⟨hle, hs, hc, -⟩ := h 0 1 zero_lt_one hγ
        exact ⟨map_comap_subtype hle ▸ K.mem_of_equiv ((S 1).subtype.substructureEquivMap _)
          (K.mem_coe_of_strong hs), hc⟩
      · obtain ⟨-, hs, -, hc, -⟩ := h 0 i (pos_iff_ne_zero.2 hi0) hi
        exact ⟨K.mem_of_strong hs, hc⟩
    have h1 : ∀ i j, i ≤ j → j < γ → S i ≤ S j ∧ K.Strong ((S i).comap (S j).subtype.toHom) := by
      intro i j hij hj
      rcases hij.eq_or_lt with rfl | hij
      · refine ⟨le_rfl, ?_⟩
        convert K.strong_top (h0 i hj).1
        exact eq_top_iff.2 fun x _ => x.2
      · exact ⟨(h i j hij hj).1, (h i j hij hj).2.1⟩
    refine ⟨fun i hi => ?_, fun i hi => (h0 i hi).2, fun i j hij hj => (h1 i j hij hj).1,
      fun i => h i _ (lt_add_one i)⟩
    let e : Set.Iio γ ≃o γ.ToType := ToType.mk
    have : Nonempty γ.ToType := ⟨e ⟨i, hi⟩⟩
    have := K.strong_of_chain (fun k => S (e.symm k))
      (fun j k hjk => (h1 _ _ (e.symm.monotone hjk) (e.symm k).2).1)
      (fun j k hjk => (h1 _ _ (e.symm.monotone hjk) (e.symm k).2).2)
      ((e.symm.toEquiv.iSup_comp (g := fun j : Set.Iio γ => S j)).trans hU) (e ⟨i, hi⟩)
    rwa [e.symm_apply_apply] at this

/-- Strong embeddings between models of cardinality `κ` preserve and reflect the condition
`B ≤ M ≤ N`. -/
theorem isTriple_map_iff {N N' : Type u} [L.Structure N] [L.Structure N'] {f : N ↪[L] N'}
    (hf : K.IsStrong f) (hN : #N = κ) (hN' : #N' = κ) {B M : L.Substructure N} :
    K.IsTriple κ (B.map f.toHom) (M.map f.toHom) ↔ K.IsTriple κ B M := by
  have hc (S : L.Substructure N) : #(S.map f.toHom) = #S :=
    (mk_congr (f.substructureEquivMap S).toEquiv).symm
  constructor
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    exact ⟨hN, (Substructure.map_le_map_iff_of_injective f.injective).1 h1,
      (strong_map_iff hf).1 h2, hc B ▸ h3, (strong_map_iff hf).1 h4, hc M ▸ h5⟩
  · rintro ⟨-, h1, h2, h3, h4, h5⟩
    exact ⟨hN', Substructure.monotone_map h1, (strong_map_iff hf).2 h2, (hc B).trans h3,
      (strong_map_iff hf).2 h4, (hc M).trans h5⟩

/-- **Independence relations.** The independence relations in the sense of Definition 2.12 are the
relations of `AEC.IndependenceRelation`, restricted to models `B ≤ M ≤ N` of cardinality `κ`. -/
theorem isIndependenceRelation_iff {Indep : ∀ {N : Type u} [L.Structure N], L.Substructure N →
    L.Substructure N → N → Prop} : IsIndependenceRelation K κ Indep ↔
      ∃ I : K.IndependenceRelation κ,
        ∀ {N : Type u} [L.Structure N] {B M : L.Substructure N} {c : N},
          Indep B M c ↔ K.IsTriple κ B M ∧ I.Indep B M c := by
  constructor
  · intro h
    refine ⟨⟨Indep, ?_, fun _ h2 h3 h4 => h.mono h4 h2 h3, fun _ h2 h3 h4 => h.base_mono h4 h2 h3⟩,
      ⟨fun hi => ⟨h.isTriple hi, hi⟩, fun hi => hi.2⟩⟩
    intro N N' _ _ f B M c hf hN' ht
    let e := f.equivRange
    have h1 : Indep (B.map e.toHom) (M.map e.toHom) (e c) ↔ Indep B M c := by
      refine ⟨fun hi => ?_, h.invariance e⟩
      have hm (S : L.Substructure N) : (S.map e.toHom).map e.symm.toHom = S := by
        rw [Substructure.map_map, show e.symm.toHom.comp e.toHom = Hom.id L N from
          Hom.ext e.symm_apply_apply, Substructure.map_id]
      have := h.invariance e.symm hi
      rwa [hm, hm, e.symm_apply_apply] at this
    rw [← h1, ← h.mono_top hf hN' ((mk_congr e.toEquiv).symm.trans ht.card_top),
      Substructure.map_map, Substructure.map_map]
    rfl
  · rintro ⟨I, hI⟩
    refine ⟨fun hi => (hI.1 hi).1, ?_, ?_, ?_, ?_⟩
    · intro N N' _ _ e B M c hi
      obtain ⟨ht, hi⟩ := hI.1 hi
      have hN' : #N' = κ := (mk_congr e.toEquiv).symm.trans ht.card_top
      have he := isStrong_equiv e (K.mem_of_strong ht.strong)
      exact hI.2 ⟨(isTriple_map_iff he ht.card_top hN').2 ht,
        (I.indep_map_iff e.toEmbedding c he hN' ht).2 hi⟩
    · intro N _ B M M' c hi ht hle
      obtain ⟨ht', hi⟩ := hI.1 hi
      exact hI.2 ⟨ht, I.mono ht' ht hle hi⟩
    · intro N _ N₀ B M c hN₀ hN hc
      have hs := isStrong_subtype_iff.2 hN₀
      have ht := isTriple_map_iff hs hc hN (B := B) (M := M)
      rw [hI, hI, ht]
      exact and_congr_right fun ht => I.indep_map_iff N₀.subtype c hs hN ht
    · intro N _ B B' M c hi ht hle
      obtain ⟨ht', hi⟩ := hI.1 hi
      exact hI.2 ⟨ht, I.base_mono ht' ht hle hi⟩

end Notions

/-! ### Forking of types -/

section Types

variable {I : K.IndependenceRelation κ}

/-- **Remark 2.14.** Whether a type does not fork over `B` does not depend on the choice of `N` and
`c`. -/
theorem doesNotFork_gtp_iff (hAP : K.Amalgamation κ) {M N : K.Model κ} {f : M ↪[L] N}
    (hf : K.IsStrong f) {c : N} {B : L.Substructure M} (hB : K.Strong B) (hc : #B = κ) :
    DoesNotFork I (gtp f hf c) B ↔ I.Indep (B.map f.toHom) f.toHom.range c := by
  refine ⟨?_, fun h => ⟨N, f, hf, c, rfl, h⟩⟩
  rintro ⟨N', f', hf', c', h, hi⟩
  exact (I.indep_iff_of_sameType hf hf' hB hc ((galoisType_mk_eq_iff hAP).1 h)).2 hi

/-- The definitions of uniqueness agree. -/
theorem uniqueness_iff (hAP : K.Amalgamation κ) : Uniqueness I ↔ I.Uniqueness := by
  constructor
  · intro h M N₁ N₂ f₁ f₂ B c₁ c₂ hf₁ hf₂ hB hc h₁ h₂ hs
    exact (galoisType_mk_eq_iff hAP).1 (h M B hB hc (gtp f₁ hf₁ c₁) (gtp f₂ hf₂ c₂) (Quot.sound hs)
      ⟨_, _, _, _, rfl, h₁⟩ ⟨_, _, _, _, rfl, h₂⟩)
  · rintro h M B hB hc ⟨N₁, f₁, hf₁, c₁⟩ ⟨N₂, f₂, hf₂, c₂⟩ hs h₁ h₂
    exact Quot.sound (h M N₁ N₂ f₁ f₂ B c₁ c₂ hf₁ hf₂ hB hc
      ((doesNotFork_gtp_iff hAP hf₁ hB hc).1 h₁) ((doesNotFork_gtp_iff hAP hf₂ hB hc).1 h₂)
      ((galoisType_mk_eq_iff hAP).1 hs))

/-- The definitions of extension agree. -/
theorem extension_iff (hAP : K.Amalgamation κ) : Extension I ↔ I.Extension := by
  constructor
  · intro h M M' N i f B c hi hf hB hc hd
    obtain ⟨⟨N', g, hg, c'⟩, hq, hd'⟩ := h M M' i hi B hB hc (gtp f hf c) ⟨_, _, _, _, rfl, hd⟩
    have hd' := (doesNotFork_gtp_iff hAP hg ((strong_map_iff hi).2 hB)
      ((mk_congr (i.substructureEquivMap B).toEquiv).symm.trans hc)).1 hd'
    rw [Substructure.map_map] at hd'
    exact ⟨N', g, c', hg, ((galoisType_mk_eq_iff hAP).1 hq).symm, hd'⟩
  · rintro h M M' i hi B hB hc ⟨N, f, hf, c⟩ hd
    obtain ⟨N', g, c', hg, hs, hd'⟩ :=
      h M M' N i f B c hi hf hB hc ((doesNotFork_gtp_iff hAP hf hB hc).1 hd)
    refine ⟨gtp g hg c', Quot.sound hs.symm, N', g, hg, c', rfl, ?_⟩
    rwa [Substructure.map_map]

/-- Let `B ≤ S ≤ M ≤ N`. The restriction to `S` of the type of `c ∈ N` over `M` does not fork over
`B` if and only if `c ⫝^N_B S`. -/
theorem doesNotFork_restrictTo_iff (hAP : K.Amalgamation κ) {M N : K.Model κ} {f : M ↪[L] N}
    (hf : K.IsStrong f) {c : N} {B S : L.Substructure M} (h : K.IsTriple κ B S) :
    DoesNotFork I (restrictTo (gtp f hf c) S h.strong h.card_eq) (B.comap S.subtype.toHom) ↔
      I.Indep (B.map f.toHom) (S.map f.toHom) c := by
  have hc : #(B.comap S.subtype.toHom) = κ := by
    rw [mk_congr (S.subtype.substructureEquivMap _).toEquiv, map_comap_subtype h.le]
    exact h.card_base
  have h1 : (B.comap S.subtype.toHom).map (f.comp S.subtype).toHom = B.map f.toHom :=
    (Substructure.map_map _ f.toHom S.subtype.toHom).symm.trans
      (congrArg _ (map_comap_subtype h.le))
  have h2 : (f.comp S.subtype).toHom.range = S.map f.toHom :=
    (Hom.range_comp S.subtype.toHom f.toHom).trans (congrArg _ S.range_subtype)
  rw [← h1, ← h2]
  exact doesNotFork_gtp_iff (M := subModel K S h.strong h.card_eq) hAP
    (hf.comp (isStrong_subtype_iff.2 h.strong)) (K.coherence h.le h.strong_base h.strong) hc

/-- Let `B ≤ M ≤ N`. The type of `c ∈ N` over `M` does not fork over `B` if and only if
`c ⫝^N_B M`. -/
theorem doesNotFork_subtype_iff (hAP : K.Amalgamation κ) {N : K.Model κ} {c : N}
    {B M : L.Substructure N} (h : K.IsTriple κ B M) :
    DoesNotFork I (gtp (M := subModel K M h.strong h.card_eq) M.subtype
      (isStrong_subtype_iff.2 h.strong) c) (B.comap M.subtype.toHom) ↔ I.Indep B M c := by
  have := doesNotFork_restrictTo_iff (I := I) hAP
    (isStrong_equiv (Language.Equiv.refl L N) N.mem) (c := c) h
  rwa [show (Language.Equiv.refl L N).toEmbedding.toHom = Hom.id L N from rfl, Substructure.map_id,
    Substructure.map_id] at this

end Types

/-! ### Chains -/

section Chains

/-- Whether `T` is universal over `S` depends only on the structure `T` and its substructure `S`. -/
theorem universalOver_of_map {M N : Type u} [L.Structure M] [L.Structure N] {f : M ↪[L] N}
    {S T : L.Substructure M} (h : K.UniversalOver κ (S.map f.toHom) (T.map f.toHom)) :
    K.UniversalOver κ S T := by
  obtain ⟨hle, hs, hS, hT, hu⟩ := h
  let eS := f.substructureEquivMap S
  let eT := f.substructureEquivMap T
  have hle' : S ≤ T := (Substructure.map_le_map_iff_of_injective f.injective).1 hle
  have hMT : K.Mem T := K.mem_of_equiv eT.symm (K.mem_of_strong hs)
  refine ⟨hle', ?_, (mk_congr eS.toEquiv).trans hS, (mk_congr eT.toEquiv).trans hT,
    fun P k hk => ?_⟩
  · rw [← strong_map_iff (isStrong_equiv eT hMT)]
    convert hs using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact ⟨⟨y, hle' hy⟩, hy, Subtype.ext hyx⟩
  · obtain ⟨g, hg, hgk⟩ := hu P (k.comp eS.symm.toEmbedding)
      (hk.comp (isStrong_equiv eS.symm (K.mem_of_equiv eS hk.mem_left)))
    refine ⟨eT.symm.toEmbedding.comp g, (isStrong_equiv eT.symm hg.mem_right).comp hg,
      fun s => f.injective ?_⟩
    have h : (g (k (eS.symm (eS s))) : N) = eS s := hgk (eS s)
    rw [eS.symm_apply_apply] at h
    exact (congrArg Subtype.val (eT.apply_symm_apply (g (k s)))).trans h

variable {N : K.Model κ} {γ : Ordinal.{u}} {S : Ordinal.{u} → L.Substructure N}

/-- The union `M` of a universal chain in `N` is a model of cardinality `κ`, and the chain is a
universal chain in `M`. -/
theorem exists_union (h0 : γ ≠ 0) (hS : K.IsUniversalChain κ γ S) :
    ∃ M : L.Substructure N, ⨆ i : Set.Iio γ, S i = M ∧ (∀ i < γ, K.IsTriple κ (S i) M) ∧
      K.IsUniversalChain κ γ (fun i => (S i).comap M.subtype.toHom) ∧
      ⨆ i : Set.Iio γ, (S i).comap M.subtype.toHom = ⊤ := by
  obtain ⟨M, hM⟩ : ∃ M, ⨆ i : Set.Iio γ, S i = M := ⟨_, rfl⟩
  have hle : ∀ i < γ, S i ≤ M := fun i hi => hM ▸ le_iSup (fun j : Set.Iio γ => S j) ⟨i, hi⟩
  have hs : K.Strong M := hM ▸ strong_iSup_Iio h0 hS.mono hS.strong
  have h0' : 0 < γ := pos_iff_ne_zero.2 h0
  have hc : #M = κ := ((mk_subtype_le _).trans N.card_eq.le).antisymm
    ((hS.card_eq 0 h0').ge.trans (mk_le_mk_of_subset (hle 0 h0')))
  have hm : ∀ i < γ, ((S i).comap M.subtype.toHom).map M.subtype.toHom = S i :=
    fun i hi => map_comap_subtype (hle i hi)
  refine ⟨M, hM, fun i hi => ⟨N.card_eq, hle i hi, hS.strong i hi, hS.card_eq i hi, hs, hc⟩,
    ⟨fun i hi => K.coherence (hle i hi) (hS.strong i hi) hs, fun i hi => ?_,
      fun i j hij hj => Substructure.monotone_comap (hS.mono i j hij hj), fun i hi => ?_⟩, ?_⟩
  · rw [mk_congr (M.subtype.substructureEquivMap _).toEquiv, hm i hi]
    exact hS.card_eq i hi
  · refine universalOver_of_map (f := M.subtype) ?_
    rw [hm i ((lt_add_one i).trans hi), hm (i + 1) hi]
    exact hS.universal i hi
  · refine Substructure.map_injective_of_injective (f := M.subtype.toHom) M.subtype.injective ?_
    rw [Substructure.map_iSup, ← Hom.range_eq_map, Substructure.range_subtype, ← hM]
    exact iSup_congr fun i => hM ▸ hm i i.2

/-- If there are no maximal models in `K_κ`, then the members of a universal chain in a model of
cardinality `κ` are pairwise different. So the length `θ` of the chain is at most `κ`. -/
theorem le_of_isUniversalChain (hN : K.NoMaximalModels κ) {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (hS : K.IsUniversalChain κ θ.ord S) : θ ≤ κ := by
  have hl : ∀ i < θ.ord, i + 1 < θ.ord := fun i => (isSuccLimit_ord hθ.aleph0_le).add_one_lt
  have key : ∀ i : Set.Iio θ.ord, ∃ x ∈ S (i + 1), x ∉ S i := by
    rintro ⟨i, hi⟩
    by_contra! hx
    obtain ⟨P, f, hf, hns⟩ := hN (subModel K (S i) (hS.strong i hi) (hS.card_eq i hi))
    obtain ⟨g, -, hgf⟩ := (hS.universal i (hl i hi)).2.2.2.2 P f hf
    exact hns fun y => ⟨⟨g y, hx _ (g y).2⟩, g.injective (Subtype.ext (hgf ⟨g y, hx _ (g y).2⟩))⟩
  choose x hx hx' using key
  have hinj : Function.Injective x := .of_lt_imp_ne fun i j hij he =>
    hx' j (he ▸ hS.mono _ _ (Order.add_one_le_of_lt hij) j.2 (hx i))
  have := mk_le_of_injective (hinj.comp (Ordinal.ToType.mk (o := θ.ord)).symm.injective)
  rwa [mk_toType, card_ord, N.card_eq] at this

end Chains

/-! ### Local character and universal continuity -/

section LocalCharacter

variable {I : K.IndependenceRelation κ} {θ : Cardinal.{u}}

/-- The definitions of `θ`-local character agree for `θ ≤ κ`. If `θ > κ`, then there are no
universal chains of length `θ`. -/
theorem localCharacter_iff (hAP : K.Amalgamation κ) (hN : K.NoMaximalModels κ)
    (hθ : θ.IsRegular) : LocalCharacter I θ ↔ (θ ≤ κ → I.LocalCharacter θ) := by
  constructor
  · intro h _ N S c hS
    obtain ⟨M, hM, hT, hS', hU⟩ := exists_union hθ.ord_pos.ne' hS
    have h1 := hT 0 hθ.ord_pos
    obtain ⟨i, hi, hd⟩ := h (subModel K M h1.strong h1.card_eq) _ hS' hU
      (gtp M.subtype (isStrong_subtype_iff.2 h1.strong) c)
    exact ⟨i, hi, hM ▸ (doesNotFork_subtype_iff hAP (hT i hi)).1 hd⟩
  · rintro h M S hS hU ⟨N, f, hf, c⟩
    obtain ⟨i, hi, hd⟩ := h (le_of_isUniversalChain hN hθ hS) N _ c (hS.map hf)
    rw [← Substructure.map_iSup f.toHom fun i : Set.Iio θ.ord => S i, hU, ← Hom.range_eq_map] at hd
    exact ⟨i, hi, N, f, hf, c, rfl, hd⟩

/-- The definitions of universal continuity agree. -/
theorem universalContinuity_iff (hAP : K.Amalgamation κ) (hN : K.NoMaximalModels κ) :
    (∀ θ : Cardinal.{u}, θ.IsRegular → UniversalContinuity I θ) ↔ I.UniversalContinuity := by
  constructor
  · intro h θ hθ _ N S c hS hi
    obtain ⟨M, hM, hT, hS', hU⟩ := exists_union hθ.ord_pos.ne' hS
    have h1 := hT 0 hθ.ord_pos
    rw [hM]
    refine (doesNotFork_subtype_iff hAP h1).1 (h θ hθ (subModel K M h1.strong h1.card_eq) _ hS' hU
      (gtp M.subtype (isStrong_subtype_iff.2 h1.strong) c) fun i hi' => ?_)
    refine (doesNotFork_restrictTo_iff hAP _ ⟨h1.card_eq, hS'.mono 0 i zero_le hi',
      hS'.strong 0 hθ.ord_pos, hS'.card_eq 0 hθ.ord_pos, hS'.strong i hi', hS'.card_eq i hi'⟩).2 ?_
    rw [map_comap_subtype h1.le, map_comap_subtype (hT i hi').le]
    exact hi i hi'
  · rintro h θ hθ M S hS hU ⟨N, f, hf, c⟩ hp
    have := h θ hθ (le_of_isUniversalChain hN hθ hS) N _ c (hS.map hf) fun i hi =>
      (doesNotFork_restrictTo_iff hAP hf ⟨M.card_eq, hS.mono 0 i zero_le hi,
        hS.strong 0 hθ.ord_pos, hS.card_eq 0 hθ.ord_pos, hS.strong i hi, hS.card_eq i hi⟩).1
        (hp i hi)
    rw [← Substructure.map_iSup f.toHom fun i : Set.Iio θ.ord => S i, hU,
      ← Hom.range_eq_map] at this
    exact ⟨N, f, hf, c, rfl, this⟩

/-- **Hypothesis 4.2.** The hypothesis of the article agrees with `SatisfiesH`. -/
theorem hypothesis42_iff : Hypothesis42 I ↔ K.LS ≤ κ ∧ I.SatisfiesH := by
  constructor
  · rintro ⟨hLS, hs, hAP, hJ, hN, hu, he, ⟨χ, h1, h2, h3⟩, hc⟩
    exact ⟨hLS, hs, hAP, hJ, hN, (uniqueness_iff hAP).1 hu, (extension_iff hAP).1 he,
      (universalContinuity_iff hAP hN).1 hc, χ, h1, Order.lt_succ_iff.1 h2,
      fun θ hθ hχ => (localCharacter_iff hAP hN hθ).1 (h3 θ hθ hχ)⟩
  · rintro ⟨hLS, hs, hAP, hJ, hN, hu, he, hc, χ, h1, h2, h3⟩
    exact ⟨hLS, hs, hAP, hJ, hN, (uniqueness_iff hAP).2 hu, (extension_iff hAP).2 he,
      ⟨χ, h1, Order.lt_succ_iff.2 h2, fun θ hθ hχ =>
        (localCharacter_iff hAP hN hθ).2 (h3 θ hθ hχ)⟩, (universalContinuity_iff hAP hN).2 hc⟩

/-- A continuous universal chain whose length is a limit ordinal can be continued by its union. -/
theorem isUniversalChain_update {M : K.Model κ} {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ)
    {S : Ordinal.{u} → L.Substructure M} (hS : K.IsUniversalChain κ δ S)
    (hc : IsContinuousChain δ S) (hU : ⨆ i : Set.Iio δ, S i = ⊤) :
    K.IsUniversalChain κ (δ + 1) (Function.update S δ ⊤) ∧
      IsContinuousChain (δ + 1) (Function.update S δ ⊤) := by
  have h1 : ∀ i < δ, Function.update S δ ⊤ i = S i := fun i hi => Function.update_of_ne hi.ne _ _
  have h2 : Function.update S δ ⊤ δ = ⊤ := Function.update_self ..
  have hlt : ∀ i < δ + 1, i < δ ∨ i = δ := fun i hi => (Order.lt_add_one_iff.1 hi).lt_or_eq
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩, fun j hj hl => ?_⟩
  · rcases hlt i hi with h | rfl
    · exact h1 i h ▸ hS.strong i h
    · rw [h2]
      exact K.strong_top M.mem
  · rcases hlt i hi with h | rfl
    · rw [h1 i h, hS.card_eq i h]
    · rw [h2, mk_congr Substructure.topEquiv.toEquiv, M.card_eq]
  · rcases hlt j hj with h | rfl
    · rw [h1 j h, h1 i (hij.trans_lt h)]
      exact hS.mono i j hij h
    · rw [h2]
      exact le_top
  · have hi' : i < δ := (lt_add_one i).trans_le (Order.lt_add_one_iff.1 hi)
    rw [h1 i hi', h1 _ (hδ.add_one_lt hi')]
    exact hS.universal i (hδ.add_one_lt hi')
  · rw [iSup_congr fun i : Set.Iio j => h1 i (i.2.trans_le (Order.lt_add_one_iff.1 hj))]
    rcases hlt j hj with h | rfl
    · exact h1 j h ▸ hc j h hl
    · rw [h2, hU]

end LocalCharacter

/-! ### The answer -/

section Answer

variable {I : K.IndependenceRelation κ}

/-- The condition in Definition 2.36 (1) for a regular cardinal `θ`, in terms of elements. -/
theorem mem_localCharacterSet_iff (hAP : K.Amalgamation κ) {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    θ.ord ∈ localCharacterSet I ↔ θ ≤ κ ∧ ∀ (N : K.Model κ) (S : Ordinal.{u} → L.Substructure N)
      (c : N), K.IsUniversalChain κ θ.ord S → IsContinuousChain θ.ord S →
      ∃ i < θ.ord, I.Indep (S i) (⨆ j : Set.Iio θ.ord, S j) c := by
  have hl : Order.IsSuccLimit θ.ord := isSuccLimit_ord hθ.aleph0_le
  refine and_congr (by rw [ord_lt_ord, Order.lt_succ_iff]) ⟨fun h N S c hS hc => ?_, ?_⟩
  · obtain ⟨M, hM, hT, hS', hU⟩ := exists_union hθ.ord_pos.ne' hS
    have h1 := hT 0 hθ.ord_pos
    have hc' : IsContinuousChain θ.ord fun i => (S i).comap M.subtype.toHom := fun j hj hlj => by
      refine Substructure.map_injective_of_injective (f := M.subtype.toHom) M.subtype.injective ?_
      rw [Substructure.map_iSup, map_comap_subtype (hT j hj).le, hc j hj hlj]
      exact iSup_congr fun i => (map_comap_subtype (hT i (i.2.trans hj)).le).symm
    let M' := subModel K M h1.strong h1.card_eq
    obtain ⟨h2, h3⟩ := isUniversalChain_update (M := M') hl hS' hc' hU
    obtain ⟨i, hi, hd⟩ := h M' _ h2 h3 (Function.update_self ..)
      (gtp (M := M') M.subtype (isStrong_subtype_iff.2 h1.strong) c)
    rw [Function.update_of_ne hi.ne] at hd
    exact ⟨i, hi, hM ▸ (doesNotFork_subtype_iff hAP (hT i hi)).1 hd⟩
  · rintro h M S hS hc hU ⟨N, f, hf, c⟩
    have hm : ∀ j ≤ θ.ord, Order.IsSuccLimit j →
        (S j).map f.toHom = ⨆ i : Set.Iio j, (S i).map f.toHom := fun j hj hlj => by
      rw [hc j (Order.lt_add_one_iff.2 hj) hlj, Substructure.map_iSup]
    obtain ⟨i, hi, hd⟩ := h N _ c ((hS.mono_length (lt_add_one _).le).map hf)
      fun j hj hlj => hm j hj.le hlj
    rw [← hm _ le_rfl hl, hU, ← Hom.range_eq_map] at hd
    exact ⟨i, hi, N, f, hf, c, rfl, hd⟩

/-- **The local character cardinal.** Under Hypothesis 4.2 the cardinal in Definition 2.36 (3)
exists, and it is `I.localCharacterCardinal`. -/
theorem isLocalCharacterCardinal_iff (h : Hypothesis42 I) {μ : Cardinal.{u}} :
    IsLocalCharacterCardinal I μ ↔ μ = I.localCharacterCardinal := by
  have hAP := h.amalgamation
  have hl : IsLocalCharacterCardinal I I.localCharacterCardinal := by
    obtain ⟨h1, h2, h3⟩ := (hypothesis42_iff.1 h).2.localCharacterCardinal_spec
    refine ⟨⟨h1, h2, fun θ hθ hμ hκ => (mem_localCharacterSet_iff hAP hθ).2
      ⟨Order.lt_succ_iff.1 hκ, h3 θ hθ hμ (Order.lt_succ_iff.1 hκ)⟩⟩, fun χ ⟨h1, h2, h3⟩ => ?_⟩
    exact csInf_le' ⟨h1, h2, fun θ hθ hχ hκ => ((mem_localCharacterSet_iff hAP hθ).1
      (h3 θ hθ hχ (Order.lt_succ_iff.2 hκ))).2⟩
  exact ⟨fun h' => h'.unique hl, fun h' => h' ▸ hl⟩

/-- A limit model is a model of cardinality `κ`. -/
theorem mem_and_card_eq_of_isLimitModel {δ : Ordinal.{u}} {N : Type u} [L.Structure N]
    (h : K.IsLimitModel κ δ N) : K.Mem N ∧ #N = κ := by
  obtain ⟨S, hS, -, htop⟩ := h
  refine ⟨K.mem_of_strong (hS.strong δ (lt_add_one δ)), ?_⟩
  rw [← hS.card_eq δ (lt_add_one δ), htop, mk_congr Substructure.topEquiv.toEquiv]

/-- **The two forms of the statement are equivalent.** The left side is the statement of the
article. The right side is the statement that is refuted in `P0083.not_forall_isEmpty_equiv` and
`P0083.problem_4_15`. -/
theorem statement_iff (κ : Cardinal.{u}) : Statement κ ↔
    ∀ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
      K.LS ≤ κ → I.SatisfiesH →
      ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
        δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
        δ₁.cof < I.localCharacterCardinal → δ₁.cof ≠ δ₂.cof →
        ∀ (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
          K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → IsEmpty (N₁ ≃[L] N₂) := by
  constructor
  · intro H L K I hLS hH δ₁ δ₂ h1 h2 h3 h4 h5 h6 N₁ N₂ _ _ hN₁ hN₂
    have h := hypothesis42_iff.2 ⟨hLS, hH⟩
    obtain ⟨hm₁, hc₁⟩ := mem_and_card_eq_of_isLimitModel hN₁
    obtain ⟨hm₂, hc₂⟩ := mem_and_card_eq_of_isLimitModel hN₂
    exact not_nonempty_iff.1 (H L K I h _ ((isLocalCharacterCardinal_iff h).2 rfl)
      δ₁ δ₂ h1 h2 h3 h4 h5 h6 ⟨N₁, hm₁, hc₁⟩ ⟨N₂, hm₂, hc₂⟩ hN₁ hN₂)
  · intro H L K I h μ hμ δ₁ δ₂ h1 h2 h3 h4 h5 h6 N₁ N₂ hN₁ hN₂
    obtain ⟨hLS, hH⟩ := hypothesis42_iff.1 h
    rw [(isLocalCharacterCardinal_iff h).1 hμ] at h5
    exact not_nonempty_iff.2 (H L K I hLS hH δ₁ δ₂ h1 h2 h3 h4 h5 h6 N₁ N₂ hN₁ hN₂)

/-- **The answer for a given cardinal, in the terms of the article.** Let `κ` be an infinite
cardinal with `κ ^ ℵ₀ = κ`. Then the statement of Theorem 4.1 is false for `κ` if we do not assume
that the class is tame. -/
theorem not_statement (κ : Cardinal.{u}) (h0 : ℵ₀ ≤ κ) (hκ : κ ^ (ℵ₀ : Cardinal.{u}) = κ) :
    ¬ Statement κ :=
  fun h => not_forall_isEmpty_equiv κ h0 hκ ((statement_iff κ).1 h)

/-- **Problem 4.15 of Beard and Mazari-Armida, in the terms of the article: the answer is no.**
Theorem 4.1 is not true without the assumption that the class is tame. -/
theorem problem_4_15 : ¬ ∀ κ : Cardinal.{u}, Statement κ :=
  fun h => P0083.problem_4_15 fun κ => (statement_iff κ).1 (h κ)

end Answer

end P0083.Source
