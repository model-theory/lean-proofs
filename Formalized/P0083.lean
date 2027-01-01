module

public import Formalized.P0083.Amalgam
public import Formalized.P0083.Arithmetic
public import Formalized.P0083.Full
public import Formalized.P0083.Splitting
public import Formalized.P0083.Tame
public import Formalized.P0083.Uniqueness
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# P0083: short limit models can be isomorphic without tameness

Let `K` be an abstract elementary class, let `κ ≥ LS(K)` be a cardinal, and let `δ < κ⁺` be a limit
ordinal. A `(κ, δ)`-*limit model* is the union of a continuous chain of length `δ` of models of
cardinality `κ` in which every model is universal over the one before it. J. Beard and
M. Mazari-Armida (*On the spectrum of limit models*, Ann. Pure Appl. Logic 176 (2025), 103647,
arXiv:2503.11605) study limit models under the following hypothesis, called (H) here. The class `K`
is stable in `κ`, its models of cardinality `κ` have amalgamation, joint embedding and no maximal
models, and there is an independence relation for the Galois types over these models that has
uniqueness, extension, universal continuity and local character. Let `κ_*` be the local character
cardinal of this relation. Their Theorem 4.1 says the following. Suppose that (H) holds and that `K`
is `ℵ₀`-tame. If `δ₁, δ₂ < κ⁺` are limit ordinals with `cf(δ₁) < κ_*` and `cf(δ₁) ≠ cf(δ₂)`, then no
`(κ, δ₁)`-limit model is isomorphic to a `(κ, δ₂)`-limit model. In Problem 4.15 they ask whether
this remains true without tameness.

The answer is no (`P0083.problem_4_15`). This file contains the theorems of the paper on P0083,
*Short limit models can be isomorphic without tameness*. Let `μ` be a regular cardinal, and let `κ`
be an infinite cardinal.

* **Theorem 1.5** (`P0083.exists_aec_of_isRegular`). If `κ ^ μ = κ`, then there is a class with an
  independence relation that satisfies (H) and has non-forking amalgamation, such that `κ_* = μ⁺`,
  any two limit models over the same model `M` are isomorphic over `M`, and all limit models of
  cardinality `κ` are isomorphic. The class is not `θ`-tame for any `θ < κ` (Proposition 4.4; see
  also `P0083.exists_types_ne`).
* **Theorem 1.6** (`P0083.power_eq_self`). If (H) holds for some class and some independence
  relation in `κ`, and `μ < κ_*`, then `κ ^ μ = κ`.
* **Corollary 1.7** (`P0083.exists_isomorphic_limitModels_iff`). So for limit ordinals `δ₁` and `δ₂`
  less than `κ⁺` with different cofinalities, the statement of Theorem 4.1 without tameness fails in
  `κ` if and only if `κ ^ cf(δ₁) = κ`.
* **Corollary 1.8** (`P0083.exists_aec_not_isSuperstable`). If `κ ^ μ = κ`, then there is a class
  that is stable in `κ` and has uniqueness of limit models in `κ`, but that is not superstable in
  `κ`, and for which the cardinal `κ*_κ(K)` of Boney and VanDieren is `μ⁺`. This answers a question
  of Boney and Vasey (`P0083.question_2_3_4`).

For `μ = ℵ₀` the hypothesis on `κ` is `κ ^ ℵ₀ = κ`. It holds for `κ = 2 ^ ℵ₀`. In this case
`κ_* = ℵ₁`, and the statement of Theorem 4.1 fails for the lengths `ω` and `ω₁` (`P0083.exists_aec`,
`P0083.not_forall_isEmpty_equiv`).

## The notions in Lean

The following definitions are in `Formalized.Common.AEC`. They are those of Beard and Mazari-Armida.

* `K : L.AEC` is an abstract elementary class in the language `L`. The structures live in the same
  universe as `L`. `K.Mem N` says that `N` belongs to the class. `K.Strong S` says that the
  substructure `S` of `N` is a strong substructure, that is, `S ≤ N` in the order of the class. The
  axioms are those of Shelah: closure under isomorphisms, reflexivity, transitivity, coherence, the
  two axioms on unions of chains, and the Löwenheim–Skolem axiom. The relation is a predicate on the
  substructures of one structure, and so a chain is a sequence of substructures of its union.
* `K.LS` is the Löwenheim–Skolem number. `K.Model κ` is the type of all models of cardinality `κ`.
  `K.IsStrong f` says that the embedding `f` is strong, that is, its image is a strong substructure.
* `K.SameType κ f₁ c₁ f₂ c₂` says that `c₁ ∈ N₁` and `c₂ ∈ N₂` have the same Galois type over `M`,
  where `f₁ : M → N₁` and `f₂ : M → N₂` are strong embeddings: over `M`, the models `N₁` and `N₂`
  have strong embeddings into one model of cardinality `κ` that map `c₁` and `c₂` to the same
  element. `K.Stable κ` says that there are at most `κ` Galois types of single elements over every
  model of cardinality `κ`.
* `K.IsLimitModel κ δ N` says that `N` is a `(κ, δ)`-limit model: there is a continuous chain
  `(S α)_{α ≤ δ}` of strong substructures of `N` of cardinality `κ` with `S δ = N`, such that
  `S (α + 1)` is universal over `S α` for all `α < δ`.
* `I : K.IndependenceRelation κ` is a relation `c ⫝^N_B M` for strong substructures `B ≤ M` of `N`
  and `c ∈ N`, all of cardinality `κ`, with invariance, monotonicity and base monotonicity. A Galois
  type over `M` is the type of an element `c` of a strong extension `N` of `M`. Whether it forks
  over `B` does not depend on the choice of `N` and `c`. So the properties of `I` are stated for `N`
  and `c`.
* `I.SatisfiesH` is the hypothesis (H), and `I.localCharacterCardinal` is `κ_*`. This is the least
  infinite cardinal `χ ≤ κ` such that, for all regular `θ` with `χ ≤ θ ≤ κ`, every type over the
  union of a continuous universal chain of length `θ` does not fork over some member of the chain.

The following definitions are in `Formalized.Common.AECSuperstable`.

* `K.IsLimitModelOver κ δ f`: the same as `K.IsLimitModel κ δ N`, where `f` embeds `M` in `N` and
  the chain begins with the image of `M`. `K.UniqueLimitModels κ` says that any two limit models
  over the same model `M` are isomorphic over `M`.
* `I.NonforkingAmalgamation`: non-forking amalgamation.
* `K.IsTame θ`: two types over a model are equal if their restrictions to all subsets of cardinality
  at most `θ` are equal.
* `K.Splits κ B M c`: the type of `c` over `M` splits over `B`, in the sense of `κ`-splitting.
* `K.IsSuperstable κ`: the class is superstable in `κ`, in the sense of W. Boney and S. Vasey, *A
  survey on tame abstract elementary classes*, arXiv:1512.00060v4, Definition 2.3.1. No type over
  the union of a continuous universal chain splits over all members of the chain.
* `K.splittingCardinal κ`: the cardinal `κ*_κ(K)` of W. Boney and M. M. VanDieren, *Limit models in
  strictly stable abstract elementary classes*, arXiv:1508.04717v6, Definition 2.1. It corresponds
  to `κ_*`, with "splits" in place of "forks".

`Order.IsSuccLimit δ` says that `δ` is a limit ordinal, `δ.cof` is its cofinality, and
`(Order.succ κ).ord` is the ordinal `κ⁺`. `N₁ ≃[L] N₂` is the type of all isomorphisms.

The file `Formalized.P0083.Source`, which is not imported here, contains the definitions as they
stand in the article of Beard and Mazari-Armida, where the properties of an independence relation
are stated for Galois types. It proves that the problem in this form is equivalent to the one used
here (`P0083.Source.statement_iff`), and it states the answer in the terms of the article
(`P0083.Source.problem_4_15`).

## The class

Let `Λ` be a set of cardinality `κ`. The structures consist of *marks*, *rows*, *columns* and
*readings* (`P0083.FrameOn`). Every mark has a kind, and there are `μ` kinds. Every column has a
mark and an index in `Λ`. Every reading has a row and a mark, and it has a value `0` or `1` at every
column with this mark. A group `G` of functions from `Λ` to `F₂` acts freely and transitively on the
readings with a given row and a given mark, and `g ∈ G` changes the value at a column of index `u`
by `g(u)`. The group `G` contains `g + 1` for every function `g` with exactly one value `1`, but it
does not contain the constant function `1`.

If `N` is a strong extension of `M` (`P0083.StrongOn`), then every row `x` of `N` that is not in `M`
*selects* some marks of `M`, at most one of each kind. If `x` selects `a`, then some reading with
row `x` and mark `a` has the value `1` at all columns of `M` with mark `a`. Otherwise some reading
with row `x` and mark `a` has the value `0` at all these columns.

* A row can select a new mark in every member of a chain of length `μ`, and then its type forks over
  every member (`P0083.failure`). This is impossible for chains of larger regular length, because
  a row selects at most `μ` marks (`P0083.localCharacter`).
* The marks that a row selects can be seen from `M`, but not from `N` alone. There are at most `κ`
  rows in a model of cardinality `κ`. So we can replace the reading that is constantly `1` by a
  reading that has the value `1` only at the columns with one index, with different indices for
  different rows. After this change every column has only finitely many values `1`. It follows that
  a limit model over `M` is determined by the numbers of its new marks, rows and columns
  (`P0083.Data.Ext.IsFull`, `P0083.exists_isFull`), and these do not depend on the length of the
  chain.
* A subset of `M` with less than `κ` elements contains no column of some index `ξ`, and the
  difference between the constant values `0` and `1` cannot be seen without the columns of index
  `ξ`. So the class is not tame (`P0083.exists_types_ne`).

## The proof

The construction is that of the paper, and so are the proofs of non-forking amalgamation, of
Proposition 4.4 and of Theorem 1.6. The other parts are organized in a different way.

* The paper defines the models of cardinality `κ` and extends this class to an abstract elementary
  class by a lemma of Shelah. Here the class is defined for all cardinalities at once
  (`P0083.Mem`, `P0083.aec`). For structures of cardinality at most `κ` the definition is equivalent
  to the one in the paper (`P0083.mem_iff_exists_finitary`).
* Models are given by combinatorial data (`P0083.Data`): the marks, rows and columns, the marks that
  a row selects, and a finite set of rows for every column. All models of cardinality at most `κ`
  and all their strong extensions of cardinality at most `κ` come from such data
  (`P0083.exists_data`, `P0083.exists_ext`). In the paper this is done with coordinates and codes.
* For the data of a model `M` we write down a universal extension of `M` (`P0083.V`). The paper
  calls it a full extension. A single lemma on embeddings into this extension
  (`P0083.exists_into_V`) yields amalgamation, joint embedding, stability, and the extension
  property of the independence relation. The paper constructs free amalgams, and it derives
  stability from a description of all Galois types.
* The uniqueness property of the independence relation is proved with embeddings of the universal
  extension into itself (`P0083.selfHom`), and not with the description of all Galois types.
* The paper cites the existence of limit models. Here it is proved that there are limit models of
  all lengths over every model if every model has a universal extension
  (`AEC.HasUniversalExtensions.exists_isLimitModelOver` in `Formalized.Common.AECChains`).
* The tree in the proof of Theorem 1.6 is constructed inside of one universal chain that is chosen
  first (`Formalized.P0083.Steps`, `Formalized.P0083.Tree`, `Formalized.P0083.Arithmetic`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Cardinal Ordinal

universe u

namespace P0083

/-! ### The class -/

section

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ] [Infinite Λ]

/-- The Löwenheim–Skolem number of the class is `|Λ|`, if there are at most `|Λ|` kinds. -/
theorem LS_aec (h : #(Kind Λ) ≤ #Λ) : (aec Λ).LS = #Λ := by
  refine le_antisymm (LS_aec_le h) (le_csInf (aec Λ).exists_lowenheimSkolem ?_)
  rintro χ ⟨-, h, -⟩
  -- there is a relation symbol for every index
  refine (mk_le_of_injective (f := fun w : Λ =>
    (.inr ⟨1, Rel.is (.col w)⟩ : (Lang Λ).Symbols)) fun w w' hw => ?_).trans h
  cases hw
  rfl

/-- The class with its independence relation satisfies Hypothesis (H). -/
theorem satisfiesH (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ) :
    (indep Λ).SatisfiesH where
  stable := stable hΛ
  amalgamation := amalgamation hΛ
  jointEmbedding := jointEmbedding hΛ
  noMaximalModels := noMaximalModels hΛ
  uniqueness := uniqueness hΛ
  extension := extension hΛ
  universalContinuity := universalContinuity
  localCharacter := ⟨Order.succ #(Kind Λ), isRegular_succ hμ.aleph0_le,
    Order.succ_le_of_lt (card_kind_lt hΛ), fun _ hθ h _ =>
      localCharacter hθ (Order.succ_le_iff.1 h)⟩

/-- The local character cardinal of the independence relation is `μ⁺`, where `μ` is the number of
kinds. -/
theorem localCharacterCardinal_indep (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ) :
    (indep Λ).localCharacterCardinal = Order.succ #(Kind Λ) := by
  have h0 : ℵ₀ ≤ Order.succ #(Kind Λ) := hμ.aleph0_le.trans (Order.le_succ _)
  have h1 : Order.succ #(Kind Λ) ≤ #Λ := Order.succ_le_of_lt (card_kind_lt hΛ)
  have h2 : ∀ θ : Cardinal.{u}, θ.IsRegular → Order.succ #(Kind Λ) ≤ θ →
      (indep Λ).LocalCharacter θ := fun _ hθ h => localCharacter hθ (Order.succ_le_iff.1 h)
  refine le_antisymm (csInf_le' ⟨h0, h1, fun θ hθ h _ N S c hS _ => h2 θ hθ h N S c hS⟩)
    (le_csInf ⟨_, h0, h1, fun θ hθ h _ N S c hS _ => h2 θ hθ h N S c hS⟩ ?_)
  rintro χ ⟨-, -, hχ⟩
  by_contra hlt
  have hδ := isSuccLimit_ord hμ.aleph0_le
  have hδ1 : (#(Kind Λ)).ord < (#(Kind Λ)).ord + 1 := by simp
  -- there is no local character for chains of length `μ`
  obtain ⟨N, S, c, hS, hc, -, hf⟩ := failure hΛ hδ (card_ord _).le
  obtain ⟨α, hα, h⟩ := hχ _ hμ (Order.lt_succ_iff.1 (not_le.1 hlt)) (card_kind_lt hΛ).le N S c
    (hS.mono_length hδ1.le) fun β hβ => hc β (hβ.trans hδ1)
  rw [← hc _ hδ1 hδ] at h
  exact (hf α hα).1 h

end

/-! ### Limit models over a model, superstability -/

section

variable {Λ : Type u} [HasKinds Λ] [DecidableEq Λ] [Infinite Λ]

/-- Every model of cardinality `|Λ|` has a universal extension. -/
theorem hasUniversalExtensions (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ) :
    (aec Λ).HasUniversalExtensions #Λ :=
  ((satisfiesH hμ hΛ).exists_steps hμ.aleph0_le
    ((Order.lt_succ _).trans_eq (localCharacterCardinal_indep hμ hΛ).symm)).1

/-- There are limit models of all lengths over every model `M`. -/
theorem exists_limitModelOver (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ)
    (M : (aec Λ).Model #Λ) {δ : Ordinal.{u}} (hδ : δ < (Order.succ #Λ).ord) :
    ∃ (N : (aec Λ).Model #Λ) (f : M ↪[Lang Λ] N), (aec Λ).IsLimitModelOver #Λ δ f :=
  (hasUniversalExtensions hμ hΛ).exists_isLimitModelOver (aleph0_le_mk Λ) M
    (Order.lt_succ_iff.1 (lt_ord.1 hδ))

/-- The class is not superstable in `|Λ|`: there is a continuous universal chain of length `ω` and a
type over its union that splits over every member. -/
theorem not_isSuperstable (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ) :
    ¬ (aec Λ).IsSuperstable #Λ := by
  intro H
  obtain ⟨N, S, c, hS, hc, -, hf⟩ :=
    failure hΛ isSuccLimit_omega0 (card_omega0.trans_le hμ.aleph0_le)
  obtain ⟨α, hα, h⟩ := H.exists_not_splits ω isSuccLimit_omega0
    (lt_ord.2 (card_omega0.trans_lt (Order.lt_succ_iff.2 (aleph0_le_mk Λ)))) N S c hS hc
  exact h (hf α hα).2

/-- The universal local character cardinal of non-splitting is `μ⁺`, where `μ` is the number of
kinds. -/
theorem splittingCardinal_aec (hμ : (#(Kind Λ)).IsRegular) (hΛ : #Λ ^ #(Kind Λ) = #Λ) :
    (aec Λ).splittingCardinal #Λ = Order.succ #(Kind Λ) := by
  refine (IsLeast.csInf_eq ⟨⟨isRegular_succ hμ.aleph0_le, Order.succ_le_of_lt (card_kind_lt hΛ),
    fun θ hθ h h' N S c hS hc _ => ?_⟩, ?_⟩)
  · -- non-forking implies non-splitting
    obtain ⟨α, hα, h1⟩ :=
      localCharacter hθ (Order.succ_le_iff.1 h) N S c (hS.mono_length le_self_add)
    rw [← hc θ.ord (by simp) (isSuccLimit_ord hθ.aleph0_le)] at h1
    exact ⟨α, hα, AEC.IndependenceRelation.not_splits (I := indep Λ) (uniqueness hΛ)
      (hS.isTriple hα.le (by simp)) h1⟩
  · rintro χ ⟨-, -, hχ⟩
    by_contra hlt
    obtain ⟨N, S, c, hS, hc, hcS, hf⟩ :=
      failure hΛ (isSuccLimit_ord hμ.aleph0_le) (card_ord #(Kind Λ)).le
    obtain ⟨α, hα, h⟩ := hχ _ hμ (Order.lt_succ_iff.1 (not_le.1 hlt)) (card_kind_lt hΛ).le N S c
      hS hc hcS
    exact h (hf α hα).2

end

/-! ### The theorems of the paper -/

/-- **Theorem 1.5 and Proposition 4.4 of the paper.** Let `μ` be a regular cardinal, and let `κ` be
an infinite cardinal with `κ ^ μ = κ`. There are an abstract elementary class `K` with
Löwenheim–Skolem number `κ` and an independence relation on its models of cardinality `κ` with the
following properties.

1. There are models of cardinality `κ`, Hypothesis (H) holds, and the relation has non-forking
   amalgamation.
2. The local character cardinal of the relation is `μ⁺`.
3. For every model `M` of cardinality `κ` and every limit ordinal `δ < κ⁺` there is a
   `(κ, δ)`-limit model over `M`. Any two limit models over the same model `M` are isomorphic over
   `M`, whatever their lengths are.
4. Any two limit models of cardinality `κ` are isomorphic, whatever their lengths are.
5. The class is not `θ`-tame for any `θ < κ`. -/
theorem exists_aec_of_isRegular (μ κ : Cardinal.{u}) (hμ : μ.IsRegular) (h0 : ℵ₀ ≤ κ)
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
  classical
  obtain ⟨Λ, rfl⟩ : ∃ Λ : Type u, #Λ = κ := ⟨κ.out, κ.mk_out⟩
  have : Infinite Λ := Cardinal.infinite_iff.2 h0
  -- there are `μ` kinds
  obtain ⟨X, rfl⟩ : ∃ X : Type u, #X = μ := ⟨μ.out, μ.mk_out⟩
  let _ : HasKinds Λ := ⟨X⟩
  have : Nonempty (Kind Λ) := mk_ne_zero_iff.1 hμ.ne_zero
  obtain ⟨N, -⟩ := failure hκ isSuccLimit_omega0 (card_omega0.trans_le hμ.aleph0_le)
  exact ⟨Lang Λ, aec Λ, indep Λ, LS_aec (card_kind_lt hκ).le, ⟨N⟩, satisfiesH hμ hκ,
    nonforkingAmalgamation, localCharacterCardinal_indep hμ hκ,
    fun M δ _ hδ => exists_limitModelOver hμ hκ M hδ, uniqueLimitModels hκ,
    fun δ₁ δ₂ N₁ N₂ _ _ h₁ h₂ H₁ H₂ => limitModel_equiv hκ h₁ h₂ H₁ H₂,
    fun θ hθ => not_isTame hκ hθ⟩

/-- **Theorem 1.6 of the paper.** Suppose that Hypothesis (H) holds for a class `K` and an
independence relation `I` on its models of cardinality `κ`, and let `μ` be a regular cardinal less
than the local character cardinal of `I`. Then `κ ^ μ = κ`. -/
theorem power_eq_self {L : Language.{u, u}} {K : L.AEC} {κ : Cardinal.{u}}
    {I : K.IndependenceRelation κ} (hI : I.SatisfiesH) {μ : Cardinal.{u}} (hμ : μ.IsRegular)
    (h : μ < I.localCharacterCardinal) : κ ^ μ = κ :=
  hI.power_eq_self hμ.aleph0_le h

/-- **Corollary 1.7 of the paper.** Let `κ` be an infinite cardinal, and let `δ₁` and `δ₂` be limit
ordinals less than `κ⁺`. There is a class with an independence relation that satisfies (H), such
that the cofinality of `δ₁` is less than the local character cardinal and some `(κ, δ₁)`-limit model
is isomorphic to some `(κ, δ₂)`-limit model, if and only if `κ ^ cf(δ₁) = κ`. The case
`cf(δ₁) ≠ cf(δ₂)` shows for which lengths the statement in Problem 4.15 of Beard and Mazari-Armida
fails. -/
theorem exists_isomorphic_limitModels_iff {κ : Cardinal.{u}} (h0 : ℵ₀ ≤ κ) {δ₁ δ₂ : Ordinal.{u}}
    (h₁ : Order.IsSuccLimit δ₁) (h₂ : Order.IsSuccLimit δ₂) (h₁' : δ₁ < (Order.succ κ).ord)
    (h₂' : δ₂ < (Order.succ κ).ord) :
    (∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ) (N₁ N₂ : K.Model κ),
      K.LS ≤ κ ∧ I.SatisfiesH ∧ δ₁.cof < I.localCharacterCardinal ∧
      K.IsLimitModel κ δ₁ N₁ ∧ K.IsLimitModel κ δ₂ N₂ ∧ Nonempty (N₁ ≃[L] N₂)) ↔
      κ ^ δ₁.cof = κ := by
  constructor
  · rintro ⟨L, K, I, -, -, -, hI, h, -⟩
    exact power_eq_self hI (isRegular_cof h₁) h
  · intro hκ
    obtain ⟨L, K, I, hLS, ⟨M⟩, hI, -, hloc, hex, -, hiso, -⟩ :=
      exists_aec_of_isRegular δ₁.cof κ (isRegular_cof h₁) h0 hκ
    obtain ⟨N₁, f₁, hN₁⟩ := hex M δ₁ h₁ h₁'
    obtain ⟨N₂, f₂, hN₂⟩ := hex M δ₂ h₂ h₂'
    exact ⟨L, K, I, N₁, N₂, hLS.le, hI, hloc ▸ Order.lt_succ _, hN₁.isLimitModel,
      hN₂.isLimitModel, hiso δ₁ δ₂ N₁ N₂ h₁ h₂ hN₁.isLimitModel hN₂.isLimitModel⟩

/-- **Corollary 1.8 of the paper.** Let `μ` be a regular cardinal, and let `κ` be an infinite
cardinal with `κ ^ μ = κ`. There is an abstract elementary class `K` with Löwenheim–Skolem number
`κ` that is stable in `κ`, whose models of cardinality `κ` exist and have amalgamation, joint
embedding and no maximal models, with the following properties.

1. Over every model of cardinality `κ` there are limit models of all lengths. The class has
   uniqueness of limit models in `κ`, but it is not superstable in `κ`.
2. For every regular `α ≤ κ`, the `(κ, α)`-limit models are isomorphic to the `(κ, κ)`-limit models.
   But the cardinal `κ*_κ(K)` of Boney and VanDieren is `μ⁺`. -/
theorem exists_aec_not_isSuperstable (μ κ : Cardinal.{u}) (hμ : μ.IsRegular) (h0 : ℵ₀ ≤ κ)
    (hκ : κ ^ μ = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC), K.LS = κ ∧ K.Stable κ ∧ Nonempty (K.Model κ) ∧
      K.Amalgamation κ ∧ K.JointEmbedding κ ∧ K.NoMaximalModels κ ∧
      (∀ (M : K.Model κ) (δ : Ordinal.{u}), Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : K.Model κ) (f : M ↪[L] N), K.IsLimitModelOver κ δ f) ∧
      K.UniqueLimitModels κ ∧ ¬ K.IsSuperstable κ ∧
      (∀ α : Cardinal.{u}, α.IsRegular → α ≤ κ → ∀ N₁ N₂ : K.Model κ,
        K.IsLimitModel κ α.ord N₁ → K.IsLimitModel κ κ.ord N₂ → Nonempty (N₁ ≃[L] N₂)) ∧
      K.splittingCardinal κ = Order.succ μ := by
  classical
  obtain ⟨Λ, rfl⟩ : ∃ Λ : Type u, #Λ = κ := ⟨κ.out, κ.mk_out⟩
  have : Infinite Λ := Cardinal.infinite_iff.2 h0
  -- there are `μ` kinds
  obtain ⟨X, rfl⟩ : ∃ X : Type u, #X = μ := ⟨μ.out, μ.mk_out⟩
  let _ : HasKinds Λ := ⟨X⟩
  obtain ⟨N, -⟩ := failure hκ isSuccLimit_omega0 (card_omega0.trans_le hμ.aleph0_le)
  have hH := satisfiesH hμ hκ
  exact ⟨Lang Λ, aec Λ, LS_aec (card_kind_lt hκ).le, hH.stable, ⟨N⟩, hH.amalgamation,
    hH.jointEmbedding, hH.noMaximalModels, fun M δ _ hδ => exists_limitModelOver hμ hκ M hδ,
    uniqueLimitModels hκ, not_isSuperstable hμ hκ,
    fun α hα _ N₁ N₂ H₁ H₂ => limitModel_equiv hκ (isSuccLimit_ord hα.aleph0_le)
      (isSuccLimit_ord h0) H₁ H₂, splittingCardinal_aec hμ hκ⟩

/-- **The question of Boney and Vasey: the answer is no.** Question 2.3.4 in *A survey on tame
abstract elementary classes* asks whether the following is true. Let `K` be an abstract elementary
class, and let `κ ≥ LS(K)`. Suppose that `K` is stable in `κ` and that the class of models of
cardinality `κ` is not empty and has amalgamation, joint embedding and no maximal models. Then `K`
has uniqueness of limit models in `κ` if and only if it is superstable in `κ`. This is false. -/
theorem question_2_3_4 :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC), K.LS ≤ κ → Nonempty (K.Model κ) →
      K.Amalgamation κ → K.JointEmbedding κ → K.NoMaximalModels κ → K.Stable κ →
      (K.UniqueLimitModels κ ↔ K.IsSuperstable κ) := by
  intro H
  obtain ⟨L, K, hLS, hst, hne, hAP, hJEP, hNMM, -, hu, hs, -⟩ :=
    exists_aec_not_isSuperstable ℵ₀ 𝔠 isRegular_aleph0 aleph0_le_continuum continuum_power_aleph0
  exact hs ((H 𝔠 L K hLS.le hne hAP hJEP hNMM hst).1 hu)

/-! ### The answer to Problem 4.15 -/

/-- If `κ ^ ℵ₀ = κ` for an infinite cardinal `κ`, then `κ` is uncountable. -/
theorem aleph_one_le {κ : Cardinal.{u}} (h0 : ℵ₀ ≤ κ) (hκ : κ ^ (ℵ₀ : Cardinal.{u}) = κ) :
    ℵ₁ ≤ κ :=
  calc ℵ₁ ≤ 𝔠 := aleph_one_le_continuum
    _ = 2 ^ (ℵ₀ : Cardinal.{u}) := two_power_aleph0.symm
    _ ≤ κ ^ (ℵ₀ : Cardinal.{u}) :=
      Cardinal.power_le_power_right ((natCast_lt_aleph0 (n := 2)).le.trans h0)
    _ = κ := hκ

/-- **Theorem.** Let `κ` be an infinite cardinal with `κ ^ ℵ₀ = κ`. There are an abstract elementary
class `K` with Löwenheim–Skolem number `κ` and an independence relation on its models of cardinality
`κ` with the following properties.

1. Hypothesis (H) of Beard and Mazari-Armida holds. That is, `K` is stable in `κ`, its models of
   cardinality `κ` have amalgamation, joint embedding and no maximal models, and the relation has
   uniqueness, extension, universal continuity, and local character for all large regular cardinals.
2. The local character cardinal of the relation is `ℵ₁`.
3. For every limit ordinal `δ < κ⁺` there is a `(κ, δ)`-limit model.
4. All limit models of cardinality `κ` are isomorphic, whatever their lengths are. -/
theorem exists_aec (κ : Cardinal.{u}) (h0 : ℵ₀ ≤ κ) (hκ : κ ^ (ℵ₀ : Cardinal.{u}) = κ) :
    ∃ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
      K.LS = κ ∧ I.SatisfiesH ∧ I.localCharacterCardinal = ℵ₁ ∧
      (∀ δ : Ordinal.{u}, Order.IsSuccLimit δ → δ < (Order.succ κ).ord →
        ∃ (N : Type u) (_ : L.Structure N), K.IsLimitModel κ δ N) ∧
      ∀ (δ₁ δ₂ : Ordinal.{u}) (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
        Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
        K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → Nonempty (N₁ ≃[L] N₂) := by
  obtain ⟨L, K, I, hLS, ⟨M⟩, hI, -, hloc, hex, -, hiso, -⟩ :=
    exists_aec_of_isRegular ℵ₀ κ isRegular_aleph0 h0 hκ
  refine ⟨L, K, I, hLS, hI, hloc.trans succ_aleph0, fun δ h1 h2 => ?_, hiso⟩
  obtain ⟨N, f, hN⟩ := hex M δ h1 h2
  exact ⟨N, _, hN.isLimitModel⟩

/-- **The answer for a given cardinal.** Let `κ` be an infinite cardinal with `κ ^ ℵ₀ = κ`. Then the
statement in Problem 4.15 of Beard and Mazari-Armida fails for `κ`. The counterexample is the class
of `P0083.exists_aec` with the lengths `ω` and `ω₁`. -/
theorem not_forall_isEmpty_equiv (κ : Cardinal.{u}) (h0 : ℵ₀ ≤ κ)
    (hκ : κ ^ (ℵ₀ : Cardinal.{u}) = κ) :
    ¬ ∀ (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
        K.LS ≤ κ → I.SatisfiesH →
        ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
          δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
          δ₁.cof < I.localCharacterCardinal → δ₁.cof ≠ δ₂.cof →
          ∀ (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
            K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → IsEmpty (N₁ ≃[L] N₂) := by
  intro H
  obtain ⟨L, K, I, hLS, hH, hloc, hex, hiso⟩ := exists_aec κ h0 hκ
  have hω : (ω : Ordinal.{u}) < (Order.succ κ).ord := by
    rwa [lt_ord, card_omega0, Order.lt_succ_iff]
  have hω₁ : (ω₁ : Ordinal.{u}) < (Order.succ κ).ord := by
    rw [lt_ord, card_omega, Order.lt_succ_iff]
    exact aleph_one_le h0 hκ
  have hl := isSuccLimit_omega0
  have hl₁ := isSuccLimit_omega 1
  obtain ⟨N₁, _, hN₁⟩ := hex ω hl hω
  obtain ⟨N₂, _, hN₂⟩ := hex ω₁ hl₁ hω₁
  obtain ⟨e⟩ := hiso ω ω₁ N₁ N₂ hl hl₁ hN₁ hN₂
  refine (H L K I hLS.le hH ω ω₁ hl hl₁ hω hω₁ ?_ ?_ N₁ N₂ hN₁ hN₂).false e
  · rw [hloc, cof_omega0]
    exact aleph0_lt_aleph_one
  · rw [cof_omega0, cof_omega_one]
    exact aleph0_lt_aleph_one.ne

/-- **Problem 4.15 of Beard and Mazari-Armida: the answer is no.** Consider the following statement.
Let `K` be an abstract elementary class, let `κ ≥ LS(K)` be a cardinal, and let `I` be an
independence relation on the models of cardinality `κ` that satisfies Hypothesis (H). Let `δ₁` and
`δ₂` be limit ordinals less than `κ⁺` such that the cofinality of `δ₁` is less than the local
character cardinal of `I` and different from the cofinality of `δ₂`. Then no `(κ, δ₁)`-limit model
is isomorphic to a `(κ, δ₂)`-limit model. This statement is false. -/
theorem problem_4_15 :
    ¬ ∀ (κ : Cardinal.{u}) (L : Language.{u, u}) (K : L.AEC) (I : K.IndependenceRelation κ),
        K.LS ≤ κ → I.SatisfiesH →
        ∀ δ₁ δ₂ : Ordinal.{u}, Order.IsSuccLimit δ₁ → Order.IsSuccLimit δ₂ →
          δ₁ < (Order.succ κ).ord → δ₂ < (Order.succ κ).ord →
          δ₁.cof < I.localCharacterCardinal → δ₁.cof ≠ δ₂.cof →
          ∀ (N₁ N₂ : Type u) [L.Structure N₁] [L.Structure N₂],
            K.IsLimitModel κ δ₁ N₁ → K.IsLimitModel κ δ₂ N₂ → IsEmpty (N₁ ≃[L] N₂) :=
  fun H => not_forall_isEmpty_equiv 𝔠 aleph0_le_continuum continuum_power_aleph0 (H 𝔠)

end P0083
