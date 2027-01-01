module

public import Formalized.P0063
import Formalized.P0063.Sequences
import Formalized.Common.Monster.Saturated

/-!
# Existence for Kim-forking in NSOP₁ theories

The theorems of `P0063.Challenge` with their proofs. This file has three parts.

* The definitions of `P0063.Challenge`, word for word.
* A comparison of these definitions with those of the library. The library defines dividing and
  forking in arbitrary structures, by elementary extensions. In a monster model this is the same.
* The theorems. They are proved in `Formalized.P0063`, where the tuples may be infinite.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language

universe u v w

namespace P0063

variable (L : Language.{u, v}) {𝕄 : Type w} [L.Structure 𝕄] {m n : ℕ}

/-! ### Types over a set, and monster models -/

/-- The tuples `a` and `b`, with the same index set `α`, have the **same type over the set `C`**:
they lie in the same sets that are definable with parameters from `C`. In other words, they satisfy
the same formulas with parameters from `C`. -/
def SameTypeOver {α : Type*} (C : Set 𝕄) (a b : α → 𝕄) : Prop :=
  ∀ D : Set (α → 𝕄), C.Definable L D → (a ∈ D ↔ b ∈ D)

/-- The structure `𝕄` is a **monster model** for the cardinal `κ`: it is `κ`-saturated and strongly
`κ`-homogeneous. (P. Simon, *A guide to NIP theories*, Section 1.1.) -/
structure IsMonster (κ : Cardinal.{w}) (𝕄 : Type w) [L.Structure 𝕄] : Prop where
  /-- Let `𝓕` be a family of sets of elements that are definable with parameters from a set `A` with
  fewer than `κ` elements. If any finitely many sets in `𝓕` have a common element, then all of them
  have a common element. -/
  saturated (A : Set 𝕄) (𝓕 : Set (Set 𝕄)) : #A < κ → (∀ D ∈ 𝓕, A.Definable₁ L D) →
    (∀ 𝓖 ⊆ 𝓕, 𝓖.Finite → (⋂₀ 𝓖).Nonempty) → (⋂₀ 𝓕).Nonempty
  /-- If two tuples with fewer than `κ` entries have the same type over the empty set, then some
  automorphism maps the first one to the second one. -/
  homogeneous {ι : Type w} (a b : ι → 𝕄) : #ι < κ → SameTypeOver L ∅ a b →
    ∃ σ : 𝕄 ≃[L] 𝕄, ∀ i, σ (a i) = b i

/-! ### NSOP₁ theories and forking

The definitions are those of B. Kim, J. Kim and H. Lee, *Existence in NSOP₁ theories*, with the
numbers of arXiv:2405.13741v2. -/

/-- The theory of `𝕄` is **NSOP₁**: no formula `φ(x; y)` has the property SOP₁. This property says
that there are tuples `bₛ` for all finite sequences `s` of zeros and ones such that for every `s`
some tuple `a` satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`, but no tuple
`a` satisfies both `φ(x; bₜ)` and `φ(x; bₛ₁)` if `t` extends `s0`. In Lean, `false` stands for zero
and `true` for one, `s ++ [true]` is the sequence `s1`, and `t <+: s` says that `t` is an initial
segment of `s`. (Definition 1.6. There it is required that the formulas `φ(x; bₜ)` for all initial
segments of an infinite sequence are consistent. By compactness this is the same.) -/
def IsNSOP1 (𝕄 : Type w) [L.Structure 𝕄] : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ ∃ b : List Bool → Fin n → 𝕄,
    (∀ s : List Bool, ∃ a : Fin m → 𝕄, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, s ++ [false] <+: t →
      ¬ ∃ a : Fin m → 𝕄, φ.Realize (Sum.elim a (b t)) ∧ φ.Realize (Sum.elim a (b (s ++ [true])))

/-- The sequence `c₀, c₁, …` of `n`-tuples is **indiscernible over the set `C`**: for all indices
`i₁ < … < iₖ` and `j₁ < … < jₖ`, the tuples `(c i₁, …, c iₖ)` and `(c j₁, …, c jₖ)` have the same
type over `C`. -/
def IsIndiscernible (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  ∀ (k : ℕ) (i j : Fin k → ℕ), StrictMono i → StrictMono j →
    SameTypeOver L C (fun p : Fin k × Fin n => c (i p.1) p.2) fun p => c (j p.1) p.2

/-- The formula `φ(x; b)` **divides** over the set `C`: there is a sequence `c₀, c₁, …` with
`c₀ = b` that is indiscernible over `C` such that no tuple satisfies all formulas `φ(x; cᵢ)`.
(Definition 1.1(1).) -/
def Divides (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ c : ℕ → Fin n → 𝕄, IsIndiscernible L C c ∧ c 0 = b ∧
    ¬ ∃ a : Fin m → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which divides over `C`. (Definition 1.1(1).) -/
def Forks (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (k : Fin r → ℕ) (ψ : ∀ l, L.Formula (Fin m ⊕ Fin (k l))) (d : ∀ l, Fin (k l) → 𝕄),
    (∀ l, Divides L (ψ l) (d l) C) ∧
    ∀ a : Fin m → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

/-- The type of the tuple `a` over the set `B` **forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that forks over `C`. (Definition 1.1(1). There it
is required that the type implies such a formula. By compactness this is the same if `B` is
small.) -/
def TypeForks (a : Fin m → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ Forks L φ b C

/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C`**: it is
indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the entries of the tuples
`cⱼ` with `j < i` does not fork over `C`. (Definition 1.1(3).) -/
def IsMorleySequence (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  IsIndiscernible L C c ∧ ∀ i, ¬ TypeForks L (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

/-! ### Kim-forking -/

/-- The formula `φ(x; b)` **Kim-divides** over the set `C`: there is a Morley sequence `c₀, c₁, …`
over `C` with `c₀ = b` such that no tuple satisfies all formulas `φ(x; cᵢ)`. If the type of `b` over
`C` forks over `C`, then there is no such sequence, and so no formula `φ(x; b)` Kim-divides over
`C`. (Definition 1.4(1). If `C` is a model and the theory is NSOP₁, then this is equivalent to the
original definition by I. Kaplan and N. Ramsey, *On Kim-independence*, arXiv:1702.03894v2,
Definition 3.13, by Theorem 7.7 there.) -/
def KimDivides (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ c : ℕ → Fin n → 𝕄, IsMorleySequence L C c ∧ c 0 = b ∧
    ¬ ∃ a : Fin m → 𝕄, ∀ i, φ.Realize (Sum.elim a (c i))

/-- The formula `φ(x; b)` **Kim-forks** over the set `C`: it implies a disjunction of finitely many
formulas `ψ₁(x; d₁), …, ψᵣ(x; dᵣ)` each of which Kim-divides over `C`. (Definition 1.4(1).) -/
def KimForks (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄) (C : Set 𝕄) : Prop :=
  ∃ (r : ℕ) (k : Fin r → ℕ) (ψ : ∀ l, L.Formula (Fin m ⊕ Fin (k l))) (d : ∀ l, Fin (k l) → 𝕄),
    (∀ l, KimDivides L (ψ l) (d l) C) ∧
    ∀ a : Fin m → 𝕄, φ.Realize (Sum.elim a b) → ∃ l, (ψ l).Realize (Sum.elim a (d l))

/-- The type of the tuple `a` over the set `B` **Kim-forks** over the set `C`: it contains a formula
`φ(x; b)`, where `b` is a finite tuple from `B`, that Kim-forks over `C`. (Definition 1.4(1). There
it is required that the type implies such a formula. By compactness this is the same if `B` is
small.) -/
def TypeKimForks (a : Fin m → 𝕄) (B C : Set 𝕄) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (b : Fin n → 𝕄),
    (∀ i, b i ∈ B) ∧ φ.Realize (Sum.elim a b) ∧ KimForks L φ b C

/-- The sequence `c₀, c₁, …` of tuples is a **Morley sequence over the set `C` in the sense of
Kim-forking**: it is indiscernible over `C`, and for every `i` the type of `cᵢ` over `C` and the
entries of the tuples `cⱼ` with `j < i` does not Kim-fork over `C`. (Definition 1.4(3).) -/
def IsKimMorleySequence (C : Set 𝕄) (c : ℕ → Fin n → 𝕄) : Prop :=
  IsIndiscernible L C c ∧ ∀ i, ¬ TypeKimForks L (c i) (C ∪ {x | ∃ j < i, ∃ k, x = c j k}) C

/-! ### Comparison with the definitions of the library -/

section Comparison

variable {L} {C : Set 𝕄}

/-- Types over a set are the same as in the library. -/
theorem sameTypeOver_iff {α : Type*} {a b : α → 𝕄} : SameTypeOver L C a b ↔ L.SameTypeOver C a b :=
  sameTypeOver_iff_forall_definable.symm

/-- Indiscernible sequences are the same as in the library. -/
theorem isIndiscernible_iff {c : ℕ → Fin n → 𝕄} :
    IsIndiscernible L C c ↔ L.IsIndiscernibleSeq C c := by
  simp only [IsIndiscernible, isIndiscernibleSeq_iff_sameTypeOver, sameTypeOver_iff]

/-- Monster models are the same as in the library, where saturated structures are defined by
complete types in a language with new constants for the parameters. -/
theorem isMonster_iff [Nonempty 𝕄] {κ : Cardinal.{w}} (hκ : ℵ₀ ≤ κ) :
    IsMonster L κ 𝕄 ↔ L.IsMonster κ 𝕄 := by
  classical
  constructor
  · refine fun h => ⟨⟨fun {ι} a ha => ?_⟩, fun a b hι hab => h.homogeneous a b hι
      (sameTypeOver_iff.2 (sameTypeOver_empty_iff.2 hab))⟩
    let : (constantsOn ι).Structure 𝕄 := constantsOn.structure a
    intro p
    -- the sentences of `p` as formulas with the variables `ι` for the parameters
    let c (σ : L[[ι]][[Unit]].Sentence) : L.Formula (ι ⊕ Unit) :=
      BoundedFormula.constantsVarsEquiv (Formula.equivSentence.symm σ)
    have hc (σ : L[[ι]][[Unit]].Sentence) (x : 𝕄) : (c σ).Realize (Sum.elim a fun _ => x) ↔
        σ ∈ (L[[ι]].completeTheory 𝕄).typeOf fun _ : Unit => x :=
      BoundedFormula.realize_constantsVarsEquiv.trans Theory.CompleteType.mem_typeOf.symm
    -- the sets that they define
    let D (σ : L[[ι]][[Unit]].Sentence) : Set 𝕄 := {x | (c σ).Realize (Sum.elim a fun _ => x)}
    have hD (σ : L[[ι]][[Unit]].Sentence) : (Set.range a).Definable₁ L (D σ) := by
      refine Set.definable_iff_exists_formula_sum.2 ⟨(c σ).relabel
        (Sum.map (fun i => ⟨a i, i, rfl⟩) fun _ => 0), ?_⟩
      ext x
      simp only [D, Set.mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map]
      rfl
    obtain ⟨x, hx⟩ := h.saturated (Set.range a) (D '' {σ | σ ∈ p}) (mk_range_le.trans_lt ha)
      (by rintro _ ⟨σ, -, rfl⟩; exact hD σ) fun 𝓖 h𝓖 hfin => by
        obtain ⟨t, ht, rfl⟩ := Set.subset_image_iff.1 h𝓖
        obtain ⟨s, hs, hst⟩ : ∃ s : Finset L[[ι]][[Unit]].Sentence,
            (s : Set _) ⊆ t ∧ D '' s = D '' t := by
          obtain ⟨s, hs, h⟩ := Set.exists_subset_bijOn t D
          have hsfin : s.Finite := Set.Finite.of_finite_image (h.image_eq ▸ hfin) h.injOn
          exact ⟨hsfin.toFinset, by simpa using hs, by simpa using h.image_eq⟩
        obtain ⟨x, hx⟩ := p.exists_forall_mem_typeOf s (hs.trans ht)
        refine ⟨x (), ?_⟩
        rw [← hst]
        rintro _ ⟨σ, hσ, rfl⟩
        exact (hc σ _).2 (hx σ hσ)
    have hx (σ : L[[ι]][[Unit]].Sentence) (hσ : σ ∈ p) :
        σ ∈ (L[[ι]].completeTheory 𝕄).typeOf fun _ : Unit => x :=
      (hc σ x).1 (hx _ ⟨σ, hσ, rfl⟩)
    refine ⟨inferInstance, fun _ => x, SetLike.ext fun σ => ⟨fun hσ => ?_, hx σ⟩⟩
    by_contra hn
    exact (Theory.CompleteType.not_mem_iff _ σ).1 (hx _ ((p.not_mem_iff σ).2 hn)) hσ
  · refine fun h => ⟨fun A 𝓕 hA h𝓕 hfin => ?_, fun a b hι hab => h.exists_equiv a b hι
      (sameTypeOver_empty_iff.1 (sameTypeOver_iff.1 hab))⟩
    let f : Set 𝕄 → Set (Fin 1 → 𝕄) := fun D => {x | x 0 ∈ D}
    obtain ⟨x, hx⟩ := h.isSaturated.sInter_nonempty hκ hA (J := Fin 1) (lift_mk_lt_of_finite hκ)
      (𝓕 := f '' 𝓕) (by rintro _ ⟨D, hD, rfl⟩; exact h𝓕 D hD) fun s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨x, hx⟩ := hfin t ht t.finite_toSet
        refine ⟨fun _ => x, ?_⟩
        rintro _ hX
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hX
        exact hx D hD
    exact ⟨x 0, fun D hD => hx _ ⟨D, hD, rfl⟩⟩

variable {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]

include κ

/-- Dividing over a small set is the same as in the library. -/
theorem divides_iff [SmallerThan κ C] {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → 𝕄} :
    Divides L φ b C ↔ φ.Divides b C := by
  simp only [Divides, divides_iff_exists_isIndiscernibleSeq, isIndiscernible_iff]

/-- Forking over a small set is the same as in the library. -/
theorem forks_iff [SmallerThan κ C] {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → 𝕄} :
    Forks L φ b C ↔ φ.Forks b C := by
  simp only [Forks, forks_iff_exists_divides, divides_iff]

/-- A type forks over a small set if and only if it does in the sense of the library. -/
theorem typeForks_iff [SmallerThan κ C] {a : Fin m → 𝕄} {B : Set 𝕄} :
    TypeForks L a B C ↔ L.TypeForks a B C := by
  simp only [TypeForks, FirstOrder.Language.TypeForks, forks_iff]

/-- Kim-dividing over a small set is the same as in the library. -/
theorem kimDivides_iff [SmallerThan κ C] {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → 𝕄} :
    KimDivides L φ b C ↔ φ.KimDividesOver b C := by
  simp only [KimDivides, Formula.KimDividesOver, IsMorleySequence, IsMorleySequenceOver,
    isIndiscernible_iff, typeForks_iff]

/-- Kim-forking over a small set is the same as in the library. -/
theorem kimForks_iff [SmallerThan κ C] {φ : L.Formula (Fin m ⊕ Fin n)} {b : Fin n → 𝕄} :
    KimForks L φ b C ↔ φ.KimForksOver b C := by
  simp only [KimForks, Formula.KimForksOver, kimDivides_iff]

/-- A type Kim-forks over a small set if and only if it does in the sense of the library. -/
theorem typeKimForks_iff [SmallerThan κ C] {a : Fin m → 𝕄} {B : Set 𝕄} :
    TypeKimForks L a B C ↔ L.TypeKimForksOver a B C := by
  simp only [TypeKimForks, TypeKimForksOver, kimForks_iff]

/-- Morley sequences over a small set in the sense of Kim-forking are the same as in the library. -/
theorem isKimMorleySequence_iff [SmallerThan κ C] {c : ℕ → Fin n → 𝕄} :
    IsKimMorleySequence L C c ↔ L.IsKimMorleySequenceOver C c := by
  simp only [IsKimMorleySequence, IsKimMorleySequenceOver, isIndiscernible_iff, typeKimForks_iff]

end Comparison

/-! ### The theorems -/

theorem not_typeKimForks {L : Language.{w, w}} {κ : Cardinal.{w}} {𝕄 : Type w} [L.Structure 𝕄]
    [Nonempty 𝕄] (hκ : ℵ₀ < κ) (hL : L.card < κ) (h𝕄 : IsMonster L κ 𝕄) (hT : IsNSOP1 L 𝕄)
    {A : Set 𝕄} (hA : #A < κ) (a : Fin n → 𝕄) : ¬ TypeKimForks L a A A := by
  obtain ⟨κ', -, _, _, _⟩ := ((isMonster_iff hκ.le).1 h𝕄).exists_bigMonster hκ (lift_lt.2 hL) hA
  have : IsNSOP1In L 𝕄 := ⟨hT⟩
  exact typeKimForks_iff.not.2 (not_typeKimForksOver a)

theorem exists_isKimMorleySequence {L : Language.{w, w}} {κ : Cardinal.{w}} {𝕄 : Type w}
    [L.Structure 𝕄] [Nonempty 𝕄] (hκ : ℵ₀ < κ) (hL : L.card < κ) (h𝕄 : IsMonster L κ 𝕄)
    (hT : IsNSOP1 L 𝕄) {A : Set 𝕄} (hA : #A < κ) (a : Fin n → 𝕄) :
    ∃ c : ℕ → Fin n → 𝕄, IsKimMorleySequence L A c ∧ c 0 = a := by
  obtain ⟨κ', -, _, _, _⟩ := ((isMonster_iff hκ.le).1 h𝕄).exists_bigMonster hκ (lift_lt.2 hL) hA
  have : IsNSOP1In L 𝕄 := ⟨hT⟩
  obtain ⟨c, hc, hc₀⟩ := exists_isKimMorleySequenceOver_of_bigMonster (L := L) (κ := κ') A a
  exact ⟨c, isKimMorleySequence_iff.2 hc, hc₀⟩

end P0063
