module

public import Formalized.Common.Trichotomy.Defs
public import Formalized.Common.Trichotomy.Excellent
public import Formalized.P0010.BigPair

/-!
# From an interpreted structure to a saturated elementary extension

Let `R` be an o-minimal expansion of an ordered field, and let `M` be a strongly minimal structure
that is a reduct of a structure interpreted in `R` (`Trichotomy.InducedReduct`). The main part of
the proof takes place in a saturated elementary extension. This file has the definitions that
describe the passage from `R` and `M` to this extension, and back.

* `P0010.Extension`: we give names to all definable relations of `R` and of `M`. So we get languages
  `L₁` and `L₂` in which *definable without parameters* means *definable with parameters* in the
  given languages (`definable_iff`, `definable_iff'`). Then `K` is a saturated elementary extension
  of `R` for the language `L₁`, and `M₁` is the structure for `L₂` that is given in `K` by the
  formulas that define `M` in `R`. It is an elementary extension of `M`. The elements of `M` and of
  `M₁` are represented by tuples of elements of `R` and of `K`, by definable functions `inc₀` and
  `inc`.
* `P0010.Setup`: in addition, the elements of `M₁` are represented by points of `K^d`, for a number
  `d` such that the set of these points has an interior point (`P0010.BigPair`), and there is an
  excellent family of plane curves in `M₁` (`Trichotomy.ExcellentFamily`). In the same way the
  elements of `M` are represented by points of `R^d`.
* `P0010.definable_univ_iff`: if *definable without parameters* in one language means *definable
  with parameters* in another language, then the two languages have the same sets that are definable
  with parameters. So a group that is interpretable in `M` for the language `L₂` is interpretable in
  `M` for the given language.

The existence of these objects is proved in `Formalized.P0010.Setup.Extension` and
`Formalized.P0010.Setup.Coordinates`.
-/

@[expose] public section

open Set Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- A saturated o-minimal elementary extension `K` of `R` and the elementary extension `M₁` of `M`
that is given by the same formulas in `K`. -/
structure Extension (I : InducedReduct L R L' M) where
  /-- A language with a relation symbol for every definable relation of `R`. -/
  L₁ : Language.{0, w}
  [isOrdered : L₁.IsOrdered]
  [strR : L₁.Structure R]
  /-- Definable without parameters in `L₁` means definable with parameters in `L`. -/
  definable_iff : ∀ {n : ℕ} (S : Set (Fin n → R)),
    (∅ : Set R).Definable L₁ S ↔ (Set.univ : Set R).Definable L S
  /-- The extension of `R`. -/
  K : Type w
  [field : Field K]
  [linearOrder : LinearOrder K]
  [isStrictOrderedRing : IsStrictOrderedRing K]
  [topology : TopologicalSpace K]
  [orderTopology : OrderTopology K]
  [strK : L₁.Structure K]
  [orderedStructure : L₁.OrderedStructure K]
  [isOMinimal : L₁.IsOMinimal K]
  [definableField : DefinableField L₁ K]
  /-- The embedding of `R` into `K` is an elementary embedding and a homomorphism of rings. -/
  j : R ↪ₑ[L₁] K
  j_add : ∀ x y, j (x + y) = j x + j y
  j_mul : ∀ x y, j (x * y) = j x * j y
  /-- The degree of saturation of `K`. -/
  κ : Cardinal.{w}
  big : IsBig L₁ K κ
  /-- A language with a relation symbol for every definable relation of `M`. -/
  L₂ : Language.{0, w'}
  [strM : L₂.Structure M]
  /-- Definable without parameters in `L₂` means definable with parameters in `L'`. -/
  definable_iff' : ∀ {n : ℕ} (S : Set (Fin n → M)),
    (∅ : Set M).Definable L₂ S ↔ (Set.univ : Set M).Definable L' S
  /-- The extension of `M`. -/
  M₁ : Type w
  [strM₁ : L₂.Structure M₁]
  /-- The embedding of `M` into `M₁` is elementary. -/
  jM : M ↪ₑ[L₂] M₁
  sm : L₂.IsStronglyMinimal M₁
  infinite_acl : (L₂.acl M₁ ∅).Infinite
  /-- A tuple that represents an element of `M`. -/
  inc₀ : M → Fin I.n → R
  inc₀_mem : ∀ x, inc₀ x ∈ I.carrier
  proj_inc₀ : ∀ x, I.proj (inc₀ x) = x
  definable_inc₀ : (Set.univ : Set R).Definable L {z : Fin I.n ⊕ Fin I.n → R |
    z ∘ Sum.inl ∈ I.carrier ∧ inc₀ (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}
  /-- The tuple that represents an element of `M₁`. -/
  inc : M₁ → Fin I.n → K
  injective_inc : Function.Injective inc
  inc_jM : ∀ x i, inc (jM x) i = j (inc₀ x i)
  /-- An element of `M₁` that is represented by a tuple from `R` belongs to `M`. -/
  mem_of_mem : ∀ y : Fin I.n → R, (fun i => j (y i)) ∈ range inc → ∃ x, inc₀ x = y
  /-- The relations that are definable without parameters in `M₁` are definable without parameters
  in `K`. -/
  definable_inc : ∀ (k : ℕ) (S : Set (Fin k → M₁)), L₂.IsDefinableSetOver (∅ : Set M₁) S →
    L₁.IsDefinableSetOver (∅ : Set K)
      {z : Fin k × Fin I.n → K | ∃ x ∈ S, ∀ i l, z (i, l) = inc (x i) l}

attribute [instance] Extension.isOrdered Extension.strR Extension.field Extension.linearOrder
  Extension.isStrictOrderedRing Extension.topology Extension.orderTopology Extension.strK
  Extension.orderedStructure Extension.isOMinimal Extension.definableField Extension.strM
  Extension.strM₁

/-- An extension as in `Extension`, together with a representation of the elements of `M₁` by points
of `K^d` such that the set of these points has an interior point, and an excellent family of plane
curves in `M₁`. -/
structure Setup (I : InducedReduct L R L' M) extends Extension I where
  /-- The dimension of `M₁`. -/
  d : ℕ
  /-- The structure `M₁` as a structure on points of `K^d`. -/
  pair : BigPair L₁ K κ L₂ M₁ d
  /-- The point of `R^d` that represents an element of `M`. -/
  emb₀ : M → Fin d → R
  emb_jM : ∀ x i, pair.emb (jM x) i = j (emb₀ x i)
  /-- An element of `M₁` that is represented by a point of `R^d` belongs to `M`. -/
  mem_of_emb_mem : ∀ y : Fin d → R, (fun i => j (y i)) ∈ range pair.emb → ∃ x, emb₀ x = y
  definable_emb₀ : (Set.univ : Set R).Definable L {z : Fin I.n ⊕ Fin d → R |
    z ∘ Sum.inl ∈ I.carrier ∧ emb₀ (I.proj (z ∘ Sum.inl)) = z ∘ Sum.inr}
  excellent : Nonempty (ExcellentFamily L₂ M₁)

/-- If the sets that are definable without parameters in the language `Λ` are the sets that are
definable with parameters in the language `L'`, then the sets that are definable with parameters are
the same in both languages. -/
theorem definable_univ_iff {Λ : Language.{0, w'}} [Λ.Structure M]
    (h : ∀ {n : ℕ} (S : Set (Fin n → M)),
      (∅ : Set M).Definable Λ S ↔ (Set.univ : Set M).Definable L' S) {α : Type} [Finite α]
    (S : Set (α → M)) : (Set.univ : Set M).Definable Λ S ↔ (Set.univ : Set M).Definable L' S := by
  have h₀ : ∀ {β : Type w'} [Finite β] (S : Set (β → M)),
      (∅ : Set M).Definable Λ S ↔ (Set.univ : Set M).Definable L' S := by
    intro β _ S
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
    have key : S = (fun g : β → M => g ∘ e.symm) ⁻¹' ((fun g : Fin n → M => g ∘ e) ⁻¹' S) := by
      ext x; simp [Function.comp_assoc]
    constructor
    · intro hS
      rw [key]
      exact ((h _).1 (hS.preimage_comp e)).preimage_comp e.symm
    · intro hS
      rw [key]
      exact ((h _).2 (hS.preimage_comp e)).preimage_comp e.symm
  have h₁ : ∀ S : Set (α → M), (Set.univ : Set M).Definable L' S → (∅ : Set M).Definable Λ S := by
    intro S hS
    have h₂ := (h₀ _).2 (hS.preimage_comp (Equiv.ulift.{w'} (α := α)).symm)
    simpa [← Set.preimage_comp, Function.comp_def] using
      h₂.preimage_comp (Equiv.ulift.{w'} (α := α))
  constructor
  · intro hS
    obtain ⟨A, -, hA⟩ := definable_iff_finitely_definable.1 hS
    obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 hA
    have h₃ : (Set.univ : Set M).Definable L' {w : (A : Set M) ⊕ ULift.{w'} α → M |
        φ.Realize (w ∘ Sum.map id ULift.up)} :=
      (h₀ _).1 (empty_definable_iff.2 ⟨φ.relabel (Sum.map id ULift.up), by
        ext w; simp [Formula.realize_relabel]⟩)
    have h₄ := h₃.preimage_map (F := fun (v : α → M) =>
      (Sum.elim (fun a : (A : Set M) => (a : M)) fun i => v i.down)) (by
        rintro (a | i)
        · exact L'.definableFun_const _ (mem_univ _)
        · exact DefinableFun.proj L')
    refine (congrArg _ ?_).mp h₄
    ext v
    simp only [mem_preimage, mem_ofPred_eq]
    refine iff_of_eq (congrArg _ ?_)
    ext (a | i) <;> rfl
  · exact fun hS => (h₁ S hS).mono (empty_subset _)

end P0010
