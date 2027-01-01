module

public import Formalized.P0038
public import Formalized.P0038.GroupsOnSets
public import Formalized.P0038.Rigidity
import Formalized.P0038.Existence
import Formalized.Vendor.TauCeti.ModelTheory.Saturation.Supplement

/-!
# Noncommutative groups with a homogeneous pregeometry

The theorems of `P0038.Challenge` with their proofs. The definitions of `P0038.Challenge` are
repeated here, except for the language of groups, which comes from the library TauCeti, and for the
definitions that only the last three theorems need, which come from `Formalized.P0038`. The proofs
come from `Formalized.P0038`. There a pregeometry is a closure operator in the sense of Mathlib, and
a global type is a set of formulas and not a set of definable sets. So this file has to show that
the definitions mean the same. The comparison of the two files checks that the definitions are the
same as in `P0038.Challenge`.
-/

@[expose] public section

universe u

open FirstOrder Set
open scoped Cardinal

namespace P0038

/-! ### Definitions of the statement file: pregeometries -/

/-- A **pregeometry** on the set `X`. -/
structure IsPregeometry {X : Type u} (cl : Set X → Set X) : Prop where
  /-- Every set `A` is contained in its closure `cl(A)`. -/
  subset_cl : ∀ A, A ⊆ cl A
  /-- `cl(cl(A)) = cl(A)`. -/
  cl_cl : ∀ A, cl (cl A) = cl A
  /-- **Finite character**. -/
  cl_eq_iUnion : ∀ A, cl A = ⋃ A₀ ∈ {A₀ : Set X | A₀ ⊆ A ∧ A₀.Finite}, cl A₀
  /-- **Exchange**. -/
  exchange : ∀ (A : Set X) (x y : X), x ∈ cl (A ∪ {y}) \ cl A → y ∈ cl (A ∪ {x})

/-- The set `B` is a **basis** for `cl`. -/
def IsBasis {X : Type u} (cl : Set X → Set X) (B : Set X) : Prop :=
  (∀ b ∈ B, b ∉ cl (B \ {b})) ∧ cl B = univ

/-- The **dimension** of `X` with respect to `cl` is `κ`. -/
def HasDimension {X : Type u} (cl : Set X → Set X) (κ : Cardinal.{u}) : Prop :=
  (∃ B, IsBasis cl B) ∧ ∀ B, IsBasis cl B → #B = κ

/-- The group `G` is **non-classical**. -/
def Nonclassical (G : Type u) [Group G] : Prop :=
  Infinite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    ∃ cl : Set G → Set G, IsPregeometry cl ∧ HasDimension cl #G ∧
      ∀ A : Set G, A.Finite → ∀ x ∉ cl A, ∀ y ∉ cl A,
        ∃ σ : G ≃* G, (∀ S : Set G, σ '' cl S = cl (σ '' S)) ∧ (∀ a ∈ A, σ a = a) ∧ σ x = y

/-! ### Definitions of the statement file: quasi-minimal groups and regular groups -/

section Definitions

/-- Every group is a structure for the language of groups. -/
instance groupStructure (G : Type u) [Group G] : Language.group.Structure G where
  funMap
    | .one, _ => 1
    | .inv, x => (x 0)⁻¹
    | .mul, x => x 0 * x 1
  RelMap := nofun

/-- The group `M` is **quasi-minimal**. -/
def QuasiMinimal (M : Type u) [Group M] : Prop :=
  Uncountable M ∧ ∀ X : Set M, (univ : Set M).Definable₁ Language.group X →
    X.Countable ∨ Xᶜ.Countable

variable {C : Type u} [Group C]

/-- The group `C` is **`μ`-saturated and strongly `μ`-homogeneous**. -/
structure Saturated (μ : Cardinal.{u}) (C : Type u) [Group C] : Prop where
  /-- Sets that are definable over a small set, and of which any finitely many have a common
  element, have a common element. -/
  sInter_nonempty : ∀ (B : Set C) (𝒮 : Set (Set C)), #B < μ →
    (∀ X ∈ 𝒮, B.Definable₁ Language.group X) →
    (∀ 𝒯 ⊆ 𝒮, 𝒯.Finite → (⋂₀ 𝒯).Nonempty) → (⋂₀ 𝒮).Nonempty
  /-- Small tuples that satisfy the same formulas are conjugate under an automorphism. -/
  exists_mulEquiv : ∀ (ι : Type u) (a b : ι → C), #ι < μ →
    (∀ φ : Language.group.Formula ι, φ.Realize a ↔ φ.Realize b) → ∃ σ : C ≃* C, ∀ i, σ (a i) = b i

/-- The set `p` is a **global type** of `C`. -/
structure IsGlobalType (p : Set (Set C)) : Prop where
  /-- The members of `p` are definable with parameters from `C`. -/
  definable : ∀ X ∈ p, (univ : Set C).Definable₁ Language.group X
  /-- Finitely many members of `p` always have a common element. -/
  consistent : ∀ 𝒯 ⊆ p, 𝒯.Finite → (⋂₀ 𝒯).Nonempty
  /-- Every formula or its negation belongs to `p`. -/
  complete : ∀ X : Set C, (univ : Set C).Definable₁ Language.group X → X ∈ p ∨ Xᶜ ∈ p

/-- The element `a` **realizes** `p|_B`. -/
def Realizes (p : Set (Set C)) (B : Set C) (a : C) : Prop :=
  ∀ X ∈ p, B.Definable₁ Language.group X → a ∈ X

/-- `p` is a **generic type** of `C`. -/
structure IsGenericType (μ : Cardinal.{u}) (p : Set (Set C)) : Prop extends IsGlobalType p where
  /-- The formula `x ≠ c` belongs to `p` for every `c`. -/
  compl_singleton_mem : ∀ c : C, {c}ᶜ ∈ p
  /-- The type is invariant under all automorphisms of `C`. -/
  image_mem : ∀ (σ : C ≃* C), ∀ X ∈ p, σ '' X ∈ p
  /-- Either `a` realizes `p|_B`, or `p|_B ⊢ p|_{B ∪ {a}}`. -/
  realizes_or : ∀ (B : Set C) (a : C), #B < μ → Realizes p B a ∨
    ∀ X ∈ p, (B ∪ {a}).Definable₁ Language.group X →
      ∃ Y ∈ p, B.Definable₁ Language.group Y ∧ Y ⊆ X

/-- The group `C` is **regular**, with respect to the uncountable cardinal `μ`. -/
def Regular (μ : Cardinal.{u}) (C : Type u) [Group C] : Prop :=
  ℵ₀ < μ ∧ Saturated μ C ∧ ∃ p : Set (Set C), IsGenericType μ p

/-- The global type `p` is **definable over the empty set**. -/
def DefinableOverEmpty (p : Set (Set C)) : Prop :=
  ∀ (n : ℕ) (φ : Language.group.Formula (Unit ⊕ Fin n)), ∃ δ : Language.group.Formula (Fin n),
    ∀ b : Fin n → C, {x : C | φ.Realize (Sum.elim (fun _ => x) b)} ∈ p ↔ δ.Realize b

/-- The global type `p` is **generically stable**. -/
def GenericallyStable (p : Set (Set C)) : Prop :=
  ∀ X : Set C, (univ : Set C).Definable₁ Language.group X → ∃ n : ℕ,
    ∀ a : ℕ → C, (∀ i, Realizes p (a '' {j | j < i}) (a i)) →
      {i | a i ∈ X}.encard ≤ n ∨ {i | a i ∉ X}.encard ≤ n

end Definitions

/-! ### They agree with the definitions of the library: pregeometries -/

section Pregeometry

variable {X : Type u}

/-- A closure operator with finite character and exchange is a pregeometry. -/
theorem isPregeometry_of {cl : ClosureOperator (Set X)} (h : cl.IsPregeometry) :
    IsPregeometry (cl : Set X → Set X) where
  subset_cl A := cl.le_closure A
  cl_cl A := cl.idempotent A
  cl_eq_iUnion A := by
    ext x
    simp only [mem_iUnion, exists_prop]
    exact ⟨fun hx => have ⟨A₀, h₁, h₂, h₃⟩ := h.isFinitary A hx; ⟨A₀, ⟨h₁, h₂⟩, h₃⟩,
      fun ⟨A₀, hA₀, hx⟩ => cl.monotone hA₀.1 hx⟩
  exchange A x y hx := h.hasSteinitzExchange A hx

namespace IsPregeometry

variable {cl : Set X → Set X}

/-- The closure of a set grows with the set. -/
theorem mono (h : IsPregeometry cl) {A B : Set X} (hAB : A ⊆ B) : cl A ⊆ cl B := by
  rw [h.cl_eq_iUnion A, h.cl_eq_iUnion B]
  exact biUnion_subset_biUnion_left fun A₀ hA₀ => ⟨hA₀.1.trans hAB, hA₀.2⟩

/-- A pregeometry as a closure operator in the sense of Mathlib. -/
def closureOperator (h : IsPregeometry cl) : ClosureOperator (Set X) where
  toFun := cl
  monotone' _ _ := h.mono
  le_closure' := h.subset_cl
  idempotent' := h.cl_cl

theorem isPregeometry_closureOperator (h : IsPregeometry cl) :
    h.closureOperator.IsPregeometry := by
  refine ⟨fun A x hx => ?_, fun A x y => h.exchange A x y⟩
  have : x ∈ cl A := hx
  rw [h.cl_eq_iUnion A] at this
  simp only [mem_iUnion, exists_prop] at this
  obtain ⟨A₀, hA₀, hx⟩ := this
  exact ⟨A₀, hA₀.1, hA₀.2, hx⟩

end IsPregeometry

theorem isBasis_iff {cl : ClosureOperator (Set X)} {B : Set X} :
    IsBasis cl B ↔ cl.IsBasisOver ∅ univ B := by
  simp [ClosureOperator.IsBasisOver, ClosureOperator.IsIndependentOver, IsBasis, univ_subset_iff]

/-- All bases have the same cardinality. -/
theorem hasDimension_of {cl : ClosureOperator (Set X)} (h : cl.IsPregeometry) {B : Set X}
    (hB : cl.IsBasisOver ∅ univ B) : HasDimension cl #B :=
  ⟨⟨B, isBasis_iff.2 hB⟩, fun _ hB' => mk_eq_mk_of_isBasisOver h (isBasis_iff.1 hB') hB⟩

/-- The two definitions of a non-classical group agree. -/
theorem nonclassical_iff {G : Type u} [Group G] : Nonclassical G ↔ IsNonclassical G := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨cl, hcl, ⟨⟨B, hB⟩, hdim⟩, hhom⟩
    exact ⟨hcl.closureOperator, hcl.isPregeometry_closureOperator, ⟨B, isBasis_iff.1 hB, hdim B hB⟩,
      fun A hA x y hx hy => hhom A hA x hx y hy⟩
  · rintro ⟨cl, hcl, ⟨B, hB, hBG⟩, hhom⟩
    exact ⟨cl, isPregeometry_of hcl, hBG ▸ hasDimension_of hcl hB,
      fun A hA x hx y hy => hhom A hA x y hx hy⟩

end Pregeometry

/-! ### Theorem 1.2, and the question of Hyttinen, Lessmann and Shelah -/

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
  obtain ⟨G, _, cl, hG, hcomm, hcl, ⟨B, hB, hBκ⟩, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_homogeneous_group hκ
  exact ⟨G, inferInstance, cl, hcomm, hG, isPregeometry_of hcl, hBκ ▸ hasDimension_of hcl hB,
    fun A hA x hx y hy => h₁ A hA x y hx hy, h₂, h₃, fun a b ha hb => isConj_iff.1 (h₄ a b ha hb),
    h₅, fun a n hn h => by_contra fun ha => h₆ a ha n hn.ne' h, fun a n hn => h₇ a n hn.ne'⟩

theorem exists_nonclassical (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G), Nonclassical G ∧ #G = κ := by
  obtain ⟨G, _, hG, h⟩ := exists_isNonclassical hκ
  exact ⟨G, inferInstance, nonclassical_iff.2 hG, h⟩

/-! ### They agree with the definitions of the library: global types -/

section Types

attribute [-instance] groupStructure
attribute [local instance] TauCeti.Group.structureOfGroup

open FirstOrder.Language

/-- In TauCeti, every group is the same structure for the language of groups. -/
theorem groupStructure_eq (G : Type u) [Group G] :
    groupStructure G = TauCeti.Group.structureOfGroup G := by
  ext n f x
  · cases f
    · exact (TauCeti.Group.funMap_one x).symm
    · exact (TauCeti.Group.funMap_inv x).symm
    · exact (TauCeti.Group.funMap_mul x).symm
  · exact f.elim

/-- Elementary extensions are the same in the statement file and in the library. -/
theorem nonempty_elementaryEmbedding_congr {G M : Type u} [Group G] [Group M] :
    Nonempty (@ElementaryEmbedding Language.group G M (groupStructure G) (groupStructure M)) ↔
      Nonempty (G ↪ₑ[Language.group] M) := by
  rw [groupStructure_eq, groupStructure_eq]

variable {C : Type u} [Group C] {μ : Cardinal.{u}} {B : Set C}
  {p : Language.group.GlobalType C Unit}

/-- The definable sets of the statement file are those of the library. -/
theorem definable₁_congr {X : Set C} : letI := groupStructure C; B.Definable₁ Language.group X ↔
    @Set.Definable₁ C B Language.group (TauCeti.Group.structureOfGroup C) X := by
  rw [groupStructure_eq]

/-- Formulas have the same meaning in the statement file and in the library. -/
theorem realize_congr {ι : Type*} {φ : Language.group.Formula ι} {a : ι → C} :
    letI := groupStructure C; φ.Realize a ↔
      @Formula.Realize Language.group C (TauCeti.Group.structureOfGroup C) ι φ a := by
  rw [groupStructure_eq]

/-- A set is definable with parameters from `B` if and only if it is the set of all solutions of a
formula with one variable `x` and one more variable for every element of `B`. -/
theorem definable₁_iff {X : Set C} : B.Definable₁ Language.group X ↔
    ∃ φ : Language.group.Formula (Unit ⊕ B), solutions φ (fun b => (b : C)) = X := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 h
    refine ⟨φ.relabel (Sum.elim .inr fun _ => .inl ()), Set.ext fun x => ?_⟩
    refine Formula.realize_relabel.trans (Iff.trans (iff_of_eq (congrArg _ ?_))
      (Set.ext_iff.1 hφ fun _ => x).symm)
    ext (b | i) <;> rfl
  · rintro ⟨φ, rfl⟩
    refine definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.elim (fun _ => .inr 0) .inl), Set.ext fun v => ?_⟩
    refine Iff.trans (iff_of_eq (congrArg φ.Realize ?_)) Formula.realize_relabel.symm
    ext (_ | b) <;> rfl

/-- The set of all solutions of `φ(x, b)` is definable over every set that contains the entries of
`b`. -/
theorem definable₁_solutions_of_mem {β : Type*} (φ : Language.group.Formula (Unit ⊕ β)) {b : β → C}
    (hb : ∀ i, b i ∈ B) : B.Definable₁ Language.group (solutions φ b) := by
  refine definable₁_iff.2 ⟨φ.relabel (Sum.map id fun i => ⟨b i, hb i⟩), Set.ext fun x => ?_⟩
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ ?_))
  ext (_ | i) <;> rfl

/-- A definable set is the set of all solutions of a formula with parameters from `C`. -/
theorem exists_solutions_id {X : Set C} (hX : (univ : Set C).Definable₁ Language.group X) :
    ∃ φ : Language.group.Formula (Unit ⊕ C), solutions φ id = X := by
  obtain ⟨φ, rfl⟩ := definable₁_iff.1 hX
  refine ⟨φ.relabel (Sum.map id (↑)), Set.ext fun x => ?_⟩
  refine Formula.realize_relabel.trans (iff_of_eq (congrArg _ ?_))
  ext (_ | i) <;> rfl

/-- The global type `p` as a set of definable sets. -/
def typeSets (p : Language.group.GlobalType C Unit) : Set (Set C) :=
  {X | ∃ φ ∈ p.formulas, solutions φ id = X}

theorem solutions_mem_typeSets {β : Type*} {φ : Language.group.Formula (Unit ⊕ β)} {b : β → C} :
    solutions φ b ∈ typeSets p ↔ p.Contains φ b := by
  have h (x : C) : x ∈ solutions (φ.relabel (Sum.map id b)) id ↔ x ∈ solutions φ b :=
    GlobalType.contains_iff_realize fun _ => x
  constructor
  · rintro ⟨ψ, hψ, hψφ⟩
    exact (GlobalType.mem_congr fun a => (Set.ext_iff.1 hψφ (a ())).trans (h (a ())).symm).1 hψ
  · exact fun hφ => ⟨_, hφ, Set.ext h⟩

/-- Sets of definable sets that are global types come from global types of the library. -/
theorem IsGlobalType.exists_eq_typeSets {P : Set (Set C)} (h : IsGlobalType P) :
    ∃ p : Language.group.GlobalType C Unit, typeSets p = P := by
  let p : Language.group.GlobalType C Unit :=
    { formulas := {φ | solutions φ (id : C → C) ∈ P}
      exists_realize := fun s hs => by
        obtain ⟨x, hx⟩ := h.consistent
          ((fun φ : Language.group.Formula (Unit ⊕ C) => solutions φ (id : C → C)) '' s)
          (by rintro _ ⟨φ, hφ, rfl⟩; exact hs hφ) (s.finite_toSet.image _)
        exact ⟨fun _ => x, fun φ hφ => hx _ ⟨φ, hφ, rfl⟩⟩
      mem_or_not_mem := fun φ => h.complete _ (definable₁_congr.2 (definable₁_solutions φ id)) }
  refine ⟨p, Set.ext fun X => ⟨?_, fun hX => ?_⟩⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact hφ
  · obtain ⟨φ, rfl⟩ := exists_solutions_id (definable₁_congr.1 (h.definable X hX))
    exact ⟨φ, hX, rfl⟩

theorem isGlobalType_typeSets : IsGlobalType (typeSets p) where
  definable := by
    rintro _ ⟨φ, -, rfl⟩
    exact definable₁_congr.2 (definable₁_solutions φ id)
  consistent := by
    classical
    intro 𝒯 h𝒯 hfin
    obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 (show (t : Set (Set C)) ⊆ _ from h𝒯)
    obtain ⟨a, ha⟩ := p.exists_realize s hs
    refine ⟨a (), fun X hX => ?_⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
    exact ha φ hφ
  complete X hX := by
    obtain ⟨φ, rfl⟩ := exists_solutions_id (definable₁_congr.1 hX)
    exact (p.mem_or_not_mem φ).imp (fun h => ⟨φ, h, rfl⟩) fun h => ⟨_, h, rfl⟩

theorem realizes_iff {a : C} : Realizes (typeSets p) B a ↔ p.Realizes B fun _ => a := by
  constructor
  · exact fun h φ hφ => h _ (solutions_mem_typeSets.2 hφ)
      (definable₁_congr.2 (definable₁_iff.2 ⟨φ, rfl⟩))
  · intro h X hX hB
    obtain ⟨φ, rfl⟩ := definable₁_iff.1 (definable₁_congr.1 hB)
    exact h φ (solutions_mem_typeSets.1 hX)

theorem restrictionImplies_iff {B' : Set C} : RestrictionImplies p B B' ↔
    ∀ X ∈ typeSets p, B'.Definable₁ Language.group X →
      ∃ Y ∈ typeSets p, B.Definable₁ Language.group Y ∧ Y ⊆ X := by
  constructor
  · intro h X hX hB'
    obtain ⟨φ, rfl⟩ := definable₁_iff.1 hB'
    obtain ⟨θ, hθ, hθφ⟩ := h φ (solutions_mem_typeSets.1 hX)
    exact ⟨_, solutions_mem_typeSets.2 hθ, definable₁_iff.2 ⟨θ, rfl⟩, fun x hx => hθφ _ hx⟩
  · intro h ψ hψ
    obtain ⟨_, hY, hB, hYX⟩ := h _ (solutions_mem_typeSets.2 hψ) (definable₁_iff.2 ⟨ψ, rfl⟩)
    obtain ⟨θ, rfl⟩ := definable₁_iff.1 hB
    exact ⟨θ, solutions_mem_typeSets.1 hY, fun x hx => hYX (show x () ∈ _ from hx)⟩

/-- An automorphism of the structure is an automorphism of the group. -/
theorem exists_mulEquiv_eq (σ : C ≃[Language.group] C) : ∃ τ : C ≃* C, ∀ x, τ x = σ x :=
  ⟨MulEquiv.mk' σ.toEquiv (map_mul_of_elementaryEmbedding σ.toElementaryEmbedding), fun _ => rfl⟩

/-- The generic types are the global types `p` for which `(p(x), x = x)` is strongly regular. -/
theorem isGenericType_typeSets_iff (hC : Language.group.IsMonster μ C) (hμ : ℵ₀ ≤ μ) :
    IsGenericType μ (typeSets p) ↔ IsStronglyRegular μ p := by
  constructor
  · intro h
    refine ⟨fun c => ?_, (isInvariant_empty_iff hC hμ).2 fun σ n φ b => ?_, fun B a hB => ?_⟩
    · have := h.compl_singleton_mem c
      rw [← solutions_neFormula] at this
      exact solutions_mem_typeSets.1 this
    · obtain ⟨τ, hτ⟩ := exists_mulEquiv_eq σ
      have hτb : σ ∘ b = τ ∘ b := funext fun i => (hτ (b i)).symm
      rw [← solutions_mem_typeSets, ← solutions_mem_typeSets, hτb, solutions_comp_mulEquiv]
      refine ⟨fun hX => ?_, h.image_mem τ _⟩
      have := h.image_mem τ.symm _ hX
      rwa [image_image, image_congr fun a _ => τ.symm_apply_apply a, image_id'] at this
    · have := h.realizes_or B a hB
      simp only [definable₁_congr] at this
      rwa [← realizes_iff, restrictionImplies_iff, ← union_singleton]
  · intro h
    refine ⟨isGlobalType_typeSets, fun c => ?_, fun σ X hX => ?_, fun B a hB => ?_⟩
    · rw [← solutions_neFormula]
      exact solutions_mem_typeSets.2 (h.contains_ne c)
    · obtain ⟨φ, rfl⟩ :=
        exists_solutions_id (definable₁_congr.1 (isGlobalType_typeSets.definable X hX))
      obtain ⟨n, ψ, e, hψ⟩ := exists_fin_formula C φ
      have hφ : solutions ψ e = solutions φ id := Set.ext fun x => hψ (fun _ => x) id
      rw [← hφ] at hX ⊢
      rw [← solutions_comp_mulEquiv, solutions_mem_typeSets]
      have := ((isInvariant_empty_iff hC hμ).1 h.isInvariant σ.groupLanguageEquiv n ψ e).2
        (solutions_mem_typeSets.1 hX)
      rwa [MulEquiv.coe_groupLanguageEquiv] at this
    · simp only [definable₁_congr]
      rw [realizes_iff, union_singleton, ← restrictionImplies_iff]
      exact h.realizes_or B a hB

theorem definableOverEmpty_typeSets (h : IsDefinableOverEmpty p) :
    DefinableOverEmpty (typeSets p) := by
  intro n φ
  simp only [realize_congr]
  exact (h n φ).imp fun _ hδ b => solutions_mem_typeSets.trans (hδ b)

theorem genericallyStable_typeSets (h : IsGenericallyStable p) :
    GenericallyStable (typeSets p) := by
  intro X hX
  obtain ⟨φ, rfl⟩ := exists_solutions_id (definable₁_congr.1 hX)
  obtain ⟨m, ψ, b, hψ⟩ := exists_fin_formula C φ
  obtain ⟨n, hn⟩ := h.2 m ψ b
  have key (x : C) : x ∈ solutions φ id ↔ ψ.Realize (Sum.elim (fun _ => x) b) :=
    (hψ (fun _ => x) id).symm
  refine ⟨n, fun a ha => ?_⟩
  simp only [key]
  refine hn (fun i _ => a i) fun i => (realizes_iff.1 (ha i)).mono ?_
  rintro x (hx | ⟨j, hj, -, rfl⟩)
  · exact hx.elim
  · exact ⟨j, hj, rfl⟩

/-! ### Saturated groups -/

theorem saturated_iff (hμ : ℵ₀ ≤ μ) : Saturated μ C ↔ Language.group.IsMonster μ C := by
  classical
  constructor
  · refine fun h => ⟨IsSaturated.of_forall_exists_realize fun {ι} a hι Φ hΦ => ?_,
      fun {ι} a b hι hab => ?_⟩
    · let f (φ : Language.group.Formula (ι ⊕ Unit)) : Set C :=
        {x | φ.Realize (Sum.elim a fun _ => x)}
      have hf (X : Set C) (hX : X ∈ f '' Φ) : (range a).Definable₁ Language.group X := by
        obtain ⟨φ, -, rfl⟩ := hX
        have hφ : solutions (φ.relabel Sum.swap) a = f φ := by
          ext x
          refine Formula.realize_relabel.trans (iff_of_eq (congrArg φ.Realize ?_))
          ext (i | i) <;> rfl
        exact hφ ▸ definable₁_solutions_of_mem _ mem_range_self
      obtain ⟨y, hy⟩ := h.sInter_nonempty (range a) (f '' Φ) (Cardinal.mk_range_le.trans_lt hι)
        (fun X hX => definable₁_congr.2 (hf X hX)) fun 𝒯 h𝒯 hfin => by
          obtain ⟨t, rfl⟩ := hfin.exists_finset_coe
          obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.1 h𝒯
          obtain ⟨x, hx⟩ := hΦ s hs
          refine ⟨x, fun X hX => ?_⟩
          obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
          exact hx φ hφ
      exact ⟨y, fun φ hφ => hy _ ⟨φ, hφ, rfl⟩⟩
    · obtain ⟨σ, hσ⟩ := h.exists_mulEquiv ι a b hι fun φ =>
        realize_congr.trans ((hab φ).trans realize_congr.symm)
      exact ⟨σ.groupLanguageEquiv, fun i => (σ.groupLanguageEquiv_apply _).trans (hσ i)⟩
  · refine fun h => ⟨fun B 𝒮 hB h𝒮 hfin => ?_, fun ι a b hι hab => ?_⟩
    · obtain ⟨x, hx⟩ := h.isSaturated.sInter_nonempty hμ hB (J := Fin 1)
        (Cardinal.lift_mk_lt_of_finite hμ) (𝓕 := (fun X : Set C => {v : Fin 1 → C | v 0 ∈ X}) '' 𝒮)
        (by rintro _ ⟨X, hX, rfl⟩; exact definable₁_congr.1 (h𝒮 X hX)) fun s hs => by
          obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
          obtain ⟨y, hy⟩ := hfin t ht t.finite_toSet
          refine ⟨fun _ => y, fun X hX => ?_⟩
          obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hX)
          exact hy Y hY
      exact ⟨x 0, fun X hX => hx _ ⟨X, hX, rfl⟩⟩
    · obtain ⟨σ, hσ⟩ := h.exists_equiv a b hι fun φ =>
        realize_congr.symm.trans ((hab φ).trans realize_congr)
      obtain ⟨τ, hτ⟩ := exists_mulEquiv_eq σ
      exact ⟨τ, fun i => (hτ _).trans (hσ i)⟩

theorem quasiMinimal_iff : QuasiMinimal C ↔ IsQuasiMinimal C := by
  simp only [QuasiMinimal, IsQuasiMinimal, definable₁_congr]

theorem regular_iff : Regular μ C ↔ IsRegularGroup μ C := by
  refine and_congr_right fun hμ => ?_
  rw [saturated_iff hμ.le]
  refine and_congr_right fun hC => ⟨fun ⟨P, hP⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · obtain ⟨p, rfl⟩ := hP.toIsGlobalType.exists_eq_typeSets
    exact ⟨p, (isGenericType_typeSets_iff hC hμ.le).1 hP⟩
  · exact ⟨_, (isGenericType_typeSets_iff hC hμ.le).2 hp⟩

end Types

/-! ### Theorem 1.3, quasi-minimal groups and regular groups -/

theorem extensions_of_nonclassical (G : Type u) [Group G] [Countable G] (hG : Nonclassical G) :
    -- (a)
    (∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      QuasiMinimal M) ∧
    -- (b)
    ∀ (C : Type u) [Group C] (μ : Cardinal.{u}), Nonempty (G ↪ₑ[Language.group] C) → ℵ₀ < μ →
      Saturated μ C → Regular μ C ∧ ∃ p : Set (Set C), IsGenericType μ p ∧
        (∀ q, IsGenericType μ q → q = p) ∧ DefinableOverEmpty p ∧ GenericallyStable p := by
  obtain ⟨⟨M, _, f, hM, hM', -⟩, h⟩ := extensions_of_isNonclassical.{u, u} (nonclassical_iff.1 hG)
  refine ⟨⟨M, inferInstance, nonempty_elementaryEmbedding_congr.2 f, hM, quasiMinimal_iff.2 hM'⟩,
    fun C _ μ hf hμ hC => ?_⟩
  obtain ⟨f⟩ := nonempty_elementaryEmbedding_congr.1 hf
  have hC' := (saturated_iff hμ.le).1 hC
  obtain ⟨h₁, -, p, hp, huniq, h₂, h₃⟩ := h C f μ hμ hC'
  refine ⟨regular_iff.2 h₁, typeSets p, (isGenericType_typeSets_iff hC' hμ.le).2 hp,
    fun q hq => ?_, definableOverEmpty_typeSets h₂, genericallyStable_typeSets h₃⟩
  obtain ⟨q, rfl⟩ := hq.toIsGlobalType.exists_eq_typeSets
  rw [huniq q ((isGenericType_typeSets_iff hC' hμ.le).1 hq)]

theorem exists_quasiMinimal_not_comm :
    ∃ (M : Type u) (_ : Group M), QuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨M, _, hM, -, hcomm⟩ := exists_isQuasiMinimal.{u}
  exact ⟨M, inferInstance, quasiMinimal_iff.2 hM, hcomm⟩

theorem exists_regular_not_comm (μ : Cardinal.{u}) (hμ : ℵ₀ < μ) :
    ∃ (C : Type u) (_ : Group C), Regular μ C ∧ ∃ a b : C, a * b ≠ b * a := by
  obtain ⟨C, _, hC, hcomm⟩ := exists_isRegularGroup hμ
  exact ⟨C, inferInstance, regular_iff.2 hC, hcomm⟩

/-! ### Theorem 1.4, Proposition 4.8 and Theorem 1.5

The definitions that these theorems need are not repeated here. They stand in the library, in
`Formalized.P0038.Hughes.Defs`, `Formalized.P0038.Plus.Defs` and `Formalized.P0038.Rigid.Torsion`.
-/

/-- Elementary embeddings with a given property are the same in the statement file and in the
library. -/
theorem exists_elementaryEmbedding_congr {G M : Type u} [Group G] [Group M]
    {P : (G → M) → Prop} :
    (∃ j : @Language.ElementaryEmbedding Language.group G M (groupStructure G) (groupStructure M),
      P (@Language.ElementaryEmbedding.toFun _ _ _ (groupStructure G) (groupStructure M) j)) ↔
      ∃ j : @Language.ElementaryEmbedding Language.group G M (TauCeti.Group.structureOfGroup G)
        (TauCeti.Group.structureOfGroup M), P (@Language.ElementaryEmbedding.toFun _ _ _
          (TauCeti.Group.structureOfGroup G) (TauCeti.Group.structureOfGroup M) j) := by
  rw [groupStructure_eq, groupStructure_eq]

theorem gGroup_elementaryEmbedding {S T : Type u} [Infinite S] (f : S ↪ T) :
    ∃ (F : ∀ n, QGroup S n →* QGroup T n) (φ : ∀ n, Triple (QGroup S n) → Triple (QGroup T n)),
      (∀ s, F 0 (FreeGroup.of s : FreeGroup S) = (FreeGroup.of (f s) : FreeGroup T)) ∧
      (∀ n, Function.Injective (F n)) ∧
      (∀ n l, (φ n l).A = F n '' l.A ∧ (φ n l).x = F n l.x ∧ (φ n l).y = F n l.y) ∧
      (∀ n u q, F (n + 1) (Plus.copy u q : Plus (QGroup S n)) =
        (Plus.copy (FreeGroup.map (φ n) u) (F n q) : Plus (QGroup T n))) ∧
      ∃ j : GGroup S ↪ₑ[Language.group] GGroup T,
        ∀ n q, j (GGroup.of n q) = GGroup.of n (F n q) := by
  obtain ⟨F, φ, h₀, h₁, h₂, h₃, j, hj⟩ := exists_elementaryEmbedding f
  exact ⟨F, φ, h₀, h₁, h₂, h₃, exists_elementaryEmbedding_congr
    (P := fun j => ∀ n q, j (GGroup.of n q) = GGroup.of n (F n q)) |>.2 ⟨j, hj⟩⟩

theorem gGroup_not_quasiMinimal (T : Type u) [Uncountable T] :
    (∀ g : GGroup T, g ≠ 1 → #(hughesClosure {g}) = #T) ∧ ¬ QuasiMinimal (GGroup T) :=
  ⟨fun _ hg => mk_hughesClosure_singleton hg,
    fun h => not_isQuasiMinimal_gGroup T (quasiMinimal_iff.1 h)⟩

theorem subgroup_rigid {G : Type u} [Group G] (hG : LocallyIndicable G) {D : Type u}
    [DivisionRing D] {γ : MonoidAlgebra ℚ G →+* D} (hγ : IsHughesFree γ) (H : Subgroup G) :
    ∃ H' : Subgroup G, (H' : Set G) = hughesClosure (H : Set G) ∧
      ∀ m : augIdeal (⊤ : Subgroup G),
        IsTorsion γ (((augIdeal H).submoduleOf (augIdeal ⊤)).mkQ m) ↔
          (m : MonoidAlgebra ℚ G) ∈ augIdeal H' :=
  isTorsion_iff_mem_augIdeal hG hγ H

end P0038
