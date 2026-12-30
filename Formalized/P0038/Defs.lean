module

public import Formalized.Common.InvariantTypes
public import Formalized.Common.Monster
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.ModelTheory.Definability
public import PaperLib.ModelTheory.Stability.Pregeometry
public import TauCeti.ModelTheory.Algebra.Group.Basic
public import TauCeti.ModelTheory.Semantics

/-!
# P0038: groups with a homogeneous pregeometry

This file has the definitions for the theorems on P0038, and Lemma 2.1 of the paper.

* `P0038.IsHomogeneousPregeometry G cl`: the closure operator `cl` is a pregeometry of infinite
  dimension on the group `G`, and for every finite set `A` and all `x` and `y` outside of `cl A`
  some automorphism of `G` fixes `A` pointwise and maps `x` to `y`.
* `P0038.IsNonclassical G`: the group `G` is *non-classical* in the sense of T. Hyttinen,
  O. Lessmann and S. Shelah, *Interpreting groups and fields in some nonelementary classes*,
  J. Math. Log. 5 (2005), Definitions 1.1 and 1.11.
* `P0038.IsQuasiMinimal M`: the group `M` is *quasi-minimal*.
* `P0038.IsHomogeneousPregeometry.exists_subgroup`,
  `P0038.IsHomogeneousPregeometry.subset_or_compl_subset` and
  `P0038.IsHomogeneousPregeometry.compl_subset_iff_mul_eq_univ`: the three parts of Lemma 2.1.
  Closed sets are subgroups; a set that is defined with parameters from a finite set `A` is
  contained in `cl A`, or it contains the complement of `cl A`; the second case holds if and only
  if every element of the group is a product of two elements of the set.

That a nonabelian group with these properties exists is Theorem 1.2 of the paper. It is proved in
`Formalized.P0038` (`P0038.exists_homogeneous_group`).
-/

@[expose] public section

universe u v w

open FirstOrder Set
open scoped Cardinal Pointwise

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Definitions -/

/-- The closure operator `cl` is a pregeometry of infinite dimension on the group `G` with property
(H) of the paper: for every finite set `A` and all `x` and `y` outside of the closure of `A`, some
automorphism of the group `G` fixes `A` pointwise and maps `x` to `y`.

The basic example is the additive group of a vector space of infinite dimension over the field of
rational numbers, with the linear span as the closure. That there are such groups that are not
abelian is Theorem 1.2 of the paper (`P0038.exists_homogeneous_group`). -/
structure IsHomogeneousPregeometry (G : Type u) [Group G] (cl : ClosureOperator (Set G)) :
    Prop where
  /-- The closure operator has finite character and satisfies the exchange axiom. -/
  isPregeometry : cl.IsPregeometry
  /-- The dimension is infinite: there is an infinite independent set. This means that every basis
  is infinite (`P0038.exists_infinite_iff`). -/
  exists_infinite : ∃ I : Set G, I.Infinite ∧ cl.IsIndependentOver ∅ I
  /-- Property (H). -/
  exists_mulEquiv : ∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
    ∃ σ : G ≃* G, (∀ a ∈ A, σ a = a) ∧ σ x = y

/-- The automorphism `σ` of the group `G` **preserves** the closure operator `cl`. -/
def Preserves {G : Type u} [Group G] (cl : ClosureOperator (Set G)) (σ : G ≃* G) : Prop :=
  ∀ A : Set G, σ '' cl A = cl (σ '' A)

/-- The infinite group `G` is **non-classical**: it is not abelian, and it carries an
`ω`-homogeneous pregeometry. This means that there is a pregeometry on `G` whose dimension is the
cardinality of `G` such that, for every finite set `A` and all `x` and `y` outside of the closure of
`A`, some automorphism of the group `G` preserves the closure operator, fixes `A` pointwise and maps
`x` to `y`. -/
def IsNonclassical (G : Type u) [Group G] : Prop :=
  Infinite G ∧ (∃ a b : G, a * b ≠ b * a) ∧ ∃ cl : ClosureOperator (Set G), cl.IsPregeometry ∧
    (∃ B : Set G, cl.IsBasisOver ∅ univ B ∧ #B = #G) ∧
    ∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
      ∃ σ : G ≃* G, Preserves cl σ ∧ (∀ a ∈ A, σ a = a) ∧ σ x = y

/-- The group `M` is **quasi-minimal**: it is uncountable, and every subset that is defined by a
formula of the language of groups in one variable, with parameters from `M`, is countable or has a
countable complement. -/
def IsQuasiMinimal (M : Type u) [Group M] : Prop :=
  Uncountable M ∧ ∀ X : Set M, (univ : Set M).Definable₁ Language.group X →
    X.Countable ∨ Xᶜ.Countable

/-! ### Pregeometries of infinite dimension -/

/-- An infinite independent set is not contained in the closure of a finite set. -/
theorem exists_mem_notMem {α : Type*} {cl : ClosureOperator (Set α)} (hcl : cl.IsPregeometry)
    {I A : Set α} (hI : I.Infinite) (hind : cl.IsIndependentOver ∅ I) (hA : A.Finite) :
    ∃ x ∈ I, x ∉ cl A := by
  by_contra! h
  obtain ⟨J, hJI, hJ, hJA⟩ := hI.exists_subset_ncard_eq (A.ncard + 1)
  have := hcl.hasSteinitzExchange.ncard_le_ncard_of_isIndependentOver_of_subset_closure
    (B := ∅) hJ hA (hind.mono hJI) (by
      rw [empty_union]
      exact fun x hx => h x (hJI hx))
  omega

/-- **Infinite dimension.** There is an infinite independent set if and only if every basis is
infinite. -/
theorem exists_infinite_iff {α : Type*} {cl : ClosureOperator (Set α)} (hcl : cl.IsPregeometry) :
    (∃ I : Set α, I.Infinite ∧ cl.IsIndependentOver ∅ I) ↔
      ∀ B : Set α, cl.IsBasisOver ∅ univ B → B.Infinite := by
  constructor
  · rintro ⟨I, hI, hind⟩ B hB hBf
    obtain ⟨x, -, hx⟩ := exists_mem_notMem hcl hI hind hBf
    refine hx ?_
    simpa using hB.subset_closure (mem_univ x)
  · intro h
    obtain ⟨B, hB⟩ := hcl.exists_isBasisOver ∅ univ
    exact ⟨B, h B hB, hB.isIndependentOver⟩

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)}

namespace IsHomogeneousPregeometry

/-- The group is not the closure of a finite set. -/
theorem exists_notMem (h : IsHomogeneousPregeometry G cl) {A : Set G} (hA : A.Finite) :
    ∃ x, x ∉ cl A := by
  obtain ⟨I, hI, hind⟩ := h.exists_infinite
  obtain ⟨x, -, hx⟩ := exists_mem_notMem h.isPregeometry hI hind hA
  exact ⟨x, hx⟩

/-- An element that is fixed by all automorphisms that fix the finite set `A` pointwise is in the
closure of `A`. -/
theorem mem_of_forall_apply_eq (h : IsHomogeneousPregeometry G cl) {A : Set G} (hA : A.Finite)
    {c : G} (hc : ∀ σ : G ≃* G, (∀ a ∈ A, σ a = a) → σ c = c) : c ∈ cl A := by
  by_contra hcA
  obtain ⟨d, hd⟩ := h.exists_notMem (hA.insert c)
  have hdA : d ∉ cl A := fun hd' => hd (cl.monotone (subset_insert c A) hd')
  obtain ⟨σ, hσ, hσc⟩ := h.exists_mulEquiv A hA c d hcA hdA
  rw [hc σ hσ] at hσc
  exact hd (hσc ▸ cl.le_closure _ (mem_insert c A))

/-! ### Lemma 2.1 -/

/-- **Lemma 2.1 (i).** Every closed subset of `G` is a subgroup. It is not needed that the
automorphisms of `G` preserve the closure operator. -/
theorem exists_subgroup (h : IsHomogeneousPregeometry G cl) {N : Set G} (hN : cl.IsClosed N) :
    ∃ H : Subgroup G, (H : Set G) = N := by
  have key {A : Set G} (hA : A.Finite) (hAN : A ⊆ N) {c : G}
      (hc : ∀ σ : G ≃* G, (∀ a ∈ A, σ a = a) → σ c = c) : c ∈ N :=
    hN.closure_le_iff.2 hAN (h.mem_of_forall_apply_eq hA hc)
  refine ⟨⟨⟨⟨N, fun {a b} ha hb => ?_⟩, ?_⟩, fun {a} ha => ?_⟩, rfl⟩
  · refine key (toFinite {a, b}) (insert_subset ha (singleton_subset_iff.2 hb)) fun σ hσ => ?_
    rw [map_mul, hσ a (by simp), hσ b (by simp)]
  · exact key finite_empty (empty_subset N) fun σ _ => map_one σ
  · refine key (finite_singleton a) (singleton_subset_iff.2 ha) fun σ hσ => ?_
    rw [map_inv, hσ a rfl]

/-- A set that is mapped into itself by all automorphisms that fix the finite set `A` pointwise is
contained in the closure of `A`, or it contains the complement of the closure of `A`. -/
theorem subset_or_compl_subset_of_forall (h : IsHomogeneousPregeometry G cl) {A X : Set G}
    (hA : A.Finite) (hX : ∀ σ : G ≃* G, (∀ a ∈ A, σ a = a) → ∀ x ∈ X, σ x ∈ X) :
    X ⊆ cl A ∨ (cl A)ᶜ ⊆ X := by
  refine or_iff_not_imp_left.2 fun hXA y hy => ?_
  obtain ⟨x, hx, hxA⟩ := not_subset.1 hXA
  obtain ⟨σ, hσ, rfl⟩ := h.exists_mulEquiv A hA x y hxA hy
  exact hX σ hσ x hx

/-- If `X` contains the complement of the closure of a finite set, then every element of the group
is a product of two elements of `X`. -/
theorem mul_eq_univ (h : IsHomogeneousPregeometry G cl) {A X : Set G} (hA : A.Finite)
    (hX : (cl A)ᶜ ⊆ X) : X * X = univ := by
  refine eq_univ_of_forall fun g => ?_
  obtain ⟨t, ht⟩ := h.exists_notMem (hA.insert g)
  obtain ⟨H, hH⟩ := h.exists_subgroup (cl.isClosed_closure (insert g A))
  refine mem_mul.2 ⟨t, hX fun ht' => ht (cl.monotone (subset_insert g A) ht'), t⁻¹ * g,
    hX fun hg => ht ?_, mul_inv_cancel_left t g⟩
  have hg₁ : g ∈ H := hH.symm.subset (cl.le_closure _ (mem_insert g A))
  have hg₂ : t⁻¹ * g ∈ H := hH.symm.subset (cl.monotone (subset_insert g A) hg)
  have : g * (t⁻¹ * g)⁻¹ ∈ H := H.mul_mem hg₁ (H.inv_mem hg₂)
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  exact hH.subset this

/-- If `X` is contained in the closure of a finite set, then not every element of the group is a
product of two elements of `X`. -/
theorem mul_ne_univ (h : IsHomogeneousPregeometry G cl) {A X : Set G} (hA : A.Finite)
    (hX : X ⊆ cl A) : X * X ≠ univ := by
  intro hXX
  obtain ⟨g, hg⟩ := h.exists_notMem hA
  obtain ⟨H, hH⟩ := h.exists_subgroup (cl.isClosed_closure A)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_mul.1 (hXX.symm.subset (mem_univ g))
  exact hg (hH.subset (H.mul_mem (hH.symm.subset (hX hs)) (hH.symm.subset (hX ht))))

end IsHomogeneousPregeometry

/-- An automorphism of the group `G` maps a set to itself if it is defined with parameters that are
fixed by the automorphism. -/
theorem apply_mem_of_definable {A X : Set G} (hX : A.Definable₁ Language.group X) {σ : G ≃* G}
    (hσ : ∀ a ∈ A, σ a = a) {x : G} (hx : x ∈ X) : σ x ∈ X := by
  obtain ⟨φ, hφ⟩ := definable_iff_exists_formula_sum.1 hX
  have key (y : G) : y ∈ X ↔ φ.Realize (Sum.elim (fun a : A => (a : G)) fun _ : Fin 1 => y) :=
    ⟨fun hy => hφ.subset (show (fun _ : Fin 1 => y) ∈ {v : Fin 1 → G | v 0 ∈ X} from hy),
      fun hy => hφ.symm.subset hy⟩
  rw [key] at hx ⊢
  rw [← Language.StrongHomClass.realize_formula σ.groupLanguageEquiv φ] at hx
  convert hx using 1
  ext (a | i)
  · exact ((σ.groupLanguageEquiv_apply a).trans (hσ a a.2)).symm
  · exact (σ.groupLanguageEquiv_apply x).symm

namespace IsHomogeneousPregeometry

/-- **Lemma 2.1 (ii).** Let `X` be a subset of `G` that is defined by a formula with parameters from
a finite set `A`. Then `X` is contained in the closure of `A` (it is *small*), or it contains the
complement of the closure of `A` (it is *large*). -/
theorem subset_or_compl_subset (h : IsHomogeneousPregeometry G cl) {A X : Set G} (hA : A.Finite)
    (hX : A.Definable₁ Language.group X) : X ⊆ cl A ∨ (cl A)ᶜ ⊆ X :=
  h.subset_or_compl_subset_of_forall hA fun _ hσ _ hx => apply_mem_of_definable hX hσ hx

/-- **Lemma 2.1 (iii).** Let `X` be a subset of `G` that is defined by a formula with parameters
from a finite set `A`. Then `X` is large if and only if every element of `G` is a product of two
elements of `X`. -/
theorem compl_subset_iff_mul_eq_univ (h : IsHomogeneousPregeometry G cl) {A X : Set G}
    (hA : A.Finite) (hX : A.Definable₁ Language.group X) : (cl A)ᶜ ⊆ X ↔ X * X = univ :=
  ⟨h.mul_eq_univ hA, fun hXX =>
    (h.subset_or_compl_subset hA hX).resolve_left fun hXA => h.mul_ne_univ hA hXA hXX⟩

end IsHomogeneousPregeometry

end P0038
