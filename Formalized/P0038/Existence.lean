module

public import Formalized.P0038.Invariant
public import Mathlib.Algebra.Group.ULift
import Formalized.P0038.Group.Further
import Mathlib.Combinatorics.Matroid.Rank.Cardinal

/-!
# P0038: a countable group, and its elementary extensions in all infinite cardinalities

This file connects the construction of a countable group with a homogeneous pregeometry
(`Formalized.P0038.Group.Main`, `Formalized.P0038.Group.Further`) with the model theory of the other
files.

* `P0038.exists_countable_group`: the countable group, as a group in an arbitrary universe. It is
  not abelian, it has a homogeneous pregeometry, and any two elements other than `1` are conjugate.
* `P0038.IsHomogeneousPregeometry.exists_extension`: every group `G` with these properties has, for
  every infinite cardinal `κ` that is at least the cardinality of `G`, an elementary extension of
  cardinality `κ` with a homogeneous pregeometry of dimension `κ` that all automorphisms preserve.
* `P0038.mk_eq_mk_of_isBasisOver`: any two bases of a pregeometry have the same cardinality. So the
  dimension is well defined.
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-- **The dimension is well defined.** Any two bases of a pregeometry have the same cardinality. -/
theorem mk_eq_mk_of_isBasisOver {α : Type u} {cl : ClosureOperator (Set α)}
    (hcl : cl.IsPregeometry) {B B' : Set α} (hB : cl.IsBasisOver ∅ univ B)
    (hB' : cl.IsBasisOver ∅ univ B') : #B = #B' :=
  (hcl.matroid_isBasis_iff.2 hB).cardinalMk_eq (hcl.matroid_isBasis_iff.2 hB')

/-- A homogeneous pregeometry on a group `G` gives one on every group that is isomorphic to `G`. -/
theorem IsHomogeneousPregeometry.comap {G : Type u} [Group G] {cl : ClosureOperator (Set G)}
    (h : IsHomogeneousPregeometry G cl) {H : Type v} [Group H] (e : H ≃* G) :
    IsHomogeneousPregeometry H (comapClosure cl e) where
  isPregeometry := isPregeometry_comapClosure h.isPregeometry
  exists_infinite := by
    obtain ⟨I, hI, hind⟩ := h.exists_infinite
    refine ⟨e ⁻¹' I, hI.preimage (e.surjective.range_eq ▸ subset_univ I),
      isIndependentOver_comapClosure e.injective ?_⟩
    rwa [image_preimage_eq I e.surjective]
  exists_mulEquiv A hA x y hx hy := by
    obtain ⟨σ, hσ, hxy⟩ := h.exists_mulEquiv (e '' A) (hA.image e) (e x) (e y) hx hy
    exact ⟨(e.trans σ).trans e.symm, fun a ha => by simp [hσ (e a) (mem_image_of_mem e ha)],
      by simp [hxy]⟩

/-- **A countable group with a homogeneous pregeometry**, in an arbitrary universe. The group is not
abelian, and any two elements other than `1` are conjugate. -/
theorem exists_countable_group :
    ∃ (G : Type u) (_ : Group G) (cl : ClosureOperator (Set G)),
      Countable G ∧ IsHomogeneousPregeometry G cl ∧ (∃ a b : G, a * b ≠ b * a) ∧
        ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b := by
  obtain ⟨G, _, cl, hG, h, ⟨a, b, hab⟩, -, hconj⟩ := exists_countable_isHomogeneousPregeometry
  refine ⟨ULift.{u} G, inferInstance, _, inferInstance, h.comap MulEquiv.ulift,
    ⟨⟨a⟩, ⟨b⟩, fun h => hab (congrArg ULift.down h)⟩, fun a b ha hb => ?_⟩
  obtain ⟨c, hc⟩ := isConj_iff.1 (hconj a.down b.down (fun h => ha (ULift.ext h))
    fun h => hb (ULift.ext h))
  exact isConj_iff.2 ⟨⟨c⟩, ULift.ext hc⟩

/-- **Elementary extensions in all larger cardinalities.** Let `G` be a group that is not abelian,
with a pregeometry of infinite dimension that has property (H), and suppose that any two elements of
`G` other than `1` are conjugate. Let `κ` be an infinite cardinal that is at least the cardinality
of `G`. Then `G` has an elementary extension `N` of cardinality `κ` with a pregeometry `cl'` that
has property (H) and a basis of cardinality `κ`, such that all automorphisms of the group `N`
preserve `cl'`. The closure of the empty set is `{1}`, and any two elements of `N` other than `1`
are conjugate. -/
theorem IsHomogeneousPregeometry.exists_extension {G : Type u} [Group G]
    {cl : ClosureOperator (Set G)} (h : IsHomogeneousPregeometry G cl)
    (hG : ∃ a b : G, a * b ≠ b * a) (hconj : ∀ a b : G, a ≠ 1 → b ≠ 1 → IsConj a b)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hGκ : #G ≤ κ) :
    ∃ (N : Type u) (_ : Group N) (cl' : ClosureOperator (Set N)),
      Nonempty (G ↪ₑ[Language.group] N) ∧ #N = κ ∧ IsHomogeneousPregeometry N cl' ∧
        (∃ B : Set N, cl'.IsBasisOver ∅ univ B ∧ #B = κ) ∧ (∀ σ : N ≃* N, Preserves cl' σ) ∧
          cl' ∅ = {1} ∧ ∀ a b : N, a ≠ 1 → b ≠ 1 → IsConj a b := by
  -- a non-classical group of cardinality `κ`, and then a second elementary extension
  obtain ⟨N₀, _, hN₀, rfl, -, hemb⟩ := h.exists_isNonclassical hG hκ
  obtain ⟨f⟩ := hemb hGκ
  obtain ⟨-, -, cl₀, hcl₀, ⟨B, hB, hBN⟩, hhom⟩ := hN₀
  have h₀ : IsHomogeneousPregeometry N₀ cl₀ := by
    refine ⟨hcl₀, ⟨B, ?_, hB.isIndependentOver⟩, fun A hA x y hx hy => ?_⟩
    · rwa [← infinite_coe_iff, Cardinal.infinite_iff, hBN]
    · exact (hhom A hA x y hx hy).imp fun σ hσ => hσ.2
  obtain ⟨N, _, cl', ⟨g⟩, hN, h', hB', hcl'⟩ := h₀.exists_preserves hB.isIndependentOver hBN
  have hconj' := isConj_of_elementaryEmbedding (g.comp f) hconj
  exact ⟨N, inferInstance, cl', ⟨g.comp f⟩, hN, h', hN ▸ hB', hcl',
    h'.closure_empty hcl' hconj', hconj'⟩

end P0038
