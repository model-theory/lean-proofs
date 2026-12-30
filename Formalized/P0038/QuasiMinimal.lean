module

public import Formalized.P0038.Chain

/-!
# P0038: a quasi-minimal group

This file has Theorem 1.3 (a) of the paper. Let `G` be a countable group with a pregeometry `cl` of
infinite dimension that has property (H) (`P0038.IsHomogeneousPregeometry`).

* `P0038.IsHomogeneousPregeometry.exists_isQuasiMinimal`: if every automorphism of `G` preserves
  `cl`, then `G` has an elementary extension of cardinality `ℵ₁` that is a quasi-minimal group.
* `P0038.IsHomogeneousPregeometry.exists_isQuasiMinimal_of_preserves`: it is enough that the
  automorphisms in property (H) can be chosen in such a way that they preserve `cl`.
* `P0038.IsNonclassical.exists_isQuasiMinimal`: so every countable non-classical group has an
  elementary extension of cardinality `ℵ₁` that is a quasi-minimal group and is not abelian.

That there is a countable non-classical group is Theorem 1.2 of the paper. It is proved in
`Formalized.P0038` (`P0038.exists_homogeneous_group`, `P0038.exists_isNonclassical`).
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language Set
open scoped Cardinal

namespace P0038

attribute [local instance] TauCeti.Group.structureOfGroup

/-- A structure for the language of groups that satisfies the axioms of groups comes from a
group. -/
theorem exists_structureOfGroup_eq {M : Type u} (S : Language.group.Structure M)
    (hM : M ⊨ Language.Theory.group) :
    ∃ _ : Group M, TauCeti.Group.structureOfGroup M = S := by
  refine ⟨TauCeti.Group.groupOfModel M, ?_⟩
  let _ := TauCeti.Group.groupOfModel M
  refine Language.Structure.ext (funext fun n => funext fun f => funext fun xs => ?_)
    (funext fun n => funext fun r => nomatch r)
  cases f with
  | one =>
    refine (TauCeti.Group.funMap_one xs).trans ((TauCeti.Group.groupOfModel_one M).trans ?_)
    exact congrArg _ (Subsingleton.elim _ _)
  | inv =>
    refine (TauCeti.Group.funMap_inv xs).trans ((TauCeti.Group.groupOfModel_inv M _).trans ?_)
    exact congrArg _ (List.ofFn_injective rfl)
  | mul =>
    refine (TauCeti.Group.funMap_mul xs).trans ((TauCeti.Group.groupOfModel_mul M _ _).trans ?_)
    exact congrArg _ (List.ofFn_injective rfl)

section

variable {G : Type u} [Group G] {M : Type v} [Group M]

/-- An elementary embedding of groups is a homomorphism. -/
theorem map_mul_of_elementaryEmbedding (f : G ↪ₑ[Language.group] M) (a b : G) :
    f (a * b) = f a * f b := by
  have := f.map_fun TauCeti.Group.mulFunc ![a, b]
  rw [TauCeti.Group.funMap_mul, TauCeti.Group.funMap_mul] at this
  exact this

/-- If a group is not abelian, then its elementary extensions are not abelian. -/
theorem exists_mul_ne_mul (f : G ↪ₑ[Language.group] M) (h : ∃ a b : G, a * b ≠ b * a) :
    ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨f a, f b, fun h => hab (f.injective ?_)⟩
  rw [map_mul_of_elementaryEmbedding, map_mul_of_elementaryEmbedding, h]

end

variable {G : Type u} [Group G] {cl : ClosureOperator (Set G)}

/-- **Theorem 1.3 (a)**, with a weaker hypothesis. Let `G` be a countable group with a pregeometry
`cl` of infinite dimension. Suppose that for every finite set `A` and all `x` and `y` outside of the
closure of `A`, some automorphism of the group `G` preserves `cl`, fixes `A` pointwise and maps `x`
to `y`. Then `G` has an elementary extension of cardinality `ℵ₁` that is a quasi-minimal group. -/
theorem IsHomogeneousPregeometry.exists_isQuasiMinimal_of_preserves [Countable G]
    (h : IsHomogeneousPregeometry G cl)
    (hcl : ∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
      ∃ σ : G ≃* G, Preserves cl σ ∧ (∀ a ∈ A, σ a = a) ∧ σ x = y) :
    ∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      IsQuasiMinimal M := by
  have hhom : IsHomogeneous Language.group cl := by
    intro A hA x y hx hy
    obtain ⟨σ, hσ, hσA, hσx⟩ := hcl A hA x y hx hy
    refine ⟨σ.groupLanguageEquiv, fun B => ?_, fun a ha => ?_, ?_⟩
    · rw [MulEquiv.coe_groupLanguageEquiv]
      exact hσ B
    · rw [MulEquiv.groupLanguageEquiv_apply, hσA a ha]
    · rw [MulEquiv.groupLanguageEquiv_apply, hσx]
  obtain ⟨M, S, ⟨f⟩, hM, hX⟩ := exists_extension h.isPregeometry h.exists_infinite hhom
  obtain ⟨g, rfl⟩ := exists_structureOfGroup_eq S
    ((f.theory_model_iff _).1 (TauCeti.Group.model_group G))
  refine ⟨M, g, ⟨f⟩, hM, ?_, hX⟩
  rw [← not_countable_iff, ← Cardinal.mk_le_aleph0_iff, hM, not_le]
  exact Cardinal.aleph0_lt_aleph_one

/-- **Theorem 1.3 (a) of the paper.** Let `G` be a countable group with a pregeometry `cl` of
infinite dimension that has property (H), and suppose that every automorphism of `G` preserves `cl`.
Then `G` has an elementary extension of cardinality `ℵ₁` that is a quasi-minimal group.

If `G` is not abelian, then the extension is not abelian (`P0038.exists_mul_ne_mul`). The existence
of a group `G` that is not abelian and satisfies the hypotheses is Theorem 1.2 of the paper
(`P0038.exists_homogeneous_group`). -/
theorem IsHomogeneousPregeometry.exists_isQuasiMinimal [Countable G]
    (h : IsHomogeneousPregeometry G cl) (hcl : ∀ σ : G ≃* G, Preserves cl σ) :
    ∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      IsQuasiMinimal M :=
  h.exists_isQuasiMinimal_of_preserves fun A hA x y hx hy =>
    let ⟨σ, hσ⟩ := h.exists_mulEquiv A hA x y hx hy
    ⟨σ, hcl σ, hσ⟩

/-- A non-classical group has a pregeometry of infinite dimension with property (H), and the
automorphisms in property (H) can be chosen in such a way that they preserve the closure
operator. -/
theorem IsNonclassical.exists_isHomogeneousPregeometry (h : IsNonclassical G) :
    ∃ cl : ClosureOperator (Set G), IsHomogeneousPregeometry G cl ∧
      ∀ A : Set G, A.Finite → ∀ x y : G, x ∉ cl A → y ∉ cl A →
        ∃ σ : G ≃* G, Preserves cl σ ∧ (∀ a ∈ A, σ a = a) ∧ σ x = y := by
  obtain ⟨hG, -, cl, hcl, ⟨B, hB, hBG⟩, hhom⟩ := h
  refine ⟨cl, ⟨hcl, ⟨B, ?_, hB.isIndependentOver⟩, fun A hA x y hx hy => ?_⟩, hhom⟩
  · rw [← infinite_coe_iff, Cardinal.infinite_iff, hBG, ← Cardinal.infinite_iff]
    exact hG
  · obtain ⟨σ, -, hσ⟩ := hhom A hA x y hx hy
    exact ⟨σ, hσ⟩

/-- **A countable non-classical group has a quasi-minimal elementary extension.** The extension has
the cardinality `ℵ₁`, and it is not abelian. That there is a countable non-classical group is
Theorem 1.2 of the paper (`P0038.exists_isNonclassical`). -/
theorem IsNonclassical.exists_isQuasiMinimal [Countable G] (h : IsNonclassical G) :
    ∃ (M : Type u) (_ : Group M), Nonempty (G ↪ₑ[Language.group] M) ∧ #M = ℵ₁ ∧
      IsQuasiMinimal M ∧ ∃ a b : M, a * b ≠ b * a := by
  obtain ⟨cl, hcl, hhom⟩ := h.exists_isHomogeneousPregeometry
  obtain ⟨M, _, ⟨f⟩, hM, hMq⟩ := hcl.exists_isQuasiMinimal_of_preserves hhom
  exact ⟨M, inferInstance, ⟨f⟩, hM, hMq, exists_mul_ne_mul f h.2.1⟩

end P0038
