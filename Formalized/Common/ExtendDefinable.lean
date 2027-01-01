module

public import Formalized.Common.SameType
public import Mathlib.ModelTheory.Definability

/-!
# The extension of a definable set along an elementary embedding

Let `g : M ↪ₑ[L] N` be an elementary embedding. A subset `X` of `M` that is definable with
parameters is extended to a subset of `N`: one applies the same formula with the images of the
parameters. The result does not depend on the formula.

* `FirstOrder.Language.ElementaryEmbedding.IsExtension`: the set `Y ⊆ N` is the extension of `X`.
* `FirstOrder.Language.ElementaryEmbedding.extend`: the extension of a set.
* `FirstOrder.Language.ElementaryEmbedding.extend_subset_iff`: extensions preserve and reflect
  inclusions.
* `FirstOrder.Language.ElementaryEmbedding.extend_congr`: the extension depends only on the images
  of the parameters.
* `FirstOrder.Language.ElementaryEmbedding.extend_comp_equiv`,
  `FirstOrder.Language.ElementaryEmbedding.extend_equiv_comp`: compatibility with automorphisms.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language.ElementaryEmbedding

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
  {g g' : M ↪ₑ[L] N} {X X' : Set M} {Y Y' : Set N}

/-- The set `Y ⊆ N` is the extension of `X ⊆ M`: both sets are given by one formula. Its parameters
in `N` are the images of its parameters in `M`. -/
def IsExtension (g : M ↪ₑ[L] N) (X : Set M) (Y : Set N) : Prop :=
  ∃ φ : L.Formula (M ⊕ Fin 1), (∀ x, x ∈ X ↔ φ.Realize (Sum.elim id fun _ => x)) ∧
    ∀ y, y ∈ Y ↔ φ.Realize (Sum.elim g fun _ => y)

theorem IsExtension.apply_mem_iff (h : IsExtension g X Y) {x : M} : g x ∈ Y ↔ x ∈ X := by
  obtain ⟨φ, hφ, hφ'⟩ := h
  rw [hφ, hφ', g.sameType (Sum.elim id fun _ => x) φ, Sum.comp_elim]
  rfl

theorem IsExtension.subset_iff (h : IsExtension g X Y) (h' : IsExtension g X' Y') :
    Y ⊆ Y' ↔ X ⊆ X' := by
  refine ⟨fun hY x hx => h'.apply_mem_iff.1 (hY (h.apply_mem_iff.2 hx)), fun hX y hy => ?_⟩
  by_contra hy'
  obtain ⟨φ, hφ, hφ'⟩ := h
  obtain ⟨ψ, hψ, hψ'⟩ := h'
  rw [hφ'] at hy
  rw [hψ'] at hy'
  classical
  obtain ⟨z, hz⟩ := (g.sameType id).symm.exists_forall_realize_sumElim {φ, ψ.not}
    (x := fun _ : Fin 1 => y) (by
      intro χ hχ
      obtain rfl | hχ := Finset.mem_insert.1 hχ
      · exact hy
      · rw [Finset.mem_singleton.1 hχ, Formula.realize_not]
        exact hy')
  have hz0 : z = fun _ => z 0 := funext fun i => congrArg z (Subsingleton.elim i 0)
  have h₁ := hz φ (by simp)
  have h₂ := hz ψ.not (by simp)
  rw [hz0] at h₁ h₂
  exact Formula.realize_not.1 h₂ ((hψ _).1 (hX ((hφ _).2 h₁)))

theorem IsExtension.unique (h : IsExtension g X Y) (h' : IsExtension g X Y') : Y = Y' :=
  ((h.subset_iff h').2 subset_rfl).antisymm ((h'.subset_iff h).2 subset_rfl)

variable {F : Set M}

/-- A definable set has an extension along every elementary embedding. Embeddings that agree on the
parameters give the same extension. -/
theorem exists_isExtension (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) :
    ∃ Y : (M ↪ₑ[L] N) → Set N, (∀ g, IsExtension g X (Y g)) ∧
      ∀ g g', (∀ x ∈ F, g x = g' x) → Y g = Y g' := by
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hX
  refine ⟨fun g => {y | φ.Realize (Sum.elim (fun a : F => g a) fun _ => y)}, fun g =>
    ⟨φ.relabel (Sum.map (↑) id), fun x => ?_, fun y => ?_⟩, fun g g' h => ?_⟩
  · rw [Formula.realize_relabel, Sum.elim_comp_map]
    exact Set.ext_iff.1 hφ fun _ => x
  · rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  · simp only [h _ (Subtype.coe_prop _)]

open scoped Classical in
/-- The extension of a definable set along an elementary embedding. -/
noncomputable def extend (g : M ↪ₑ[L] N) (X : Set M) : Set N :=
  if h : ∃ Y, IsExtension g X Y then h.choose else ∅

theorem IsExtension.extend_eq (h : IsExtension g X Y) : g.extend X = Y := by
  have h' : ∃ Y, IsExtension g X Y := ⟨Y, h⟩
  rw [extend, dite_eq_left h']
  exact h'.choose_spec.unique h

theorem isExtension_extend (g : M ↪ₑ[L] N) (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) :
    IsExtension g X (g.extend X) := by
  obtain ⟨Y, hY, -⟩ := exists_isExtension (N := N) hX
  rw [(hY g).extend_eq]
  exact hY g

theorem extend_congr (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) (h : ∀ x ∈ F, g x = g' x) :
    g.extend X = g'.extend X := by
  obtain ⟨Y, hY, hY'⟩ := exists_isExtension (N := N) hX
  rw [(hY g).extend_eq, (hY g').extend_eq, hY' g g' h]

theorem apply_mem_extend_iff (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) {x : M} :
    g x ∈ g.extend X ↔ x ∈ X :=
  (isExtension_extend g hX).apply_mem_iff

/-- The extension of `{x}` is `{g x}`. -/
theorem extend_singleton (g : M ↪ₑ[L] N) (x : M) : g.extend {x} = {g x} := by
  refine IsExtension.extend_eq ⟨(Term.var (.inr 0)).equal (Term.var (.inl x)), fun y => ?_,
    fun y => ?_⟩
  all_goals
    rw [Formula.realize_equal]
    rfl

variable {F' : Set M}

theorem extend_subset_iff (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X})
    (hX' : F'.Definable L {x : Fin 1 → M | x 0 ∈ X'}) :
    g.extend X ⊆ g.extend X' ↔ X ⊆ X' :=
  (isExtension_extend g hX).subset_iff (isExtension_extend g hX')

theorem extend_inj (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X})
    (hX' : F'.Definable L {x : Fin 1 → M | x 0 ∈ X'}) :
    g.extend X = g.extend X' ↔ X = X' := by
  rw [Set.Subset.antisymm_iff, extend_subset_iff hX hX', extend_subset_iff hX' hX,
    Set.Subset.antisymm_iff]

/-- The extension along `g ∘ c`, where `c` is an automorphism. -/
theorem extend_comp_equiv (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) (g : M ↪ₑ[L] N)
    (c : M ≃[L] M) : (g.comp c.toElementaryEmbedding).extend X = g.extend (c '' X) := by
  obtain ⟨φ, hφ, hφ'⟩ := isExtension_extend (g.comp c.toElementaryEmbedding) hX
  refine (IsExtension.extend_eq ⟨φ.relabel (Sum.map c id), fun x => ?_, fun y => ?_⟩).symm
  · obtain ⟨x, rfl⟩ := c.surjective x
    rw [c.injective.mem_set_image, hφ, Formula.realize_relabel, Sum.elim_comp_map,
      c.sameType (Sum.elim id fun _ => x) φ, Sum.comp_elim]
    rfl
  · rw [hφ', Formula.realize_relabel, Sum.elim_comp_map]
    rfl

/-- The extension along `σ ∘ g`, where `σ` is an automorphism. -/
theorem extend_equiv_comp (hX : F.Definable L {x : Fin 1 → M | x 0 ∈ X}) (g : M ↪ₑ[L] N)
    (σ : N ≃[L] N) : (σ.toElementaryEmbedding.comp g).extend X = σ '' g.extend X := by
  obtain ⟨φ, hφ, hφ'⟩ := isExtension_extend g hX
  refine IsExtension.extend_eq ⟨φ, hφ, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := σ.surjective y
  rw [σ.injective.mem_set_image, hφ', σ.sameType (Sum.elim g fun _ => y) φ, Sum.comp_elim]
  rfl

end FirstOrder.Language.ElementaryEmbedding
