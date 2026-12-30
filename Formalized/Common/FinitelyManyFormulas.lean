module

public import Mathlib.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Satisfiability

/-!
# Finitely many formulas suffice

A common form of the compactness theorem: let `θᵢ(x)` be formulas such that in every model of the
theory `T` every tuple satisfies at least one of them. Then finitely many of these formulas have the
same property (`FirstOrder.Language.Theory.exists_finset_forall_exists_realize`).

The proof uses the compactness theorem for formulas with free variables in TauCeti
(`FirstOrder.Language.Theory.exists_modelType_forall_realize_of_finset`).
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}} {T : L.Theory} {α : Type w} {ι : Type*}

/-- **Compactness.** If in every model of `T` every tuple satisfies one of the formulas `θ i`, then
finitely many of these formulas suffice for all models and all tuples. It is enough to know the
hypothesis for the models in one universe, and the conclusion holds for the models in every
universe. -/
theorem exists_finset_forall_exists_realize (θ : ι → L.Formula α)
    (h : ∀ (M : ModelType.{u, v, max u v w} T) (x : α → M), ∃ i, (θ i).Realize x) :
    ∃ s : Finset ι, ∀ (M : ModelType.{u, v, w'} T) (x : α → M), ∃ i ∈ s, (θ i).Realize x := by
  classical
  by_contra! hs
  obtain ⟨M, x, hx⟩ := exists_modelType_forall_realize_of_finset (T := T)
    (Set.range fun i => (θ i).not) fun t ht => by
      obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ ht)
      obtain ⟨M, x, hx⟩ := hs s
      refine ⟨M, x, fun φ hφ => ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hφ
      exact Formula.realize_not.2 (hx i hi)
  obtain ⟨i, hi⟩ := h M x
  exact Formula.realize_not.1 (hx _ ⟨i, rfl⟩) hi

end FirstOrder.Language.Theory
