module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Types
public import Formalized.Common.SameType
import Formalized.Vendor.PaperLib.ModelTheory.RyllNardzewski

/-!
# Theories with finitely many types

Let `T` be a theory with only finitely many complete types of `k`-tuples, for every number `k`.
Among the complete theories with infinite models in a countable language, these are the countably
categorical ones, by the theorem of Engeler, Ryll-Nardzewski and Svenonius.

* `FirstOrder.Language.Theory.exists_formula_sameType`: the type of a finite tuple in a model of `T`
  is determined by one formula.
* `FirstOrder.Language.SameType.exists_extend`: let `a` and `b` be finite tuples of the same type in
  two models of `T`. Then for every finite tuple `x` of the first model there is a tuple `y` of the
  second one such that `(a, x)` and `(b, y)` have the same type.
-/

@[expose] public section

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {T : L.Theory}

/-- Suppose that `T` has only finitely many complete types of `k`-tuples for every `k`. Then for
every finite tuple `v` in a model of `T` there is a formula that is true for `v`, and that is true
in models of `T` only for tuples with the same type as `v`. -/
theorem Theory.exists_formula_sameType (hT : ∀ k : ℕ, Finite (T.CompleteType (Fin k)))
    {M : Type w} [L.Structure M] [Nonempty M] (hM : M ⊨ T) {ι : Type*} [Finite ι] (v : ι → M) :
    ∃ θ : L.Formula ι, θ.Realize v ∧ ∀ {N : Type w'} [L.Structure N] [Nonempty N], N ⊨ T →
      ∀ w : ι → N, θ.Realize w → L.SameType v w := by
  have := Fintype.ofFinite ι
  have := hT (Fintype.card ι)
  let e := Fintype.equivFin ι
  obtain ⟨θ, hθ⟩ := PaperLib.ModelTheory.exists_isolating_formula_of_finite_completeType T
    (T.typeOf (v ∘ e.symm))
  have hv : θ.Realize (v ∘ e.symm) := by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← Theory.CompleteType.mem_typesWith_iff,
      hθ]
    rfl
  refine ⟨θ.relabel e.symm, by rwa [Formula.realize_relabel], fun {N} _ _ hN w hw => ?_⟩
  rw [Formula.realize_relabel, ← Theory.CompleteType.formula_mem_typeOf (T := T),
    ← Theory.CompleteType.mem_typesWith_iff, hθ, Set.mem_singleton_iff] at hw
  have h : L.SameType (v ∘ e.symm) (w ∘ e.symm) := fun φ => by
    rw [← Theory.CompleteType.formula_mem_typeOf (T := T), ← hw,
      Theory.CompleteType.formula_mem_typeOf]
  simpa [Function.comp_assoc] using h.comp e

/-- Suppose that `T` has only finitely many complete types of `k`-tuples for every `k`. Let `a` and
`b` be finite tuples of the same type in two models of `T`. Then for every finite tuple `x` of the
first model there is a tuple `y` of the second one such that `(a, x)` and `(b, y)` have the same
type. -/
theorem SameType.exists_extend (hT : ∀ k : ℕ, Finite (T.CompleteType (Fin k))) {M : Type w}
    {N : Type w'} [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N] (hM : M ⊨ T)
    (hN : N ⊨ T) {ι α : Type*} [Finite ι] [Finite α] {a : ι → M} {b : ι → N}
    (h : L.SameType a b) (x : α → M) :
    ∃ y : α → N, L.SameType (Sum.elim a x) (Sum.elim b y) := by
  obtain ⟨θ, hθ, hθ'⟩ := T.exists_formula_sameType hT hM (Sum.elim a x)
  obtain ⟨y, hy⟩ := h.exists_forall_realize_sumElim {θ} (x := x) (by simpa using hθ)
  exact ⟨y, hθ' hN _ (hy θ (by simp))⟩

end FirstOrder.Language
