module

public import Formalized.P0010.General.InducedSort

/-!
# Structures that are interpreted in an induced structure

Let `U` be a structure, and let `F` be a sort of `U`, for example a definable subset, with a
structure whose definable relations are the relations between elements of `F` that are definable in
`U`. Let `M` be another sort of `U`, and suppose that there is a definable map from a power of `F`
onto `M`. Then `M` is interpreted in the structure `F`:

* A structure on `M` whose definable relations are definable in `U` is a reduct of a structure
  interpreted in `F` (`P0010.inducedReductOfSurjective`).
* A map from a power of `F` to `M` that is definable in the structure `F` is definable in `U`
  (`P0010.definableOver_of_inducedReductOfSurjective`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' u'' v'' w w'

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {Λ : Language.{u'', v''}} {F : Type w}
  [Λ.Structure F] [PlotSpace L U F] [IsSort L U F] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] [PlotSpace L U M] [IsSort L U M]

/-- Let `Λ` be the language of a structure on `F` whose definable relations are the relations that
are definable in `U`, and let `π` be a definable map from a power of `F` onto `M`. If the relations
that are definable in `M` are definable in `U`, then `M` is a reduct of a structure interpreted in
`F`. -/
def inducedReductOfSurjective (hΛ : ∀ {α : Type} [Finite α] (X : Set (α → F)),
      Λ.IsDefinableSetOver (univ : Set F) X ↔ L.IsDefinableSetOver (univ : Set U) X)
    (hred : IsReduct L U L' M) {n : ℕ} {π : (Fin n → F) → M}
    (hπ : L.DefinableOver (univ : Set U) π) (hπs : Function.Surjective π) :
    InducedReduct Λ F L' M where
  n := n
  carrier := univ
  proj := π
  surjOn v _ := by
    obtain ⟨x, hx⟩ := hπs v
    exact ⟨x, mem_univ x, hx⟩
  definable k S hS := by
    refine isDefinableSetOver_iff_definable.1 ((hΛ _).2 (.and (.forall_finite fun _ =>
      .const_prop True) ?_))
    exact DefinableOver.comp (hred k S (isDefinableSetOver_iff_definable.2 hS))
      (.pi fun i => hπ.comp (.pi fun j => .apply (i, j)))

/-- A map to `M` that is definable in the structure `F` is definable in `U`. -/
theorem definableOver_of_inducedReductOfSurjective [Nonempty M]
    (hΛ : ∀ {α : Type} [Finite α] (X : Set (α → F)),
      Λ.IsDefinableSetOver (univ : Set F) X ↔ L.IsDefinableSetOver (univ : Set U) X)
    (hred : IsReduct L U L' M) {n : ℕ} {π : (Fin n → F) → M}
    (hπ : L.DefinableOver (univ : Set U) π) (hπs : Function.Surjective π) {m : ℕ}
    {f : (Fin m → F) → M}
    (hf : letI := (inducedReductOfSurjective hΛ hred hπ hπs).toSort.plotSpace;
      Λ.DefinableOver (univ : Set F) f) : L.DefinableOver (univ : Set U) f := by
  let I := inducedReductOfSurjective hΛ hred hπ hπs
  let _ : PlotSpace Λ F M := I.toSort.plotSpace
  have _ : IsSort Λ F M := I.toSort.isSort
  have hπ' : Λ.DefinableOver (univ : Set F) π := by
    have h : I.toSort.proj = π := funext fun u => I.toSort_proj (mem_univ u)
    rw [← h]
    exact I.toSort.definableOver_proj subset_rfl
  -- the relation between the arguments and the tuples that represent the values
  have h₁ : Λ.IsDefinableSetOver (univ : Set F)
      {z : Fin m ⊕ Fin n → F | f (z ∘ Sum.inl) = π (z ∘ Sum.inr)} :=
    .eq_sort (hf.comp (.pi fun i => .apply (Sum.inl i)))
      (hπ'.comp (.pi fun i => .apply (Sum.inr i)))
  have h₂ := (hΛ _).1 h₁
  have h₃ : L.DefinableOver (univ : Set U) fun p : (Fin m → F) × M =>
      ∃ y : Fin n → F, π y = p.2 ∧
        Sum.elim p.1 y ∈ {z : Fin m ⊕ Fin n → F | f (z ∘ Sum.inl) = π (z ∘ Sum.inr)} :=
    .exists_sort (P := fun (p : (Fin m → F) × M) (y : Fin n → F) => π y = p.2 ∧
      Sum.elim p.1 y ∈ {z : Fin m ⊕ Fin n → F | f (z ∘ Sum.inl) = π (z ∘ Sum.inr)})
        (.and (.eq_sort (hπ.comp .snd) (.comp .snd .fst))
          (DefinableOver.comp h₂ (.sumElim (.comp .fst .fst) .snd)))
  refine .of_graph_sort ((congrArg _ (funext fun p => propext ?_)).mp h₃)
  constructor
  · rintro ⟨y, hy, h⟩
    have h' : f p.1 = π y := h
    exact h'.trans hy
  · intro h
    obtain ⟨y, hy⟩ := hπs (f p.1)
    exact ⟨y, hy.trans h, hy.symm⟩

end P0010
