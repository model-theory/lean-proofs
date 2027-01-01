module

public import Formalized.Common.DefinableOver
import Formalized.Common.ElementaryDefinable

/-!
# Definable sets in elementary extensions

Let `j : N → M` be an elementary embedding of structures. For every definable set `S` of tuples from
`N` there is exactly one set `T` of tuples from `M` that is definable over the image of `N` and
whose points in `N` are the points of `S`. It is defined by the same formula as `S`.

* `ElementaryEmbedding.exists_isDefinableSetOver_comp`: the existence of `T`;
* `ElementaryEmbedding.eq_of_comp_mem_iff`: the uniqueness;
* `ElementaryEmbedding.forall_of_forall_comp`: if a condition that is definable over the image of
  `N` holds for all points in `N`, then it holds everywhere;
* `ElementaryEmbedding.exists_definableOver_comp_eq`: every definable function on tuples from `N`
  has a definable extension to the tuples from `M`.

The file `Formalized.Common.ElementaryDefinable` has the transfer in the other direction, from `M`
to `N`.
-/

@[expose] public section

open Set

universe u v w w'

namespace FirstOrder.Language.ElementaryEmbedding

variable {L : Language.{u, v}} {N : Type w} {M : Type w'} [L.Structure N] [L.Structure M]
  (j : N ↪ₑ[L] M) {α : Type} [Finite α]

/-- Every definable set of tuples from `N` is the set of the points in `N` of a set that is defined
in `M` over the image of the parameters. -/
theorem exists_isDefinableSetOver_comp {A : Set N} {S : Set (α → N)}
    (hS : L.IsDefinableSetOver A S) :
    ∃ T : Set (α → M), L.IsDefinableSetOver (j '' A) T ∧ ∀ v : α → N, j ∘ v ∈ T ↔ v ∈ S := by
  obtain ⟨φ, rfl⟩ := definable_iff_exists_formula_sum.1 (isDefinableSetOver_iff_definable.1 hS)
  let c (a : A) : (j '' A : Set M) := ⟨j a, mem_image_of_mem j a.2⟩
  refine ⟨{x | φ.Realize (Sum.elim (fun a => j a) x)}, ?_, fun v => ?_⟩
  · refine isDefinableSetOver_iff_definable.2 (definable_iff_exists_formula_sum.2
      ⟨φ.relabel (Sum.map c id), ?_⟩)
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, Formula.realize_relabel]
    refine iff_of_eq (congrArg _ ?_)
    ext (a | i) <;> rfl
  · rw [mem_ofPred_eq, mem_ofPred_eq, ← j.map_formula φ]
    refine iff_of_eq (congrArg _ ?_)
    ext (a | i) <;> rfl

/-- If a condition that is definable over the image of `N` holds for all points in `N`, then it
holds for all points in `M`. -/
theorem forall_of_forall_comp {P : (α → M) → Prop} (hP : L.DefinableOver (Set.range j) P)
    (h : ∀ v : α → N, P (j ∘ v)) (x : α → M) : P x := by
  by_contra hx
  obtain ⟨v, hv⟩ := j.exists_comp_mem (S := {x | ¬ P x}) hP.not ⟨x, hx⟩
  exact hv (h v)

/-- If a condition on elements that is definable over the image of `N` holds for all elements of
`N`, then it holds for all elements of `M`. -/
theorem forall_of_forall {P : M → Prop} (hP : L.DefinableOver (Set.range j) P)
    (h : ∀ a : N, P (j a)) (x : M) : P x :=
  j.forall_of_forall_comp (α := Fin 1) (P := fun v => P (v 0)) (by fun_prop) (fun v => h (v 0))
    fun _ => x

/-- Two sets of tuples from `M` that are definable over the image of `N` are equal if they have the
same points in `N`. -/
theorem eq_of_comp_mem_iff {S T : Set (α → M)} (hS : L.IsDefinableSetOver (Set.range j) S)
    (hT : L.IsDefinableSetOver (Set.range j) T) (h : ∀ v : α → N, j ∘ v ∈ S ↔ j ∘ v ∈ T) : S = T :=
  Set.ext (j.forall_of_forall_comp (DefinableOver.iff hS hT) h)

/-- A nonempty subset of `M` that is definable over the image of `N` has an element in `N`. -/
theorem exists_mem {S : Set M} (hS : L.IsDefinableSetOver (Set.range j) S) (hne : S.Nonempty) :
    ∃ a : N, j a ∈ S := by
  obtain ⟨x, hx⟩ := hne
  by_contra! h
  exact j.forall_of_forall (P := fun x => ¬ x ∈ S) (DefinableOver.not hS) h x hx

/-- Every definable function on tuples from `N` has an extension to the tuples from `M` that is
defined over the image of the parameters. -/
theorem exists_definableOver_comp_eq {A : Set N} {f : (α → N) → N} (hf : L.DefinableOver A f) :
    ∃ g : (α → M) → M, L.DefinableOver (j '' A) g ∧ ∀ v : α → N, g (j ∘ v) = j (f v) := by
  obtain ⟨T, hT, h⟩ := j.exists_isDefinableSetOver_comp (S := {w | f (w ∘ Sum.inl) = w (.inr ())})
    (A := A) (α := α ⊕ Unit) (by
      change L.DefinableOver A fun w : α ⊕ Unit → N => f (fun i => w (.inl i)) = w (.inr ())
      fun_prop)
  have hT' := hT.mono (image_subset_range j A)
  have hvec (v : α → N) (y : N) :
      j ∘ Sum.elim v (fun _ => y) = Sum.elim (j ∘ v) (fun _ : Unit => j y) := Sum.comp_elim _ _ _
  have h' (v : α → N) (y : N) : Sum.elim (j ∘ v) (fun _ : Unit => j y) ∈ T ↔ f v = y := by
    rw [← hvec, h, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr]
  -- the set `T` is the graph of a function
  have key : ∀ x : α → M, ∃ y, Sum.elim x (fun _ : Unit => y) ∈ T ∧
      ∀ y', Sum.elim x (fun _ : Unit => y') ∈ T → y' = y := by
    refine j.forall_of_forall_comp (by fun_prop (disch := assumption)) fun v => ?_
    refine ⟨j (f v), (h' v (f v)).2 rfl, ?_⟩
    have h₁ : ∀ a, j a ∈ L.dcl M (Set.range j) := fun a =>
      (L.dcl M).le_closure _ (mem_range_self a)
    exact j.forall_of_forall (by fun_prop (disch := first | assumption | apply h₁))
      fun y hy => by rw [(h' v y).1 hy]
  choose g hg hg' using key
  refine ⟨g, .of_graph ?_, fun v => (hg' _ _ ((h' v (f v)).2 rfl)).symm⟩
  have h₁ : L.DefinableOver (j '' A) fun p : (α → M) × M =>
      Sum.elim p.1 (fun _ : Unit => p.2) ∈ T := by fun_prop (disch := assumption)
  refine (congrArg (L.DefinableOver (j '' A)) (funext fun p => propext ?_)).mp h₁
  exact ⟨fun h => (hg' _ _ h).symm, fun h => h ▸ hg p.1⟩

end FirstOrder.Language.ElementaryEmbedding
