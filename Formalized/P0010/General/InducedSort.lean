module

public import Formalized.Common.DefinableSort
public import Formalized.Common.Trichotomy.Defs
public import Formalized.P0010.General.MaxBox

/-!
# An interpreted structure as a sort

Let `M` be a structure that is a reduct of a structure interpreted in `U`
(`Trichotomy.InducedReduct`): a map `I.proj` of a definable set `I.carrier` of tuples from `U` onto
`M` is given such that the relations that are definable in `M` are definable in `U`. Then `M` is a
sort of `U` in the sense of `Formalized.Common.SortOver` (`Trichotomy.InducedReduct.toSort`), and so
the elements of `M` can be used in the calculus of definable maps. The relations that are definable
in `M` are definable in `U` in this sense (`Trichotomy.InducedReduct.isReduct`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language P0010

universe u v u' v' w w'

namespace Trichotomy

namespace InducedReduct

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {L' : Language.{u', v'}} {M : Type w'}
  [L'.Structure M] (I : InducedReduct L U L' M)

/-- The set of the tuples that represent the elements of `M` is definable. -/
theorem definable_carrier : L.IsDefinableSetOver (univ : Set U) I.carrier := by
  have h := isDefinableSetOver_iff_definable.2 (I.definable 1 univ
    (definableOver_iff_definable.1 (.const_prop True)))
  refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun u => propext ?_)).mp
    (DefinableOver.comp h (g := fun (u : Fin I.n → U) q => u q.2) (by fun_prop))
  exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, trivial⟩⟩

/-- It is definable whether two tuples represent the same element. -/
theorem definable_eq : L.DefinableOver (univ : Set U) fun p : (Fin I.n → U) × (Fin I.n → U) =>
    (p.1 ∈ I.carrier ∧ p.2 ∈ I.carrier) ∧ I.proj p.1 = I.proj p.2 := by
  have h := isDefinableSetOver_iff_definable.2 (I.definable 2 {x | x 0 = x 1}
    (definableOver_iff_definable.1 (.eq (.apply 0) (.apply 1))))
  have h₁ : ∀ i j, L.DefinableOver (univ : Set U)
      fun p : (Fin I.n → U) × (Fin I.n → U) => ![p.1 j, p.2 j] i :=
    Fin.forall_fin_two.2 ⟨fun j => (DefinableOver.apply j).comp DefinableOver.fst,
      fun j => (DefinableOver.apply j).comp DefinableOver.snd⟩
  refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun p => propext ?_)).mp
    (DefinableOver.comp h (g := fun (p : (Fin I.n → U) × (Fin I.n → U)) (q : Fin 2 × Fin I.n) =>
      ![p.1 q.2, p.2 q.2] q.1) (.pi fun q => h₁ q.1 q.2))
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨h₁ 0, h₁ 1⟩, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Fin.forall_fin_two.2 h₁, h₂⟩

variable [Nonempty M]

open Classical in
/-- The set `M` as a sort of `U`. The tuples outside of `I.carrier` represent a fixed element. -/
noncomputable def toSort : SortOver L (univ : Set U) M where
  n := I.n
  proj u := if u ∈ I.carrier then I.proj u else Classical.arbitrary M
  surjective m := by
    obtain ⟨u, hu, rfl⟩ := I.surjOn (mem_univ m)
    exact ⟨u, ite_eq_left hu⟩
  definable_eq := by
    obtain ⟨u₀, hu₀, h₀⟩ := I.surjOn (mem_univ (Classical.arbitrary M))
    have hc := I.definable_carrier
    have h₁ : L.DefinableOver (univ : Set U) fun u : Fin I.n → U =>
        (u ∈ I.carrier ∧ u₀ ∈ I.carrier) ∧ I.proj u = I.proj u₀ :=
      I.definable_eq.comp (g := fun u => (u, u₀)) (.prodMk .id (.const_univ u₀))
    have hl : L.DefinableOver (univ : Set U) fun z : Fin I.n ⊕ Fin I.n → U => z ∘ Sum.inl := by
      fun_prop
    have hr : L.DefinableOver (univ : Set U) fun z : Fin I.n ⊕ Fin I.n → U => z ∘ Sum.inr := by
      fun_prop
    have h : L.DefinableOver (univ : Set U) fun z : Fin I.n ⊕ Fin I.n → U =>
        ((z ∘ Sum.inl ∈ I.carrier ∧ z ∘ Sum.inr ∈ I.carrier) ∧
          I.proj (z ∘ Sum.inl) = I.proj (z ∘ Sum.inr)) ∨
        (((z ∘ Sum.inl ∈ I.carrier ∧ u₀ ∈ I.carrier) ∧ I.proj (z ∘ Sum.inl) = I.proj u₀) ∧
          ¬ z ∘ Sum.inr ∈ I.carrier) ∨
        (¬ z ∘ Sum.inl ∈ I.carrier ∧ (z ∘ Sum.inr ∈ I.carrier ∧ u₀ ∈ I.carrier) ∧
          I.proj (z ∘ Sum.inr) = I.proj u₀) ∨
        (¬ z ∘ Sum.inl ∈ I.carrier ∧ ¬ z ∘ Sum.inr ∈ I.carrier) :=
      .or (I.definable_eq.comp (hl.prodMk hr)) (.or (.and (h₁.comp hl) (.not (.comp hc hr)))
        (.or (.and (.not (.comp hc hl)) (h₁.comp hr))
          (.and (.not (.comp hc hl)) (.not (.comp hc hr)))))
    refine (congrArg ((univ : Set U).Definable L) ?_).mp (definableOver_iff_definable.1 h)
    ext z
    simp only [mem_ofPred_eq, h₀]
    by_cases hl : z ∘ Sum.inl ∈ I.carrier <;> by_cases hr : z ∘ Sum.inr ∈ I.carrier <;>
      simp [hl, hr, hu₀, eq_comm]

/-- A tuple in `I.carrier` represents the same element in the sort. -/
theorem toSort_proj {u : Fin I.n → U} (hu : u ∈ I.carrier) : I.toSort.proj u = I.proj u :=
  ite_eq_left hu

/-- The relations that are definable in `M` are definable in `U` for the sort. -/
theorem isReduct : letI := I.toSort.plotSpace; IsReduct L U L' M := by
  let _ := I.toSort.plotSpace
  have _ : IsSort L U M := I.toSort.isSort
  intro k S hS
  have h := isDefinableSetOver_iff_definable.2 (I.definable k S
    (isDefinableSetOver_iff_definable.1 hS))
  -- an element of `S` is represented by a tuple of elements of the carrier
  have h₁ : L.DefinableOver (univ : Set U) fun x : Fin k → M => ∃ z : Fin k × Fin I.n → U,
      (∀ i, I.toSort.proj (fun j => z (i, j)) = x i) ∧
        z ∈ {z : Fin k × Fin I.n → U | (∀ i, (fun j => z (i, j)) ∈ I.carrier) ∧
          (fun i => I.proj fun j => z (i, j)) ∈ S} := by
    refine .exists_tuple (.and (.forall_finite fun i => .eq_sort
      ((I.toSort.definableOver_proj subset_rfl).comp (.pi fun j => .comp (.apply (i, j)) .snd))
        (.comp (.apply i) .fst)) (DefinableOver.comp h .snd))
  refine (congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp h₁
  constructor
  · rintro ⟨z, hz, hzc, hzS⟩
    have h₂ : (fun i => I.proj fun j => z (i, j)) = x := funext fun i =>
      (I.toSort_proj (hzc i)).symm.trans (hz i)
    rwa [h₂] at hzS
  · intro hx
    choose z hz hzx using fun i => I.surjOn (mem_univ (x i))
    refine ⟨fun q => z q.1 q.2, fun i => (I.toSort_proj (hz i)).trans (hzx i), hz, ?_⟩
    rwa [show (fun i => I.proj fun j => z i j) = x from funext hzx]

end InducedReduct

end Trichotomy
