module

public import Formalized.Common.DefinableSort
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import TauCeti.ModelTheory.OMinimal.Basic
import Formalized.Common.OMinimalOfLanguage
import Formalized.P0109.General.Field.Induced

/-!
# The structure induced on an ordered sort

Let `F` be a sort of a structure `U`, with a definable linear order such that every definable subset
of `F` is a finite union of points and open intervals of `F`. Then there is an o-minimal structure
on the ordered set `F` whose definable relations are the relations between elements of `F` that are
definable in `U` (`P0010.exists_induced_language`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language

universe u v w

namespace P0010

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] {F : Type w} [LinearOrder F]
  [PlotSpace L U F] [IsSort L U F]

/-- The relations between elements of an ordered sort that are definable in the structure form an
o-minimal structure on the sort, if the definable subsets of the sort are finite unions of points
and open intervals. -/
noncomputable def inducedOMinimalStructure
    (hlt : L.DefinableOver (univ : Set U) fun p : F × F => p.1 < p.2)
    (hfin : ∀ s : Set F, L.IsDefinableSetOver (univ : Set U) s →
      s.IsFiniteUnionOfPointsAndIntervals) : TauCeti.OMinimalStructure F where
  Definable' _ s := L.IsDefinableSetOver (univ : Set U) s
  isSetAlgebra' _ :=
    { empty_mem := .const_prop False
      compl_mem := fun _ hs => .not hs
      union_mem := fun _ _ hs ht => .or hs ht }
  definable_setOf_tail_mem' hs := hs.comp (.pi fun i => .apply i.succ)
  definable_setOf_init_mem' hs := hs.comp (.pi fun i => .apply i.castSucc)
  definable_setOf_eq' _ i j := .eq_sort (.apply i) (.apply j)
  definable_setOf_lt' := hlt.comp (.prodMk (.apply 0) (.apply 1))
  definable_image_tail' hs := .exists_sort (.and (hs.comp .snd)
    (.eq_sort (.pi fun i => (DefinableOver.apply i.succ).comp .snd) .fst))
  definable_one_iff' := by
    intro s
    constructor
    · intro hs
      have hs' : L.IsDefinableSetOver (univ : Set U) {t : F | (fun _ : Fin 1 => t) ∈ s} :=
        hs.comp (.pi fun _ => .id)
      obtain ⟨P, J, h⟩ := P0109.General.exists_finset_endpoints (hfin _ hs')
      refine ⟨P, J, ext fun x => ?_⟩
      have h₁ := Set.ext_iff.1 h (x 0)
      have h₀ : (fun _ => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
      rwa [mem_ofPred_eq, h₀] at h₁
    · rintro ⟨P, J, rfl⟩
      have h₁ (a : WithBot F) : L.DefinableOver (univ : Set U) fun x : Fin 1 → F =>
          a < (x 0 : WithBot F) := by
        cases a with
        | bot => exact (DefinableOver.const_prop True).congr' fun x => by simp
        | coe a =>
          exact (hlt.comp (.prodMk (.const_sort a) (.apply 0))).congr' fun x => by simp
      have h₂ (b : WithTop F) : L.DefinableOver (univ : Set U) fun x : Fin 1 → F =>
          (x 0 : WithTop F) < b := by
        cases b with
        | top => exact (DefinableOver.const_prop True).congr' fun x => by simp
        | coe b =>
          exact (hlt.comp (.prodMk (.apply 0) (.const_sort b))).congr' fun x => by simp
      have h₃ : L.DefinableOver (univ : Set U) fun x : Fin 1 → F =>
          (∃ a : P, x 0 = a) ∨ ∃ p : J, p.1.1 < (x 0 : WithBot F) ∧ (x 0 : WithTop F) < p.1.2 :=
        .or (.exists_finite fun a => .eq_sort (.apply 0) (.const_sort (a : F)))
          (.exists_finite fun p => .and (h₁ p.1.1) (h₂ p.1.2))
      exact h₃.congr' fun x => propext (or_congr
        ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
        ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩)

/-- **The induced structure.** Let `F` be an ordered sort of `U` whose definable subsets are finite
unions of points and open intervals. There is an o-minimal structure on `F` whose definable
relations are the relations that are definable in `U`. -/
theorem exists_induced_language
    (hlt : L.DefinableOver (univ : Set U) fun p : F × F => p.1 < p.2)
    (hfin : ∀ s : Set F, L.IsDefinableSetOver (univ : Set U) s →
      s.IsFiniteUnionOfPointsAndIntervals) :
    ∃ (Λ : Language.{0, w}) (_ : Λ.IsOrdered) (_ : Λ.Structure F), Λ.OrderedStructure F ∧
      Λ.IsOMinimal F ∧ ∀ {α : Type} [Finite α] (X : Set (α → F)),
        Λ.IsDefinableSetOver (univ : Set F) X ↔ L.IsDefinableSetOver (univ : Set U) X := by
  let S := inducedOMinimalStructure hlt hfin
  have hS {n : ℕ} {X : Set (Fin n → F)} :
      S.Definable n X ↔ L.IsDefinableSetOver (univ : Set U) X :=
    TauCeti.OMinimalStructure.definable_def _
  have hle : S.Definable 2 {x : Fin 2 → F | x 0 ≤ x 1} := by
    refine hS.2 ((congrArg (L.DefinableOver (univ : Set U)) (funext fun x => propext ?_)).mp
      (.not (hlt.comp (.prodMk (.apply 1) (.apply 0)))))
    exact not_lt
  let _ : S.language.IsOrdered := ⟨TauCeti.OMinimalStructure.relationSymbol hle⟩
  have hdef (A : Set F) {n : ℕ} {X : Set (Fin n → F)} :
      A.Definable S.language X ↔ L.IsDefinableSetOver (univ : Set U) X :=
    (TauCeti.OMinimalStructure.definable_iff_setDefinable_language A).symm.trans hS
  refine ⟨S.language, inferInstance, inferInstance, ⟨fun x => ?_⟩, ⟨fun s hs => ?_⟩, ?_⟩
  · exact TauCeti.OMinimalStructure.relMap_relationSymbol hle x
  · have h₁ : L.IsDefinableSetOver (univ : Set U) {x : Fin 1 → F | x 0 ∈ s} := (hdef univ).1 hs
    exact hfin s (h₁.comp (g := fun (t : F) (_ : Fin 1) => t) (.pi fun _ => .id))
  · intro α _ X
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have h (X : Set (Fin n → F)) :
        S.language.IsDefinableSetOver (univ : Set F) X ↔
          L.IsDefinableSetOver (univ : Set U) X :=
      isDefinableSetOver_iff_definable.trans (hdef univ)
    have hX : X = {x | (fun i => x (e.symm i)) ∈ {y : Fin n → F | (fun a => y (e a)) ∈ X}} := by
      ext x
      simp
    constructor
    · intro hX'
      have h' : S.language.IsDefinableSetOver (univ : Set F)
          {y : Fin n → F | (fun a => y (e a)) ∈ X} :=
        DefinableOver.comp hX' (g := fun (y : Fin n → F) a => y (e a)) (by fun_prop)
      rw [hX]
      exact DefinableOver.comp ((h _).1 h') (g := fun (x : α → F) i => x (e.symm i)) (by fun_prop)
    · intro hX'
      have h' : L.IsDefinableSetOver (univ : Set U) {y : Fin n → F | (fun a => y (e a)) ∈ X} :=
        DefinableOver.comp hX' (g := fun (y : Fin n → F) a => y (e a)) (by fun_prop)
      rw [hX]
      exact DefinableOver.comp ((h _).2 h') (g := fun (x : α → F) i => x (e.symm i)) (by fun_prop)

end P0010
