module

public import Formalized.P0096.Additivity.ArcBase
public import Formalized.P0096.Additivity.BaseFinite

/-!
# Reduction of additivity to one transcendental parameter

For a tower F ≤ E ≤ L, the parameter of a transcendental step lies in E.
View it in L to use the input for the top field. Induction uses a finite
generating set of E over F, handling the algebraic steps by finite descent.
-/

@[expose] public section

namespace P0096.ArcCover

variable (ht : ∀ {Ω : Type} [Field Ω] [CharZero Ω] {F E : Subfield Ω} {x : Ω},
    IsGeneralType F E → x ∈ E → Transcendental F x →
      IsGeneralType (F ⊔ Subfield.closure {x}) ⊤ → IsGeneralType F ⊤)

include ht

/-- Apply the one-parameter assertion inside the subfield L. The inclusion
E ≤ L is needed to view x as an element of the new ambient field. -/
theorem step_of_top {Ω : Type} [Field Ω] [CharZero Ω] {F E L : Subfield Ω} {x : Ω}
    (hG : IsGeneralType F E) (hEL : E ≤ L) (hx : x ∈ E) (hxt : Transcendental F x)
    (hL : IsGeneralType (F ⊔ Subfield.closure {x}) L) : IsGeneralType F L := by
  let K := F.comap L.subtype
  let A := E.comap L.subtype
  let y : L := ⟨x, hEL hx⟩
  have hK : K.map L.subtype = F := by
    rw [Subfield.map_comap_subtype, inf_eq_right.mpr (hG.base_le.trans hEL)]
  have hA : A.map L.subtype = E := by
    rw [Subfield.map_comap_subtype, inf_eq_right.mpr hEL]
  have htop : (⊤ : Subfield L).map L.subtype = L := by
    rw [Subfield.map_top, Subfield.fieldRange_subtype]
  have hG' : IsGeneralType K A := by
    rw [← isGeneralType_map L.subtype, hK, hA]
    exact hG
  have hy : Transcendental K y := by
    intro ha
    have hi := fldIso_map L.subtype (F := K) (E := ⊤) le_top
    exact hxt (hi.isAlgebraic (K' := F) le_top (fun _ hz ↦ hz) (x := y) trivial ha)
  have hL' : IsGeneralType (K ⊔ Subfield.closure {y}) ⊤ := by
    rw [← isGeneralType_map L.subtype, map_sup_closure, hK, Set.image_singleton, htop]
    exact hL
  have h := (isGeneralType_map L.subtype K ⊤).mpr (ht hG' (show y ∈ A from hx) hy hL')
  rwa [hK, htop] at h

/-- Each generator either gives a finite algebraic extension of the base or
admits the one-parameter step. The empty set includes the zero-dimensional
base case E = F. -/
theorem additivity_of_step {Ω : Type} [Field Ω] [CharZero Ω] {F E L : Subfield Ω}
    (hG : IsGeneralType F E) (hL : IsGeneralType E L) : IsGeneralType F L := by
  classical
  obtain ⟨S, hS⟩ := hG.1
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp at hS
    exact hS ▸ hL
  | insert x S _ ih =>
    let M := F ⊔ Subfield.closure {x}
    have hEM : E = M ⊔ Subfield.closure (S : Set Ω) := by
      rw [hS, Finset.coe_insert, ← Set.singleton_union, Subfield.closure_union, ← sup_assoc]
    have hME : M ≤ E := hEM.symm ▸ le_sup_left
    have hGM := hG.mono (show F ≤ M from le_sup_left)
    rw [sup_eq_right.mpr hME] at hGM
    have hLM : IsGeneralType M L := ih hGM hEM
    by_cases ha : IsAlgebraic F x
    · exact Cover.isGeneralType_of_finite_base le_sup_left hLM.base_le
        (fun _ hz ↦ isAlgebraic_sup_closure (by rintro _ rfl; exact ha) hz) ⟨{x}, by simp⟩ hLM
    · exact step_of_top ht hG hL.base_le (hME (mem_sup_closure rfl)) ha hLM

end P0096.ArcCover
