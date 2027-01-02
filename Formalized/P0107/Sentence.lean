module

public import Formalized.P0107.Action
public import Formalized.P0107.Syntax

/-! An infinitary relational sentence for the finite flips acting on labelled boards. -/

@[expose] public section

set_option maxHeartbeats 2000000

open Transfer Transfer.Normal Transfer.Relational
open scoped symmDiff
namespace P0107
open Syntax

variable {n : ℕ}

private theorem tuple (v : Fin n → ℕ) (x y : Fin n) : v ∘ ![x,y] = ![v x,v y] :=
  funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)

private theorem move_qf (g : Flip) (x y : Fin n) :
    QF (n := n) (fun M v => move M g (v x) (v y)) := by
  simpa only [move,tuple] using qf_rel (.edge g : Rel 2) ![x,y]

private theorem bit_qf (x y : Fin n) : QF (n := n) (fun M v => bit M (v x) (v y)) := by
  simpa only [bit,tuple] using qf_rel (.mark : Rel 2) ![x,y]

private theorem totality : Schema (n := 0)
    (fun M _ => ∀ (g : Flip) (x : ℕ), ∃ y, move M g x y) := by
  apply schema_index
  intro g
  exact (move_qf (n := 2) g 1 0).witness.all

private theorem reachability : Schema (n := 0)
    (fun M _ => ∀ x y, ∃ g, move M g x y) := by
  have h : QF (n := 2) (fun M v => ∃ g, move M g (v 1) (v 0)) := by
    apply qf_or
    intro g
    exact move_qf g 1 0
  exact h.toSchema.all.all

private theorem zero : Schema (n := 0) (fun M _ =>
    ∀ g x y, move M g x y → (g = ∅ ↔ x = y)) := by
  apply schema_index
  intro g
  have h : QF (R := Rel) (n := 2) (fun _ v => g = ∅ ↔ v 1 = v 0) := by
    by_cases he : g = ∅
    · simpa only [he,iff_true,true_iff] using (qf_eq (R := Rel) (n := 2) 1 0)
    · simpa only [he,false_iff] using (qf_eq (R := Rel) (n := 2) 1 0).neg
  exact ((move_qf g 1 0).imp h).toSchema.all.all

private theorem triangle : Schema (n := 0) (fun M _ =>
    ∀ g h x y z, move M g x y → move M h x z → move M (g ∆ h) y z) := by
  apply schema_index
  intro g
  apply schema_index
  intro h
  exact ((move_qf (n := 3) g 2 1).imp
    ((move_qf h 2 0).imp (move_qf (g ∆ h) 1 0))).toSchema.all.all.all

private theorem shift : Schema (n := 0) (fun M _ =>
    ∀ g h x y z w, move M g x y → move M h x z → move M g z w →
      (bit M z w ↔ if idx.symm g ∈ h then ¬ bit M x y else bit M x y)) := by
  apply schema_index
  intro g
  apply schema_index
  intro h
  have a : QF (n := 4) (fun M v =>
      if idx.symm g ∈ h then ¬ bit M (v 3) (v 2) else bit M (v 3) (v 2)) := by
    by_cases e : idx.symm g ∈ h
    · simpa only [e,ite_true] using (bit_qf (n := 4) 3 2).neg
    · simpa only [e,ite_false] using bit_qf (n := 4) 3 2
  exact ((move_qf g 3 2).imp ((move_qf h 3 1).imp ((move_qf g 1 0).imp
    ((bit_qf 1 0).iff a)))).toSchema.all.all.all.all

theorem sentence : ∃ σ : Formula Rel 0, Good σ ∧
    ∀ c : Code Rel, c ∈ models σ ↔ Valid (read c) := by
  obtain ⟨σ,hσ,he⟩ := totality.and (reachability.and (zero.and (triangle.and shift)))
  refine ⟨σ,hσ,fun c => (he (read c) Fin.elim0).trans ?_⟩
  exact ⟨fun ⟨t,r,z,d,s⟩ => ⟨t,r,z,d,s⟩,fun h => ⟨h.total,h.reach,h.zero,h.triangle,h.shift⟩⟩

end P0107
