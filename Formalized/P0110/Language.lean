module

public import Formalized.P0110.Defs
public import Mathlib.ModelTheory.Semantics

/-!
# P0110: point-line structures as first-order structures

The language `Lang` has a unary relation symbol for each of the three kinds of elements and binary
relation symbols for the relations `I` and `R`. A point-line structure `S` on the type `Ω` is a
structure in this language, with the universe `S.Carrier`, which is `Ω`. Its automorphisms are the
elements of the group `S.autFix ∅`.
-/

@[expose] public section

namespace P0110

open FirstOrder

/-- The relation symbols: a unary symbol for each kind, and binary symbols for the relations `I` and
`R`. -/
inductive RelSymb : ℕ → Type
  /-- The symbol for the set of the elements of the kind `κ`. -/
  | kind (κ : Kind) : RelSymb 1
  /-- The symbol for the relation `I`. -/
  | I : RelSymb 2
  /-- The symbol for the relation `R`. -/
  | R : RelSymb 2

/-- The language of point-line structures. -/
def Lang : Language.{0, 0} := ⟨fun _ => Empty, RelSymb⟩

instance : Lang.IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The language has five symbols. -/
instance : Finite (Σ n, Lang.Relations n) := by
  refine Finite.of_surjective (fun x : Kind ⊕ Bool => (match x with
    | .inl κ => ⟨1, RelSymb.kind κ⟩
    | .inr true => ⟨2, RelSymb.I⟩
    | .inr false => ⟨2, RelSymb.R⟩ : Σ n, Lang.Relations n)) ?_
  rintro ⟨_, κ | _ | _⟩
  exacts [⟨.inl κ, rfl⟩, ⟨.inr true, rfl⟩, ⟨.inr false, rfl⟩]

namespace PLS

variable {Ω : Type*} (S : PLS Ω)

/-- The universe of the point-line structure `S` as a structure in the language `Lang`. -/
def Carrier (_ : PLS Ω) : Type _ := Ω

instance : Lang.Structure S.Carrier where
  funMap f := f.elim
  RelMap r x := match r, x with
    | .kind κ, x => S.kind (x 0) = κ
    | .I, x => S.I (x 0) (x 1)
    | .R, x => S.R (x 0) (x 1)

theorem relMap_kind (κ : Kind) (x : Fin 1 → S.Carrier) :
    Language.Structure.RelMap (L := Lang) (RelSymb.kind κ) x ↔ S.kind (x 0) = κ := Iff.rfl

theorem relMap_I (x : Fin 2 → S.Carrier) :
    Language.Structure.RelMap (L := Lang) RelSymb.I x ↔ S.I (x 0) (x 1) := Iff.rfl

theorem relMap_R (x : Fin 2 → S.Carrier) :
    Language.Structure.RelMap (L := Lang) RelSymb.R x ↔ S.R (x 0) (x 1) := Iff.rfl

variable {S}

/-- An element of the group `S.autFix D` as an automorphism of the first-order structure. -/
def equivOfMem {D : Set Ω} {σ : Equiv.Perm Ω} (hσ : σ ∈ S.autFix D) :
    S.Carrier ≃[Lang] S.Carrier where
  toEquiv := σ
  map_fun' f := f.elim
  map_rel' r x := by
    cases r with
    | kind κ => exact iff_of_eq (congrArg (· = κ) (hσ.1 _))
    | I => exact hσ.2.1 _ _
    | R => exact hσ.2.2.1 _ _

@[simp]
theorem equivOfMem_apply {D : Set Ω} {σ : Equiv.Perm Ω} (hσ : σ ∈ S.autFix D) (x : Ω) :
    equivOfMem hσ x = σ x := rfl

/-- Every automorphism of the first-order structure belongs to the group `S.autFix ∅`. -/
theorem toEquiv_mem_autFix (g : S.Carrier ≃[Lang] S.Carrier) :
    (g.toEquiv : Equiv.Perm Ω) ∈ S.autFix ∅ := by
  refine ⟨fun x => ?_, fun x y => ?_, fun x y => ?_, fun x hx => hx.elim⟩
  · exact (g.map_rel (RelSymb.kind (S.kind x)) ![x]).2 rfl
  · exact g.map_rel RelSymb.I ![x, y]
  · exact g.map_rel RelSymb.R ![x, y]

end PLS

end P0110
