module

public import Formalized.Common.DefinableOver

/-!
# The language of all definable relations

Let `N` be an `L`-structure. We consider the language `definableRel L N` that has no function
symbols and one relation symbol for every relation on `N` that is definable in `L` with arbitrary
parameters. In this language a relation is definable without parameters if and only if it is
definable in `L` with parameters (`isDefinableSetOver_definableRel_iff`).

This is a convenient way to name all elements of `N` and to simplify the language: an elementary
extension of `N` as a structure for `definableRel L N` contains a copy of every definable relation
of `N`.
-/

@[expose] public section

open Set

universe u v u' v' w

namespace FirstOrder.Language

open Structure

/-- Let `N` be a structure for two languages, and suppose that the functions and relations that are
named by the symbols of `L'` are definable in `L` over `A`. Then every relation that is defined by a
formula of `L'` is definable in `L` over `A`. -/
theorem definableOver_realize {L : Language.{u, v}} {L' : Language.{u', v'}} {N : Type w}
    [L.Structure N] [L'.Structure N] {A : Set N}
    (hfun : ∀ {n : ℕ} (f : L'.Functions n), L.DefinableOver A fun v : Fin n → N => funMap f v)
    (hrel : ∀ {n : ℕ} (r : L'.Relations n), L.DefinableOver A fun v : Fin n → N => RelMap r v)
    {α : Type} {n : ℕ} (φ : L'.BoundedFormula α n) :
    L.DefinableOver A fun p : (α → N) × (Fin n → N) => φ.Realize p.1 p.2 := by
  have hterm {β : Type} (t : L'.Term β) : L.DefinableOver A fun v : β → N => t.realize v := by
    induction t with
    | var b => exact .apply b
    | func f ts ih => exact (hfun f).comp (.pi ih)
  induction φ with
  | falsum => exact .const_prop False
  | equal t₁ t₂ =>
    exact DefinableOver.eq ((hterm t₁).comp (by fun_prop)) ((hterm t₂).comp (by fun_prop))
  | rel r ts => exact (hrel r).comp (.pi fun i => (hterm (ts i)).comp (by fun_prop))
  | imp φ₁ φ₂ ih₁ ih₂ => exact ih₁.imp ih₂
  | @all n φ ih =>
    refine .forall_elem (ih.comp (g := fun p : ((α → N) × (Fin n → N)) × N =>
      (p.1.1, (Fin.snoc p.1.2 p.2 : Fin (n + 1) → N))) (.prodMk (by fun_prop) (.pi fun i => ?_)))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [Fin.snoc_last] using DefinableOver.snd
    · simp only [Fin.snoc_castSucc]
      fun_prop

variable (L : Language.{u, v}) (N : Type w) [L.Structure N]

/-- The language that has one relation symbol for every relation on `N` that is definable in `L`
with parameters. -/
def definableRel : Language.{0, w} :=
  ⟨fun _ => Empty, fun n => {S : Set (Fin n → N) // L.IsDefinableSetOver (univ : Set N) S}⟩

/-- The language `definableRel L N` has no function symbols. -/
instance : (definableRel L N).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The symbols of the language `definableRel L N` are interpreted by the relations that they
stand for. -/
instance : (definableRel L N).Structure N where
  funMap f := f.elim
  RelMap r v := v ∈ r.1

variable {L N}

/-- **The relations that are definable in the language of all definable relations.** A relation is
definable in `definableRel L N` without parameters if and only if it is definable in `L` with
parameters. -/
theorem isDefinableSetOver_definableRel_iff {α : Type} [Finite α] {S : Set (α → N)} :
    (definableRel L N).IsDefinableSetOver (∅ : Set N) S ↔
      L.IsDefinableSetOver (univ : Set N) S := by
  constructor
  · intro h
    obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 h)
    have h := definableOver_realize (L := L) (L' := definableRel L N) (A := (univ : Set N))
      (fun f => f.elim) (fun r => r.2) φ
    exact h.comp (g := fun v : α → N => (v, default)) (by fun_prop)
  · intro h
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let r : (definableRel L N).Relations n := ⟨{v | v ∘ e ∈ S},
      DefinableOver.comp h (g := fun (v : Fin n → N) a => v (e a)) (by fun_prop)⟩
    refine isDefinableSetOver_iff_definable.2 (empty_definable_iff.2
      ⟨r.formula fun i => .var (e.symm i), ?_⟩)
    ext v
    change v ∈ S ↔ (r.formula fun i => .var (e.symm i)).Realize v
    rw [Formula.realize_rel]
    change v ∈ S ↔ (fun i => v (e.symm i)) ∘ e ∈ S
    refine iff_of_eq (congrArg (· ∈ S) (funext fun a => ?_))
    simp

end FirstOrder.Language
