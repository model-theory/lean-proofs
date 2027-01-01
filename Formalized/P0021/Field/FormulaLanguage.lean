module

public import Formalized.P0021.Field.InterpretedExtension
import Formalized.Common.DefinableRelations

/-!
# The language whose relation symbols are formulas

Let `L` be a language. We consider the language `formulaLang L` without function symbols whose
relation symbols of arity `k` are the formulas of `L` in `k` variables. Every structure for `L` is a
structure for this language. The same sets are definable over the same parameters
(`P0021.isDefinableSetOver_formulaLang_iff`), and an elementary embedding for `L` is elementary for
`formulaLang L` (`P0021.nonempty_formulaLang_embedding`). So we may assume that a language has no
function symbols.
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Structure

universe u v w w'

namespace P0021

/-- The language whose relation symbols are the formulas of `L`. -/
def formulaLang (L : Language.{u, v}) : Language.{0, max u v} :=
  ⟨fun _ => Empty, fun k => L.Formula (Fin k)⟩

variable {L : Language.{u, v}}

instance : (formulaLang L).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

instance instFormulaLangStructure {N : Type w} [L.Structure N] : (formulaLang L).Structure N where
  funMap f := f.elim
  RelMap {k} (φ : L.Formula (Fin k)) x := φ.Realize x

variable {N : Type w} [L.Structure N]

/-- If the sets that are definable without parameters for one language are also definable for
another one, then the same is true for definability over a set of parameters. -/
theorem isDefinableSetOver_of_forall_empty {L₁ : Language} {L₂ : Language} [L₁.Structure N]
    [L₂.Structure N] (h : ∀ {α : Type} [Finite α] {S : Set (α → N)},
      L₁.IsDefinableSetOver (∅ : Set N) S → L₂.IsDefinableSetOver (∅ : Set N) S) {B : Set N}
    {α : Type} [Finite α] {S : Set (α → N)} (hS : L₁.IsDefinableSetOver B S) :
    L₂.IsDefinableSetOver B S := by
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  have hT : L₁.IsDefinableSetOver (∅ : Set N)
      {w : Fin s ⊕ α → N | (fun i => w (.inr i)) ∈ F fun i => w (.inl i)} :=
    DefinableOver.mem (E := fun w : Fin s ⊕ α → N => F fun i => w (.inl i))
      (f := fun w i => w (.inr i)) (hF.comp (by fun_prop)) (by fun_prop)
  exact DefinableOver.comp ((h hT).mono (empty_subset _)) (g := fun x : α → N => Sum.elim c x)
    (.sumElim (.const_tuple fun i => (L₂.dcl N).le_closure _ (hc i)) .id)

/-- The same sets are definable over the same parameters. -/
theorem isDefinableSetOver_formulaLang_iff {B : Set N} {α : Type} [Finite α] {S : Set (α → N)} :
    (formulaLang L).IsDefinableSetOver B S ↔ L.IsDefinableSetOver B S := by
  refine ⟨isDefinableSetOver_of_forall_empty fun {α} _ S hS => ?_,
    isDefinableSetOver_of_forall_empty fun {α} _ S hS => ?_⟩
  · obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 hS)
    have h := definableOver_realize (L := L) (L' := formulaLang L) (A := (∅ : Set N))
      (fun f => f.elim) (fun {k} (r : L.Formula (Fin k)) => definableOver_iff_definable.2
        (empty_definable_iff.2 ⟨r, rfl⟩)) φ
    exact h.comp (g := fun v : α → N => (v, default)) (.prodMk .id (.pi fun i => i.elim0))
  · obtain ⟨φ, rfl⟩ := empty_definable_iff.1 (isDefinableSetOver_iff_definable.1 hS)
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    let r : (formulaLang L).Relations n := φ.relabel e
    refine isDefinableSetOver_iff_definable.2 (empty_definable_iff.2
      ⟨r.formula fun i => .var (e.symm i), ?_⟩)
    ext v
    change φ.Realize v ↔ (r.formula fun i => .var (e.symm i)).Realize v
    rw [Formula.realize_rel]
    change φ.Realize v ↔ (φ.relabel e).Realize fun i => v (e.symm i)
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext fun a => ?_))
    simp

/-- An elementary embedding for `L` is an elementary embedding for `formulaLang L`. -/
theorem nonempty_formulaLang_embedding {N₁ : Type w'} [L.Structure N₁] (j : N ↪ₑ[L] N₁) :
    Nonempty (N ↪ₑ[formulaLang L] N₁) := by
  have h : SameDefinition j (formulaLang L) (univ : Set (Fin 1 → N)) (fun z => z 0)
      (univ : Set (Fin 1 → N₁)) fun z => z 0 :=
    { surjOn := fun m _ => ⟨fun _ => m, mem_univ _, rfl⟩
      surjOn₁ := fun m _ => ⟨fun _ => m, mem_univ _, rfl⟩
      definable := .const_prop True
      mem_iff := fun z => Iff.rfl
      eq := ⟨{y | y 0 0 = y 1 0}, .eq (by fun_prop) (by fun_prop),
        fun z _ => j.injective.eq_iff, fun y _ => Iff.rfl⟩
      rel := fun {k} (φ : L.Formula (Fin k)) => ⟨{y | φ.Realize fun i => y i 0}, by
        have h₁ : L.IsDefinableSetOver (range j) {v : Fin k → N₁ | φ.Realize v} :=
          (isDefinableSetOver_iff_definable.2 (empty_definable_iff.2 ⟨φ, rfl⟩)).mono
            (empty_subset _)
        exact DefinableOver.comp h₁ (g := fun (y : Fin k → Fin 1 → N₁) i => y i 0) (by fun_prop),
        fun z _ => j.map_formula φ fun i => z i 0, fun y _ => Iff.rfl⟩ }
  obtain ⟨jM, -⟩ := h.exists_elementaryEmbedding
  exact ⟨jM⟩

end P0021
