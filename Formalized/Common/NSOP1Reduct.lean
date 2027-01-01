module

public import Formalized.Common.Forking
import Formalized.Common.NSOP1.Arrays
import Formalized.Common.NTP2Interpretation
import TauCeti.ModelTheory.Satisfiability

/-!
# NSOP₁ passes to reducts

Let `f : L →ᴸ L'` be a map of languages, and let `M` be a model of an NSOP₁ theory in the language
`L'`. Then the theory of the reduct of `M` to the language `L` is NSOP₁
(`FirstOrder.Language.Theory.IsNSOP1.completeTheory_of_isExpansionOn`). The proof is compactness: a
tree for SOP₁ in a structure that is elementarily equivalent to the reduct gives a tree in a model
of the larger theory.
-/

@[expose] public section

universe u v u' v' w

open Set

namespace FirstOrder.Language

/-- **NSOP₁ passes to reducts.** If the structure `M` for the language `L'` is a model of an NSOP₁
theory, then the complete theory of its reduct to the language `L` is NSOP₁. -/
theorem Theory.IsNSOP1.completeTheory_of_isExpansionOn {L : Language.{u, v}}
    {L' : Language.{u', v'}} (f : L →ᴸ L') {T : L'.Theory} (hT : T.IsNSOP1) (M : Type w)
    [L.Structure M] [L'.Structure M] [f.IsExpansionOn M] [Nonempty M] [M ⊨ T] :
    (L.completeTheory M).IsNSOP1 := by
  classical
  rintro m n φ ⟨A, _, _, _, b, hpath, hsplit⟩
  -- a family with the same type in the reduct of a model of `T`
  obtain ⟨N, z, hz⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T)
    (f.onFormula '' {χ : L.Formula (List Bool × Fin n) | χ.Realize fun p => b p.1 p.2})
    fun s hs => by
      have hs' : ∀ ψ ∈ s, ∃ χ : L.Formula (List Bool × Fin n),
          (χ.Realize fun p => b p.1 p.2) ∧ f.onFormula χ = ψ := fun ψ hψ => hs hψ
      choose! χ hχ hχs using hs'
      obtain ⟨-, y, hy⟩ := Theory.exists_realize_of_forall_mem (S := L.completeTheory M)
        (N := fun _ : Unit => M) (fun σ hσ => hσ ()) (A := A)
        (χ := Formula.iInf fun ψ : s => χ ψ.1)
        (Formula.realize_iInf.2 fun ψ => hχ _ ψ.2)
      refine ⟨.of T M, y, fun ψ hψ => ?_⟩
      rw [← hχs ψ hψ]
      exact (f.realize_onFormula (M := M) _).2 (Formula.realize_iInf.1 hy ⟨ψ, hψ⟩)
  let _ := f.reduct N
  have key {ι : Type} [Finite ι] (g : ι → List Bool) :
      (∃ a : Fin m → A, ∀ i, φ.Realize (Sum.elim a (b (g i)))) ↔
        ∃ a : Fin m → N, ∀ i, φ.Realize (Sum.elim a fun y => z (g i, y)) := by
    have h : L.SameType (fun p : List Bool × Fin n => b p.1 p.2) z :=
      .of_forall_imp fun χ hχ => (f.realize_onFormula _).1 (hz _ ⟨χ, hχ, rfl⟩)
    have := h ((φ.commonSolution ι).relabel fun q : ι × Fin n => (g q.1, q.2))
    rw [Formula.realize_relabel, Formula.realize_commonSolution, Formula.realize_relabel,
      Formula.realize_commonSolution] at this
    exact this
  refine hT m n (f.onFormula φ) (Formula.HasSOPOneIn.hasSOPOne (𝕄 := N)
    ⟨fun s y => z (s, y), fun s => ?_, fun s t hst => ?_⟩)
  · obtain ⟨a, ha⟩ := hpath s
    obtain ⟨a', ha'⟩ := (key fun t : {t // t ∈ s.inits} => t.1).1
      ⟨a, fun t => ha _ ((List.mem_inits _ _).1 t.2)⟩
    exact ⟨a', fun t ht => (f.realize_onFormula _).2 (ha' ⟨t, (List.mem_inits _ _).2 ht⟩)⟩
  · rintro ⟨a, ha, ha'⟩
    obtain ⟨a', ha'⟩ := (key fun i : Bool => cond i t (s ++ [true])).2
      ⟨a, by rintro (_ | _); exacts [(f.realize_onFormula _).1 ha', (f.realize_onFormula _).1 ha]⟩
    exact hsplit s t hst ⟨a', ha' true, ha' false⟩

end FirstOrder.Language
