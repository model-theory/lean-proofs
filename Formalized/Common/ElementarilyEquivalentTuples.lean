module

public import Mathlib.ModelTheory.Semantics

/-!
# Tuples in elementarily equivalent structures

* `FirstOrder.Language.ElementarilyEquivalent.exists_forall_realize_iff`: elementarily equivalent
  structures realize the same types in finitely many formulas.
-/

@[expose] public section

namespace FirstOrder.Language

variable {L : Language}

/-- Elementarily equivalent structures realize the same types in finitely many formulas: for every
tuple `c` in `N` there is a tuple `d` in `M` that satisfies the same formulas among the formulas
`ψ k`. -/
theorem ElementarilyEquivalent.exists_forall_realize_iff {M N : Type*} [L.Structure M]
    [L.Structure N] (h : M ≅[L] N) {ι κ : Type*} [Finite ι] [Finite κ] (ψ : κ → L.Formula ι)
    (c : ι → N) : ∃ d : ι → M, ∀ k, (ψ k).Realize d ↔ (ψ k).Realize c := by
  classical
  let χ (k : κ) : L.Formula ι := if (ψ k).Realize c then ψ k else (ψ k).not
  let θ : L.Sentence := Formula.iExs ι ((Formula.iInf χ).relabel Sum.inr)
  have hN : N ⊨ θ := by
    refine Formula.realize_iExs.2 ⟨c, ?_⟩
    simp only [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iInf, χ]
    intro k
    split_ifs with hk
    exacts [hk, Formula.realize_not.2 hk]
  obtain ⟨d, hd⟩ := Formula.realize_iExs.1 ((elementarilyEquivalent_iff.1 h θ).2 hN)
  simp only [Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iInf, χ] at hd
  refine ⟨d, fun k => ?_⟩
  specialize hd k
  split_ifs at hd with hk
  exacts [iff_of_true hd hk, iff_of_false (Formula.realize_not.1 hd) hk]

end FirstOrder.Language
