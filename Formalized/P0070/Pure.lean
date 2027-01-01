module

public import Formalized.Common.CMinimalValuedField
public import Formalized.P0070.Defs

/-!
# Algebraically closed valued fields are C-minimal fields

An algebraically closed field with a nontrivial valuation ring, without more structure, is a
C-minimal field in the sense of `P0070.IsCMinimalField`. So this definition is not empty. The main
part, the C-minimality, is a theorem of D. Macpherson and C. Steinhorn, see
`Formalized.Common.CMinimalValuedField`.
-/

public section

open FirstOrder FirstOrder.Language TauCeti

universe w

namespace P0070

variable {K : Type w} [Field K]

/-- Every algebraically closed field with a nontrivial valuation is a C-minimal field, in the
language of valued fields. -/
theorem isCMinimalField_valStructure [IsAlgClosed K] {V : ValuationSubring K} (hV : V ≠ ⊤) :
    letI := V.valStructure
    IsCMinimalField valLang V := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.isExpansionOn_valStructure
  refine ⟨hV, ?_, ?_, ValuationSubring.cFormula, V.rel₃_cFormula, V.isCMinimal_valStructure hV⟩
  · refine Set.Definable.map_expansion (L := Language.ring) (Set.empty_definable_iff.2
      ⟨((Term.var 0 + Term.var 1 : Language.ring.Term (Fin 3))).equal (Term.var 2), ?_⟩)
        (LHom.sumInl : Language.ring →ᴸ valLang)
    ext z
    simp
  · refine Set.Definable.map_expansion (L := Language.ring) (Set.empty_definable_iff.2
      ⟨((Term.var 0 * Term.var 1 : Language.ring.Term (Fin 3))).equal (Term.var 2), ?_⟩)
        (LHom.sumInl : Language.ring →ᴸ valLang)
    ext z
    simp

end P0070
