module

public import Formalized.P0086.Tame.ElementarySubfield
public import Formalized.P0086.Tame.FiniteComplements
import Formalized.Common.ValuedExtension
import Formalized.Common.ValuedFieldQE

/-!
# P0086: algebraic closures of valued fields

We show two facts about algebraically closed fields that are needed for the amalgamation of valued
fields.

* An algebraically closed subfield of an algebraically closed valued field is an elementary subfield
  if its valuation is not trivial (`P0086.Tame.isElementarySubfield_of_isAlgClosed`).
* Let `C` be relatively algebraically closed in the perfect field `U`. Then every automorphism over
  `C` of the algebraic closure of `C` is induced by an automorphism over `U` of the algebraic
  closure of `U` (`P0086.Tame.exists_algEquiv_forall_mem_eq`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language IntermediateField TauCeti ValuationSubring

universe u

namespace P0086.Tame

/-- **Algebraically closed subfields are elementary.** -/
theorem isElementarySubfield_of_isAlgClosed {V : Type u} [Field V] [IsAlgClosed V]
    {O : ValuationSubring V} {A₁ : Subfield V} [IsAlgClosed A₁] (h : O.comap A₁.subtype ≠ ⊤) :
    IsElementarySubfield O A₁ := by
  intro n φ x
  have hO : O ≠ ⊤ := by
    rintro rfl
    exact h (ValuationSubring.ext _ _ fun _ => iff_of_true trivial trivial)
  obtain ⟨ψ, hψ, h1⟩ := ValuationSubring.exists_isQF_realize_iff.{u} φ
  rw [h1 A₁ _ h, h1 V O hO]
  let := O.valStructure
  let := (O.comap A₁.subtype).valStructure
  have h2 := hψ.realize_embedding (O.comapEmbedding A₁.subtype) (v := x) (xs := default)
  rw [Subsingleton.elim (O.comapEmbedding A₁.subtype ∘ (default : Fin 0 → A₁)) default] at h2
  exact h2.symm

/-- **Extension of automorphisms of the algebraic closure.** Let `C` be relatively algebraically
closed in the perfect field `U`, and let `Ω` be the algebraic closure of `U`. Every endomorphism
over `C` of the algebraic closure of `C` in `Ω` is induced by an automorphism of `Ω` over `U`. -/
theorem exists_algEquiv_forall_mem_eq {C U Ω : Type*} [Field C] [Field U] [Field Ω] [Algebra C U]
    [Algebra U Ω] [Algebra C Ω] [IsScalarTower C U Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic U Ω]
    [PerfectField C] [PerfectField U]
    (hrel : ∀ y : U, IsAlgebraic C y → ∃ c : C, algebraMap C U c = y)
    (σ : algebraicClosure C Ω →ₐ[C] algebraicClosure C Ω) :
    ∃ g : Ω ≃ₐ[U] Ω, ∀ y : algebraicClosure C Ω, g y = σ y := by
  have : IsAlgClosure U Ω := ⟨inferInstance, inferInstance⟩
  have : Normal U Ω := IsAlgClosure.normal U Ω
  have : IsGalois U Ω := {}
  obtain ⟨g, hg⟩ := exists_algEquiv_forall_mem (K := U)
    (fun x => {z : Ω | ∀ hx : x ∈ algebraicClosure C Ω, z = σ ⟨x, hx⟩}) fun T => by
      -- a finite Galois extension of `C` that contains the algebraic elements of the finite set
      obtain ⟨N, _, _, hTN⟩ := exists_isGalois_forall_mem (C := C)
        (T := {x | x ∈ T ∧ x ∈ algebraicClosure C Ω}) (T.finite_toSet.subset fun x hx => hx.1)
        fun x hx => mem_algebraicClosure_iff.1 hx.2
      have hN : N ≤ algebraicClosure C Ω := fun x hx => mem_algebraicClosure_iff.2
        ((isAlgebraic_algebraMap_iff (algebraMap N Ω).injective).2
          (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : N)))
      obtain ⟨τ, hτ⟩ := AlgHom.exists_algEquiv_apply_eq
        (((algebraicClosure C Ω).val.comp σ).comp (inclusion hN)) N.val
      obtain ⟨g, hg⟩ := exists_algEquiv_forall_eq hrel τ
      exact ⟨g, fun x hx hxA => (hg ⟨x, hTN ⟨hx, hxA⟩⟩).trans (hτ ⟨x, hTN ⟨hx, hxA⟩⟩).symm⟩
  exact ⟨g, fun y => hg y y.2⟩

end P0086.Tame
