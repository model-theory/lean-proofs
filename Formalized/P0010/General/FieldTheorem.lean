module

public import Formalized.P0010.General.FieldTransfer
public import Formalized.P0010.General.Minimal
import Formalized.Common.OMinimalRealClosed
import Formalized.P0010.Setup.Coordinates
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Peterzil's conjecture for o-minimal expansions of fields, with a strongly minimal field

Castle and Hasson's theorem (announced in *Strongly minimal relics of T-convex fields*, Model Theory
5 (2026), page 184; their proof has not yet appeared); another proof.

Let `R` be an o-minimal expansion of an ordered field, and let `M` be a strongly minimal structure
that is a reduct of a structure interpreted in `R`. Suppose that `M` is not locally modular. We
prove all parts of Theorem 1.2 of the paper for this case (`P0010.exists_stronglyMinimal_field`).

* The field `R` is real closed.
* An algebraically closed field is interpretable in `M`, and its universe is a strongly minimal set.
  In Lean this is the field `R[i]` with an interpretation `D` in `M`.
* The isomorphism between the interpreted field and `R[i]` is definable in `R`.
* There is a set `Γ` of pairs of elements of the field and of `M` that is interpretable in `M`, and
  the projections of `Γ` to the field and to `M` have finite fibres and images with finite
  complements.

In particular the additive group of the field is a strongly minimal group that is interpretable in
`M` (`Trichotomy.InterpRing.addGroup`, `Trichotomy.InterpRing.isStronglyMinimal_addGroup_iff`).

The field in the saturated extension is constructed on a strongly minimal group
(`Formalized.P0010.Identification`), and so there is a definable correspondence between its universe
and the strongly minimal structure (`Formalized.P0010.General.FieldData`). It is transferred to `M`
together with the field (`Formalized.P0010.General.FieldTransfer`), and it implies that the field in
`M` is strongly minimal (`Formalized.P0010.General.Minimal`).
-/

@[expose] public section

open Set FirstOrder FirstOrder.Language Trichotomy

universe u v u' v' w w'

namespace P0010

variable {L : Language.{u, v}} {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [L.Structure R] {L' : Language.{u', v'}} {M : Type w'} [L'.Structure M]

/-- **Theorem 1.2 for o-minimal expansions of ordered fields.** Let `R` be an o-minimal expansion of
an ordered field, and let `M` be a strongly minimal structure that is a reduct of a structure
interpreted in `R`. If `M` is not locally modular, then `R` is a real closed field, and there is an
interpretation `D` of the algebraically closed field `R[i]` in `M` such that the universe of the
interpreted field is a strongly minimal set, the isomorphism between the interpreted field and
`R[i]` is definable in `R`, and there is a relation `Γ` between the field and `M` that is
interpretable in `M` such that its projections to the field and to `M` have finite fibres and
images with finite complements. -/
theorem exists_stronglyMinimal_field [L.IsOMinimal R]
    (hlt : (univ : Set R).Definable L {z : Fin 2 → R | z 0 < z 1})
    (hadd : (univ : Set R).Definable L {z : Fin 3 → R | z 0 + z 1 = z 2})
    (hmul : (univ : Set R).Definable L {z : Fin 3 → R | z 0 * z 1 = z 2})
    (hM : L'.IsStronglyMinimal M) (I : InducedReduct L R L' M) (hlm : ¬ IsLocallyModular L' M) :
    IsRealClosed R ∧ ∃ D : InterpRing L' M (QuadraticAlgebra R (-1) 0), D.IsStronglyMinimal ∧
      (univ : Set R).Definable L {z : (Fin D.n × Fin I.n) ⊕ Fin 2 → R |
        (∀ i, (fun j => z (.inl (i, j))) ∈ I.carrier) ∧
        (fun i => I.proj fun j => z (.inl (i, j))) ∈ D.carrier ∧
        D.proj (fun i => I.proj fun j => z (.inl (i, j))) = ⟨z (.inr 0), z (.inr 1)⟩} ∧
      ∃ Γ : Set (QuadraticAlgebra R (-1) 0 × M),
        D.IsDefinableRel Γ ∧ IsFiniteCorrespondence Γ := by
  obtain ⟨s⟩ := exists_setup hlt hadd hmul hM I hlm
  obtain ⟨E⟩ := s.excellent
  obtain ⟨G⟩ := s.pair.exists_labelField E
  obtain ⟨D₁, l, Rel, hRel, hcorr⟩ := BigPair.exists_fieldData_isCorrespondence G
  obtain ⟨D, hD, Γ, hΓ, h₁, h₂, h₃, h₄⟩ := s.exists_interpRing_correspondence D₁ hRel hcorr
  have hR : IsRealClosed R := IsOMinimal.isRealClosed_of_definable hlt hadd hmul
  have hi : Fact (∀ r : R, r ^ 2 ≠ -1 + 0 * r) := ⟨fun r h => by nlinarith [sq_nonneg r]⟩
  exact ⟨hR, D, D.isStronglyMinimal_of_correspondence hM hΓ h₁ h₂ h₃, hD, Γ, hΓ,
    fun x => finite_of_encard_le_coe (h₁ x), fun m => finite_of_encard_le_coe (h₂ m),
    finite_of_encard_le_coe h₃, finite_of_encard_le_coe h₄⟩

end P0010
