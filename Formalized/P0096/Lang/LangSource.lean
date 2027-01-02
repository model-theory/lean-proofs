module

public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.DenseOpen.UniformPositivity
public import Formalized.Vendor.OAI.NumberTheory.Vojta.Geometry.Exceptional.UniformSlope

/-!
# The two results needed from the published proof

The empty-boundary instance uses resolution and the geometric exceptional set
directly. The proofs use the geometry library of `openai/math` for
*Vojta’s conjecture and strong Bombieri–Lang*, Theorem 14.1. See
`Formalized/Vendor/OAI/NOTICE` for the Lean sources and the port.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta.Geometry

namespace P0096.RatioCriterion

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}

/-- Existence of a projective resolution of a proper integral variety. -/
theorem empty_resolution (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Resolves π ∅ f :=
  exists_resolves π isClosed_empty Set.empty_ne_univ

/-- The complement of the empty-boundary exceptional set is open and nonempty. -/
theorem open_of_logGeneral [IsAlgClosed k]
    (π : X ⟶ Sp k) [IsProjective π] [IsIntegral X] (h : LogGeneral π ∅) :
    IsOpen (badUnion π ∅)ᶜ ∧ ((badUnion π ∅)ᶜ : Set X).Nonempty :=
  ⟨(Exceptional.badUnion_closed canonicalSpec (DenseOpen.denseOpen k)
    isClosed_empty).isOpen_compl,
   Set.nonempty_compl.mpr (Exceptional.badUnion_ne_univ canonicalSpec
     (DenseOpen.denseOpen k) isClosed_empty Set.empty_ne_univ h)⟩

end P0096.RatioCriterion
