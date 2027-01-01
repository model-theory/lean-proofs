module

public import Formalized.Common.Rounded.SameDiagram
public import Formalized.Common.Rounded.Theory

/-!
# Diagrams and types in rounded structures

Let `R` be a rounding (see `Formalized.Common.Rounded.Basic`). This file describes the types of
tuples in the models of the theory `R.theory` of rounded structures: two tuples have the same type
if and only if they have the same diagram (`Rounded.Rounding.Frame.Fits.sameDiagram`,
`Rounded.Rounding.Frame.SameDiagram.sameType`). Diagrams are defined in
`Formalized.Common.Rounded.SameDiagram`.
-/

@[expose] public noncomputable section

namespace Rounded.Rounding.Frame

open FirstOrder Language

variable {P : Type} [NormedAddCommGroup P] {G : ℕ → Type} [∀ k, AddCommGroup (G k)]
  {R : Rounding P G} {α M M' : Type*} {F : R.Frame M} {F' : R.Frame M'} {v : α → M} {v' : α → M'}
  [R.lang.Structure M] [R.lang.Structure M']

/-- **In models of the theory of rounded structures, tuples with the same diagram have the same
type.** The converse is `Rounded.Rounding.Frame.Fits.sameDiagram`. -/
theorem SameDiagram.sameType [ProperSpace P] [Nonempty M] [Nonempty M'] [M ⊨ R.theory]
    [M' ⊨ R.theory] (hF : F.Fits) (hF' : F'.Fits) (h : F.SameDiagram F' v v') :
    R.lang.SameType v v' := by
  intro φ
  obtain ⟨ψ, hψ, hφψ⟩ :=
    (R.hasQuantifierElimination_theory.isQFEquivalent φ).exists_representative
  obtain ⟨Θ, K, H, hview⟩ := R.exists_view hψ
  rw [hφψ.realize_iff, hφψ.realize_iff]
  exact hview F F' hF hF' v v' (h.sameView Θ K H)

end Rounded.Rounding.Frame
