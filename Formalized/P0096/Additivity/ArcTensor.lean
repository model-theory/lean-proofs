module

public import Formalized.P0096.Additivity.ArcBase
public import Formalized.P0096.Additivity.ArcFrame
public import Formalized.P0096.Additivity.TensorPower
public import Formalized.P0096.Additivity.JacTensor

/-! # Nonzero covariant tensors with a simultaneous bound on generators -/

@[expose] public section
noncomputable section

namespace P0096.ArcCover

variable {Ω : Type} [Field Ω] {F : Subfield Ω} {d e : ℕ}

/-- The required bounds at each place need only be tested on derivations
which are integral at a finite list of local functions. -/
def Bounded (F : Subfield Ω) (S : Finset Ω)
    (T : MultilinearMap (RingHom.id Ω) (fun _ : Fin d => Derivation F Ω Ω) Ω) : Prop :=
  ∀ v : Places F, ∃ s : Finset Ω, (∀ x ∈ s, x ∈ v.val) ∧
    ∀ f : Fin d → Derivation F Ω Ω, (∀ i x, x ∈ s → f i x ∈ v.val) →
      T f ∈ v.val ∧ ∀ z ∈ S, z * T f ∈ v.val

theorem isDer_of_derivation {E : Subfield Ω} (f : Derivation F Ω Ω) : IsDer F E f := by
  refine ⟨fun x _ y _ => map_add _ _ _, fun x _ y _ => ?_, fun x hx => ?_⟩
  · simp [Derivation.leibniz]
  · exact f.map_algebraMap (⟨x,hx⟩ : F)

end P0096.ArcCover
