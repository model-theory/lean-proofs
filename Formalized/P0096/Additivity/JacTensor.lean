module

public import Formalized.P0096.Additivity.ArcBase
import TauCeti.RingTheory.Kaehler.Transcendental

/-! The Jacobian of an algebraically independent tuple as a nonzero multilinear form. -/

@[expose] public section

namespace P0096.ArcCover

/-- The rows are obtained by evaluating a derivation on the tuple. The dual
derivations provide a tuple at which the resulting form has value one. -/
theorem exists_jacTensor {Ω : Type} [Field Ω] [CharZero Ω] {F : Subfield Ω} {d : ℕ}
    {t : Fin d → Ω} (ht : AlgebraicIndependent F t) :
    ∃ T : MultilinearMap (RingHom.id Ω) (fun _ : Fin d ↦ Derivation F Ω Ω) Ω,
      T ≠ 0 ∧ ∀ f, T f = jac (fun i ↦ ⇑(f i)) t := by
  classical
  let eval : Derivation F Ω Ω →ₗ[Ω] (Fin d → Ω) :=
    { toFun := fun D j ↦ D (t j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T := (Matrix.detRowAlternating.compLinearMap eval).toMultilinearMap
  have hT : ∀ f, T f = jac (fun i ↦ ⇑(f i)) t := fun _ ↦ rfl
  have hder : ∀ i, ∃ D : Derivation F Ω Ω, ∀ j, D (t j) = if i = j then 1 else 0 := by
    intro i
    let K := F ⊔ Subfield.closure (t '' {i}ᶜ)
    let : Algebra F K := (Subfield.inclusion (show F ≤ K from le_sup_left)).toAlgebra
    have : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hi : Transcendental K (t i) :=
      transcendental_of_algebraicIndependent ht (s := {i}ᶜ) (j := i) (by simp)
    obtain ⟨D, hD⟩ := hi.exists_derivation_apply_eq_one
    refine ⟨D.restrictScalars F, fun j ↦ ?_⟩
    rw [Derivation.restrictScalars_apply]
    by_cases hij : i = j
    · subst j
      simp [hD]
    · rw [ite_eq_right hij]
      have hj : t j ∈ K := mem_sup_closure ⟨j, fun h ↦ hij h.symm, rfl⟩
      exact D.map_algebraMap ⟨_, hj⟩
  choose D hD using hder
  have hid : (Matrix.of fun i j ↦ D i (t j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, hD, Matrix.one_apply]
  have hone : T D = 1 := by rw [hT, jac, hid, Matrix.det_one]
  refine ⟨T, fun h0 ↦ ?_, hT⟩
  rw [h0] at hone
  exact zero_ne_one hone

end P0096.ArcCover
