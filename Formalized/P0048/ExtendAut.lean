module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import TauCeti.FieldTheory.AlgebraicClosure

/-!
# P0048: extension of automorphisms

Let `E` be a perfect field that is algebraically closed in the extension field `F`, and let `Ω` be
an algebraic extension of `E` inside the algebraic closure `C` of `F`. Then `F ⊗[E] Ω` is a field,
so every automorphism of `Ω` over `E` extends to an automorphism of `C` over `F`
(`P0048.exists_algEquiv_extension`).
-/

@[expose] public section

open TensorProduct

universe u

namespace P0048

/-- **Extension of automorphisms.** -/
theorem exists_algEquiv_extension {E F Ω C : Type u} [Field E] [Field F] [Field Ω] [Field C]
    [Algebra E F] [Algebra E Ω] [Algebra E C] [Algebra F C] [Algebra Ω C] [IsScalarTower E F C]
    [IsScalarTower E Ω C] [PerfectField E] (hEF : IsIntegrallyClosedIn E F)
    [Algebra.IsAlgebraic E Ω] [IsAlgClosed C] [Algebra.IsAlgebraic F C] (τ : Ω ≃ₐ[E] Ω) :
    ∃ τ' : C ≃ₐ[F] C, ∀ x : Ω, τ' (algebraMap Ω C x) = algebraMap Ω C (τ x) := by
  have hdom : IsDomain (F ⊗[E] Ω) := TauCeti.isDomain_tensorProduct_of_isIntegrallyClosedIn hEF Ω
  have hfield : IsField (F ⊗[E] Ω) :=
    isField_of_isIntegral_of_isField' (R := F) (S := F ⊗[E] Ω) (Field.toIsField F)
  let := hfield.toField
  let φ (g : Ω →ₐ[E] C) : F ⊗[E] Ω →ₐ[F] C :=
    Algebra.TensorProduct.lift (Algebra.ofId F C) g fun _ _ => Commute.all _ _
  have hφ : ∀ g x, φ g (1 ⊗ₜ x) = g x := fun g x => by simp [φ]
  let i : Ω →ₐ[E] C := IsScalarTower.toAlgHom E Ω C
  let : Algebra (F ⊗[E] Ω) C := (φ i).toRingHom.toAlgebra
  have : IsScalarTower F (F ⊗[E] Ω) C := .of_algebraMap_eq fun a => ((φ i).commutes a).symm
  have : Algebra.IsAlgebraic (F ⊗[E] Ω) C := Algebra.IsAlgebraic.tower_top (K := F) _
  obtain ⟨Φ, hΦ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := F)
    (L := F ⊗[E] Ω) (M := C) (E := C) (φ (i.comp τ.toAlgHom))
  refine ⟨AlgEquiv.ofBijective Φ (Algebra.IsAlgebraic.algHom_bijective Φ), fun x => ?_⟩
  have h₁ := congrFun (congrArg DFunLike.coe hΦ) (1 ⊗ₜ x)
  rw [hφ] at h₁
  refine Eq.trans ?_ h₁
  change Φ (i x) = Φ (φ i (1 ⊗ₜ x))
  rw [hφ]

end P0048
