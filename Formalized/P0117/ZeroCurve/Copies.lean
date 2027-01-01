module

public import Formalized.P0117.ZeroCurve.LinearDisjoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# P0117: two independent copies of a differential field

Let `Ω` be an algebraically closed differential field of characteristic zero, and let `A` be an
algebraically closed subfield that is closed under the derivation.

* `P0117.exists_two_copies`: there are an algebraically closed differential field `Ω'` and two
  embeddings `e₁` and `e₂` of `Ω` in `Ω'` that agree on `A`, such that `e₂ x` is in `e₁(Ω)` only if
  `x` is in `A`.

The field `Ω'` is the algebraic closure of the field of fractions of the tensor product of `Ω` with
itself over `A`, which is a domain because `A` is algebraically closed.
-/

@[expose] public section

open scoped TensorProduct

namespace P0117

universe u v

variable {k : Type v} {Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {δ : Derivation k Ω Ω}
  {A : IntermediateField k Ω}

/-- The derivation of `Ω ⊗ Ω` over a subfield `A` that is closed under the derivation `δ`. -/
theorem exists_derivation_tensor (hA : Stable δ A) :
    ∃ d : Derivation k (Ω ⊗[A] Ω) (Ω ⊗[A] Ω), ∀ x y, d (x ⊗ₜ y) = δ x ⊗ₜ y + x ⊗ₜ δ y := by
  let f : Ω →+ Ω →+ Ω ⊗[A] Ω := AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y =>
      δ x ⊗ₜ y + x ⊗ₜ δ y) fun y z => by
        rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, add_add_add_comm])
    fun x y => by
      ext z
      change δ (x + y) ⊗ₜ z + (x + y) ⊗ₜ δ z = (δ x ⊗ₜ z + x ⊗ₜ δ z) + (δ y ⊗ₜ z + y ⊗ₜ δ z)
      rw [TensorProduct.add_tmul, map_add, TensorProduct.add_tmul, add_add_add_comm]
  have hsmul (c : A) (x : Ω) : δ (c • x) = c • δ x + hA.deriv c • x := by
    rw [Algebra.smul_def, δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x]
    rfl
  let T : Ω ⊗[A] Ω →+ Ω ⊗[A] Ω := TensorProduct.liftAddHom f fun c x y => by
    change δ (c • x) ⊗ₜ y + (c • x) ⊗ₜ δ y = δ x ⊗ₜ (c • y) + x ⊗ₜ δ (c • y)
    rw [hsmul, hsmul, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, TensorProduct.smul_tmul, add_assoc, add_comm (x ⊗ₜ[A] _)]
  have hT (x y : Ω) : T (x ⊗ₜ y) = δ x ⊗ₜ y + x ⊗ₜ δ y := rfl
  let T' : Ω ⊗[A] Ω →ₗ[k] Ω ⊗[A] Ω :=
    { T with
      map_smul' := fun c z => by
        induction z using TensorProduct.inductionOn with
        | tmul x y =>
          change δ (c • x) ⊗ₜ y + (c • x) ⊗ₜ δ y = c • (δ x ⊗ₜ y + x ⊗ₜ δ y)
          rw [δ.map_smul, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
        | add z w hz hw =>
          change T (c • z) = c • T z at hz
          change T (c • w) = c • T w at hw
          change T (c • (z + w)) = c • T (z + w)
          rw [smul_add, map_add, hz, hw, map_add, smul_add] }
  refine ⟨Derivation.mk' T' fun z w => ?_, hT⟩
  change T (z * w) = z • T w + w • T z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    induction w using TensorProduct.inductionOn with
    | tmul x' y' =>
      simp only [smul_eq_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, hT, δ.leibniz,
        TensorProduct.add_tmul, TensorProduct.tmul_add, mul_comm x' x, mul_comm y' y]
      abel
    | add w w' hw hw' =>
      rw [mul_add, map_add, hw, hw', map_add, smul_add, add_smul]
      abel
  | add z z' hz hz' =>
    rw [add_mul, map_add, hz, hz', map_add, add_smul, smul_add]
    abel

/-- **Two independent copies.** Let `Ω` be an algebraically closed differential field of
characteristic zero, and let `A` be an algebraically closed subfield that is closed under the
derivation. Then there are an algebraically closed differential field `Ω'` and two embeddings of `Ω`
in `Ω'` that agree on `A`, such that the images of elements outside `A` under the second embedding
are not in the image of the first one. -/
theorem exists_two_copies [CharZero k] [IsAlgClosed A] (hA : Stable δ A) :
    ∃ (Ω' : Type u) (_ : Field Ω') (_ : Algebra k Ω') (_ : IsAlgClosed Ω')
      (δ' : Derivation k Ω' Ω') (e₁ e₂ : Ω →ₐ[k] Ω'), (∀ x, δ' (e₁ x) = e₁ (δ x)) ∧
        (∀ x, δ' (e₂ x) = e₂ (δ x)) ∧ (∀ x ∈ A, e₁ x = e₂ x) ∧
          ∀ x, e₂ x ∈ e₁.fieldRange → x ∈ A := by
  obtain ⟨d, hd⟩ := exists_derivation_tensor hA
  let T := Ω ⊗[A] Ω
  let Q := FractionRing T
  let Ω' := AlgebraicClosure Q
  have _ : CharZero Q := charZero_of_injective_algebraMap (algebraMap k Q).injective
  have _ : Algebra.FormallyEtale Q Ω' := Algebra.FormallyEtale.of_isSeparable Q Ω'
  have _ : Algebra.FormallyEtale T Q := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors T)
  have _ : Algebra.FormallyEtale T Ω' := Algebra.FormallyEtale.comp T Q Ω'
  let δ' : Derivation k Ω' Ω' := ((Algebra.linearMap T Ω').compDer d).extendOfFormallyEtale Ω'
  have hδ' (z : T) : δ' (algebraMap T Ω' z) = algebraMap T Ω' (d z) :=
    Derivation.extendOfFormallyEtale_algebraMap _ z
  have hinj : Function.Injective (algebraMap T Ω') := by
    rw [IsScalarTower.algebraMap_eq T Q Ω']
    exact (algebraMap Q Ω').injective.comp (IsFractionRing.injective T Q)
  let j : T →ₐ[k] Ω' := IsScalarTower.toAlgHom k T Ω'
  let e₁ : Ω →ₐ[k] Ω' := j.comp Algebra.TensorProduct.includeLeft
  let e₂ : Ω →ₐ[k] Ω' :=
    j.comp ((Algebra.TensorProduct.includeRight : Ω →ₐ[A] Ω ⊗[A] Ω).restrictScalars k)
  refine ⟨Ω', inferInstance, inferInstance, inferInstance, δ', e₁, e₂, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · change δ' (algebraMap T Ω' (x ⊗ₜ 1)) = algebraMap T Ω' (δ x ⊗ₜ 1)
    rw [hδ', hd, δ.map_one_eq_zero, TensorProduct.tmul_zero, add_zero]
  · change δ' (algebraMap T Ω' (1 ⊗ₜ x)) = algebraMap T Ω' (1 ⊗ₜ δ x)
    rw [hδ', hd, δ.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  · change algebraMap T Ω' (x ⊗ₜ 1) = algebraMap T Ω' (1 ⊗ₜ x)
    have h1 : (⟨x, hx⟩ : A) • (1 : Ω) = x := (Algebra.smul_def _ _).trans (mul_one _)
    congr 1
    calc x ⊗ₜ[A] (1 : Ω) = ((⟨x, hx⟩ : A) • (1 : Ω)) ⊗ₜ 1 := by rw [h1]
      _ = 1 ⊗ₜ ((⟨x, hx⟩ : A) • (1 : Ω)) := TensorProduct.smul_tmul _ _ _
      _ = 1 ⊗ₜ x := by rw [h1]
  · obtain ⟨y, hy⟩ := hx
    have h1 : y ⊗ₜ[A] (1 : Ω) = 1 ⊗ₜ x := hinj hy
    obtain ⟨φ, hφ⟩ := (Algebra.linearMap A Ω).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap A Ω).injective)
    have h2 : φ 1 = 1 := by
      have := LinearMap.congr_fun hφ 1
      rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at this
    have h3 := congrArg (fun z => TensorProduct.lid A Ω (φ.rTensor Ω z)) h1
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, h2, one_smul] at h3
    rw [← h3, Algebra.smul_def, mul_one]
    exact (φ y).2

end P0117
