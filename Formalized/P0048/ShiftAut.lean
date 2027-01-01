module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
import Formalized.P0048.ExtendAut
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# P0048: an automorphism that fixes a transcendental element

Let `N` be an extension field of the perfect field `K`, let `σ` be an automorphism of `N` over `K`,
and let `a` be transcendental over `N`. Let `Ω` be an algebraic closure of `N(a)`, and suppose that
`K` is algebraically closed in `N(a)`. Then `σ` extends to an automorphism of `Ω` that fixes `a` and
all elements of `Ω` that are algebraic over `K` (`P0048.exists_ringAut_extension`).
-/

@[expose] public section

open Polynomial IntermediateField

universe u

namespace P0048

/-- **Extension of an automorphism.** -/
theorem exists_ringAut_extension {K N Ω : Type u} [Field K] [PerfectField K] [Field N] [Field Ω]
    [IsAlgClosed Ω] [Algebra K N] [Algebra K Ω] [Algebra N Ω] [IsScalarTower K N Ω] (σ : N ≃ₐ[K] N)
    {a : Ω} (ha : Transcendental N a) [Algebra.IsAlgebraic N⟮a⟯ Ω]
    (hK : ∀ x ∈ N⟮a⟯, IsAlgebraic K x → x ∈ Set.range (algebraMap K Ω)) :
    ∃ s : RingAut Ω, (∀ y, s (algebraMap N Ω y) = algebraMap N Ω (σ y)) ∧ s a = a ∧
      ∀ x, IsAlgebraic K x → s x = x := by
  -- The field `Ω` is an algebraic closure of the polynomial ring `N[X]`, if `X` acts as `a`.
  let : Algebra N[X] Ω := (aeval a : N[X] →ₐ[N] Ω).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap N[X] Ω) := transcendental_iff_injective.1 ha
  have : FaithfulSMul N[X] Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have halg : Algebra.IsAlgebraic N[X] Ω := by
    refine ⟨fun x => ?_⟩
    have h₁ : IsAlgebraic (Algebra.adjoin N {a}) x :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := N⟮a⟯) x)
    have hmem : ∀ f : N[X], aeval a f ∈ Algebra.adjoin N {a} := fun f =>
      Algebra.adjoin_singleton_eq_range_aeval N a ▸ ⟨f, rfl⟩
    refine IsAlgebraic.of_ringHom_of_comp_eq (f := (aeval a : N[X] →ₐ[N] Ω).codRestrict _ hmem)
      (g := RingHom.id Ω) h₁ ?_ Function.injective_id (RingHom.ext fun f => rfl)
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, Subtype.ext hf⟩
  have : IsAlgClosure N[X] Ω := ⟨inferInstance, halg⟩
  let σ₁ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (mapEquiv (σ : N ≃+* N))
  have hσ₁ : ∀ f : N[X], σ₁ (aeval a f) = aeval a (f.map ((σ : N ≃+* N) : N →+* N)) := fun f =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (mapEquiv (σ : N ≃+* N)) f
  have hσN : ∀ y, σ₁ (algebraMap N Ω y) = algebraMap N Ω (σ y) := fun y => by
    simpa using hσ₁ (C y)
  have hσa : σ₁ a = a := by simpa using hσ₁ X
  -- We correct it on the algebraic closure of `K`.
  let A := AlgebraicClosure K
  let i : A →ₐ[K] Ω := IsAlgClosed.lift
  let : Algebra A Ω := i.toRingHom.toAlgebra
  have : IsScalarTower K A Ω := .of_algebraMap_eq fun x => (i.commutes x).symm
  let σ₂ : Ω ≃ₐ[K] Ω := AlgEquiv.ofCommutes σ₁ fun x => by
    rw [IsScalarTower.algebraMap_apply K N Ω, hσN, AlgEquiv.commutes]
  let τ : A ≃ₐ[K] A := σ₂.restrictNormal A
  have hτ : ∀ x : A, algebraMap A Ω (τ x) = σ₁ (algebraMap A Ω x) :=
    fun x => σ₂.restrictNormal_commutes A x
  have : IsScalarTower K N⟮a⟯ Ω := .of_algebraMap_eq fun x => rfl
  have hKB : IsIntegrallyClosedIn K N⟮a⟯ := by
    refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K N⟮a⟯).injective, fun {x} hx => ?_⟩
    obtain ⟨y, hy⟩ := hK x x.2 (hx.isAlgebraic.algebraMap (A := Ω))
    exact ⟨y, Subtype.ext hy⟩
  obtain ⟨γ, hγ⟩ := exists_algEquiv_extension (F := N⟮a⟯) (C := Ω) hKB τ
  have hγB : ∀ x : N⟮a⟯, γ.symm (algebraMap N⟮a⟯ Ω x) = algebraMap N⟮a⟯ Ω x :=
    fun x => γ.symm.commutes x
  refine ⟨γ.symm.toRingEquiv.trans σ₁, fun y => ?_, ?_, fun x hx => ?_⟩
  · refine Eq.trans ?_ (hσN y)
    exact congrArg σ₁ (hγB (algebraMap N N⟮a⟯ y))
  · refine Eq.trans ?_ hσa
    exact congrArg σ₁ (hγB ⟨a, mem_adjoin_simple_self N a⟩)
  · obtain ⟨y, rfl⟩ : ∃ y : A, algebraMap A Ω y = x := by
      have hx' : IsIntegral A x := (hx.tower_top A).isIntegral
      have : Algebra.IsAlgebraic A A⟮x⟯ := isAlgebraic_adjoin_simple hx'
      have h₁ := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic A⟮x⟯
      exact IntermediateField.mem_bot.1 (h₁ ▸ mem_adjoin_simple_self A x)
    obtain ⟨z, rfl⟩ := τ.surjective y
    change σ₁ (γ.symm (algebraMap A Ω (τ z))) = _
    rw [← hγ, AlgEquiv.symm_apply_apply, hγ, hτ]

end P0048
