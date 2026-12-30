module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-!
# Finite-dimensional algebras over an algebraically closed field

Let `K` be an algebraically closed field and `O` a commutative `K`-algebra of finite dimension:
the ring of functions of a finite scheme over `K`. Its points are the `K`-algebra maps
`χ : O → K`. The algebra `O` is the product of local algebras `O_χ`, one for every point, and
every element of `O_χ` is the sum of its value at `χ` and a nilpotent element. So the determinant
of the multiplication by `u` on `O` is the product of the `χ u ^ μ χ`, where `μ χ` is the
dimension of `O_χ`.

* `P0102.finite_algHom_of_finite`: there are finitely many points.
* `P0102.exists_multiplicity`: the multiplicities `μ χ`, with sum `dim O`, and the formula for
  the norm.
* `P0102.exists_separating`: elements `ε χ` of `O` with value `1` at `χ` and `0` at the other
  points.

The proof of the formula does not use the decomposition of `O`. Every finite `O`-module `N` has a
filtration with quotients isomorphic to `O / 𝔭` for prime ideals `𝔭`. The domain `O / 𝔭` has
finite dimension over `K`, so it is `K`, and `O` acts on it through a point. Along the filtration
the dimensions add up and the determinants multiply (`P0102.finrank_and_det_lsmul_of_exact`). So
there are multiplicities for every `N` (`P0102.exists_multiplicity_module`), and the theorem is
the case `N = O`. The elements `ε χ` come from the Chinese remainder theorem for the kernels of
the points.
-/

@[expose] public section

namespace P0102

/-! ### The action of the algebra on a module -/

section Module

variable {K : Type*} [Field K] {O : Type*} [CommRing O] [Algebra K O]

/-- The determinants of two endomorphisms that correspond to each other under an isomorphism are
equal. -/
theorem det_eq_det_of_equiv {V V' : Type*} [AddCommGroup V] [AddCommGroup V'] [Module K V]
    [Module K V'] {φ : V →ₗ[K] V} {φ' : V' →ₗ[K] V'} (e : V ≃ₗ[K] V')
    (h : ∀ x, e (φ x) = φ' (e x)) : LinearMap.det φ = LinearMap.det φ' := by
  rw [← LinearMap.det_conj φ e]
  congr 1
  exact LinearMap.ext fun y => by simp [h]

/-- In a short exact sequence of `O`-modules of finite dimension over `K` the dimensions add up,
and the determinants of the multiplication by an element of `O` multiply. -/
theorem finrank_and_det_lsmul_of_exact {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [AddCommGroup N₂]
    [AddCommGroup N₃] [Module O N₁] [Module O N₂] [Module O N₃] [Module K N₁] [Module K N₂]
    [Module K N₃] [IsScalarTower K O N₁] [IsScalarTower K O N₂] [IsScalarTower K O N₃]
    [Module.Finite K N₂] {f : N₁ →ₗ[O] N₂} {g : N₂ →ₗ[O] N₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.finrank K N₂ = Module.finrank K N₁ + Module.finrank K N₃ ∧
      ∀ u : O, LinearMap.det (Algebra.lsmul K K N₂ u) =
        LinearMap.det (Algebra.lsmul K K N₁ u) * LinearMap.det (Algebra.lsmul K K N₃ u) := by
  let f' : N₁ →ₗ[K] N₂ := f.restrictScalars K
  let g' : N₂ →ₗ[K] N₃ := g.restrictScalars K
  have hfg' : Function.Exact f' g' := hfg
  let e₁ : N₁ ≃ₗ[K] LinearMap.ker g' :=
    (LinearEquiv.ofInjective f' hf).trans (LinearEquiv.ofEq _ _ hfg'.linearMap_ker_eq.symm)
  let e₃ : (N₂ ⧸ LinearMap.ker g') ≃ₗ[K] N₃ := g'.quotKerEquivOfSurjective hg
  refine ⟨?_, fun u => ?_⟩
  · rw [e₁.finrank_eq, ← e₃.finrank_eq, add_comm, Submodule.finrank_quotient_add_finrank]
  · have hW : LinearMap.ker g' ≤ (LinearMap.ker g').comap (Algebra.lsmul K K N₂ u) := by
      intro x hx
      have hx' : g x = 0 := hx
      change g (u • x) = 0
      rw [map_smul, hx', smul_zero]
    rw [LinearMap.det_eq_det_mul_det (LinearMap.ker g') _ hW]
    congr 1
    · refine (det_eq_det_of_equiv (φ := Algebra.lsmul K K N₁ u) e₁ fun x => ?_).symm
      exact Subtype.ext (map_smul f u x)
    · refine det_eq_det_of_equiv e₃ fun y => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact map_smul g u x

variable [IsAlgClosed K] [Module.Finite K O]

/-- Let `O` be an algebra of finite dimension over the algebraically closed field `K`, and
`𝔭` a prime ideal of `O`. Then `O` acts on every module that is isomorphic to `O / 𝔭` through a
point of `O`. -/
theorem exists_forall_smul_eq_of_equiv_quotient {N : Type*} [AddCommGroup N] [Module O N]
    [Module K N] [IsScalarTower K O N] (𝔭 : Ideal O) [𝔭.IsPrime] (e : N ≃ₗ[O] O ⧸ 𝔭) :
    ∃ χ : O →ₐ[K] K, ∀ (u : O) (n : N), u • n = χ u • n := by
  have hb : Function.Bijective (algebraMap K (O ⧸ 𝔭)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ψ : K ≃ₐ[K] O ⧸ 𝔭 := AlgEquiv.ofBijective (Algebra.ofId K (O ⧸ 𝔭)) hb
  refine ⟨(ψ.symm : (O ⧸ 𝔭) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K 𝔭), fun u n => e.injective ?_⟩
  have hu : algebraMap K (O ⧸ 𝔭) (ψ.symm (Ideal.Quotient.mk 𝔭 u)) = Ideal.Quotient.mk 𝔭 u :=
    ψ.apply_symm_apply _
  change e (u • n) = e (ψ.symm (Ideal.Quotient.mk 𝔭 u) • n)
  rw [map_smul, ← algebraMap_smul O (ψ.symm (Ideal.Quotient.mk 𝔭 u)) n, map_smul,
    Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  congr 1
  exact hu.symm

/-- The multiplicities of the points in a module. If `O` is an algebra of finite dimension over
the algebraically closed field `K`, and `N` a finite `O`-module, then the determinant of the
multiplication by `u` on `N` is a product of powers of the values of `u` at the points, with
exponents that do not depend on `u` and have the sum `dim N`. -/
theorem exists_multiplicity_module {N : Type*} [AddCommGroup N] [Module O N]
    (hN : Module.Finite O N) : ∀ [Module K N] [IsScalarTower K O N],
      ∃ μ : (O →ₐ[K] K) → ℕ, ∑ᶠ χ, μ χ = Module.finrank K N ∧
        ∀ u : O, LinearMap.det (Algebra.lsmul K K N u) = ∏ᶠ χ, χ u ^ μ χ := by
  classical
  let _ : Fintype (O →ₐ[K] K) := Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  have : IsNoetherianRing O := IsNoetherianRing.of_finite K O
  induction hN using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime O with
  | subsingleton N =>
    intro _ _
    exact ⟨0, by simp [Module.finrank_zero_of_subsingleton],
      fun u => by simp [LinearMap.det_eq_one_of_subsingleton]⟩
  | quotient N p e =>
    intro _ _
    obtain ⟨χ, hχ⟩ := exists_forall_smul_eq_of_equiv_quotient (K := K) p.asIdeal e
    refine ⟨Pi.single χ (Module.finrank K N), by simp, fun u => ?_⟩
    have hu : Algebra.lsmul K K N u = χ u • LinearMap.id := LinearMap.ext (hχ u)
    rw [hu, LinearMap.det_smul, LinearMap.det_id, mul_one, Finset.prod_eq_single χ]
    · simp
    · intro χ' _ hne
      simp [hne]
    · simp
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    intro _ _
    let _ : Module K N₁ := Module.compHom N₁ (algebraMap K O)
    let _ : Module K N₃ := Module.compHom N₃ (algebraMap K O)
    have : IsScalarTower K O N₁ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower K O N₃ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite K N₂ := Module.Finite.trans O N₂
    obtain ⟨hdim, hdet⟩ := finrank_and_det_lsmul_of_exact (K := K) hf hg hfg
    obtain ⟨μ₁, hμ₁, hdet₁⟩ := h₁
    obtain ⟨μ₃, hμ₃, hdet₃⟩ := h₃
    refine ⟨μ₁ + μ₃, ?_, fun u => ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hμ₁, hμ₃, hdim]
    · rw [hdet, hdet₁, hdet₃, ← Finset.prod_mul_distrib]
      simp only [Pi.add_apply, pow_add]

end Module

/-! ### The points -/

variable (K : Type*) [Field K] (O : Type*) [CommRing O] [Algebra K O] [Module.Finite K O]

/-- A finite-dimensional algebra has finitely many points. -/
theorem finite_algHom_of_finite : Finite (O →ₐ[K] K) :=
  inferInstance

/-- The multiplicities of the points: their sum is the dimension, and the norm of an element is
the product of the powers of its values at the points. -/
theorem exists_multiplicity [IsAlgClosed K] :
    ∃ μ : (O →ₐ[K] K) → ℕ, ∑ᶠ χ, μ χ = Module.finrank K O ∧
      ∀ u : O, Algebra.norm K u = ∏ᶠ χ, χ u ^ μ χ :=
  exists_multiplicity_module (N := O) inferInstance

/-- Elements that separate the points. -/
theorem exists_separating :
    ∃ ε : (O →ₐ[K] K) → O, ∀ χ : O →ₐ[K] K, χ (ε χ) = 1 ∧ ∀ χ', χ' ≠ χ → χ' (ε χ) = 0 := by
  classical
  have hcop : Pairwise (Function.onFun IsCoprime
      fun χ : O →ₐ[K] K => RingHom.ker (χ : O →+* K)) := by
    intro χ χ' hne
    obtain ⟨u, hu⟩ : ∃ u, χ u ≠ χ' u := DFunLike.ne_iff.1 hne
    have hc : χ' u - χ u ≠ 0 := sub_ne_zero.2 hu.symm
    rw [Function.onFun, Ideal.isCoprime_iff_exists]
    refine ⟨algebraMap K O (χ' u - χ u)⁻¹ * (u - algebraMap K O (χ u)), ?_,
      algebraMap K O (χ' u - χ u)⁻¹ * (algebraMap K O (χ' u) - u), ?_, ?_⟩
    · simp [RingHom.mem_ker]
    · simp [RingHom.mem_ker]
    · rw [← mul_add, sub_add_sub_comm, add_comm u, add_sub_add_right_eq_sub, ← map_sub,
        ← map_mul, inv_mul_cancel₀ hc, map_one]
  choose ε hε using
    fun χ : O →ₐ[K] K => Ideal.exists_forall_sub_mem_ideal hcop (Pi.single χ 1)
  refine ⟨ε, fun χ => ⟨?_, fun χ' hne => ?_⟩⟩
  · simpa [RingHom.mem_ker, sub_eq_zero] using hε χ χ
  · simpa [RingHom.mem_ker, hne] using hε χ χ'

end P0102
