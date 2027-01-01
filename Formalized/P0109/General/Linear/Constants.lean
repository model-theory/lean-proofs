module

public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Hom
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace

/-!
# Lie algebras that are given by structure constants

Let `K` be a field. A family `c i j k` of elements of `K` defines a bilinear bracket `brk c` on the
space `K ^ n`. If it satisfies the axioms of a Lie algebra (`IsLieConst c`), then `K ^ n` becomes
a Lie algebra (`lieRingOfConst`, `lieAlgebraOfConst`). This file describes in terms of the
constants when the Killing form is non-degenerate (`isKilling_of_isNondegConst`), and the
automorphisms as matrices (`IsConstAut`, `autOfMatrix`). Every Lie algebra with a finite basis is
given by structure constants (`constOfBasis`).

We use this description to pass from one field to another one.
-/

@[expose] public section

universe w

namespace P0109.General

section Bracket

variable {K : Type*} [Field K] {n : ℕ} (c : Fin n → Fin n → Fin n → K)

/-- The bracket with the structure constants `c`. -/
def brk (x y : Fin n → K) : Fin n → K := fun k => ∑ i, ∑ j, x i * y j * c i j k

theorem brk_add_left (x y z : Fin n → K) : brk c (x + y) z = brk c x z + brk c y z := by
  funext k
  simp only [brk, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem brk_add_right (x y z : Fin n → K) : brk c x (y + z) = brk c x y + brk c x z := by
  funext k
  simp only [brk, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem brk_smul_left (a : K) (x y : Fin n → K) : brk c (a • x) y = a • brk c x y := by
  funext k
  simp only [brk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem brk_smul_right (a : K) (x y : Fin n → K) : brk c x (a • y) = a • brk c x y := by
  funext k
  simp only [brk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The axioms of a Lie algebra for the bracket with the structure constants `c`. -/
structure IsLieConst : Prop where
  self : ∀ x, brk c x x = 0
  leibniz : ∀ x y z, brk c x (brk c y z) = brk c (brk c x y) z + brk c y (brk c x z)

variable {c}

/-- The Lie algebra with the structure constants `c`. -/
@[reducible] def lieRingOfConst (hc : IsLieConst c) : LieRing (Fin n → K) where
  bracket := brk c
  add_lie := brk_add_left c
  lie_add := brk_add_right c
  lie_self := hc.self
  leibniz_lie := hc.leibniz

/-- The Lie algebra with the structure constants `c`. -/
@[reducible] def lieAlgebraOfConst (hc : IsLieConst c) :
    letI := lieRingOfConst hc; LieAlgebra K (Fin n → K) :=
  letI := lieRingOfConst hc
  { lie_smul := fun a x y => brk_smul_right c a x y }

variable (c)

/-- The Killing form of the Lie algebra with the structure constants `c`. -/
def kil (x y : Fin n → K) : K := ∑ k, brk c x (brk c y (Pi.single k 1)) k

/-- The Killing form is non-degenerate. -/
def IsNondegConst : Prop := ∀ x, (∀ y, kil c x y = 0) → x = 0

variable {c}

theorem killingForm_eq_kil (hc : IsLieConst c) (x y : Fin n → K) :
    letI := lieRingOfConst hc
    letI := lieAlgebraOfConst hc
    killingForm K (Fin n → K) x y = kil c x y := by
  let := lieRingOfConst hc
  let := lieAlgebraOfConst hc
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp
  rfl

theorem isKilling_of_isNondegConst (hc : IsLieConst c) (h : IsNondegConst c) :
    letI := lieRingOfConst hc
    letI := lieAlgebraOfConst hc
    LieAlgebra.IsKilling K (Fin n → K) := by
  let := lieRingOfConst hc
  let := lieAlgebraOfConst hc
  refine ⟨?_⟩
  rw [LieSubmodule.eq_bot_iff]
  intro x hx
  refine h x fun y => ?_
  rw [LieIdeal.mem_killingCompl] at hx
  rw [← killingForm_eq_kil hc, LieModule.traceForm_comm]
  exact hx y (LieSubmodule.mem_top y)

theorem isNondegConst_of_isKilling (hc : IsLieConst c)
    (h : letI := lieRingOfConst hc; letI := lieAlgebraOfConst hc
      LieAlgebra.IsKilling K (Fin n → K)) : IsNondegConst c := by
  let := lieRingOfConst hc
  let := lieAlgebraOfConst hc
  intro x hx
  have h₁ : x ∈ LinearMap.ker (killingForm K (Fin n → K)) :=
    LinearMap.mem_ker.2 (LinearMap.ext fun y => (killingForm_eq_kil hc x y).trans (hx y))
  rwa [LieAlgebra.IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot] at h₁

/-- If the Killing form is non-degenerate, then all derivations are inner. -/
theorem exists_eq_brk_of_derivation (hc : IsLieConst c) (h : IsNondegConst c)
    (d : (Fin n → K) →ₗ[K] Fin n → K)
    (hd : ∀ x y, d (brk c x y) = brk c (d x) y + brk c x (d y)) : ∃ z, ∀ x, d x = brk c z x := by
  let := lieRingOfConst hc
  let := lieAlgebraOfConst hc
  have := isKilling_of_isNondegConst hc h
  let D : LieDerivation K (Fin n → K) (Fin n → K) :=
    { toLinearMap := d
      leibniz' := fun x y => by
        have h₁ : ⁅y, d x⁆ = -⁅d x, y⁆ := (lie_skew y (d x)).symm
        rw [h₁, sub_neg_eq_add, add_comm]
        exact hd x y }
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨z, fun x => ?_⟩
  have h₁ : D x = LieDerivation.ad K (Fin n → K) z x := by rw [hz]
  refine h₁.trans ?_
  simp
  rfl

/-! ### Automorphisms -/

variable (c) in
/-- The matrix `A` is an automorphism of the Lie algebra with the structure constants `c`. -/
def IsConstAut (A : Matrix (Fin n) (Fin n) K) : Prop :=
  (∃ B, A * B = 1 ∧ B * A = 1) ∧
    ∀ x y, A.mulVec (brk c x y) = brk c (A.mulVec x) (A.mulVec y)

/-- The automorphism with a given matrix. -/
noncomputable def autOfMatrix (hc : IsLieConst c) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsConstAut c A) :
    letI := lieRingOfConst hc
    letI := lieAlgebraOfConst hc
    (Fin n → K) ≃ₗ⁅K⁆ (Fin n → K) :=
  letI := lieRingOfConst hc
  letI := lieAlgebraOfConst hc
  LieEquiv.ofBijective { A.mulVecLin with map_lie' := fun {x y} => hA.2 x y } (by
    obtain ⟨B, h₁, h₂⟩ := hA.1
    refine Function.bijective_iff_has_inverse.2 ⟨B.mulVec, fun x => ?_, fun x => ?_⟩
    · exact (Matrix.mulVec_mulVec x B A).trans (by rw [h₂, Matrix.one_mulVec])
    · exact (Matrix.mulVec_mulVec x A B).trans (by rw [h₁, Matrix.one_mulVec]))

theorem autOfMatrix_apply (hc : IsLieConst c) {A : Matrix (Fin n) (Fin n) K}
    (hA : IsConstAut c A) (x : Fin n → K) :
    letI := lieRingOfConst hc
    letI := lieAlgebraOfConst hc
    autOfMatrix hc hA x = A.mulVec x := rfl

/-- The matrix of an automorphism. -/
theorem exists_matrix_of_aut (hc : IsLieConst c)
    (ψ : letI := lieRingOfConst hc; letI := lieAlgebraOfConst hc
      (Fin n → K) ≃ₗ⁅K⁆ (Fin n → K)) :
    ∃ A, IsConstAut c A ∧ ∀ x, A.mulVec x = ψ x := by
  let := lieRingOfConst hc
  let := lieAlgebraOfConst hc
  have h₁ : ∀ (ψ : (Fin n → K) ≃ₗ⁅K⁆ (Fin n → K)) x,
      (LinearMap.toMatrix' (ψ.toLinearEquiv : (Fin n → K) →ₗ[K] Fin n → K)).mulVec x = ψ x :=
    fun ψ x => LinearMap.toMatrix'_mulVec _ x
  refine ⟨LinearMap.toMatrix' (ψ.toLinearEquiv : (Fin n → K) →ₗ[K] Fin n → K), ⟨⟨LinearMap.toMatrix'
    (ψ.symm.toLinearEquiv : (Fin n → K) →ₗ[K] Fin n → K), ?_, ?_⟩, fun x y => ?_⟩, h₁ ψ⟩
  · refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← Matrix.mulVec_mulVec, h₁, h₁, Matrix.one_mulVec, LieEquiv.apply_symm_apply]
  · refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← Matrix.mulVec_mulVec, h₁, h₁, Matrix.one_mulVec, LieEquiv.symm_apply_apply]
  · rw [h₁, h₁, h₁]
    exact LieEquiv.map_lie ψ x y

end Bracket

/-! ### Structure constants of a Lie algebra with a basis -/

section Basis

variable {K : Type*} [Field K] {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤]
  (B : Module.Basis (Fin n) K 𝔤)

/-- The structure constants of a Lie algebra with a basis. -/
noncomputable def constOfBasis (i j k : Fin n) : K := B.repr ⁅B i, B j⁆ k

theorem equivFun_symm_brk (x y : Fin n → K) :
    B.equivFun.symm (brk (constOfBasis B) x y) = ⁅B.equivFun.symm x, B.equivFun.symm y⁆ := by
  have h : ∀ i j, ∑ k, constOfBasis B i j k • B k = ⁅B i, B j⁆ := fun i j => B.sum_repr _
  calc B.equivFun.symm (brk (constOfBasis B) x y)
      = ∑ k, ∑ i, ∑ j, (x i * y j * constOfBasis B i j k) • B k := by
        simp only [Module.Basis.equivFun_symm_apply, brk, Finset.sum_smul]
    _ = ∑ i, ∑ j, ∑ k, (x i * y j * constOfBasis B i j k) • B k := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ j, (x i * y j) • ⁅B i, B j⁆ := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← h, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]
    _ = ⁅B.equivFun.symm x, B.equivFun.symm y⁆ := by
        rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply, _root_.sum_lie_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_lie, lie_smul, smul_smul]

theorem isLieConst_constOfBasis : IsLieConst (constOfBasis B) := by
  constructor
  · intro x
    refine B.equivFun.symm.injective ?_
    rw [equivFun_symm_brk, lie_self, map_zero]
  · intro x y z
    refine B.equivFun.symm.injective ?_
    simp only [equivFun_symm_brk, map_add]
    exact leibniz_lie _ _ _

theorem isNondegConst_constOfBasis [LieAlgebra.IsKilling K 𝔤] :
    IsNondegConst (constOfBasis B) := by
  refine isNondegConst_of_isKilling (isLieConst_constOfBasis B) ?_
  let := lieRingOfConst (isLieConst_constOfBasis B)
  let := lieAlgebraOfConst (isLieConst_constOfBasis B)
  let e : (Fin n → K) ≃ₗ⁅K⁆ 𝔤 :=
    { B.equivFun.symm with map_lie' := fun {x y} => equivFun_symm_brk B x y }
  exact e.symm.isKilling

end Basis

end P0109.General
