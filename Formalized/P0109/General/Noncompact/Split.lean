module

public import Formalized.P0109.General.Noncompact.Eigen
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import TauCeti.LinearAlgebra.Eigenspace.Decomposition
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Eigenspace.Trace

/-!
# Existence of split elements

Let `𝔰` be a finite-dimensional Lie algebra over a real closed field `F` with a non-degenerate
Killing form that is not negative definite. Then `𝔰` has a split element `h ≠ 0`
(`exists_isSplit_ne_zero`).

Proof. There is an element `x` with `B(x, x) > 0`. Over the algebraic closure `F(i)` consider the
endomorphism that multiplies the generalized eigenspace of `ad x` for the eigenvalue `μ` by the real
part of `μ`. This is a derivation, since the bracket adds the eigenvalues, so it is `ad h` for an
element `h`. It commutes with the complex conjugation, so `h` lies in `𝔰`. If `h = 0`, then all
eigenvalues of `ad x` are purely imaginary, and the trace `B(x, x)` of `(ad x) ^ 2` is not positive.
-/

@[expose] public section

open Set Module
open scoped TensorProduct TauCeti.RealClosure

namespace P0109.Noncompact

/-- Let `s` be an additive map from an algebraically closed field to itself. Then there is an
element `z` of the Lie algebra that acts on the generalized eigenspace of `ad a` for the eigenvalue
`μ` as the scalar `s μ`. -/
private theorem exists_lie_eq_smul {K 𝔤 : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing 𝔤] [LieAlgebra K 𝔤] [Module.Finite K 𝔤] [LieAlgebra.IsKilling K 𝔤] (a : 𝔤) (s : K → K)
    (hs : ∀ μ ν, s (μ + ν) = s μ + s ν) :
    ∃ z : 𝔤, ∀ μ, ∀ v ∈ (LieAlgebra.ad K 𝔤 a).maxGenEigenspace μ, ⁅z, v⁆ = s μ • v := by
  let A := LieAlgebra.ad K 𝔤 a
  have htop : ⨆ μ, A.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top A
  let D := A.scalarOn s
  have hD : ∀ {μ v}, v ∈ A.maxGenEigenspace μ → D v = s μ • v := fun {μ v} hv =>
    Module.End.scalarOn_apply htop s hv
  have hadd : ∀ {μ ν u v}, u ∈ A.maxGenEigenspace μ → v ∈ A.maxGenEigenspace ν →
      ⁅u, v⁆ ∈ A.maxGenEigenspace (μ + ν) := by
    have h₁ : ((LieDerivation.ad K 𝔤 a : LieDerivation K 𝔤 𝔤) : Module.End K 𝔤) = A :=
      LinearMap.ext fun v => by simp [A]
    rw [← h₁]
    exact fun {μ ν u v} hu hv => LieDerivation.lie_mem_maxGenEigenspace _ hu hv
  -- The endomorphism `D` is a derivation.
  have hder : ∀ u v, D ⁅u, v⁆ = ⁅u, D v⁆ - ⁅v, D u⁆ := fun u v => by
    have hu : u ∈ ⨆ μ, A.maxGenEigenspace μ := htop ▸ Submodule.mem_top
    have hv : v ∈ ⨆ μ, A.maxGenEigenspace μ := htop ▸ Submodule.mem_top
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add u u' _ _ hu hu' =>
      rw [add_lie, map_add, hu, hu', add_lie, map_add, lie_add]
      abel
    | mem μ u hu =>
      induction hv using Submodule.iSup_induction' with
      | zero => simp
      | add v v' _ _ hv hv' =>
        rw [lie_add, map_add, hv, hv', map_add, lie_add, add_lie]
        abel
      | mem ν v hv =>
        rw [hD (hadd hu hv), hD hu, hD hv, hs, lie_smul, lie_smul, ← lie_skew v u, add_smul,
          smul_neg, sub_neg_eq_add, add_comm]
  obtain ⟨z, hz⟩ := LieDerivation.IsKilling.exists_eq_ad
    ({ D with leibniz' := hder } : LieDerivation K 𝔤 𝔤)
  refine ⟨z, fun μ v hv => ?_⟩
  have h₁ : ⁅z, v⁆ = D v := by
    have h₂ := LieDerivation.congr_fun hz v
    simpa using h₂
  rw [h₁, hD hv]

section Complexification

variable {F 𝔰 : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  [LieRing 𝔰] [LieAlgebra F 𝔰]

/-- The algebraic closure of the real closed field. -/
local notation "𝕂" => QuadraticAlgebra F (-1) 0

/-- The complexification of the Lie algebra. -/
local notation "𝔤" => 𝕂 ⊗[F] 𝔰

-- The bracket of the complexification comes from its structure of a Lie algebra.
attribute [-instance] LieAlgebra.ExtendScalars.instBracketTensorProduct

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem tmul_lie_tmul (k l : 𝕂) (v w : 𝔰) :
    ⁅(k ⊗ₜ[F] v : 𝕂 ⊗[F] 𝔰), (l ⊗ₜ[F] w : 𝕂 ⊗[F] 𝔰)⁆ = (k * l) ⊗ₜ[F] ⁅v, w⁆ :=
  LieAlgebra.ExtendScalars.bracket_tmul F 𝕂 𝔰 𝔰 k l v w

omit [IsRealClosed F] in
/-- The complex conjugation of the complexification of `𝔰`. -/
private theorem exists_conj : ∃ c : 𝕂 ⊗[F] 𝔰 →ₗ[F] 𝕂 ⊗[F] 𝔰,
    (∀ (k : 𝕂) t, c (k • t) = star k • c t) ∧ (∀ s t, c ⁅s, t⁆ = ⁅c s, c t⁆) ∧ (∀ t, c (c t) = t) ∧
      (∀ v : 𝔰, c (1 ⊗ₜ v) = 1 ⊗ₜ v) ∧ ∀ t, c t = t → ∃ v : 𝔰, t = 1 ⊗ₜ v := by
  let c₀ : 𝕂 →ₗ[F] 𝕂 := (QuadraticAlgebra.starAlgEquiv : 𝕂 ≃ₐ[F] 𝕂).toLinearMap
  have hc₀ : ∀ k, c₀ k = star k := fun _ => rfl
  let c := LinearMap.rTensor 𝔰 c₀
  have hc : ∀ k v, c (k ⊗ₜ v) = star k ⊗ₜ v := fun k v => by
    rw [LinearMap.rTensor_tmul, hc₀]
  refine ⟨c, fun k t => ?_, fun s t => ?_, fun t => ?_, fun v => ?_, fun t ht => ?_⟩
  · induction t using TensorProduct.inductionOn with
    | tmul l v => rw [TensorProduct.smul_tmul', hc, hc, TensorProduct.smul_tmul', smul_eq_mul,
        smul_eq_mul, star_mul']
    | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]
  · induction s using TensorProduct.inductionOn with
    | add s s' hs hs' => rw [add_lie, map_add, hs, hs', map_add, add_lie]
    | tmul k v =>
      induction t using TensorProduct.inductionOn with
      | add t t' ht ht' => rw [lie_add, map_add, ht, ht', map_add, lie_add]
      | tmul l w =>
        rw [tmul_lie_tmul, hc, hc, hc, tmul_lie_tmul, star_mul']
  · induction t using TensorProduct.inductionOn with
    | tmul l v => rw [hc, hc, star_star]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  · rw [hc, star_one]
  · -- The real and the imaginary part.
    have h₁ : ∀ t : 𝕂 ⊗[F] 𝔰, ∃ v : 𝔰, t + c t = 1 ⊗ₜ v := fun t => by
      induction t using TensorProduct.inductionOn with
      | add s t hs ht =>
        obtain ⟨v, hv⟩ := hs
        obtain ⟨w, hw⟩ := ht
        refine ⟨v + w, ?_⟩
        rw [TensorProduct.tmul_add, ← hv, ← hw, map_add]
        abel
      | tmul k v =>
        refine ⟨(2 * k.re) • v, ?_⟩
        rw [hc, ← TensorProduct.add_tmul, ← TensorProduct.smul_tmul]
        congr 1
        ext <;> simp [two_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    obtain ⟨v, hv⟩ := h₁ t
    refine ⟨(2 : F)⁻¹ • v, ?_⟩
    rw [ht, ← two_smul F t] at hv
    rw [TensorProduct.tmul_smul, ← hv, inv_smul_smul₀ two_ne_zero]

/-- **Existence of split elements.** If the Killing form is non-degenerate and takes a positive
value, then there is a split element `h ≠ 0`. -/
theorem exists_isSplit_ne_zero [Module.Finite F 𝔰] [LieAlgebra.IsKilling F 𝔰] {x : 𝔰}
    (hx : 0 < killingForm F 𝔰 x x) : ∃ h : 𝔰, h ≠ 0 ∧ IsSplit F h := by
  have : LieAlgebra.IsKilling 𝕂 𝔤 := (TauCeti.isKilling_baseChange_iff F 𝕂 𝔰).2 inferInstance
  have : CharZero 𝕂 := charZero_of_injective_algebraMap (algebraMap F 𝕂).injective
  let A : Module.End 𝕂 𝔤 := LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] x)
  have htop : ⨆ μ, A.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top A
  -- The derivation that multiplies with the real parts of the eigenvalues.
  obtain ⟨z, hz⟩ := exists_lie_eq_smul (K := 𝕂) (1 ⊗ₜ[F] x : 𝔤) (fun μ => algebraMap F 𝕂 μ.re)
    fun μ ν => by rw [QuadraticAlgebra.re_add, map_add]
  -- It commutes with the complex conjugation.
  obtain ⟨c, hc, hclie, hcc, hc1, hcfix⟩ := exists_conj (F := F) (𝔰 := 𝔰)
  have hcA : ∀ v, A (c v) = c (A v) := fun v => by
    change ⁅(1 ⊗ₜ x : 𝔤), c v⁆ = c ⁅(1 ⊗ₜ x : 𝔤), v⁆
    rw [hclie, hc1]
  have hceig : ∀ μ, ∀ v ∈ A.maxGenEigenspace μ, c v ∈ A.maxGenEigenspace (star μ) := by
    intro μ v hv
    obtain ⟨k, hk⟩ := (A.mem_maxGenEigenspace μ v).1 hv
    refine (A.mem_maxGenEigenspace _ _).2 ⟨k, ?_⟩
    have h₁ : ∀ (k : ℕ) (v : 𝔤), ((A - star μ • 1) ^ k) (c v) = c (((A - μ • 1) ^ k) v) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro v
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        congr 1
        change A (c v) - star μ • c v = c (A v - μ • v)
        rw [map_sub, hcA, hc]
    rw [h₁, hk, map_zero]
  have hzc : ∀ v, ⁅z, c v⁆ = c ⁅z, v⁆ := fun v => by
    have hv : v ∈ ⨆ μ, A.maxGenEigenspace μ := htop ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | zero => simp
    | add v v' _ _ hv hv' => rw [map_add, lie_add, hv, hv', lie_add, map_add]
    | mem μ v hv =>
      rw [hz _ _ (hceig μ v hv), hz _ _ hv, hc]
      congr 1
      ext <;> simp
  -- So it is given by an element `h` of `𝔰`.
  obtain ⟨h, hh⟩ : ∃ h : 𝔰, z = 1 ⊗ₜ h := by
    refine hcfix z ?_
    have h₁ : c z - z ∈ LieAlgebra.center 𝕂 𝔤 := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro v
      rw [← lie_skew, neg_eq_zero, sub_lie, sub_eq_zero]
      have h₂ := hzc (c v)
      rwa [hcc, hclie, hcc, eq_comm] at h₂
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, sub_eq_zero] at h₁
    exact h₁
  subst hh
  have hbase : ∀ y : 𝔰, (LieAlgebra.ad F 𝔰 y).baseChange 𝕂 = LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] y) := by
    intro y
    ext v
    change (1 : 𝕂) ⊗ₜ[F] ⁅y, v⁆ = ⁅(1 ⊗ₜ[F] y : 𝔤), (1 ⊗ₜ[F] v : 𝔤)⁆
    rw [tmul_lie_tmul, one_mul]
  refine ⟨h, ?_, ?_⟩
  · -- If `h = 0`, then all eigenvalues of `ad x` are purely imaginary.
    rintro rfl
    have him : ∀ μ, A.HasEigenvalue μ → μ.re = 0 := fun μ hμ => by
      obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
      have h₁ := hz μ v (Module.End.eigenspace_le_maxGenEigenspace hv)
      rw [TensorProduct.tmul_zero, zero_lie, eq_comm, smul_eq_zero, or_iff_left hv0] at h₁
      simpa using h₁
    have htr := Module.End.trace_pow_eq_sum_finrank A A.finite_hasEigenvalue.toFinset
      (fun μ hμ => by simpa using hμ) 2
    have h₁ : LinearMap.trace 𝕂 𝔤 (A ^ 2) = algebraMap F 𝕂 (killingForm F 𝔰 x x) := by
      change LinearMap.trace 𝕂 𝔤 ((LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] x)) ^ 2) =
        algebraMap F 𝕂 (LinearMap.trace F 𝔰 (LieAlgebra.ad F 𝔰 x * LieAlgebra.ad F 𝔰 x))
      rw [← hbase, ← pow_two, ← LinearMap.trace_baseChange, LinearMap.baseChange_pow]
    rw [htr] at h₁
    have h₂ := congrArg QuadraticAlgebra.re h₁
    have h₃ : (∑ μ ∈ A.finite_hasEigenvalue.toFinset,
        μ ^ 2 * (finrank 𝕂 (A.maxGenEigenspace μ) : 𝕂)).re ≤ 0 := by
      refine Finset.sum_induction _ (fun μ : 𝕂 => μ.re ≤ 0)
        (fun μ ν hμ hν => by rw [QuadraticAlgebra.re_add]; exact add_nonpos hμ hν) le_rfl
          fun μ hμ => ?_
      have hμ' := him μ (by simpa using hμ)
      have h₄ : (μ ^ 2 * (finrank 𝕂 (A.maxGenEigenspace μ) : 𝕂)).re =
          -(μ.im * μ.im * (finrank 𝕂 (A.maxGenEigenspace μ) : F)) := by
        simp [pow_two, hμ']
      rw [h₄]
      exact neg_nonpos.2 (mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _))
    rw [h₂, QuadraticAlgebra.algebraMap_re] at h₃
    exact absurd hx (not_lt.2 h₃)
  · -- The endomorphism `ad h` is annihilated by a product of different linear factors.
    classical
    let S : Finset F := A.finite_hasEigenvalue.toFinset.image QuadraticAlgebra.re
    let P : Polynomial F := ∏ a ∈ S, (Polynomial.X - Polynomial.C a)
    have hP : Polynomial.aeval (LieAlgebra.ad F 𝔰 h) P = 0 := by
      have h₁ : (Polynomial.aeval (LieAlgebra.ad F 𝔰 h) P).baseChange 𝕂 = Polynomial.aeval
          (LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] h)) (P.map (algebraMap F 𝕂)) := by
        rw [Polynomial.aeval_map_algebraMap, ← hbase]
        exact (Polynomial.aeval_algHom_apply (Module.End.baseChangeHom F 𝕂 𝔰) _ P).symm
      have h₂ : ∀ v, Polynomial.aeval (LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] h))
          (P.map (algebraMap F 𝕂)) v = 0 := fun v => by
        have hv : v ∈ ⨆ μ, A.maxGenEigenspace μ := htop ▸ Submodule.mem_top
        induction hv using Submodule.iSup_induction' with
        | zero => simp
        | add v v' _ _ hv hv' => rw [map_add, hv, hv', add_zero]
        | mem μ v hv =>
          by_cases hv0 : v = 0
          · rw [hv0, map_zero]
          have h₃ : μ.re ∈ S := by
            refine Finset.mem_image_of_mem _ (A.finite_hasEigenvalue.mem_toFinset.2 ?_)
            have h₄ : A.HasUnifEigenvalue μ ⊤ := fun h₀ => hv0 (by
              rw [← Submodule.mem_bot 𝕂, ← h₀]
              exact hv)
            exact h₄.lt zero_lt_one
          have h₄ : LieAlgebra.ad 𝕂 𝔤 (1 ⊗ₜ[F] h) v = algebraMap F 𝕂 μ.re • v := hz μ v hv
          rw [Module.End.aeval_apply_of_mem_apply_eq_smul h₄, Polynomial.eval_map_algebraMap,
            Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval,
              Polynomial.eval_prod, Finset.prod_eq_zero h₃ (by simp), map_zero, zero_smul]
      ext v
      have h₃ := LinearMap.congr_fun h₁ (1 ⊗ₜ[F] v)
      rw [h₂, LinearMap.baseChange_tmul] at h₃
      exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := 𝕂) 𝔰
        (h₃.trans (TensorProduct.tmul_zero _ _).symm)
    have h₁ := Module.End.iSup_eigenspace_eq_top_of_aeval_eq_zero
      (.prod fun a _ => .X_sub_C a) (Polynomial.separable_prod_X_sub_C_iff'.2
        fun a _ b _ hab => hab) hP
    rw [IsSplit, eig]
    simpa using h₁

end Complexification

end P0109.Noncompact
