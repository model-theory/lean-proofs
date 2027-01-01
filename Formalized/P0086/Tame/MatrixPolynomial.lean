module

public import Formalized.P0086.Tame.Elementary
public import Formalized.P0086.Tame.ElementarySubfield
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# P0086: polynomials at linear combinations of matrices

Let `M k` be finitely many square matrices over a commutative ring. For tuples `a` and `x` we
consider the value of the monic polynomial `X ^ n + ∑ i, a i * X ^ i` at the matrix `∑ k, x k • M k`
(`P0086.Tame.matrixPoly`). The equation `matrixPoly M a x = 0` is a definable condition on the
entries of the matrices and on `a` and `x`. So it can be used to describe the finite extensions of a
field by sentences.

If the matrices have a common eigenvector or commute with each other, then this equation implies the
same equation for the eigenvalues (`P0086.Tame.eval_eq_zero_of_matrixPoly_eq_zero` and
`P0086.Tame.exists_eval_eq_zero_of_commute`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language Matrix TauCeti

universe w

namespace P0086.Tame

/-- The value of the polynomial `X ^ n + ∑ i, a i * X ^ i` at the matrix `∑ k, x k • M k`. -/
def matrixPoly {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (M : ι → Matrix κ κ R) (a : Fin n → R) (x : ι → R) : Matrix κ κ R :=
  (∑ k, x k • M k) ^ n + ∑ i : Fin n, a i • (∑ k, x k • M k) ^ (i : ℕ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {n : ℕ}

theorem map_matrixPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : ι → Matrix κ κ R)
    (a : Fin n → R) (x : ι → R) :
    (matrixPoly M a x).map f = matrixPoly (fun k => (M k).map f) (fun i => f (a i))
      (fun k => f (x k)) := by
  have h1 (r : R) (A : Matrix κ κ R) : f.mapMatrix (r • A) = f r • f.mapMatrix A :=
    Matrix.map_smul' f r A fun _ _ => map_mul f _ _
  change f.mapMatrix (matrixPoly M a x) = _
  rw [matrixPoly, map_add, map_pow, map_sum, map_sum]
  simp only [h1, map_pow, map_sum]
  rfl

/-! ### Eigenvalues -/

section Eigenvalues

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] {M : ι → Matrix κ κ F}

/-- **Common eigenvectors.** Let `v` be a common eigenvector of the matrices `M k` with the
eigenvalues `l k`. If the polynomial `X ^ n + ∑ i, a i * X ^ i` vanishes at `∑ k, x k • M k`, then
it vanishes at `∑ k, x k * l k`. -/
theorem eval_eq_zero_of_matrixPoly_eq_zero {v : κ → Ω} (hv : v ≠ 0) {l : ι → Ω}
    (h : ∀ k, v ᵥ* (M k).map (algebraMap F Ω) = l k • v) {a : Fin n → F} {x : ι → F}
    (hM : matrixPoly M a x = 0) :
    (∑ k, algebraMap F Ω (x k) * l k) ^ n +
      ∑ i : Fin n, algebraMap F Ω (a i) * (∑ k, algebraMap F Ω (x k) * l k) ^ (i : ℕ) = 0 := by
  let ξ := ∑ k, algebraMap F Ω (x k) * l k
  let A := ∑ k, algebraMap F Ω (x k) • (M k).map (algebraMap F Ω)
  have hA : v ᵥ* A = ξ • v := by
    simp only [A, ξ, Matrix.vecMul_sum, Matrix.vecMul_smul, h, Finset.sum_smul, smul_smul]
  have hpow (i : ℕ) : v ᵥ* A ^ i = ξ ^ i • v := by
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.vecMul_one, one_smul]
    | succ i ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hA, smul_smul,
        pow_succ]
  have h1 : matrixPoly (fun k => (M k).map (algebraMap F Ω)) (fun i => algebraMap F Ω (a i))
      (fun k => algebraMap F Ω (x k)) = 0 := by
    rw [← map_matrixPoly, hM]
    exact Matrix.map_zero _ (map_zero _)
  have h2 : v ᵥ* (A ^ n + ∑ i : Fin n, algebraMap F Ω (a i) • A ^ (i : ℕ)) = 0 := by
    rw [show A ^ n + ∑ i : Fin n, algebraMap F Ω (a i) • A ^ (i : ℕ) = 0 from h1,
      Matrix.vecMul_zero]
  simp only [Matrix.vecMul_add, Matrix.vecMul_sum, Matrix.vecMul_smul, hpow, smul_smul,
    ← Finset.sum_smul, ← add_smul] at h2
  exact (smul_eq_zero.1 h2).resolve_right hv

/-- Every nonzero commutative algebra of finite dimension over `F` has a homomorphism into an
algebraically closed extension of `F`. -/
theorem nonempty_algHom_of_finite (F R Ω : Type*) [Field F] [CommRing R] [Nontrivial R]
    [Algebra F R] [Module.Finite F R] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] :
    Nonempty (R →ₐ[F] Ω) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let π₀ : (R ⧸ 𝔪) →ₐ[F] Ω := IsAlgClosed.lift
  exact ⟨π₀.comp (Ideal.Quotient.mkₐ F 𝔪)⟩

/-- **Common eigenvalues of commuting matrices.** Let the matrices `M k` over the field `F` commute
with each other, and let `Ω` be an algebraically closed extension of `F`. Then there are eigenvalues
`l k` of the matrices in `Ω` with the following property: if the polynomial
`X ^ n + ∑ i, a i * X ^ i` vanishes at `∑ k, x k • M k`, then it vanishes at `∑ k, x k * l k`. -/
theorem exists_eval_eq_zero_of_commute [IsAlgClosed Ω] [Nonempty κ]
    (hM : ∀ k k', M k * M k' = M k' * M k) :
    ∃ l : ι → Ω, (∀ k, Polynomial.aeval (l k) (M k).charpoly = 0) ∧
      ∀ (n : ℕ) (a : Fin n → F) (x : ι → F), matrixPoly M a x = 0 →
        (∑ k, algebraMap F Ω (x k) * l k) ^ n +
          ∑ i : Fin n, algebraMap F Ω (a i) * (∑ k, algebraMap F Ω (x k) * l k) ^ (i : ℕ) = 0 := by
  let R := Algebra.adjoin F (Set.range M)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin F (by
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ _
    exact hM k k')
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : Module.Finite F R := inferInstanceAs (Module.Finite F (Subalgebra.toSubmodule R))
  obtain ⟨π⟩ := nonempty_algHom_of_finite F R Ω
  let μ (k : ι) : R := ⟨M k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
  refine ⟨fun k => π (μ k), fun k => ?_, fun n a x h => ?_⟩
  · rw [Polynomial.aeval_algHom_apply]
    have h1 : Polynomial.aeval (μ k) (M k).charpoly = 0 := Subtype.ext (by
      refine (Polynomial.aeval_algHom_apply R.val (μ k) _).symm.trans ?_
      exact Matrix.aeval_self_charpoly (M k))
    rw [h1, map_zero]
  · let ξ : R := ∑ k, x k • μ k
    have h1 : ξ ^ n + ∑ i : Fin n, a i • ξ ^ (i : ℕ) = 0 := Subtype.ext (by
      have h2 : R.val ξ = ∑ k, x k • M k := by
        simp only [ξ, map_sum, map_smul]
        rfl
      change R.val (ξ ^ n + ∑ i : Fin n, a i • ξ ^ (i : ℕ)) = 0
      simp only [map_add, map_sum, map_smul, map_pow, h2]
      exact h)
    have h2 := congrArg π h1
    simp only [ξ, map_add, map_sum, map_smul, map_pow, map_zero] at h2
    simpa only [Algebra.smul_def] using h2

end Eigenvalues

/-! ### Definability -/

section Definability

open MvPolynomial

omit [DecidableEq κ] in
/-- It is a definable condition that a matrix with polynomial entries vanishes. -/
theorem definable_matrix_eq_zero {σ : Type*} (P : Matrix κ κ (MvPolynomial σ ℤ)) :
    ValuedFieldType.Definable.{w} fun F v => P.map (aeval v) = (0 : Matrix κ κ F.carrier) := by
  refine (UniformlyDefinableOver.forall_finite fun i : κ => .forall_finite fun j : κ =>
    ValuedFieldType.definable_valuation_le (P i j) 0).congr fun F v => ?_
  rw [← Matrix.ext_iff]
  simp

/-- The equation `matrixPoly M a x = 0` is a definable condition. -/
theorem definable_matrixPoly {σ : Type*} (M : ι → Matrix κ κ (MvPolynomial σ ℤ))
    (a : Fin n → MvPolynomial σ ℤ) (x : ι → MvPolynomial σ ℤ) :
    ValuedFieldType.Definable.{w} fun F v => matrixPoly (fun k => (M k).map (aeval v))
      (fun i => aeval v (a i)) (fun k => aeval v (x k)) = (0 : Matrix κ κ F.carrier) :=
  (definable_matrix_eq_zero (matrixPoly M a x)).congr fun F v => by
    have h1 := map_matrixPoly (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] F.carrier).toRingHom M a x
    exact iff_of_eq (congrArg (· = (0 : Matrix κ κ F.carrier)) h1)

/-- **Definable conditions in elementary subfields.** A definable condition holds for a tuple in an
elementary subfield if and only if it holds in the large field. -/
theorem IsElementarySubfield.definable_iff {U : Type w} [Field U] {W : ValuationSubring U}
    {A₁ : Subfield U} (hA : IsElementarySubfield W A₁) {α : Type*}
    {P : ∀ F : ValuedFieldType.{w}, (α → F.carrier) → Prop} (hP : ValuedFieldType.Definable P)
    (x : α → A₁) : P ⟨A₁, W.comap A₁.subtype⟩ x ↔ P ⟨U, W⟩ (A₁.subtype ∘ x) := by
  obtain ⟨φ, hφ⟩ := hP
  have key (F : ValuedFieldType.{w}) (y : α → F.carrier) :
      (φ.relabel (Sum.elim id Empty.elim)).Realize y ↔ P F y := by
    refine Iff.trans ?_ (hφ F y)
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg φ.Realize (funext ?_))
    rintro (z | z)
    · rfl
    · exact z.elim
  refine ((key ⟨A₁, W.comap A₁.subtype⟩ x).symm.trans ?_).trans (key ⟨U, W⟩ (A₁.subtype ∘ x))
  exact hA.realize_iff _ x

end Definability

end P0086.Tame
