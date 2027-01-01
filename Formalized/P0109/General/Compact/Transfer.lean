module

public import Formalized.P0109.General.Compact.Matrices
public import Mathlib.Algebra.Lie.Killing
public import TauCeti.Algebra.Lie.Hom
import Formalized.P0109.General.Compact.Real
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Trace

/-!
# Compact Lie algebras over real closed fields

Let `F` be a real closed field and let `𝔰` be a Lie algebra over `F` whose Killing form is negative
definite. We regard the negative of the Killing form as a scalar product. The automorphisms of `𝔰`
preserve it. The ball of radius `r` around `1` in the group `𝔰 ≃ₗ⁅F⁆ 𝔰` of all automorphisms, for
the operator norm, is called `killBall F 𝔰 r`.

The group of the automorphisms has the same first-order properties as a compact Lie group:

* `exists_groupData`: the local data of `P0109.Twist.GroupData`, which describe the twist moves;
* `exists_killBall_root`: the elements in a ball around `1` have roots of all orders;
* `exists_mem_killBall_ne_one`: every ball of positive rational radius has an element different
  from `1`.
-/

@[expose] public section

open Set Module
open scoped Matrix

namespace P0109.Twist

section Defs

variable {F : Type*} [Field F] [LinearOrder F] {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra F 𝔰]

/-- The open ball of radius `r` around `1` in the group of the automorphisms, for the operator norm
that belongs to the negative of the Killing form. -/
def killBall (F : Type*) [Field F] [LinearOrder F] (𝔰 : Type*) [LieRing 𝔰] [LieAlgebra F 𝔰]
    (r : F) : Set (𝔰 ≃ₗ⁅F⁆ 𝔰) :=
  {g | ∃ s, 0 ≤ s ∧ s < r ∧
    ∀ x, -killingForm F 𝔰 (g x - x) (g x - x) ≤ s ^ 2 * -killingForm F 𝔰 x x}

end Defs

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {𝔰 : Type*} [LieRing 𝔰] [LieAlgebra F 𝔰] [Module.Finite F 𝔰]

/-- There is a basis that is orthonormal for the negative of the Killing form. -/
theorem exists_orthonormal_basis (h : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0) :
    ∃ b : Basis (Fin (finrank F 𝔰)) F 𝔰,
      ∀ i j, killingForm F 𝔰 (b i) (b j) = -(1 : Matrix _ _ F) i j := by
  have : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := F) (V := 𝔰)
    (B := killingForm F 𝔰) (LieModule.traceForm_isSymm F 𝔰 𝔰)
  have h₁ : ∀ i, ∃ s : F, s ≠ 0 ∧ killingForm F 𝔰 (v i) (v i) = -(s * s) := fun i => by
    have h₂ := h (v i) (v.ne_zero i)
    obtain ⟨s, hs⟩ := IsRealClosed.nonneg_iff_isSquare.1 (neg_nonneg.2 h₂.le)
    refine ⟨s, ?_, by rw [← hs, neg_neg]⟩
    rintro rfl
    rw [mul_zero, neg_eq_zero] at hs
    exact h₂.ne hs
  choose s hs hs' using h₁
  refine ⟨v.isUnitSMul fun i => (inv_ne_zero (hs i)).isUnit, fun i j => ?_⟩
  rw [Basis.isUnitSMul_apply, Basis.isUnitSMul_apply, map_smul, map_smul, LinearMap.smul_apply]
  by_cases hij : i = j
  · subst hij
    rw [hs', Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul]
    field_simp [hs i]
  · rw [hv hij, Matrix.one_apply_ne hij, smul_zero, smul_zero, neg_zero]

/-! ### The table of a basis -/

section Table

variable {n : ℕ} (b : Basis (Fin n) F 𝔰)

/-- The table of the Lie algebra for a given basis. -/
noncomputable def basisTable (i : Fin n) : Matrix (Fin n) (Fin n) F :=
  LinearMap.toMatrix b b (LieAlgebra.ad F 𝔰 (b i))

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem tableAd_basisTable (x : 𝔰) :
    tableAd (basisTable b) (b.repr x) = LinearMap.toMatrix b b (LieAlgebra.ad F 𝔰 x) := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [tableAd, basisTable, map_sum, map_smul]

/-- The group homomorphism that sends an automorphism to its matrix. -/
noncomputable def matrixHom : (𝔰 ≃ₗ⁅F⁆ 𝔰) →* (Matrix (Fin n) (Fin n) F)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => LinearMap.toMatrix b b (g : 𝔰 →ₗ[F] 𝔰)
      map_one' := LinearMap.toMatrix_one b
      map_mul' := fun g h => LinearMap.toMatrix_comp b b b (g : 𝔰 →ₗ[F] 𝔰) (h : 𝔰 →ₗ[F] 𝔰) }

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem coe_matrixHom (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) : (matrixHom b g : Matrix (Fin n) (Fin n) F) =
    LinearMap.toMatrix b b (g : 𝔰 →ₗ[F] 𝔰) := rfl

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem matrixHom_mulVec (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) (x : 𝔰) :
    (matrixHom b g : Matrix (Fin n) (Fin n) F) *ᵥ b.repr x = b.repr (g x) :=
  LinearMap.toMatrix_mulVec_repr b b (g : 𝔰 →ₗ[F] 𝔰) x

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem matrixHom_injective : Function.Injective (matrixHom b) := fun g h hgh => by
  ext x
  refine b.repr.injective (DFunLike.coe_injective ?_)
  rw [← matrixHom_mulVec, ← matrixHom_mulVec, hgh]

omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
/-- The matrices of the automorphisms are the automorphisms of the table. -/
theorem map_matrixHom : (⊤ : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)).map (matrixHom b) = matAut (basisTable b) := by
  have hrepr : ∀ v : Fin n → F, ∃ x : 𝔰, ⇑(b.repr x) = v := fun v =>
    ⟨b.equivFun.symm v, b.equivFun.apply_symm_apply v⟩
  ext g
  constructor
  · rintro ⟨g, -, rfl⟩ v
    obtain ⟨x, rfl⟩ := hrepr v
    rw [matrixHom_mulVec, tableAd_basisTable, tableAd_basisTable, ← map_inv, coe_matrixHom,
      coe_matrixHom, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    congr 1
    ext y
    change ⁅g x, y⁆ = g ⁅x, g.symm y⁆
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
  · intro hg
    let e : 𝔰 ≃ₗ[F] 𝔰 := Matrix.toLinOfInv b b (Units.mul_inv g) (Units.inv_mul g)
    have he : ∀ x, b.repr (e x) = (g : Matrix (Fin n) (Fin n) F) *ᵥ b.repr x := fun x =>
      Matrix.repr_toLin b b (g : Matrix (Fin n) (Fin n) F) x
    have had : ∀ x y : 𝔰, ⇑(b.repr ⁅x, y⁆) = tableAd (basisTable b) (b.repr x) *ᵥ b.repr y :=
      fun x y => by
        rw [tableAd_basisTable, LinearMap.toMatrix_mulVec_repr]
        rfl
    have hlie : ∀ {x y : 𝔰}, e ⁅x, y⁆ = ⁅e x, e y⁆ := fun {x y} => by
      refine b.repr.injective (DFunLike.coe_injective ?_)
      rw [had, he, he, he, had, hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
        Units.inv_mul, mul_one]
    let g' : 𝔰 ≃ₗ⁅F⁆ 𝔰 :=
      { (e : 𝔰 →ₗ[F] 𝔰) with
        map_lie' := hlie
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv }
    refine ⟨g', Subgroup.mem_top _, Units.ext ?_⟩
    change LinearMap.toMatrix b b (e : 𝔰 →ₗ[F] 𝔰) = g
    exact LinearMap.toMatrix_toLin b b (g : Matrix (Fin n) (Fin n) F)

variable (hb : ∀ i j, killingForm F 𝔰 (b i) (b j) = -(1 : Matrix _ _ F) i j)

include hb in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
/-- In an orthonormal basis the scalar product is the standard scalar product. -/
theorem killingForm_eq_dotProduct (x y : 𝔰) :
    killingForm F 𝔰 x y = -(b.repr x ⬝ᵥ b.repr y) := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hb, dotProduct,
    smul_eq_mul, Matrix.one_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

include hb in
omit [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem isCompactTable_basisTable : IsCompactTable (basisTable b) := by
  have hrepr : ∀ v : Fin n → F, ∃ x : 𝔰, ⇑(b.repr x) = v := fun v =>
    ⟨b.equivFun.symm v, b.equivFun.apply_symm_apply v⟩
  have had : ∀ x y : 𝔰, tableAd (basisTable b) (b.repr x) *ᵥ b.repr y = ⇑(b.repr ⁅x, y⁆) :=
    fun x y => by
      rw [tableAd_basisTable, LinearMap.toMatrix_mulVec_repr]
      rfl
  refine ⟨fun v w => ?_, fun v w => ?_, fun v w => ?_⟩
  all_goals
    obtain ⟨x, rfl⟩ := hrepr v
    obtain ⟨y, rfl⟩ := hrepr w
  · rw [had, had, ← lie_skew, map_neg]
    rfl
  · rw [had, tableAd_basisTable, tableAd_basisTable, tableAd_basisTable, ← LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_mul, ← map_sub]
    exact congrArg _ (LinearMap.ext fun z => lie_lie x y z)
  · rw [tableAd_basisTable, tableAd_basisTable, ← LinearMap.toMatrix_mul,
      ← killingForm_eq_dotProduct b hb x y, killingForm_apply_apply,
      LinearMap.trace_eq_matrix_trace F b]
    rfl

include hb in
omit [IsStrictOrderedRing F] [IsRealClosed F] [Module.Finite F 𝔰] in
theorem preimage_matBall (r : F) : matrixHom b ⁻¹' matBall r = killBall F 𝔰 r := by
  have hrepr : ∀ v : Fin n → F, ∃ x : 𝔰, ⇑(b.repr x) = v := fun v =>
    ⟨b.equivFun.symm v, b.equivFun.apply_symm_apply v⟩
  ext g
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ => ?_
  have h : ∀ x : 𝔰, ((matrixHom b g : Matrix (Fin n) (Fin n) F) *ᵥ b.repr x - ⇑(b.repr x)) ⬝ᵥ
      ((matrixHom b g : Matrix (Fin n) (Fin n) F) *ᵥ b.repr x - ⇑(b.repr x)) =
        -killingForm F 𝔰 (g x - x) (g x - x) := fun x => by
    rw [matrixHom_mulVec, killingForm_eq_dotProduct b hb, neg_neg, map_sub]
    rfl
  have h' : ∀ x : 𝔰, ⇑(b.repr x) ⬝ᵥ ⇑(b.repr x) = -killingForm F 𝔰 x x := fun x => by
    rw [killingForm_eq_dotProduct b hb, neg_neg]
  constructor
  · intro hv x
    rw [← h, ← h']
    exact hv _
  · intro hx v
    obtain ⟨x, rfl⟩ := hrepr v
    rw [h, h']
    exact hx x

end Table

/-! ### The transferred statements -/

variable (h : ∀ x : 𝔰, x ≠ 0 → killingForm F 𝔰 x x < 0)

include h in
/-- **The local data over a real closed field.** The twist moves of the automorphism group of a Lie
algebra with negative definite Killing form act transitively near `1`, and the radii `ε` and `δ`
are rational. -/
theorem exists_groupData {m : ℕ} (hm : 0 < m) : ∃ (N : ℕ) (ε δ : ℚ), 0 < ε ∧ 0 < δ ∧
    GroupData (⊤ : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)) (killBall F 𝔰 (ε : F)) (killBall F 𝔰 (δ : F)) m N := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis h
  obtain ⟨J, hJ, hdata⟩ := hasGroupData_real (finrank F 𝔰) hm
  obtain ⟨j, hj⟩ := transfer_groupData F hdata _ (isCompactTable_basisTable b hb)
  refine ⟨j.1.1, j.1.2.1, j.1.2.2, (hJ _ j.2).1, (hJ _ j.2).2, ?_⟩
  rw [← map_matrixHom] at hj
  simpa only [preimage_matBall b hb] using hj.of_map (matrixHom_injective b)

include h in
/-- The automorphisms in a ball around `1` have roots of all orders that commute with everything
that commutes with the given automorphism. -/
theorem exists_killBall_root : ∃ r : ℚ, 0 < r ∧ ∀ g ∈ killBall F 𝔰 (r : F), ∀ m : ℕ, 0 < m →
    ∃ a, a ^ m = g ∧ ∀ k, Commute k g → Commute k a := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis h
  obtain ⟨r, hr, hroot⟩ := hasRoots_real (finrank F 𝔰)
  refine ⟨r, hr, fun g hg m hm => ?_⟩
  have hmem : ∀ k, matrixHom b k ∈ matAut (basisTable b) := fun k => by
    rw [← map_matrixHom]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top k)
  rw [← preimage_matBall b hb] at hg
  obtain ⟨a', ha', hag, hcomm⟩ := transfer_roots F (hroot m hm) _ (isCompactTable_basisTable b hb) _
    (hmem g) hg
  rw [← map_matrixHom] at ha'
  obtain ⟨a, -, rfl⟩ := ha'
  refine ⟨a, matrixHom_injective b (by rw [map_pow, hag]), fun k hk => ?_⟩
  have h₁ := (hcomm _ (hmem k) (hk.map (matrixHom b))).eq
  rw [← map_mul, ← map_mul] at h₁
  exact matrixHom_injective b h₁

include h in
/-- Every ball around `1` has an element different from `1`. -/
theorem exists_mem_killBall_ne_one [Nontrivial 𝔰] {r : ℚ} (hr : 0 < r) :
    ∃ g ∈ killBall F 𝔰 (r : F), g ≠ 1 := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis h
  obtain ⟨g', hg', hgr, hne⟩ := transfer_ne_one F (hasNeOne_real finrank_pos hr) _
    (isCompactTable_basisTable b hb)
  rw [← map_matrixHom] at hg'
  obtain ⟨g, -, rfl⟩ := hg'
  refine ⟨g, ?_, fun h => hne (by rw [h, map_one])⟩
  rw [← preimage_matBall b hb]
  exact hgr

end P0109.Twist
