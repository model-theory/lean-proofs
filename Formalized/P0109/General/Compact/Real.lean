module

public import Formalized.P0109.General.Compact.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Compact Lie algebras over the real numbers, in terms of matrices

This file proves over `ℝ` the three statements that are transferred to all real closed fields in
`Formalized.P0109.General.Compact.Matrices`: `hasGroupData_real`, `hasRoots_real` and
`hasNeOne_real`. A table of matrices gives a bracket on the Euclidean space `ℝⁿ`
(`tableBracket`), and the first statement is `P0109.Twist.exists_uniform`.
-/

@[expose] public section

open NormedSpace TauCeti Filter Topology Set WithLp
open scoped RealInnerProductSpace Matrix

attribute [local instance] TauCeti.normedAlgebraRatOfReal

namespace P0109.Twist

variable {n : ℕ}

/-- The endomorphism of the Euclidean space that is given by a matrix. -/
noncomputable abbrev clm (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

/-- The bracket on the Euclidean space that is given by a table of matrices. -/
noncomputable def tableBracket (c : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => clm (tableAd c (ofLp x))
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        simp only [tableAd, ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        simp only [tableAd, ofLp_smul, Pi.smul_apply, smul_assoc, Finset.smul_sum] }

theorem tableBracket_apply (c : Fin n → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tableBracket c x = clm (tableAd c (ofLp x)) := rfl

theorem traceL_clm (A : Matrix (Fin n) (Fin n) ℝ) : traceL (clm A) = A.trace := by
  rw [traceL_apply, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]

theorem IsCompactTable.isCompactBracket {c : Fin n → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsCompactTable c) : IsCompactBracket (tableBracket c) where
  skew x y := by
    refine WithLp.ofLp_injective 2 ?_
    exact hc.skew _ _
  jacobi x y := by
    rw [tableBracket_apply, tableBracket_apply, tableBracket_apply, ← map_mul, ← map_mul, ← map_sub]
    exact congrArg clm (hc.jacobi _ _)
  trace x y := by
    rw [tableBracket_apply, tableBracket_apply, ← map_mul, traceL_clm, hc.trace]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Invertible matrices as invertible endomorphisms of the Euclidean space. -/
noncomputable def unitsClm : (Matrix (Fin n) (Fin n) ℝ)ˣ ≃*
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
  Units.mapEquiv (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) : _ ≃* _)

theorem coe_unitsClm (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    (unitsClm g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = clm g := rfl

theorem unitsClm_mem {c : Fin n → Matrix (Fin n) (Fin n) ℝ} {g : (Matrix (Fin n) (Fin n) ℝ)ˣ} :
    unitsClm g ∈ autGroup (tableBracket c) ↔ g ∈ matAut c := by
  rw [mem_autGroup, mem_matAut]
  have h : ∀ y : EuclideanSpace ℝ (Fin n), tableBracket c ((unitsClm g : EuclideanSpace ℝ (Fin n)
      →L[ℝ] EuclideanSpace ℝ (Fin n)) y) = (unitsClm g : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) * tableBracket c y * ((unitsClm g)⁻¹ : (EuclideanSpace ℝ (Fin n)
          →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ) ↔
      tableAd c ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ ofLp y) =
        (g : Matrix (Fin n) (Fin n) ℝ) * tableAd c (ofLp y) *
          (g⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) := fun y => by
    rw [← map_inv, coe_unitsClm, coe_unitsClm, tableBracket_apply, tableBracket_apply, ← map_mul,
      ← map_mul]
    exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).injective.eq_iff
  exact ⟨fun h' v => (h (toLp 2 v)).1 (h' _), fun h' y => (h y).2 (h' _)⟩

theorem map_matAut (c : Fin n → Matrix (Fin n) (Fin n) ℝ) :
    (matAut c).map (unitsClm (n := n)).toMonoidHom = autGroup (tableBracket c) := by
  ext g
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact unitsClm_mem.2 hg
  · intro hg
    refine ⟨unitsClm.symm g, unitsClm_mem.1 ?_, ?_⟩
    · rwa [unitsClm.apply_symm_apply]
    · exact unitsClm.apply_symm_apply g

/-- The ball in the group of matrices is the ball for the operator norm. -/
theorem mem_matBall_iff {r : ℝ} {g : (Matrix (Fin n) (Fin n) ℝ)ˣ} :
    g ∈ matBall r ↔ ‖(unitsClm g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖
      < r := by
  have h : ∀ v : Fin n → ℝ, ‖(clm (g : Matrix (Fin n) (Fin n) ℝ) - 1) (toLp 2 v)‖ ^ 2 =
      ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - v) ⬝ᵥ ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v - v) :=
    fun v => by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rfl
  have h' : ∀ v : Fin n → ℝ, ‖toLp 2 v‖ ^ 2 = v ⬝ᵥ v := fun v => by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [coe_unitsClm]
  constructor
  · rintro ⟨s, hs, hsr, hv⟩
    refine (ContinuousLinearMap.opNorm_le_bound _ hs fun v => ?_).trans_lt hsr
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow]
    have h₁ := hv (ofLp v)
    rw [← h, ← h'] at h₁
    exact h₁
  · intro hr
    refine ⟨_, norm_nonneg _, hr, fun v => ?_⟩
    rw [← h, ← h', ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2

/-! ### The three statements -/

/-- The uniform local data for all compact Lie algebras, in terms of matrices. -/
theorem hasGroupData_real (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ J : Finset (ℕ × ℚ × ℚ), (∀ j ∈ J, 0 < j.2.1 ∧ 0 < j.2.2) ∧ HasGroupData ℝ n m J := by
  obtain ⟨J, hJ, h⟩ := exists_uniform (EuclideanSpace ℝ (Fin n)) hm
  refine ⟨J, hJ, fun c hc => ?_⟩
  obtain ⟨j, hj, h⟩ := h _ hc.isCompactBracket
  refine ⟨⟨j, hj⟩, ?_⟩
  have h₁ : GroupData ((matAut c).map (unitsClm (n := n)).toMonoidHom)
      {g | ‖(g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖ < j.2.1}
      {g | ‖(g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖ < j.2.2} m j.1 := by
    rw [map_matAut]
    exact h
  have h₂ : ∀ r : ℚ, matBall (n := n) (r : ℝ) = (unitsClm (n := n)).toMonoidHom ⁻¹'
      {g | ‖(g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) - 1‖ < r} :=
    fun r => ext fun g => mem_matBall_iff
  rw [h₂, h₂]
  exact h₁.of_map unitsClm.injective

/-- Automorphisms near `1` have roots that commute with everything that commutes with the given
automorphism. The neighbourhood does not depend on the bracket or on the exponent. -/
theorem exists_root {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ r : ℚ, 0 < r ∧ ∀ c : V →L[ℝ] V →L[ℝ] V, IsCompactBracket c →
      ∀ g ∈ autGroup c, ‖(g : V →L[ℝ] V) - 1‖ < r → ∀ m : ℕ, 0 < m →
        ∃ a ∈ autGroup c, a ^ m = g ∧ ∀ h ∈ autGroup c, Commute h g → Commute h a := by
  obtain ⟨ε, hε, h₁⟩ := Metric.eventually_nhds_iff.1 (eventually_eq_expUnit (V := V))
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
  refine ⟨r, by exact_mod_cast hr, fun c hc g hg hgr m hm => ?_⟩
  set w := grad c (log (g : V →L[ℝ] V)) with hw
  have hgw : expUnit (c w) = g := h₁ (by
    rw [dist_eq_norm]
    exact hgr.trans hrε) c g rfl hc hg
  refine ⟨expUnit (((1 : ℝ) / m) • c w), ?_, by rw [expUnit_div_pow hm, one_smul, hgw],
    fun h hh hhg => ?_⟩
  · rw [← map_smul]
    exact hc.expUnit_mem _
  · -- The vector `w` is fixed by `h`.
    have h₂ : Commute (h : V →L[ℝ] V) (log (g : V →L[ℝ] V)) :=
      Commute.log_right (by
        have h₃ := congrArg (Units.val) hhg.eq
        exact h₃)
    have h₃ : (h : V →L[ℝ] V) w = w := by
      rw [hw, ← hc.grad_conj hh, h₂.eq, mul_assoc, Units.mul_inv, mul_one]
    have h₄ : (h : V →L[ℝ] V) * c w = c w * h := by
      have h₅ := hh w
      rw [h₃] at h₅
      have h₆ := congrArg (fun X => X * (h : V →L[ℝ] V)) h₅
      simp only [mul_assoc, Units.inv_mul, mul_one] at h₆
      exact h₆.symm
    have h₅ : Commute (h : V →L[ℝ] V) (((1 : ℝ) / m) • c w) := Commute.smul_right h₄ _
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, expUnit_coe]
    exact h₅.exp_right

theorem hasRoots_real (n : ℕ) : ∃ r : ℚ, 0 < r ∧ ∀ m : ℕ, 0 < m → HasRoots ℝ n m r := by
  obtain ⟨r, hr, h⟩ := exists_root (V := EuclideanSpace ℝ (Fin n))
  refine ⟨r, hr, fun m hm c hc g hg hgr => ?_⟩
  obtain ⟨a, ha, hag, h'⟩ := h _ hc.isCompactBracket (unitsClm g) (unitsClm_mem.2 hg)
    (mem_matBall_iff.1 hgr) m hm
  refine ⟨unitsClm.symm a, unitsClm_mem.1 ?_, ?_, fun k hk hkg => ?_⟩
  · rwa [unitsClm.apply_symm_apply]
  · rw [← map_pow, hag, unitsClm.symm_apply_apply]
  · have h₁ := h' (unitsClm k) (unitsClm_mem.2 hk) (hkg.map unitsClm)
    have h₂ := h₁.map unitsClm.symm
    rwa [unitsClm.symm_apply_apply] at h₂

/-- Exponentials near `1` that are different from `1`. -/
theorem exists_expUnit_ne_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : V →L[ℝ] V} (hX : X ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, ‖(expUnit (t • X) : V →L[ℝ] V) - 1‖ < r ∧ expUnit (t • X) ≠ 1 := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, ‖t • X‖ < Real.log 2 ∧ ‖(expUnit (t • X) : V →L[ℝ] V) - 1‖ < r := by
    have h₂ : Continuous fun t : ℝ => ‖t • X‖ := by fun_prop
    have h₃ : Continuous fun t : ℝ => ‖(expUnit (t • X) : V →L[ℝ] V) - 1‖ := by
      simp only [expUnit_coe]
      have h₄ : Continuous fun t : ℝ => exp (t • X) := exp_continuous.comp (by fun_prop)
      fun_prop
    refine (h₂.tendsto 0).eventually_lt_const ?_ |>.and ((h₃.tendsto 0).eventually_lt_const ?_)
    · rw [zero_smul, norm_zero]
      exact Real.log_pos one_lt_two
    · rwa [zero_smul, expUnit_zero, Units.val_one, sub_self, norm_zero]
  obtain ⟨t, ⟨h₂, h₃⟩, ht⟩ := ((h₁.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ ({0}ᶜ : Set ℝ))).exists
  refine ⟨t, h₃, fun h₄ => ?_⟩
  have h₅ := log_exp_of_norm_lt_log_two h₂
  rw [← expUnit_coe, h₄, Units.val_one, log_one, eq_comm, smul_eq_zero] at h₅
  exact h₅.elim ht hX

theorem hasNeOne_real {n : ℕ} (hn : 0 < n) {r : ℚ} (hr : 0 < r) : HasNeOne ℝ n r := by
  intro c hc
  have hc' := hc.isCompactBracket
  let w : EuclideanSpace ℝ (Fin n) := toLp 2 fun _ => 1
  have hw : tableBracket c w ≠ 0 := fun h => by
    have h₁ := hc'.trace w w
    rw [h, zero_mul, map_zero, eq_comm, neg_eq_zero, inner_self_eq_zero] at h₁
    have h₂ := congrFun (congrArg ofLp h₁) ⟨0, hn⟩
    exact one_ne_zero h₂
  obtain ⟨t, h₁, h₂⟩ := exists_expUnit_ne_one hw (r := r) (by exact_mod_cast hr)
  refine ⟨unitsClm.symm (expUnit (t • tableBracket c w)), unitsClm_mem.1 ?_,
    mem_matBall_iff.2 ?_, fun h => h₂ ?_⟩
  · rw [unitsClm.apply_symm_apply, ← map_smul]
    exact hc'.expUnit_mem _
  · rwa [unitsClm.apply_symm_apply]
  · rw [← unitsClm.apply_symm_apply (expUnit (t • tableBracket c w)), h, map_one]

end P0109.Twist
