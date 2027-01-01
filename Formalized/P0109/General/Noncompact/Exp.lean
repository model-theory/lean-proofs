module

public import Formalized.P0109.General.Noncompact.Eigen
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import TauCeti.Algebra.Lie.InnerAutomorphism
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Weights.Eigenvector

/-!
# Exponentials of nilpotent elements of a Lie algebra

Let `𝔰` be a finite-dimensional Lie algebra over a field `F` of characteristic zero. For an element
`x` such that `ad x` is nilpotent, `expAd F x` is the automorphism `exp (ad x)` of `𝔰`. For all
other elements, `expAd F x` is the identity.
-/

@[expose] public section

open Set Module

namespace P0109.Noncompact

variable {F 𝔰 : Type*} [Field F] [CharZero F] [LieRing 𝔰] [LieAlgebra F 𝔰]

open scoped Classical in
variable (F) in
/-- The automorphism `exp (ad x)` if `ad x` is nilpotent, and the identity otherwise. -/
noncomputable def expAd (x : 𝔰) : 𝔰 ≃ₗ⁅F⁆ 𝔰 :=
  if hx : IsNilpotent (LieAlgebra.ad F 𝔰 x) then
    letI := TauCeti.ratLieAlgebra F 𝔰
    TauCeti.expAd x hx.exists_pow_apply_eq_zero
  else 1

/-- The exponential series. -/
theorem expAd_apply {x : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)) {k : ℕ} {y : 𝔰}
    (hk : (LieAlgebra.ad F 𝔰 x ^ k) y = 0) :
    expAd F x y = ∑ i ∈ Finset.range k, (i.factorial : F)⁻¹ • (LieAlgebra.ad F 𝔰 x ^ i) y := by
  let := TauCeti.ratLieAlgebra F 𝔰
  rw [expAd, dite_eq_left hx, TauCeti.expAd_apply_eq_sum _ hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Rat.cast_smul_eq_qsmul F]
  simp

theorem expAd_of_not_isNilpotent {x : 𝔰} (hx : ¬ IsNilpotent (LieAlgebra.ad F 𝔰 x)) :
    expAd F x = 1 := dite_eq_right hx

theorem expAd_zero : expAd F (0 : 𝔰) = 1 := by
  ext y
  rw [expAd_apply (k := 1) (by simp) (by simp)]
  simp

/-- A subspace that is invariant under `ad x` is invariant under `exp (ad x)`. More precisely, one
has `exp (ad x) y - y ∈ p` if `[x, y] ∈ p`. -/
theorem expAd_sub_mem {x : 𝔰} {p : Submodule F 𝔰} (hp : ∀ y ∈ p, ⁅x, y⁆ ∈ p) {y : 𝔰}
    (hy : ⁅x, y⁆ ∈ p) : expAd F x y - y ∈ p := by
  by_cases hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)
  swap
  · rw [expAd_of_not_isNilpotent hx]
    simp
  obtain ⟨k, hk⟩ := hx.exists_pow_apply_eq_zero y
  have hk' : (LieAlgebra.ad F 𝔰 x ^ (k + 1)) y = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hk, map_zero]
  rw [expAd_apply hx hk', Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_smul,
    add_sub_cancel_right]
  refine sum_mem fun i hi => p.smul_mem _ ?_
  clear hi
  induction i with
  | zero => simpa using hy
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hp _ ih

theorem expAd_mem {x : 𝔰} {p : Submodule F 𝔰} (hp : ∀ y ∈ p, ⁅x, y⁆ ∈ p) {y : 𝔰}
    (hy : y ∈ p) : expAd F x y ∈ p := by
  simpa using add_mem (expAd_sub_mem hp (hp y hy)) hy

theorem expAd_sub_sub_mem {x : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)) {p : Submodule F 𝔰}
    (hp : ∀ y ∈ p, ⁅x, y⁆ ∈ p) {y : 𝔰} (hy : ⁅x, ⁅x, y⁆⁆ ∈ p) :
    expAd F x y - y - ⁅x, y⁆ ∈ p := by
  obtain ⟨k, hk⟩ := hx.exists_pow_apply_eq_zero y
  have hk' : (LieAlgebra.ad F 𝔰 x ^ (k + 1 + 1)) y = 0 := by
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, hk, map_zero, map_zero]
  rw [expAd_apply hx hk', Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_apply_eq_self, one_smul,
    add_sub_cancel_right, zero_add, Nat.factorial_one, pow_one, LieAlgebra.ad_apply]
  refine sum_mem fun i hi => p.smul_mem _ ?_
  clear hi
  induction i with
  | zero => simpa [pow_two] using hy
  | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hp _ ih

/-- The exponential is trivial on the elements that commute with `x`. -/
theorem expAd_apply_of_lie_eq_zero {x y : 𝔰} (hy : ⁅x, y⁆ = 0) : expAd F x y = y := by
  have h := expAd_sub_mem (F := F) (p := ⊥) (x := x) (y := y) (by simp) (by simpa using hy)
  rwa [Submodule.mem_bot, sub_eq_zero] at h

theorem expAd_apply_of_lie_lie_eq_zero {x y : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x))
    (hy : ⁅x, ⁅x, y⁆⁆ = 0) : expAd F x y = y + ⁅x, y⁆ := by
  have h := expAd_sub_sub_mem hx (p := ⊥) (y := y) (by simp) (by simpa using hy)
  rw [Submodule.mem_bot, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [h, add_comm]

theorem coe_expAd {x : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)) :
    letI := TauCeti.ratLieAlgebra F 𝔰
    ((expAd F x : 𝔰 ≃ₗ⁅F⁆ 𝔰) : 𝔰 → 𝔰) = IsNilpotent.exp (LieAlgebra.ad F 𝔰 x) := by
  let := TauCeti.ratLieAlgebra F 𝔰
  ext y
  rw [expAd, dite_eq_left hx, TauCeti.expAd_apply x hx y]

/-- The exponentials of commuting elements. -/
theorem expAd_add {x y : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x))
    (hy : IsNilpotent (LieAlgebra.ad F 𝔰 y)) (hxy : ⁅x, y⁆ = 0) :
    expAd F (x + y) = expAd F x * expAd F y := by
  let := TauCeti.ratLieAlgebra F 𝔰
  have hc : Commute (LieAlgebra.ad F 𝔰 x) (LieAlgebra.ad F 𝔰 y) := by
    refine LinearMap.ext fun z => ?_
    simp only [mul_apply_eq_comp, LieAlgebra.ad_apply]
    rw [leibniz_lie, hxy, zero_lie, zero_add]
  have h : IsNilpotent (LieAlgebra.ad F 𝔰 (x + y)) := by
    rw [map_add]
    exact hc.isNilpotent_add hx hy
  ext z
  rw [coe_expAd h, mul_apply_eq_comp, coe_expAd hx, coe_expAd hy, map_add,
    IsNilpotent.exp_add_of_commute hc hx hy, mul_apply_eq_comp]

omit [CharZero F] in
theorem isNilpotent_ad_smul {x : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)) (t : F) :
    IsNilpotent (LieAlgebra.ad F 𝔰 (t • x)) := by
  rw [map_smul]
  exact hx.smul t

/-- The inverse of `exp (ad x)` is `exp (ad (-x))`. -/
theorem expAd_neg (x : 𝔰) : expAd F (-x) = (expAd F x)⁻¹ := by
  by_cases hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)
  · have hx' : IsNilpotent (LieAlgebra.ad F 𝔰 (-x)) := by simpa using isNilpotent_ad_smul hx (-1)
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← expAd_add hx' hx (by simp), neg_add_cancel, expAd_zero]
  · have hx' : ¬ IsNilpotent (LieAlgebra.ad F 𝔰 (-x)) := fun h =>
      hx (by simpa using isNilpotent_ad_smul h (-1))
    rw [expAd_of_not_isNilpotent hx, expAd_of_not_isNilpotent hx', inv_one]

theorem expAd_nsmul {x : 𝔰} (hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)) (n : ℕ) :
    expAd F ((n : F) • x) = expAd F x ^ n := by
  induction n with
  | zero => simp [expAd_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, expAd_add (isNilpotent_ad_smul hx _) hx (by simp), ih,
      pow_succ]

/-- The exponentials have roots. So they lie in all subgroups of finite index. -/
theorem expAd_mem_of_finiteIndex (S : Subgroup (𝔰 ≃ₗ⁅F⁆ 𝔰)) [S.FiniteIndex] (x : 𝔰) :
    expAd F x ∈ S := by
  by_cases hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)
  · have hn : (S.index.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h := expAd_nsmul (isNilpotent_ad_smul hx (S.index.factorial : F)⁻¹) S.index.factorial
    rw [smul_inv_smul₀ hn] at h
    rw [h]
    exact Subgroup.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero _
      fun m hm hm' => Nat.dvd_factorial hm hm'
  · rw [expAd_of_not_isNilpotent hx]
    exact one_mem S

/-- Conjugation of an exponential by an automorphism. -/
theorem mul_expAd (g : 𝔰 ≃ₗ⁅F⁆ 𝔰) (x : 𝔰) : g * expAd F x = expAd F (g x) * g := by
  have h₀ : ∀ n y, (LieAlgebra.ad F 𝔰 (g x) ^ n) (g y) = g ((LieAlgebra.ad F 𝔰 x ^ n) y) := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  by_cases hx : IsNilpotent (LieAlgebra.ad F 𝔰 x)
  · have hx' : IsNilpotent (LieAlgebra.ad F 𝔰 (g x)) := (g.isNilpotent_ad_apply_iff x).2 hx
    ext y
    obtain ⟨k, hk⟩ := hx.exists_pow_apply_eq_zero y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, expAd_apply hx hk,
      expAd_apply hx' (by rw [h₀, hk, map_zero]), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h₀]
  · have hx' : ¬ IsNilpotent (LieAlgebra.ad F 𝔰 (g x)) := fun h =>
      hx ((g.isNilpotent_ad_apply_iff x).1 h)
    rw [expAd_of_not_isNilpotent hx, expAd_of_not_isNilpotent hx', mul_one, one_mul]

/-- Eigenvectors of `ad h` with eigenvalues `≠ 0` are nilpotent. -/
theorem isNilpotent_ad_of_mem_eig [Module.Finite F 𝔰] {h x : 𝔰} {c : F} (hc : c ≠ 0)
    (hx : x ∈ eig h {c}) : IsNilpotent (LieAlgebra.ad F 𝔰 x) := by
  have : HasUniqueDiv 𝔰 := .of_isTorsionFree F 𝔰
  refine TauCeti.isNilpotent_toEnd_of_mem_iSup_eigenspace_ad (R := F) (h := c⁻¹ • h)
    (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem one_pos ?_))
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, smul_lie, mem_eig_singleton.1 hx,
    inv_smul_smul₀ hc]
  simp

end P0109.Noncompact
