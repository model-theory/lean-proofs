module

public import Formalized.P0109.General.Compact.Circle
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Characters of commutative groups of isometries

Let `F` be a real closed field, and let `V` be a finite-dimensional vector space over `F` with a
positive definite scalar product. Let `T` be a commutative group of isometries of `V`. Then `T` has
finitely many homomorphisms to the circle over `F` such that only the identity is in all kernels
(`exists_characters`). They are given by linear functionals on the space of the endomorphisms of
`V`. So they are definable if `T` is.

The homomorphisms are the restrictions of the algebra homomorphisms from the commutative algebra
`F[T] ⊆ End V` to the algebraically closed field `F[i]`.
-/

@[expose] public section

open Set
open scoped TauCeti.RealClosure QuadraticAlgebra

namespace P0109.General

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {V : Type*} [AddCommGroup V] [Module F V]

section Algebra

variable {A : Type*} [CommRing A] [Algebra F A] [Module.Finite F A]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- An element of a finite-dimensional commutative algebra that is sent to `0` by all homomorphisms
to `F[i]` is nilpotent. -/
theorem isNilpotent_of_forall_algHom {x : A}
    (h : ∀ χ : A →ₐ[F] QuadraticAlgebra F (-1) 0, χ x = 0) : IsNilpotent x := by
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  refine nilpotent_iff_mem_prime.2 fun J hJ => ?_
  have hJ' : J.IsMaximal := inferInstance
  let := Ideal.Quotient.field J
  let ψ : A ⧸ J →ₐ[F] QuadraticAlgebra F (-1) 0 := IsAlgClosed.lift
  have h₁ : ψ (Ideal.Quotient.mk J x) = 0 := h (ψ.comp (Ideal.Quotient.mkₐ F J))
  rw [map_eq_zero] at h₁
  exact Ideal.Quotient.eq_zero_iff_mem.1 h₁

end Algebra

section Isometry

variable {B : LinearMap.BilinForm F V} (hsymm : ∀ x y, B x y = B y x)
  (hpos : ∀ x, x ≠ 0 → 0 < B x x) {g : Module.End F V} (hg : ∀ x y, B (g x) (g y) = B x y)

include hpos hg in
omit [IsStrictOrderedRing F] [IsRealClosed F] in
/-- An isometry `g` such that `g - 1` is nilpotent is the identity. -/
theorem eq_one_of_isNilpotent_sub_one (h : IsNilpotent (g - 1)) : g = 1 := by
  have h₁ : ∀ u, (g - 1) ((g - 1) u) = 0 → (g - 1) u = 0 := fun u hu => by
    by_contra hne
    set w := (g - 1) u with hw
    have h₂ : g w = w := sub_eq_zero.1 hu
    have h₃ : B w w = 0 := by
      have h₄ : B w w = B (g u) w - B u w := by
        conv_lhs => rw [hw]
        change B (g u - u) w = _
        rw [map_sub, LinearMap.sub_apply]
      have h₅ : B (g u) w = B u w := by
        conv_lhs => rw [← h₂]
        exact hg u w
      rw [h₄, h₅, sub_self]
    exact (hpos w hne).ne' h₃
  obtain ⟨k, hk⟩ := h
  have h₂ : ∀ k : ℕ, (g - 1) ^ (k + 1) = 0 → g - 1 = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      refine ih (LinearMap.ext fun u => ?_)
      rw [pow_succ']
      refine h₁ _ ?_
      have h₃ := LinearMap.congr_fun hk u
      rwa [pow_succ', pow_succ'] at h₃
  refine sub_eq_zero.1 (h₂ k ?_)
  rw [pow_succ, hk, zero_mul]

include hsymm hpos hg in
omit [IsRealClosed F] in
/-- The complex eigenvalues of an isometry have absolute value `1`. -/
theorem sq_add_sq_eq_one {a b : F} {v : V} (hv : v ≠ 0)
    (h : g (g v) - (2 * a) • g v + (a ^ 2 + b ^ 2) • v = 0) : a ^ 2 + b ^ 2 = 1 := by
  set N := a ^ 2 + b ^ 2 with hN
  have h₁ : g (g v) = (2 * a) • g v - N • v := by
    rw [← sub_eq_zero, ← h]
    abel
  have hp := hpos v hv
  set p := B v v
  set c := B (g v) v
  have h₂ : c = 2 * a * p - N * c := by
    have h₃ : B (g (g v)) (g v) = c := hg _ _
    rw [h₁, map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hg, smul_eq_mul, smul_eq_mul, hsymm v (g v)] at h₃
    exact h₃.symm
  have h₄ : p = 4 * a ^ 2 * p - 4 * a * N * c + N ^ 2 * p := by
    have h₃ : B (g (g v)) (g (g v)) = p := (hg _ _).trans (hg _ _)
    rw [h₁] at h₃
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h₃
    rw [hg, hsymm v (g v)] at h₃
    linear_combination -h₃
  have h₅ : p * ((1 - N) * ((1 + N) ^ 2 - 4 * a ^ 2)) = 0 := by
    linear_combination (1 + N) * h₄ - 4 * a * N * h₂
  have h₆ := (mul_eq_zero.1 h₅).resolve_left hp.ne'
  obtain h₇ | h₇ := mul_eq_zero.1 h₆
  · linear_combination -h₇
  · -- Then `a = 1` or `a = -1`, and `b = 0`.
    have h₈ : ((a - 1) ^ 2 + b ^ 2) * ((a + 1) ^ 2 + b ^ 2) = 0 := by
      rw [← h₇, hN]
      ring
    obtain h₉ | h₉ := mul_eq_zero.1 h₈
    · have hb : b = 0 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
      have ha : a = 1 := by nlinarith [sq_nonneg (a - 1), sq_nonneg b]
      rw [hN, ha, hb]
      ring
    · have hb : b = 0 := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
      have ha : a = -1 := by nlinarith [sq_nonneg (a + 1), sq_nonneg b]
      rw [hN, ha, hb]
      ring

end Isometry

/-- **Characters.** Let `T` be a commutative group that acts faithfully by isometries on a
finite-dimensional vector space `V` with a positive definite scalar product, over a real closed
field `F`. There are finitely many homomorphisms `χ i` from `T` to the circle over `F` that together
are injective. The real part and the imaginary part of `χ i t` are given by linear functionals of
the endomorphism `ρ t`. -/
theorem exists_characters [Module.Finite F V] {B : LinearMap.BilinForm F V}
    (hsymm : ∀ x y, B x y = B y x) (hpos : ∀ x, x ≠ 0 → 0 < B x x) {T : Type*} [CommGroup T]
    (ρ : T →* Module.End F V) (hinj : Function.Injective ρ)
    (hB : ∀ t x y, B (ρ t x) (ρ t y) = B x y) :
    ∃ (n : ℕ) (χ : Fin n → T →* Circle F) (l l' : Fin n → Module.Dual F (Module.End F V)),
      (∀ i t, (χ i t : QuadraticAlgebra F (-1) 0).re = l i (ρ t) ∧
        (χ i t : QuadraticAlgebra F (-1) 0).im = l' i (ρ t)) ∧
      ∀ t, (∀ i, χ i t = 1) → t = 1 := by
  -- The commutative algebra that is generated by the group.
  let R := Algebra.adjoin F (range ρ)
  have hcomm : IsMulCommutative R := Algebra.isMulCommutative_adjoin F (by
    rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ -
    rw [commute_iff_eq, ← map_mul, ← map_mul, mul_comm])
  let : CommRing R := { (inferInstance : Ring R) with
    mul_comm := fun a b => hcomm.is_comm.comm a b }
  let ρ' : T →* R := ρ.codRestrict R fun t => Algebra.subset_adjoin (mem_range_self t)
  -- An injective element of the algebra is not in the kernel of a homomorphism to `F[i]`.
  have hker : ∀ (χ : R →ₐ[F] QuadraticAlgebra F (-1) 0) (w : R), χ w = 0 →
      ∃ v, v ≠ 0 ∧ (w : Module.End F V) v = 0 := fun χ w hw => by
    by_contra hne
    push Not at hne
    have h₁ : Function.Injective (LinearMap.mulLeft F w) := by
      refine (injective_iff_map_eq_zero _).2 fun r hr => Subtype.ext (LinearMap.ext fun v => ?_)
      by_contra hv
      exact hne _ hv (LinearMap.congr_fun (congrArg Subtype.val hr) v)
    obtain ⟨r, hr⟩ := LinearMap.injective_iff_surjective.1 h₁ 1
    have h₂ := congrArg χ hr
    rw [LinearMap.mulLeft_apply, map_mul, hw, zero_mul, map_one] at h₂
    exact zero_ne_one h₂
  -- The values on the group are in the circle.
  have hmem : ∀ (χ : R →ₐ[F] QuadraticAlgebra F (-1) 0) (t : T),
      χ (ρ' t) ∈ unitary (QuadraticAlgebra F (-1) 0) := fun χ t => by
    set z := χ (ρ' t) with hz
    let w : R := ρ' t * ρ' t - (2 * z.re) • ρ' t + (z.re ^ 2 + z.im ^ 2) • 1
    have hw : χ w = 0 := by
      have h₁ : χ w = z * z - (2 * z.re) • z + (z.re ^ 2 + z.im ^ 2) • 1 := by
        simp only [w, map_add, map_sub, map_mul, map_smul, map_one, hz]
      rw [h₁]
      ext
      · simp
        ring
      · simp
        ring
    obtain ⟨v, hv, hv'⟩ := hker χ w hw
    exact mem_circle_iff.2 (sq_add_sq_eq_one hsymm hpos (hB t) hv hv')
  let char (χ : R →ₐ[F] QuadraticAlgebra F (-1) 0) : T →* Circle F :=
    ((χ : R →* QuadraticAlgebra F (-1) 0).comp ρ').codRestrict _ (hmem χ)
  -- A linear functional of the algebra extends to all endomorphisms.
  have hext : ∀ l : R →ₗ[F] F, ∃ l' : Module.Dual F (Module.End F V), ∀ t, l (ρ' t) = l' (ρ t) :=
    fun l => by
      obtain ⟨l', hl'⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule R) l
      exact ⟨l', fun t => (LinearMap.congr_fun hl' (ρ' t)).symm⟩
  let re : QuadraticAlgebra F (-1) 0 →ₗ[F] F :=
    { toFun := QuadraticAlgebra.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let im : QuadraticAlgebra F (-1) 0 →ₗ[F] F :=
    { toFun := QuadraticAlgebra.im, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  choose l hl using fun χ : R →ₐ[F] QuadraticAlgebra F (-1) 0 => hext (re ∘ₗ χ.toLinearMap)
  choose l' hl' using fun χ : R →ₐ[F] QuadraticAlgebra F (-1) 0 => hext (im ∘ₗ χ.toLinearMap)
  have : Finite (R →ₐ[F] QuadraticAlgebra F (-1) 0) :=
    @Finite.of_fintype _ (minpoly.AlgHom.fintype F R (QuadraticAlgebra F (-1) 0))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (R →ₐ[F] QuadraticAlgebra F (-1) 0)
  refine ⟨n, fun i => char (e.symm i), fun i => l (e.symm i), fun i => l' (e.symm i),
    fun i t => ⟨hl _ t, hl' _ t⟩, fun t ht => hinj ?_⟩
  have h₁ : IsNilpotent (ρ' t - 1) := isNilpotent_of_forall_algHom fun χ => by
    have h₂ := congrArg Subtype.val (ht (e χ))
    simp only [Equiv.symm_apply_apply] at h₂
    rw [map_sub, map_one, sub_eq_zero]
    exact h₂
  rw [map_one]
  exact eq_one_of_isNilpotent_sub_one hpos (hB t) (h₁.map R.subtype)

end P0109.General
