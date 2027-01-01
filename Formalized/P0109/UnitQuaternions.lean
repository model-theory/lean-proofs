module

public import Formalized.Common.CentralExtension
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Ring.Semireal.Defs
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.FieldTheory.IsRealClosed.Basic
import Formalized.P0109.Criterion
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Quaternion.NormForm
import TauCeti.FieldTheory.RealClosure.AlgebraicClosed

/-!
# Central extensions of the group of unit quaternions

Let `F` be a field. We write `Sp(1,F)` for the group `unitary ℍ[F]` of all unit quaternions, that
is, of all quaternions `x` over `F` with `x x̄ = 1`. This file proves that a central extension of
`Sp(1,F)` splits as soon as commuting elements have commuting lifts. We only need that `F` is
formally real (Mathlib's `IsSemireal F`, that is, `-1` is not a sum of squares) and *Pythagorean*,
that is, that every sum of two squares is a square. Real closed fields and, more generally, all
ordered fields in which every positive element is a square have these properties
(`P0109.isSquare_sq_add_sq`, `P0109.isSquare_sq_add_sq_of_nonneg`).

An *imaginary unit* is a unit quaternion `v` with real part `0`, and then `v² = -1`. For every
imaginary unit `v`, the elements `a + b v` with `a, b ∈ F` and `a² + b² = 1` form a subgroup
`P0109.circle v` of `Sp(1,F)`. We call these subgroups *circles*. They are isomorphic to the group
`P0109.CircleGroup F` of all elements of norm `1` in `F(i)`. Any two commuting unit quaternions lie
in a common circle (`P0109.exists_mem_circle_of_commute`).

## Main results

* `P0109.IsMild`: an extension of `Sp(1,F)` is *mild* if the preimage of every circle is
  commutative. This means that commuting elements have commuting lifts
  (`P0109.isMild_iff_hasCommutingLifts`).
* `P0109.nonempty_splitting_iff_hasCommutingLifts`: a central extension of `Sp(1,F)` splits if and
  only if commuting elements have commuting lifts, that is, if and only if it is mild. The kernel is
  arbitrary. This is Lemma 4.2 in version 1 of the paper, for more general fields.
* `P0109.nonempty_splitting_of_forall_monoidHom_eq_one`: if the circle group has only trivial
  homomorphisms to the kernel, then every central extension of `Sp(1,F)` with this kernel is mild
  (`P0109.isMild_of_forall_monoidHom_eq_one`), and so it splits.
* `P0109.subsingleton_splitting`: there is at most one splitting, because every element of `Sp(1,F)`
  is a commutator (`P0109.exists_commutatorElement_eq`).
* `P0109.exists_pow_eq`, `P0109.exists_sq_eq`: the circle group of a real closed field is divisible,
  and the circle group of a formally real Pythagorean field is divisible by two. Hence, over a real
  closed field, every unit quaternion is an `n`-th power for all `n ≠ 0`
  (`P0109.exists_unitary_pow_eq`).

## The proof

The proof in version 1 of the paper compares the lifts of the edges of a triangle on the
three-dimensional sphere. Here is a shorter one. We apply the criterion
`P0109.nonempty_splitting_of_factorizations` to the set `C` of all imaginary units.

* For all `x` and `y` in `Sp(1,F)` there is an imaginary unit `w` that is orthogonal to the
  imaginary parts of `x` and `y`. Then `x w⁻¹` and `w y` are imaginary units
  (`P0109.exists_common_imaginaryUnit`).
* Let `u v = u' v'`, where all four elements are imaginary units. If `u' ≠ -u`, then
  `(1 - u' u) u = u + u' = u' (1 - u' u)`, and the quaternion `1 - u' u` commutes with `u v`. We
  divide it by its norm. If `u' = -u`, then we take an imaginary unit that is orthogonal to `u` and
  to `v` (`P0109.exists_conj_imaginaryUnit`).
-/

@[expose] public section

open scoped Quaternion commutatorElement

namespace P0109

/-! ### Fields in which sums of squares are squares -/

section Field

variable {F : Type*} [Field F]

/-- If `a² + s = 0` in a formally real field, where `s` is a sum of squares, then `a = 0`. -/
theorem eq_zero_of_mul_self_add_eq_zero [IsSemireal F] {a s : F} (hs : IsSumSq s)
    (h : a * a + s = 0) : a = 0 := by
  by_contra ha
  refine (IsSumSq.mul (IsSumSq.mul_self a⁻¹) hs).one_add_ne_zero ?_
  field_simp
  linear_combination h

/-- In a formally real field, if a power of `a² + b²` is `1`, then `a² + b² = 1`. -/
theorem sq_add_sq_eq_one_of_pow_eq_one [IsSemireal F] {a b : F} {n : ℕ} (hn : n ≠ 0)
    (h : (a ^ 2 + b ^ 2) ^ n = 1) : a ^ 2 + b ^ 2 = 1 := by
  have h1 : ∀ i : ℕ, IsSumSq ((a ^ 2 + b ^ 2) ^ i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, sq, sq]
      exact IsSumSq.mul (by simpa only [sq] using ih)
        ((IsSumSq.mul_self a).add (IsSumSq.mul_self b))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h2 := geom_sum_mul (a ^ 2 + b ^ 2) (m + 1)
  rw [Nat.succ_eq_add_one] at h
  rw [h, sub_self, mul_eq_zero, sub_eq_zero, Finset.sum_range_succ'] at h2
  refine h2.resolve_left ?_
  rw [pow_zero, add_comm]
  exact (IsSumSq.sum fun i _ => h1 (i + 1)).one_add_ne_zero

/-- Let `F` be a formally real field such that for every `a ∈ F` one of the elements `a` and `-a` is
a square. Then every sum of two squares is a square. -/
theorem isSquare_sq_add_sq_of_isSquare_or [IsSemireal F]
    (hF : ∀ a : F, IsSquare a ∨ IsSquare (-a)) (a b : F) : IsSquare (a ^ 2 + b ^ 2) := by
  rcases hF (a ^ 2 + b ^ 2) with h | ⟨c, hc⟩
  · exact h
  · have h1 : a = 0 := eq_zero_of_mul_self_add_eq_zero (s := b * b + c * c)
      ((IsSumSq.mul_self b).add (IsSumSq.mul_self c)) (by linear_combination -hc)
    have h2 : b = 0 := eq_zero_of_mul_self_add_eq_zero (s := a * a + c * c)
      ((IsSumSq.mul_self a).add (IsSumSq.mul_self c)) (by linear_combination -hc)
    simp [h1, h2]

/-- In a real closed field, every sum of two squares is a square. -/
theorem isSquare_sq_add_sq [IsRealClosed F] (a b : F) : IsSquare (a ^ 2 + b ^ 2) :=
  isSquare_sq_add_sq_of_isSquare_or IsRealClosed.isSquare_or_isSquare_neg a b

/-- In an ordered field in which every nonnegative element is a square, every sum of two squares is
a square. -/
theorem isSquare_sq_add_sq_of_nonneg [LinearOrder F] [IsStrictOrderedRing F]
    (hF : ∀ a : F, 0 ≤ a → IsSquare a) (a b : F) : IsSquare (a ^ 2 + b ^ 2) :=
  hF _ (by positivity)

end Field

variable {F : Type*} [Field F]

/-! ### Unit quaternions -/

/-- A nonzero quaternion over a formally real field has a nonzero norm. -/
theorem normSq_ne_zero [IsSemireal F] {q : ℍ[F]} (hq : q ≠ 0) : Quaternion.normSq q ≠ 0 := by
  intro h
  rw [Quaternion.normSq_def'] at h
  have h1 : ∀ a b c d : F, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 → a = 0 := by
    intro a b c d h
    refine eq_zero_of_mul_self_add_eq_zero (s := b * b + c * c + d * d) ?_ (by
      linear_combination h)
    exact ((IsSumSq.mul_self b).add (IsSumSq.mul_self c)).add (IsSumSq.mul_self d)
  refine hq (Quaternion.ext _ _ ?_ ?_ ?_ ?_)
  · exact h1 _ _ _ _ h
  · exact h1 q.imI q.re q.imJ q.imK (by linear_combination h)
  · exact h1 q.imJ q.re q.imI q.imK (by linear_combination h)
  · exact h1 q.imK q.re q.imI q.imJ (by linear_combination h)

theorem normSq_coe (x : unitary ℍ[F]) : Quaternion.normSq (x : ℍ[F]) = 1 :=
  (Quaternion.mem_unitary_iff_normSq_eq_one _).1 x.2

theorem coe_inv (x : unitary ℍ[F]) : ((x⁻¹ : unitary ℍ[F]) : ℍ[F]) = star (x : ℍ[F]) :=
  rfl

/-- Over a formally real Pythagorean field, every nonzero quaternion is a multiple of a unit
quaternion. -/
theorem exists_eq_smul_unitary [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    {q : ℍ[F]} (hq : q ≠ 0) : ∃ (r : F) (x : unitary ℍ[F]), r ≠ 0 ∧ q = r • (x : ℍ[F]) := by
  obtain ⟨s, hs⟩ := hF q.re q.imI
  obtain ⟨t, ht⟩ := hF q.imJ q.imK
  obtain ⟨r, hr⟩ := hF s t
  have h : Quaternion.normSq q = r * r := by
    rw [Quaternion.normSq_def']
    linear_combination hs + ht + hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact normSq_ne_zero hq (by simpa using h)
  refine ⟨r, ⟨r⁻¹ • q, ?_⟩, hr0, ?_⟩
  · rw [Quaternion.mem_unitary_iff_normSq_eq_one, Quaternion.normSq_smul, h]
    field_simp
  · simp [smul_smul, hr0]

/-! ### Imaginary units -/

variable (F) in
/-- The *imaginary units*: the unit quaternions with real part `0`. -/
def imaginaryUnits : Set (unitary ℍ[F]) :=
  {v | (v : ℍ[F]).re = 0}

theorem mem_imaginaryUnits {v : unitary ℍ[F]} : v ∈ imaginaryUnits F ↔ (v : ℍ[F]).re = 0 :=
  Iff.rfl

theorem conj_mem_imaginaryUnits {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F)
    (g : unitary ℍ[F]) : g * v * g⁻¹ ∈ imaginaryUnits F := by
  have h1 : ∀ p q : ℍ[F], (p * q).re = (q * p).re := by
    intro p q
    simp only [Quaternion.re_mul]
    ring
  have h : ((g * v * g⁻¹ : unitary ℍ[F]) : ℍ[F]).re =
      ((g⁻¹ * (g * v) : unitary ℍ[F]) : ℍ[F]).re := h1 _ _
  rw [inv_mul_cancel_left] at h
  exact h.trans hv

theorem inv_mem_imaginaryUnits {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) :
    v⁻¹ ∈ imaginaryUnits F :=
  (Quaternion.re_star _).trans hv

theorem coe_inv_eq_neg {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) :
    ((v⁻¹ : unitary ℍ[F]) : ℍ[F]) = -(v : ℍ[F]) := by
  have hv : (v : ℍ[F]).re = 0 := hv
  ext <;> simp [hv, coe_inv]

/-- An imaginary unit is a square root of `-1`. -/
theorem mul_self_eq_neg_one {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) :
    (v : ℍ[F]) * v = -1 := by
  have h : ((v⁻¹ * v : unitary ℍ[F]) : ℍ[F]) = 1 := by simp
  rw [Submonoid.coe_mul, coe_inv_eq_neg hv, neg_mul] at h
  rw [← h, neg_neg]

/-- Two imaginary units whose product is also an imaginary unit anticommute. -/
theorem mul_eq_neg_mul {v w : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F)
    (hw : w ∈ imaginaryUnits F) (h : v * w ∈ imaginaryUnits F) :
    (w : ℍ[F]) * v = -(v * w) := by
  have h1 := coe_inv_eq_neg h
  rw [mul_inv_rev, Submonoid.coe_mul, coe_inv_eq_neg hv, coe_inv_eq_neg hw, neg_mul_neg,
    Submonoid.coe_mul] at h1
  exact h1

/-- Two imaginary units `v` and `w` for which `v w⁻¹` is an imaginary unit anticommute. -/
theorem mul_eq_neg_mul_of_mul_inv {v w : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F)
    (hw : w ∈ imaginaryUnits F) (h : v * w⁻¹ ∈ imaginaryUnits F) :
    (w : ℍ[F]) * v = -(v * w) := by
  refine mul_eq_neg_mul hv hw ?_
  have h1 : ((v * w⁻¹ : unitary ℍ[F]) : ℍ[F]) = -((v * w : unitary ℍ[F]) : ℍ[F]) := by
    rw [Submonoid.coe_mul, coe_inv_eq_neg hw, mul_neg, Submonoid.coe_mul]
  rwa [mem_imaginaryUnits, h1, Quaternion.re_neg, neg_eq_zero] at h

/-- For any two unit quaternions `x` and `y` there is an imaginary unit `w` such that `x w⁻¹` and
`w y` are imaginary units. This means that `w` is orthogonal to the imaginary parts of `x` and
`y`. -/
theorem exists_common_imaginaryUnit [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (x y : unitary ℍ[F]) :
    ∃ w ∈ imaginaryUnits F, x * w⁻¹ ∈ imaginaryUnits F ∧ w * y ∈ imaginaryUnits F := by
  -- three linear equations in a space of dimension four have a nonzero solution
  let L : ℍ[F] →ₗ[F] Fin 3 → F :=
    { toFun := fun w => ![w.re, (x * star w).re, (w * y).re]
      map_add' := by
        intro v w
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r w
        ext i
        fin_cases i <;> simp }
  have hL : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    rw [Quaternion.finrank_eq_four]
    simp
  obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).1 hL
  obtain ⟨r, w, hr, rfl⟩ := exists_eq_smul_unitary hF hq0
  have h : L (r • (w : ℍ[F])) = 0 := hq
  rw [map_smul, smul_eq_zero, or_iff_right hr] at h
  exact ⟨w, congrFun h 0, congrFun h 1, congrFun h 2⟩

/-- Let `u v = u' v'`, where all four elements are imaginary units. Then some unit quaternion
commutes with `u v` and conjugates `u` to `u'`. -/
theorem exists_conj_imaginaryUnit [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    {u v u' v' : unitary ℍ[F]} (hu : u ∈ imaginaryUnits F) (hv : v ∈ imaginaryUnits F)
    (hu' : u' ∈ imaginaryUnits F) (hv' : v' ∈ imaginaryUnits F) (h : u * v = u' * v') :
    ∃ g, Commute g (u * v) ∧ g * u * g⁻¹ = u' := by
  -- it suffices to find such a quaternion that is not zero
  suffices H : ∃ q : ℍ[F], q ≠ 0 ∧ q * (u * v) = u * v * q ∧ q * u = u' * q by
    obtain ⟨q, hq, h1, h2⟩ := H
    obtain ⟨r, g, hr, rfl⟩ := exists_eq_smul_unitary hF hq
    refine ⟨g, Subtype.ext ?_, ?_⟩
    · refine smul_right_injective _ hr ?_
      simpa using h1
    · rw [mul_inv_eq_iff_eq_mul]
      refine Subtype.ext (smul_right_injective _ hr ?_)
      simpa using h2
  have huu := mul_self_eq_neg_one hu
  have huu' := mul_self_eq_neg_one hu'
  by_cases hneg : (u' : ℍ[F]) = -u
  · -- an imaginary unit that is orthogonal to `u` and `v`
    obtain ⟨w, hw, h1, h2⟩ := exists_common_imaginaryUnit hF u v
    have h3 : (w : ℍ[F]) * u = -(u * w) := mul_eq_neg_mul_of_mul_inv hu hw h1
    have h4 : (v : ℍ[F]) * w = -(w * v) := mul_eq_neg_mul hw hv h2
    refine ⟨w, ?_, ?_, ?_⟩
    · intro h0
      have := normSq_coe w
      rw [h0, map_zero] at this
      exact zero_ne_one this
    · rw [← mul_assoc, h3, mul_assoc, h4, neg_mul, mul_assoc]
      simp
    · rw [h3, hneg, neg_mul]
  · refine ⟨1 - u' * u, ?_, ?_, ?_⟩
    · intro h0
      refine hneg ?_
      rw [sub_eq_zero] at h0
      calc (u' : ℍ[F]) = -(u' * (u * u)) := by rw [huu]; simp
        _ = -(u' * u * u) := by rw [mul_assoc]
        _ = -u := by rw [← h0, one_mul]
    · -- the inverse of `u v` is `v u`, and it is also `v' u'`
      have h1 : (v : ℍ[F]) * u = v' * u' := by
        have h2 : ((v⁻¹ * u⁻¹ : unitary ℍ[F]) : ℍ[F]) = ((v'⁻¹ * u'⁻¹ : unitary ℍ[F]) : ℍ[F]) := by
          rw [← mul_inv_rev, ← mul_inv_rev, h]
        simpa [coe_inv_eq_neg, hu, hv, hu', hv'] using h2
      have h2 : (u : ℍ[F]) * v = u' * v' := congrArg Subtype.val h
      have h3 : (u' : ℍ[F]) * u * (u * v) = u * v * (u' * u) := by
        calc (u' : ℍ[F]) * u * (u * v) = u' * (u * u) * v := by simp only [mul_assoc]
          _ = u' * v * (u * u) := by rw [huu]; simp
          _ = u' * (v * u) * u := by simp only [mul_assoc]
          _ = u * v * (u' * u) := by rw [h1, h2]; simp only [mul_assoc]
      rw [sub_mul, mul_sub, h3, one_mul, mul_one]
    · rw [sub_mul, mul_sub, mul_assoc, huu, ← mul_assoc, huu']
      simp [add_comm]

/-! ### The circle group -/

variable (F) in
/-- The circle group `SO(2,F)`: the group of all elements `a + b i` of `F(i)` with `a² + b² = 1`.
Here `F(i)` is Mathlib's `QuadraticAlgebra F (-1) 0`, and the condition says that the conjugate is
an inverse. -/
abbrev CircleGroup : Type _ := unitary (QuadraticAlgebra F (-1) 0)

theorem sq_add_sq_eq_one (z : CircleGroup F) : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
  have h := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.2 z.2
  rw [QuadraticAlgebra.norm_def] at h
  linear_combination h

/-- The circle group of a real closed field is divisible. The reason is that `F(i)` is algebraically
closed. -/
theorem exists_pow_eq [IsRealClosed F] {n : ℕ} (hn : n ≠ 0) (z : CircleGroup F) :
    ∃ w : CircleGroup F, w ^ n = z := by
  open scoped TauCeti.RealClosure in
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : QuadraticAlgebra F (-1) 0)
    (Nat.pos_of_ne_zero hn)
  refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
  rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary]
  have h1 : (QuadraticAlgebra.norm w) ^ n = 1 := by
    rw [← map_pow, hw]
    exact QuadraticAlgebra.norm_eq_one_iff_mem_unitary.2 z.2
  have h2 : QuadraticAlgebra.norm w = w.re ^ 2 + w.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    ring
  rw [h2] at h1 ⊢
  exact sq_add_sq_eq_one_of_pow_eq_one hn h1

/-- In the circle group of a formally real Pythagorean field, every element is a square. For
`z ≠ -1` the element `(1 + z) / |1 + z|` is a square root of `z`, and `i` is a square root of
`-1`. -/
theorem exists_sq_eq [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (z : CircleGroup F) : ∃ w : CircleGroup F, w ^ 2 = z := by
  suffices H : ∃ a b : F, a ^ 2 + b ^ 2 = 1 ∧ a ^ 2 - b ^ 2 = z.1.re ∧ 2 * a * b = z.1.im by
    obtain ⟨a, b, h1, h2, h3⟩ := H
    refine ⟨⟨⟨a, b⟩, ?_⟩, Subtype.ext ?_⟩
    · rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
      linear_combination h1
    · rw [SubmonoidClass.coe_pow, sq]
      ext
      · simp only [QuadraticAlgebra.re_mul]
        linear_combination h2
      · simp only [QuadraticAlgebra.im_mul]
        linear_combination h3
  have hz := sq_add_sq_eq_one z
  generalize z.1.re = a at hz ⊢
  generalize z.1.im = b at hz ⊢
  by_cases ha : 1 + a = 0
  · refine ⟨0, 1, by simp, by linear_combination -ha, ?_⟩
    have : b ^ 2 = 0 := by linear_combination hz + (1 - a) * ha
    rw [pow_eq_zero_iff two_ne_zero] at this
    simp [this]
  · obtain ⟨r, hr⟩ := hF (1 + a) b
    have hr0 : r ≠ 0 := by
      rintro rfl
      refine ha (eq_zero_of_mul_self_add_eq_zero (IsSumSq.mul_self b) ?_)
      linear_combination hr
    have hr2 : r * r = 2 * (1 + a) := by linear_combination hz - hr
    refine ⟨(1 + a) / r, b / r, ?_, ?_, ?_⟩
    · field_simp
      linear_combination hr
    · field_simp
      linear_combination -a * hr2 - hz
    · field_simp
      linear_combination -b * hr2

/-! ### Circles in the group of unit quaternions -/

/-- For an imaginary unit `v`, this is the circle `{a + b v : a, b ∈ F, a² + b² = 1}`. The equation
`a² + b² = 1` is automatic, because we only consider unit quaternions. -/
def circle (v : unitary ℍ[F]) : Set (unitary ℍ[F]) :=
  {x | ∃ a b : F, (x : ℍ[F]) = (a : ℍ[F]) + b • (v : ℍ[F])}

/-- For an imaginary unit `v`, this is the homomorphism `a + b i ↦ a + b v` from the circle group to
the group of unit quaternions. -/
def circleHom {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) : CircleGroup F →* unitary ℍ[F] :=
  (Unitary.map
    { toFun := QuadraticAlgebra.lift (R := F) (a := -1) (b := 0)
        ⟨(v : ℍ[F]), by rw [mul_self_eq_neg_one hv]; simp⟩
      map_one' := map_one _
      map_mul' := map_mul _
      map_star' := by
        intro z
        have h : star (v : ℍ[F]) = -v := coe_inv_eq_neg hv
        simp [h] }).toMonoidHom

theorem coe_circleHom {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) (z : CircleGroup F) :
    (circleHom hv z : ℍ[F]) = (z.1.re : ℍ[F]) + z.1.im • (v : ℍ[F]) := by
  have h : (circleHom hv z : ℍ[F]) = z.1.re • (1 : ℍ[F]) + z.1.im • (v : ℍ[F]) := rfl
  rw [h, ← Quaternion.coe_mul_eq_smul, mul_one]

/-- The circle that belongs to `v` is the image of the circle group. -/
theorem range_circleHom {v : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F) :
    Set.range (circleHom hv) = circle v := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, _, coe_circleHom hv z⟩
  · rintro ⟨a, b, h⟩
    refine ⟨⟨⟨a, b⟩, ?_⟩, Subtype.ext ((coe_circleHom hv _).trans h.symm)⟩
    rw [← QuadraticAlgebra.norm_eq_one_iff_mem_unitary, QuadraticAlgebra.norm_def]
    have h1 := normSq_coe x
    have h2 := normSq_coe v
    rw [h, Quaternion.normSq_def'] at h1
    rw [Quaternion.normSq_def', mem_imaginaryUnits.1 hv] at h2
    simp [mem_imaginaryUnits.1 hv] at h1
    linear_combination h1 - b ^ 2 * h2

/-- Two elements of the same circle commute. -/
theorem commute_of_mem_circle {v x y : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F)
    (hx : x ∈ circle v) (hy : y ∈ circle v) : Commute x y := by
  rw [← range_circleHom hv] at hx hy
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact (Commute.all z w).map _

/-- A unit quaternion that commutes with an imaginary unit `v` lies in the circle of `v`. -/
theorem mem_circle_of_commute [IsSemireal F] {v x : unitary ℍ[F]} (hv : v ∈ imaginaryUnits F)
    (h : (x : ℍ[F]) * v = v * x) : x ∈ circle v := by
  have hv0 : (v : ℍ[F]).re = 0 := hv
  have hvv := mul_self_eq_neg_one hv
  have hsv : star (v : ℍ[F]) = -v := coe_inv_eq_neg hv
  refine ⟨(x : ℍ[F]).re, -((x : ℍ[F]) * v).re, ?_⟩
  -- the difference `z` of both sides satisfies `Re z = 0`, `z v = v z` and `Re (z v) = 0`
  obtain ⟨z, hz⟩ : ∃ z, z = (x : ℍ[F]) - (((x : ℍ[F]).re : ℍ[F]) +
      (-((x : ℍ[F]) * v).re) • (v : ℍ[F])) := ⟨_, rfl⟩
  suffices H : z = 0 by
    rw [H] at hz
    exact sub_eq_zero.1 hz.symm
  have hz0 : z.re = 0 := by simp [hz, hv0]
  have hzv : z * v = v * z := by
    rw [hz, sub_mul, mul_sub, h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Quaternion.coe_commutes]
  have hzv0 : (z * v).re = 0 := by
    rw [hz, sub_mul, add_mul, smul_mul_assoc, hvv, Quaternion.coe_mul_eq_smul]
    simp [hv0]
  have h1 : star (z * v) = z * v := by
    rw [star_mul, hsv, Quaternion.star_eq_neg.2 hz0, neg_mul_neg, hzv]
  have h2 : z * v = 0 := by
    rw [Quaternion.star_eq_self.1 h1, hzv0]
    simp
  calc z = -(z * v * v) := by rw [mul_assoc, hvv]; simp
    _ = 0 := by rw [h2]; simp

/-- Every unit quaternion lies in a circle. -/
theorem exists_mem_circle [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (x : unitary ℍ[F]) : ∃ v ∈ imaginaryUnits F, x ∈ circle v := by
  by_cases hx : (x : ℍ[F]).im = 0
  · obtain ⟨v, hv, -⟩ := exists_common_imaginaryUnit hF 1 1
    refine ⟨v, hv, (x : ℍ[F]).re, 0, ?_⟩
    rw [zero_smul, add_zero]
    conv_lhs => rw [← Quaternion.re_add_im (x : ℍ[F]), hx, add_zero]
  · obtain ⟨r, v, hr, hv⟩ := exists_eq_smul_unitary hF hx
    refine ⟨v, ?_, (x : ℍ[F]).re, r, ?_⟩
    · have h1 : (r • (v : ℍ[F])).re = 0 := by rw [← hv]; rfl
      rw [Quaternion.re_smul, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left hr
    · rw [← hv, Quaternion.re_add_im]

/-- Over a real closed field, every unit quaternion is an `n`-th power for all `n ≠ 0`, because the
circles are divisible. -/
theorem exists_unitary_pow_eq [IsRealClosed F] {n : ℕ} (hn : n ≠ 0) (x : unitary ℍ[F]) :
    ∃ y, y ^ n = x := by
  obtain ⟨v, hv, hx⟩ := exists_mem_circle isSquare_sq_add_sq x
  rw [← range_circleHom hv] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := exists_pow_eq hn z
  exact ⟨circleHom hv w, (map_pow _ _ _).symm⟩

/-- Any two commuting unit quaternions lie in a common circle. -/
theorem exists_mem_circle_of_commute [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    {x y : unitary ℍ[F]} (h : Commute x y) :
    ∃ v ∈ imaginaryUnits F, x ∈ circle v ∧ y ∈ circle v := by
  obtain ⟨v, hv, a, b, hx⟩ := exists_mem_circle hF x
  by_cases hb : b = 0
  · obtain ⟨w, hw, hy⟩ := exists_mem_circle hF y
    exact ⟨w, hw, ⟨a, 0, by rw [hx, hb, zero_smul, zero_smul]⟩, hy⟩
  · refine ⟨v, hv, ⟨a, b, hx⟩, mem_circle_of_commute hv ?_⟩
    have h1 : (x : ℍ[F]) * y = y * x := congrArg Subtype.val h.eq
    rw [hx, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, Quaternion.coe_commutes,
      add_right_inj] at h1
    exact (smul_right_injective _ hb h1).symm

/-- Every unit quaternion is a commutator of two unit quaternions. -/
theorem exists_commutatorElement_eq [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (x : unitary ℍ[F]) : ∃ y w : unitary ℍ[F], ⁅y, w⁆ = x := by
  -- `x` is the square of an element `y` of a circle, and some `w` conjugates `y` to `y⁻¹`
  obtain ⟨v, hv, hx⟩ := exists_mem_circle hF x
  rw [← range_circleHom hv] at hx
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨z, rfl⟩ := exists_sq_eq hF z
  obtain ⟨w, hw, h1, -⟩ := exists_common_imaginaryUnit hF v 1
  have h2 : (w : ℍ[F]) * v = -(v * w) := mul_eq_neg_mul_of_mul_inv hv hw h1
  have h3 : w * (circleHom hv z)⁻¹ = circleHom hv z * w := by
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_inv, coe_circleHom, star_add,
      Quaternion.star_smul, Quaternion.star_coe, ← coe_inv, coe_inv_eq_neg hv, mul_add, add_mul,
      mul_smul_comm, mul_neg, h2, neg_neg, smul_mul_assoc, Quaternion.coe_commutes]
  refine ⟨circleHom hv z, w, ?_⟩
  rw [commutatorElement_def, mul_assoc (circleHom hv z), h3, map_pow, sq]
  group

/-! ### Extensions of the group of unit quaternions -/

variable {A E : Type*} [Group A] [Group E] {S : GroupExtension A E (unitary ℍ[F])}

/-- An extension of the group of unit quaternions is *mild* if the preimage of every circle is
commutative. For a central extension and a real closed field `F`, this is Definition 3.1 in version
1 of the paper, because two circles in `Sp(1,F)` that commute elementwise are equal, and `Sp(1,F)`
contains no half-lines. -/
def IsMild (S : GroupExtension A E (unitary ℍ[F])) : Prop :=
  ∀ v ∈ imaginaryUnits F, ∀ e f : E, S.rightHom e ∈ circle v → S.rightHom f ∈ circle v →
    Commute e f

/-- An extension of the group of unit quaternions is mild if and only if two elements commute as
soon as their images commute. -/
theorem isMild_iff_hasCommutingLifts [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2)) :
    IsMild S ↔ S.HasCommutingLifts := by
  constructor
  · intro h e f hef
    obtain ⟨v, hv, he, hf⟩ := exists_mem_circle_of_commute hF hef
    exact h v hv e f he hf
  · intro h v hv e f he hf
    exact h e f (commute_of_mem_circle hv he hf)

/-- **Central extensions of the group of unit quaternions.** Let `F` be a formally real Pythagorean
field, for example a real closed field. A central extension of the group `Sp(1,F)` of unit
quaternions by an arbitrary group `A` splits if and only if any two elements commute as soon as
their images in `Sp(1,F)` commute. -/
theorem nonempty_splitting_iff_hasCommutingLifts [IsSemireal F]
    (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2)) (hS : S.inl.range ≤ Subgroup.center E) :
    Nonempty S.Splitting ↔ S.HasCommutingLifts := by
  refine ⟨fun ⟨s⟩ => s.hasCommutingLifts hS, fun h => ?_⟩
  exact nonempty_splitting_of_factorizations h (imaginaryUnits F)
    (fun _ hu g => conj_mem_imaginaryUnits hu g) (fun _ hu => inv_mem_imaginaryUnits hu)
    (exists_common_imaginaryUnit hF)
    (fun _ hu _ hv _ hu' _ hv' huv => exists_conj_imaginaryUnit hF hu hv hu' hv' huv)

/-- Every mild extension of `Sp(1,F)` splits. This is Lemma 4.2 in version 1 of the paper, for more
general fields. The kernel is arbitrary. -/
theorem nonempty_splitting_of_isMild [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (hS : IsMild S) : Nonempty S.Splitting := by
  rw [isMild_iff_hasCommutingLifts hF] at hS
  exact (nonempty_splitting_iff_hasCommutingLifts hF hS.range_inl_le_center).2 hS

/-- Suppose that the circle group of `F` has only trivial homomorphisms to `A`. Then every central
extension of `Sp(1,F)` by `A` is mild. -/
theorem isMild_of_forall_monoidHom_eq_one (hA : ∀ χ : CircleGroup F →* A, χ = 1)
    (hS : S.inl.range ≤ Subgroup.center E) : IsMild S := by
  intro v hv e f he hf
  rw [← range_circleHom hv] at he hf
  obtain ⟨z, hz⟩ := he
  obtain ⟨w, hw⟩ := hf
  refine GroupExtension.commute_of_forall_monoidHom_eq_one hS hA (circleHom hv) hz fun d => ?_
  rw [← hw]
  exact (Commute.all d w).map _

/-- Let `F` be a formally real Pythagorean field, and suppose that the circle group of `F` has only
trivial homomorphisms to `A`. Then every central extension of `Sp(1,F)` by `A` splits. -/
theorem nonempty_splitting_of_forall_monoidHom_eq_one [IsSemireal F]
    (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2)) (hA : ∀ χ : CircleGroup F →* A, χ = 1)
    (hS : S.inl.range ≤ Subgroup.center E) : Nonempty S.Splitting :=
  nonempty_splitting_of_isMild hF (isMild_of_forall_monoidHom_eq_one hA hS)

/-- A central extension of `Sp(1,F)` has at most one splitting. -/
theorem subsingleton_splitting [IsSemireal F] (hF : ∀ a b : F, IsSquare (a ^ 2 + b ^ 2))
    (hS : S.inl.range ≤ Subgroup.center E) : Subsingleton S.Splitting := by
  refine ⟨fun s t => DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨y, w, rfl⟩ := exists_commutatorElement_eq hF x
  rw [map_commutatorElement, map_commutatorElement]
  exact GroupExtension.commutatorElement_congr hS (by simp) (by simp)

end P0109
