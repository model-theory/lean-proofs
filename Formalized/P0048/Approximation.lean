module

public import Formalized.P0048.Defs
public import TauCeti.Algebra.Order.Ring.Ordering.Space
import Formalized.P0048.Hypersurface
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# P0048: the approximation theorem for the orders of a pseudo real closed field

Let `K` be a pseudo real closed field of characteristic zero with finitely many orders, and let `f
P` be a natural number for every order `P`. This file proves that there is an element `x` of `K`
that lies between `f P` and `f P + 1` for every order `P` (`P0048.exists_forall_mem_cone`). This is
a special case of the approximation theorem of A. Prestel and M. Ziegler for orders that induce
different topologies (*Model-theoretic methods in the theory of topological fields*, J. Reine Angew.
Math. 299/300 (1978), Theorem 4.1), together with the theorem of A. Prestel that different orders of
a pseudo real closed field induce different topologies. The proof here uses neither of them.

**The proof.**

1. Let `a ≠ 0`, and let `k ≥ 1`. The curve `y ^ 2 = a (x ^ 2 + a k ^ 2) (x ^ 2 + a (k + 1) ^ 2)` is
   absolutely irreducible, because the polynomial on the right has a simple zero
   (`P0048.irreducible_sqCurve`). It has points with `y ≠ 0` in every real closure of `K`, for both
   signs of `a`. So it has a point `(x, y)` in `K` (`P0048.exists_sq_eq_eval`). If `x = 0`, then `a`
   is a square, and we take `v = 2 k + 1`. Otherwise let `v = y / (a x)`. Then `a (v ^ 2 - (2 k + 1)
   ^ 2)` and `a (v ^ 2 - 1)` are squares. So `v ^ 2 ≥ (2 k + 1) ^ 2` for the orders with `a > 0`,
   and `v ^ 2 ≤ 1` for the orders with `a < 0` (`P0048.exists_sq_bounds`).
2. Let `P` and `Q` be different orders, and let `a` be positive for `P` and negative for `Q`. The
   element `v ^ 2 / (v ^ 2 + 2 k + 1)` lies between `0` and `1` for all orders. It is near `1` for
   `P` and near `0` for `Q`. The product `e P` of these elements for all `Q ≠ P` is near `1` for `P`
   and near `0` for all other orders.
3. The sum of the elements `(f P + 1 / 2) e P` has the desired property.
-/

@[expose] public section

open TauCeti

universe u

namespace P0048

/-! ### The curve `y ^ 2 = g x` -/

section Curve

open MvPolynomial

/-- The polynomial `X₁ ^ 2 - g(X₀)`. -/
noncomputable def sqCurve {K : Type*} [CommRing K] (g : Polynomial K) : MvPolynomial (Fin 2) K :=
  X 1 ^ 2 - g.eval₂ C (X 0)

/-- The polynomial `X₁ ^ 2 - g(X₀)` after a change of the coefficients. -/
theorem map_sqCurve {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L) (g : Polynomial K) :
    (sqCurve g).map φ = sqCurve (g.map φ) := by
  rw [sqCurve, sqCurve, map_sub, map_pow, map_X, Polynomial.hom_eval₂, map_X, Polynomial.eval₂_map]
  refine congrArg (fun ψ => X 1 ^ 2 - Polynomial.eval₂ ψ (X 0) g) (RingHom.ext fun a => ?_)
  simp

/-- If `g` has a simple zero, then the curve `y ^ 2 = g x` is irreducible. -/
theorem irreducible_sqCurve {K : Type*} [Field K] {g : Polynomial K} {s : K} (hs : g.eval s = 0)
    (hs' : g.derivative.eval s ≠ 0) : Irreducible (sqCurve g) := by
  let P : Ideal (MvPolynomial (Fin 1) K) := RingHom.ker (eval fun _ => s)
  have hP : P.IsPrime := RingHom.ker_isPrime _
  let b : MvPolynomial (Fin 1) K := -g.eval₂ C (X 0)
  let f : Polynomial (MvPolynomial (Fin 1) K) := Polynomial.X ^ 2 + Polynomial.C b
  have hf : finSuccEquiv K 1 (rename (Equiv.swap 0 1) (sqCurve g)) = f := by
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    have h₂ : finSuccEquiv K 1 (rename (Equiv.swap 0 1) (g.eval₂ C (X (0 : Fin 2)))) =
        Polynomial.C (g.eval₂ C (X 0)) := by
      let ρ : MvPolynomial (Fin 2) K →+* Polynomial (MvPolynomial (Fin 1) K) :=
        (finSuccEquiv K 1 : _ →+* _).comp (rename (Equiv.swap (0 : Fin 2) 1) : _ →ₐ[K] _).toRingHom
      have h₃ : ρ.comp C = Polynomial.C.comp C := RingHom.ext fun a => by
        have := (finSuccEquiv K 1).commutes a
        simpa [ρ] using this
      have h₄ : ρ (X 0) = Polynomial.C (X 0) := by
        change finSuccEquiv K 1 (rename (Equiv.swap (0 : Fin 2) 1) (X 0)) = _
        rw [rename_X, Equiv.swap_apply_left, h1, finSuccEquiv_X_succ]
      change ρ _ = _
      rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, h₃, h₄]
    rw [sqCurve, map_sub, map_sub, h₂, map_pow, map_pow, rename_X, Equiv.swap_apply_right,
      finSuccEquiv_X_zero]
    simp [f, b, sub_eq_add_neg]
  have hbP : b ∈ P := by
    have h₁ : (eval fun _ : Fin 1 => s).comp C = RingHom.id K := RingHom.ext fun a => eval_C a
    rw [RingHom.mem_ker, map_neg, Polynomial.hom_eval₂, eval_X, h₁, Polynomial.eval₂_id, hs,
      neg_zero]
  -- a homomorphism to the dual numbers shows that `b` has a simple zero at `s`
  have hb : b ∉ P ^ 2 := by
    intro h
    let d : MvPolynomial (Fin 1) K →ₐ[K] DualNumber K :=
      aeval fun _ => algebraMap K _ s + DualNumber.eps
    have hd (q : MvPolynomial (Fin 1) K) : (d q).fst = eval (fun _ => s) q := by
      have : (TrivSqZeroExt.fstHom K K K).comp d = aeval fun _ => s := by
        ext i
        simp [d, TrivSqZeroExt.algebraMap_eq_inl]
      exact (DFunLike.congr_fun this q).trans (by rw [aeval_eq_eval])
    have hker : P ^ 2 ≤ RingHom.ker d.toRingHom := by
      rw [pow_two, Ideal.mul_le]
      intro q hq r hr
      rw [RingHom.mem_ker] at hq hr ⊢
      have hq' := (hd q).trans hq
      have hr' := (hd r).trans hr
      refine (map_mul d q r).trans ?_
      ext <;> simp [hq', hr']
    have h₂ : d b = 0 := RingHom.mem_ker.1 (hker h)
    have h₃ : d (g.eval₂ C (X 0)) = Polynomial.aeval (algebraMap K _ s + DualNumber.eps) g := by
      have h₁ := Polynomial.hom_eval₂ g C d.toRingHom (X 0)
      have h₂ : d.toRingHom.comp C = algebraMap K (DualNumber K) :=
        RingHom.ext fun a => d.commutes a
      have h₃ : d.toRingHom (X 0) = algebraMap K _ s + DualNumber.eps := aeval_X _ _
      rwa [h₂, h₃] at h₁
    have h₄ : (DualNumber.eps : DualNumber K) ^ 2 = 0 := by
      rw [pow_two, DualNumber.eps_mul_eps]
    rw [map_neg, neg_eq_zero, h₃, Polynomial.aeval_add_of_sq_eq_zero _ _ _ h₄,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h₂
    have h₅ := congrArg TrivSqZeroExt.snd h₂
    simp [TrivSqZeroExt.algebraMap_eq_inl] at h₅
    exact hs' h₅
  have hmonic : f.Monic := Polynomial.monic_X_pow_add_C b two_ne_zero
  have hdeg : f.degree = 2 := Polynomial.degree_X_pow_add_C two_pos b
  have hirr : Irreducible f := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ (fun n hn => ?_) ?_ ?_
      hmonic.isPrimitive
    · rw [hmonic.leadingCoeff]
      exact fun h => hP.ne_top (P.eq_top_iff_one.2 h)
    · rw [hdeg] at hn
      have hn2 : n < 2 := by exact_mod_cast hn
      interval_cases n
      · simpa [f] using hbP
      · simp [f, Polynomial.coeff_X_pow]
    · rw [hdeg]
      exact two_pos
    · simpa [f] using hb
  rw [← hf] at hirr
  exact (MulEquiv.irreducible_iff ((renameEquiv K (Equiv.swap (0 : Fin 2) 1)).trans
    (finSuccEquiv K 1))).1 hirr

/-- **Points on the curve `y ^ 2 = g x`.** Let `K` be a pseudo real closed field, and let `g` be a
polynomial over `K` that has a simple zero in the algebraic closure of `K`. If the curve has a point
with `y ≠ 0` in every real closure of `K`, then it has a point in `K`. -/
theorem exists_sq_eq_eval {K : Type u} [Field K] (hK : IsPRC K) {g : Polynomial K}
    {s : AlgebraicClosure K} (hs : Polynomial.aeval s g = 0)
    (hs' : Polynomial.aeval s g.derivative ≠ 0)
    (hreal : ∀ (R : Type u) [Field R] [Algebra K R], IsRealClosed R → Algebra.IsAlgebraic K R →
      ∃ x y : R, y ^ 2 = Polynomial.aeval x g ∧ y ≠ 0) :
    ∃ x y : K, y ^ 2 = g.eval x := by
  have hg : (g.map (algebraMap K (AlgebraicClosure K))).eval s = 0 := by
    rwa [Polynomial.eval_map_algebraMap]
  have hg' : (g.map (algebraMap K (AlgebraicClosure K))).derivative.eval s ≠ 0 := by
    rwa [Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  have hirr := irreducible_sqCurve hg hg'
  have haeval {R : Type u} [Field R] [Algebra K R] (x : Fin 2 → R) :
      aeval x (sqCurve g) = x 1 ^ 2 - Polynomial.aeval (x 0) g := by
    have h₁ := Polynomial.hom_eval₂ g C (aeval x : MvPolynomial (Fin 2) K →ₐ[K] R).toRingHom (X 0)
    have h₂ : (aeval x : MvPolynomial (Fin 2) K →ₐ[K] R).toRingHom.comp C = algebraMap K R :=
      RingHom.ext fun a => (aeval x : MvPolynomial (Fin 2) K →ₐ[K] R).commutes a
    have h₃ : (aeval x : MvPolynomial (Fin 2) K →ₐ[K] R).toRingHom (X 0) = x 0 := aeval_X _ _
    rw [h₂, h₃] at h₁
    rw [sqCurve, map_sub, map_pow, aeval_X]
    exact congrArg (fun z => x 1 ^ 2 - z) h₁
  obtain ⟨x, hx⟩ := hK.hasHypersurfacePoints 2 (sqCurve g) (by
    rw [Ideal.map_span, Set.image_singleton, map_sqCurve]
    exact (Ideal.span_singleton_prime hirr.ne_zero).2 hirr.prime) fun R _ _ hR hR' => by
      obtain ⟨x, y, hxy, hy⟩ := hreal R hR hR'
      have hchar : CharZero R := inferInstance
      refine ⟨![x, y], ?_, 1, ?_⟩
      · rw [haeval]
        simp [hxy]
      · have h₁ : pderiv (1 : Fin 2) (g.eval₂ C (X 0)) = 0 := by
          have := (pderiv (R := K) (1 : Fin 2)).map_aeval g (X 0)
          rw [pderiv_X_of_ne (by decide), smul_zero] at this
          exact this
        rw [sqCurve, map_sub, h₁, sub_zero]
        simpa [Derivation.leibniz_pow] using hy
  refine ⟨x 0, x 1, ?_⟩
  have h₁ := haeval x
  rw [aeval_eq_eval] at h₁
  have h₂ : x 1 ^ 2 - Polynomial.aeval (x 0) g = 0 := h₁.symm.trans hx
  rw [sub_eq_zero.1 h₂]
  simp

end Curve

/-! ### An element that is large or small, according to the sign of `a` -/

section Bounds

variable {K : Type u} [Field K]

/-- The polynomial `a (X ^ 2 + a k ^ 2) (X ^ 2 + a (k + 1) ^ 2)`. -/
noncomputable def signPoly (a : K) (k : ℕ) : Polynomial K :=
  .C a * (.X ^ 2 + .C (a * (k : K) ^ 2)) * (.X ^ 2 + .C (a * ((k : K) + 1) ^ 2))

/-- The values of the polynomial `a (X ^ 2 + a k ^ 2) (X ^ 2 + a (k + 1) ^ 2)`. -/
theorem aeval_signPoly {R : Type*} [Field R] [Algebra K R] (a : K) (k : ℕ) (x : R) :
    Polynomial.aeval x (signPoly a k) = algebraMap K R a *
      (x ^ 2 + algebraMap K R a * (k : R) ^ 2) *
        (x ^ 2 + algebraMap K R a * ((k : R) + 1) ^ 2) := by
  simp [signPoly]

/-- The values of the derivative of `a (X ^ 2 + b) (X ^ 2 + c)`. -/
theorem aeval_derivative_mul {R : Type*} [Field R] [Algebra K R] (a b c : K) (x : R) :
    Polynomial.aeval x
        (.C a * (.X ^ 2 + .C b) * (.X ^ 2 + .C c) : Polynomial K).derivative =
      2 * algebraMap K R a * x * ((x ^ 2 + algebraMap K R b) + (x ^ 2 + algebraMap K R c)) := by
  have h2 : algebraMap K R 2 = 2 := map_ofNat _ 2
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X_pow,
    map_add, map_mul, map_pow, map_zero, Polynomial.aeval_C, Polynomial.aeval_X]
  push_cast
  rw [h2]
  ring

/-- In a real closed field the sum of two squares is a square. -/
theorem exists_sq_eq_add_sq {R : Type*} [Field R] [IsRealClosed R] (a b : R) :
    ∃ c : R, c ^ 2 = a ^ 2 + b ^ 2 := by
  rcases IsRealClosed.isSquare_or_isSquare_neg (a ^ 2 + b ^ 2) with ⟨c, hc⟩ | ⟨c, hc⟩
  · exact ⟨c, by rw [hc, pow_two]⟩
  · rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨b, by ring⟩
    · have hsum : IsSumSq ((b / a) * (b / a) + (c / a) * (c / a)) :=
        (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
      refine (IsSumSq.one_add_ne_zero hsum ?_).elim
      field_simp
      linear_combination -hc

/-- Let `a ≠ 0` be an element of a pseudo real closed field of characteristic zero. There is an
element `v` such that `v ^ 2 ≥ (2 k + 1) ^ 2` for all orders with `a > 0` and `v ^ 2 ≤ 1` for all
orders with `a < 0`. -/
theorem exists_sq_bounds [CharZero K] (hK : IsPRC K) {a : K} (ha : a ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ∃ v : K, ∀ P : OrderingSpace K, (a ∈ P.cone → v ^ 2 - (2 * k + 1) ^ 2 ∈ P.cone) ∧
      (-a ∈ P.cone → 1 - v ^ 2 ∈ P.cone) := by
  have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk2 : (k : K) ≠ 0 := by exact_mod_cast hk
  -- a point on the curve `y ^ 2 = a (x ^ 2 + a k ^ 2) (x ^ 2 + a (k + 1) ^ 2)`
  obtain ⟨x, y, hxy⟩ : ∃ x y : K, y ^ 2 = (signPoly a k).eval x := by
    obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-algebraMap K (AlgebraicClosure K) a)
    have hchar : CharZero (AlgebraicClosure K) :=
      charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
    have ha' : algebraMap K (AlgebraicClosure K) a ≠ 0 := (map_ne_zero _).2 ha
    have hzero : (i * ((k : AlgebraicClosure K) + 1)) ^ 2 +
        algebraMap K (AlgebraicClosure K) a * ((k : AlgebraicClosure K) + 1) ^ 2 = 0 := by
      linear_combination -((k : AlgebraicClosure K) + 1) ^ 2 * hi
    refine exists_sq_eq_eval hK (s := i * ((k : AlgebraicClosure K) + 1)) ?_ ?_ fun R _ _ _ _ => ?_
    · rw [aeval_signPoly, hzero, mul_zero]
    · have hd : Polynomial.aeval (i * ((k : AlgebraicClosure K) + 1)) (signPoly a k).derivative =
          -(2 * algebraMap K (AlgebraicClosure K) a ^ 2 * (2 * k + 1) *
            (i * ((k : AlgebraicClosure K) + 1))) := by
        rw [signPoly, aeval_derivative_mul]
        simp only [map_mul, map_pow, map_add, map_natCast, map_one]
        linear_combination 4 * algebraMap K (AlgebraicClosure K) a *
          (i * ((k : AlgebraicClosure K) + 1)) * hzero
      rw [hd]
      have h1 : ((k : AlgebraicClosure K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have h2 : (2 * (k : AlgebraicClosure K) + 1) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero (2 * k)
      have h3 : i ≠ 0 := by
        rintro rfl
        rw [zero_mul, neg_eq_zero] at hi
        exact ha' hi
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ ha'))
        h2) (mul_ne_zero h3 h1))
    · have ha' : algebraMap K R a ≠ 0 := (map_ne_zero _).2 ha
      have hone {b c : R} (h : c ^ 2 = 1 ^ 2 + b ^ 2) : c ≠ 0 := by
        rintro rfl
        refine IsSumSq.one_add_ne_zero (IsSumSq.mul_self b) ?_
        linear_combination -h
      have hr0 {r : R} (h : r * r ≠ 0) : r ≠ 0 := fun h' => h (by rw [h', zero_mul])
      simp only [aeval_signPoly]
      rcases IsRealClosed.isSquare_or_isSquare_neg (algebraMap K R a) with ⟨r, hr⟩ | ⟨r, hr⟩
      · -- the element `a` is positive
        obtain ⟨c, hc⟩ := exists_sq_eq_add_sq (1 : R) (r * k)
        obtain ⟨d, hd⟩ := exists_sq_eq_add_sq (1 : R) (r * (k + 1))
        refine ⟨1, r * c * d, ?_, ?_⟩
        · rw [mul_pow, mul_pow, hc, hd, hr]
          ring
        · exact mul_ne_zero (mul_ne_zero (hr0 (hr ▸ ha')) (hone hc)) (hone hd)
      · -- the element `a` is negative
        obtain ⟨w, hw⟩ := exists_sq_eq_add_sq (1 : R) (2 * k + 1)
        refine ⟨r * w / 2, r ^ 3 * (k + 1 / 2), ?_, ?_⟩
        · have hr' : algebraMap K R a = -(r * r) := by rw [← hr, neg_neg]
          rw [hr', div_pow, mul_pow r w, hw]
          ring
        · refine mul_ne_zero (pow_ne_zero _ (hr0 (hr ▸ neg_ne_zero.2 ha'))) ?_
          have h2 : (2 * (k : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
          intro h
          exact h2 (by linear_combination 2 * h)
  have hxy' : y ^ 2 = a * (x ^ 2 + a * (k : K) ^ 2) * (x ^ 2 + a * ((k : K) + 1) ^ 2) := by
    rw [hxy, signPoly]
    simp
  rcases eq_or_ne x 0 with rfl | hx
  · -- then `a` is a square
    have hsq : a = (y / (a * k * (k + 1))) ^ 2 := by
      rw [div_pow, hxy']
      field_simp
      ring
    refine ⟨2 * k + 1, fun P => ⟨fun _ => ?_, fun h => ?_⟩⟩
    · rw [sub_self]
      exact zero_mem _
    · refine absurd (P.eq_zero_of_mem_of_neg_mem ?_ h) ha
      rw [hsq]
      exact P.isPreordering.mem_of_isSquare (IsSquare.sq _)
  · refine ⟨y / (a * x), fun P => ?_⟩
    have hsq (z : K) : z ^ 2 ∈ P.cone := P.isPreordering.mem_of_isSquare (IsSquare.sq z)
    have h₁ : (y / (a * x)) ^ 2 - (2 * k + 1) ^ 2 =
        a * ((x ^ 2 - a * k * (k + 1)) / (a * x)) ^ 2 := by
      rw [div_pow, hxy']
      field_simp
      ring
    have h₂ : 1 - (y / (a * x)) ^ 2 = -a * ((x ^ 2 + a * k * (k + 1)) / (a * x)) ^ 2 := by
      rw [div_pow, hxy']
      field_simp
      ring
    rw [h₁, h₂]
    exact ⟨fun h => mul_mem h (hsq _), fun h => mul_mem h (hsq _)⟩

/-- Let `P` and `Q` be different orders of a pseudo real closed field of characteristic zero. There
is an element `e` that lies between `0` and `1` for all orders, that is near `1` for the order `P`
and near `0` for the order `Q`. -/
theorem exists_near_one_near_zero [CharZero K] (hK : IsPRC K) {P Q : OrderingSpace K} (hPQ : P ≠ Q)
    {k : ℕ} (hk : k ≠ 0) : ∃ e : K, (∀ R : OrderingSpace K, e ∈ R.cone ∧ 1 - e ∈ R.cone) ∧
      1 - (2 * k + 2) * (1 - e) ∈ P.cone ∧ 1 - (2 * k + 2) * e ∈ Q.cone := by
  obtain ⟨a, haP, haQ⟩ := OrderingSpace.exists_mem_notMem_of_ne hPQ
  have ha : a ≠ 0 := by
    rintro rfl
    exact haQ (zero_mem _)
  obtain ⟨v, hv⟩ := exists_sq_bounds hK ha hk
  refine ⟨v ^ 2 / (v ^ 2 + (2 * k + 1)), fun R => ?_, ?_, ?_⟩
  · let := R.linearOrder
    have := R.isStrictOrderedRing_linearOrder
    have hm : (0 : K) < v ^ 2 + (2 * k + 1) := by positivity
    rw [← R.linearOrder_nonneg_iff, ← R.linearOrder_nonneg_iff, sub_nonneg, div_le_one₀ hm]
    exact ⟨by positivity, le_add_of_nonneg_right (by positivity)⟩
  · have h := (hv P).1 haP
    let := P.linearOrder
    have := P.isStrictOrderedRing_linearOrder
    have hm : (0 : K) < v ^ 2 + (2 * k + 1) := by positivity
    rw [← P.linearOrder_nonneg_iff] at h ⊢
    have h₁ : 1 - (2 * k + 2) * (1 - v ^ 2 / (v ^ 2 + (2 * k + 1))) =
        (v ^ 2 - (2 * k + 1) ^ 2) / (v ^ 2 + (2 * k + 1)) := by
      field_simp
      ring
    rw [h₁]
    exact div_nonneg h hm.le
  · have h := (hv Q).2 ((Q.mem_or_neg_mem a).resolve_left haQ)
    let := Q.linearOrder
    have := Q.isStrictOrderedRing_linearOrder
    have hm : (0 : K) < v ^ 2 + (2 * k + 1) := by positivity
    rw [← Q.linearOrder_nonneg_iff] at h ⊢
    have h₁ : 1 - (2 * k + 2) * (v ^ 2 / (v ^ 2 + (2 * k + 1))) =
        (2 * k + 1) * (1 - v ^ 2) / (v ^ 2 + (2 * k + 1)) := by
      field_simp
      ring
    rw [h₁]
    exact div_nonneg (mul_nonneg (by positivity) h) hm.le

/-- For every order `P` there is an element that lies between `0` and `1` for all orders, that is
near `1` for the order `P` and near `0` for the orders in a given finite set that does not contain
`P`. -/
theorem exists_near_one_near_zero_finset [CharZero K] (hK : IsPRC K) (P : OrderingSpace K)
    {k : ℕ} (hk : k ≠ 0) (T : Finset (OrderingSpace K)) (hT : P ∉ T) :
    ∃ e : K, (∀ R : OrderingSpace K, e ∈ R.cone ∧ 1 - e ∈ R.cone) ∧
      (T.card - (2 * k + 2) * (1 - e) : K) ∈ P.cone ∧
        ∀ Q ∈ T, 1 - (2 * k + 2) * e ∈ Q.cone := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun R => by simp [one_mem], by simp, by simp⟩
  | insert Q T hQT ih =>
    rw [Finset.mem_insert, not_or] at hT
    obtain ⟨e, he, heP, heT⟩ := ih hT.2
    obtain ⟨d, hd, hdP, hdQ⟩ := exists_near_one_near_zero hK hT.1 hk
    refine ⟨d * e, fun R => ?_, ?_, fun R hR => ?_⟩
    · have h₁ := he R
      have h₂ := hd R
      let := R.linearOrder
      have := R.isStrictOrderedRing_linearOrder
      rw [← R.linearOrder_nonneg_iff, ← R.linearOrder_nonneg_iff] at h₁ h₂ ⊢
      constructor
      · exact mul_nonneg h₂.1 h₁.1
      · nlinarith [mul_nonneg h₂.1 h₁.2]
    · have h₁ := he P
      have h₂ := hd P
      let := P.linearOrder
      have := P.isStrictOrderedRing_linearOrder
      rw [← P.linearOrder_nonneg_iff, ← P.linearOrder_nonneg_iff] at h₁ h₂
      rw [← P.linearOrder_nonneg_iff] at heP hdP ⊢
      rw [Finset.card_insert_of_notMem hQT]
      have h₃ : (0 : K) ≤ (2 * k + 2) * ((1 - d) * (1 - e)) :=
        mul_nonneg (by positivity) (mul_nonneg h₂.2 h₁.2)
      push_cast
      linarith
    · have h₁ := he R
      have h₂ := hd R
      rcases Finset.mem_insert.1 hR with rfl | hR
      · let := R.linearOrder
        have := R.isStrictOrderedRing_linearOrder
        rw [← R.linearOrder_nonneg_iff, ← R.linearOrder_nonneg_iff] at h₁ h₂
        rw [← R.linearOrder_nonneg_iff] at hdQ ⊢
        have h₃ : (0 : K) ≤ (2 * k + 2) * (d * (1 - e)) :=
          mul_nonneg (by positivity) (mul_nonneg h₂.1 h₁.2)
        linarith
      · have h₄ := heT R hR
        let := R.linearOrder
        have := R.isStrictOrderedRing_linearOrder
        rw [← R.linearOrder_nonneg_iff, ← R.linearOrder_nonneg_iff] at h₁ h₂
        rw [← R.linearOrder_nonneg_iff] at h₄ ⊢
        have h₃ : (0 : K) ≤ (2 * k + 2) * ((1 - d) * e) :=
          mul_nonneg (by positivity) (mul_nonneg h₂.2 h₁.1)
        linarith

/-- **Approximation.** Let `K` be a pseudo real closed field of characteristic zero with finitely
many orders, and let `f` be a function from the set of the orders to the natural numbers. Then there
is an element `x` of `K` such that `f P ≤ x ≤ f P + 1` for every order `P`. -/
theorem exists_forall_mem_cone [CharZero K] (hK : IsPRC K) [Finite (OrderingSpace K)]
    (f : OrderingSpace K → ℕ) :
    ∃ x : K, ∀ P : OrderingSpace K, x - f P ∈ P.cone ∧ (f P + 1 : K) - x ∈ P.cone := by
  classical
  have := Fintype.ofFinite (OrderingSpace K)
  let n := Fintype.card (OrderingSpace K)
  let c := ∑ P, (f P + 1)
  let k := n * c + 1
  choose e he heP heQ using fun P : OrderingSpace K =>
    exists_near_one_near_zero_finset hK P (k := k) (Nat.succ_ne_zero _) (Finset.univ.erase P)
      (Finset.notMem_erase P _)
  refine ⟨∑ P, (f P + 1 / 2) * e P, fun P₀ => ?_⟩
  let := P₀.linearOrder
  have := P₀.isStrictOrderedRing_linearOrder
  rw [← P₀.linearOrder_nonneg_iff, ← P₀.linearOrder_nonneg_iff]
  -- the elements `e P` differ little from `0` and `1`
  have hn : (1 : K) ≤ n := by
    have : 0 < n := Fintype.card_pos_iff.2 ⟨P₀⟩
    exact_mod_cast this
  have hdiff (P : OrderingSpace K) :
      |(2 * k + 2) * (e P - if P = P₀ then 1 else 0)| ≤ (n : K) := by
    have h₁ := he P P₀
    rw [← P₀.linearOrder_nonneg_iff, ← P₀.linearOrder_nonneg_iff] at h₁
    have hk : (0 : K) ≤ 2 * k + 2 := by positivity
    by_cases hP : P = P₀
    · subst hP
      have h₂ := heP P
      rw [← P.linearOrder_nonneg_iff, Finset.card_erase_of_mem (Finset.mem_univ P)] at h₂
      have h₃ : (((Finset.univ : Finset (OrderingSpace K)).card - 1 : ℕ) : K) ≤ n :=
        Nat.cast_le.2 (Nat.sub_le _ _)
      rw [ite_eq_left rfl, abs_le]
      constructor <;> nlinarith [mul_nonneg hk h₁.2]
    · have h₂ := heQ P P₀ (Finset.mem_erase.2 ⟨fun h => hP h.symm, Finset.mem_univ _⟩)
      rw [← P₀.linearOrder_nonneg_iff] at h₂
      rw [ite_eq_right hP, abs_le]
      constructor <;> nlinarith [mul_nonneg hk h₁.1]
  have hsum : |(2 * k + 2) * (∑ P, (f P + 1 / 2) * e P - (f P₀ + 1 / 2))| ≤ (n * c : K) := by
    have h₁ : (2 * k + 2) * (∑ P, (f P + 1 / 2) * e P - (f P₀ + 1 / 2)) =
        ∑ P, (f P + 1 / 2) * ((2 * k + 2) * (e P - if P = P₀ then 1 else 0)) := by
      have h₂ : (f P₀ + 1 / 2 : K) =
          ∑ P, ((f P : K) + 1 / 2) * (if P = P₀ then 1 else 0) := by
        simp
      rw [h₂, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h₁]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₃ : (n * c : K) = ∑ P, ((f P : K) + 1) * n := by
      rw [← Finset.sum_mul, mul_comm]
      simp [c]
    rw [h₃]
    refine Finset.sum_le_sum fun P _ => ?_
    have h₄ : (0 : K) ≤ f P + 1 / 2 := by positivity
    rw [abs_mul, abs_of_nonneg h₄]
    refine mul_le_mul ?_ (hdiff P) (abs_nonneg _) (by positivity)
    linarith
  have hk : (2 * k + 2 : K) = 2 * (n * c) + 4 := by
    simp only [k]
    push_cast
    ring
  have hnc : (0 : K) ≤ n * c := by positivity
  rw [abs_le] at hsum
  constructor
  · by_contra! h
    have h₁ : ∑ P, (f P + 1 / 2) * e P - (f P₀ + 1 / 2) < -(1 / 2) := by linarith
    nlinarith [hsum.1]
  · by_contra! h
    have h₁ : 1 / 2 < ∑ P, (f P + 1 / 2) * e P - (f P₀ + 1 / 2) := by linarith
    nlinarith [hsum.2]

end Bounds

end P0048
