module

public import Formalized.P0160.PlaceBounds
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Remainders of powers modulo a polynomial, with bounds for the coefficients

Let `M` be a subfield of a field `L`, let `A` be a polynomial ring in finitely many variables over
`M`, and let `p` be a polynomial over `A` of degree `δ ≥ 1` with the leading coefficient `l`. For
every `n` the polynomial `l ^ n * Y ^ n` is congruent modulo `p` to a polynomial of degree less than
`δ`. Its coefficients belong to `A`; their degree and the size of their coefficients grow at most
linearly with `n` (`P0160.exists_remainder`).

The size is measured with an arbitrary absolute value of `L`. The number `t` in the bounds is `0`
if the absolute value is not Archimedean, and `log 2` in general; this is expressed by
`P0160.Tame`.
-/

@[expose] public section

open MvPolynomial

namespace P0160

variable {L : Type*} [Field L]

/-- The absolute value of a sum of `n` numbers is at most the largest absolute value of a summand,
multiplied with `exp (log₂ n * t)`. -/
def Tame (v : AbsoluteValue L ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ {α : Type} (s : Finset α) {x : α → L} {M : ℝ}, (∀ i ∈ s, v (x i) ≤ Real.exp M) →
    v (∑ i ∈ s, x i) ≤ Real.exp (M + Real.logb 2 s.card * t)

theorem Tame.sub_le {v : AbsoluteValue L ℝ} {t : ℝ} (h : Tame v t) {x y : L} {M : ℝ}
    (hx : v x ≤ Real.exp M) (hy : v y ≤ Real.exp M) : v (x - y) ≤ Real.exp (M + t) := by
  have h1 := h.2 (Finset.univ : Finset Bool) (x := fun i => if i then x else -y) (M := M)
    fun i _ => by
      cases i
      · simpa using hy
      · simpa using hx
  simpa [sub_eq_add_neg] using h1

/-- An upper bound for the absolute values of the elements of a finite set. -/
noncomputable def setSize (T : Finset L) (v : AbsoluteValue L ℝ) : ℝ :=
  ∑ κ ∈ T, max 0 (Real.log (v κ))

theorem setSize_nonneg (T : Finset L) (v : AbsoluteValue L ℝ) : 0 ≤ setSize T v :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem abv_le_exp_setSize {T : Finset L} {κ : L} (hκ : κ ∈ T) (v : AbsoluteValue L ℝ) :
    v κ ≤ Real.exp (setSize T v) := by
  have h1 : max 0 (Real.log (v κ)) ≤ setSize T v :=
    Finset.single_le_sum (f := fun κ => max 0 (Real.log (v κ))) (fun _ _ => le_max_left _ _) hκ
  by_cases h0 : κ = 0
  · rw [h0, map_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.log_le_iff_le_exp (v.pos h0)]
    exact (le_max_right _ _).trans h1

variable {M : Subfield L} {d : ℕ}

/-- The polynomial `q` has degree at most `n * Δ`, and its coefficients have absolute values of at
most `exp (n * (setSize T + log₂ (2 s) * t))`. -/
def PolyBound (T : Finset L) (s Δ n : ℕ) (q : MvPolynomial (Fin d) M) : Prop :=
  q.totalDegree ≤ n * Δ ∧ ∀ (v : AbsoluteValue L ℝ) (t : ℝ), Tame v t → ∀ γ,
    v (q.coeff γ) ≤ Real.exp (n * (setSize T v + Real.logb 2 (2 * s) * t))

/-- The polynomial `u` has degree at most `Δ`, at most `s` terms, and its coefficients belong to
`T`. -/
structure Basic (T : Finset L) (s Δ : ℕ) (u : MvPolynomial (Fin d) M) : Prop where
  degree : u.totalDegree ≤ Δ
  card : u.support.card ≤ s
  mem : ∀ γ ∈ u.support, (u.coeff γ : L) ∈ T

variable {T : Finset L} {s Δ n : ℕ}

theorem polyBound_zero (n : ℕ) : PolyBound T s Δ n (0 : MvPolynomial (Fin d) M) := by
  refine ⟨by simp, fun v t _ γ => ?_⟩
  simpa using (Real.exp_pos _).le

theorem logb_two_mul_nonneg (s : ℕ) : 0 ≤ Real.logb 2 (2 * s) := by
  have := logb_natCast_nonneg (2 * s)
  push_cast at this
  exact this

theorem polyBound_one : PolyBound T s Δ 0 (1 : MvPolynomial (Fin d) M) := by
  classical
  refine ⟨by simp, fun v t _ γ => ?_⟩
  rw [coeff_one, Nat.cast_zero, zero_mul, Real.exp_zero]
  split <;> simp

theorem PolyBound.coeff_basic_mul {u q : MvPolynomial (Fin d) M} (hu : Basic T s Δ u)
    (hq : PolyBound T s Δ n q) {v : AbsoluteValue L ℝ} {t : ℝ} (ht : Tame v t) (γ : Fin d →₀ ℕ) :
    v ((u * q).coeff γ) ≤
      Real.exp (n * (setSize T v + Real.logb 2 (2 * s) * t) + setSize T v + Real.logb 2 s * t) := by
  classical
  -- the coefficient as a sum over the support of `u`
  have h1 : (u * q).coeff γ =
      ∑ δ ∈ u.support, if δ ≤ γ then u.coeff δ * q.coeff (γ - δ) else 0 := by
    conv_lhs => rw [u.as_sum, Finset.sum_mul, coeff_sum]
    exact Finset.sum_congr rfl fun δ _ => coeff_monomial_mul' _ _ _ _
  rw [h1, AddSubmonoidClass.coe_finsetSum]
  have h2 := ht.2 u.support (x := fun δ => ((if δ ≤ γ then u.coeff δ * q.coeff (γ - δ) else 0 : M) :
    L)) (M := n * (setSize T v + Real.logb 2 (2 * s) * t) + setSize T v) fun δ hδ => by
      split
      · rw [Subfield.coe_mul, map_mul, add_comm, Real.exp_add]
        exact mul_le_mul (abv_le_exp_setSize (hu.mem δ hδ) v) (hq.2 v t ht _) (v.nonneg _)
          (Real.exp_pos _).le
      · rw [ZeroMemClass.coe_zero, map_zero]
        exact (Real.exp_pos _).le
  refine h2.trans (Real.exp_le_exp.2 (add_le_add_right (mul_le_mul_of_nonneg_right ?_ ht.1) _))
  rcases Nat.eq_zero_or_pos u.support.card with h3 | h3
  · rw [h3]
    simpa using logb_natCast_nonneg s
  · exact Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast h3) (by exact_mod_cast hu.card)

/-- One step of the recursion. -/
theorem PolyBound.step {u u' q q' : MvPolynomial (Fin d) M} (hs : 1 ≤ s) (hu : Basic T s Δ u)
    (hu' : Basic T s Δ u') (hq : PolyBound T s Δ n q) (hq' : PolyBound T s Δ n q') :
    PolyBound T s Δ (n + 1) (u * q - u' * q') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), fun v t ht γ => ?_⟩
  · exact (totalDegree_mul _ _).trans (by linarith [hu.degree, hq.1])
  · exact (totalDegree_mul _ _).trans (by linarith [hu'.degree, hq'.1])
  · rw [AddMonoidAlgebra.coeff_sub, sub_apply, Subfield.coe_sub]
    refine (ht.sub_le (hq.coeff_basic_mul hu ht γ) (hq'.coeff_basic_mul hu' ht γ)).trans
      (Real.exp_le_exp.2 (le_of_eq ?_))
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hs)
    rw [Real.logb_mul two_ne_zero hs', Real.logb_self_eq_one one_lt_two]
    push_cast
    ring

theorem Basic.zero : Basic T s Δ (0 : MvPolynomial (Fin d) M) :=
  ⟨by simp, by simp, by simp⟩

theorem PolyBound.mul {u q : MvPolynomial (Fin d) M} (hs : 1 ≤ s) (hu : Basic T s Δ u)
    (hq : PolyBound T s Δ n q) : PolyBound T s Δ (n + 1) (u * q) := by
  simpa using hq.step hs hu .zero (polyBound_zero n)

theorem PolyBound.pow_mul {u q : MvPolynomial (Fin d) M} (hs : 1 ≤ s) (hu : Basic T s Δ u)
    (hq : PolyBound T s Δ n q) (m : ℕ) : PolyBound T s Δ (n + m) (u ^ m * q) := by
  induction m with
  | zero => simpa using hq
  | succ m ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.mul hs hu

/-- **Remainders with bounds.** -/
theorem exists_remainder {p : Polynomial (MvPolynomial (Fin d) M)} {δ : ℕ}
    (hδ : p.natDegree = δ + 1) (hs : 1 ≤ s) (hp : ∀ i, Basic T s Δ (p.coeff i))
    {q : MvPolynomial (Fin d) M} (hq : PolyBound T s Δ n q) (m : ℕ) :
    ∃ c : Fin (δ + 1) → MvPolynomial (Fin d) M, (∀ i, PolyBound T s Δ (n + m) (c i)) ∧
      ∃ Q : Polynomial (MvPolynomial (Fin d) M),
        Polynomial.C (p.leadingCoeff ^ m * q) * Polynomial.X ^ m =
          ∑ i : Fin (δ + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) + p * Q := by
  induction m with
  | zero =>
    refine ⟨Fin.cons q 0, fun i => ?_, 0, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using hq
      | succ i => simpa using polyBound_zero _
    · rw [Fin.sum_univ_succ]
      simp
  | succ m ih =>
    obtain ⟨c, hc, Q, hQ⟩ := ih
    -- the coefficients of the product with `Y`, and the contribution of the highest one
    let c' : Fin (δ + 1) → MvPolynomial (Fin d) M := Fin.cons 0 fun i : Fin δ => c i.castSucc
    refine ⟨fun i => p.leadingCoeff * c' i - p.coeff i * c (Fin.last δ), fun i => ?_,
      Polynomial.C p.leadingCoeff * Polynomial.X * Q + Polynomial.C (c (Fin.last δ)), ?_⟩
    · refine PolyBound.step hs (hp _) (hp _) ?_ (hc _)
      cases i using Fin.cases with
      | zero => simpa [c'] using polyBound_zero _
      | succ i => simpa [c'] using hc _
    · have h1 : p = Polynomial.C p.leadingCoeff * Polynomial.X ^ (δ + 1) +
          ∑ i : Fin (δ + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (i : ℕ) := by
        conv_lhs => rw [p.as_sum_range_C_mul_X_pow, hδ, Finset.sum_range_succ, add_comm,
          Finset.sum_range]
        rw [Polynomial.leadingCoeff, hδ]
      have h2 : ∑ i : Fin (δ + 1), Polynomial.C (c' i) * Polynomial.X ^ (i : ℕ) +
          Polynomial.C (c (Fin.last δ)) * Polynomial.X ^ (δ + 1) =
            (∑ i : Fin (δ + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) * Polynomial.X := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := δ)]
        simp only [c', Fin.cons_zero, Fin.cons_succ, map_zero, zero_mul, zero_add, Fin.val_succ,
          Fin.val_castSucc, Fin.val_last, add_mul, Finset.sum_mul, pow_succ, mul_assoc]
      have h3 : Polynomial.C (p.leadingCoeff ^ (m + 1) * q) * Polynomial.X ^ (m + 1) =
          Polynomial.C p.leadingCoeff * Polynomial.X *
            (Polynomial.C (p.leadingCoeff ^ m * q) * Polynomial.X ^ m) := by
        simp only [map_mul, map_pow]
        ring
      have h4 : ∑ i : Fin (δ + 1), Polynomial.C (p.leadingCoeff * c' i - p.coeff i *
          c (Fin.last δ)) * Polynomial.X ^ (i : ℕ) + Polynomial.C (c (Fin.last δ)) *
            ∑ i : Fin (δ + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (i : ℕ) =
              Polynomial.C p.leadingCoeff *
                ∑ i : Fin (δ + 1), Polynomial.C (c' i) * Polynomial.X ^ (i : ℕ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, map_mul]
        ring
      rw [h3, hQ]
      linear_combination Polynomial.C p.leadingCoeff * (-h2) - h4 -
        Polynomial.C (c (Fin.last δ)) * h1

end P0160
