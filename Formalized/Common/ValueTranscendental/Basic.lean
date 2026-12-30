module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Elements with a new value over an algebraically closed field

Let `V` be a valuation ring of a field `A`, let `M` be an algebraically closed subfield of `A`, and
let `z` be an element of `A` whose value is not the value of an element of `M`. Then nonzero
monomials `a * z ^ i` with coefficients in `M` and different exponents `i` have different values.
Therefore the values on the field `M⟮z⟯` are known, and the residue field does not grow.

* `ValuationSubring.valuation_sum_mul_pow`: the value of a sum of monomials `a i * z ^ i` is the
  maximum of the values of the monomials.
* `ValuationSubring.exists_valuation_eq_of_mem_adjoin`: the value of every nonzero element of `M⟮z⟯`
  is the value of a monomial `a * z ^ n`, where `n` is an integer.
* `ValuationSubring.exists_valuation_sub_lt_one`: if `y` is algebraic over `M⟮z⟯` and has the value
  `1`, then `y` is congruent to an element of `M` modulo the maximal ideal of `V`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace ValuationSubring

variable {M A : Type*} [Field M] [IsAlgClosed M] [Field A] [Algebra M A] (V : ValuationSubring A)
  {z : A}

section

variable (hz : ∀ a : M, V.valuation z ≠ V.valuation (algebraMap M A a))

include hz

omit [IsAlgClosed M] in
theorem ne_zero_of_forall_valuation_ne : z ≠ 0 := by
  rintro rfl
  exact hz 0 (by rw [map_zero, map_zero, map_zero])

omit [IsAlgClosed M] in
theorem valuation_ne_zero_of_forall_valuation_ne : V.valuation z ≠ 0 :=
  V.valuation.ne_zero_iff.2 (V.ne_zero_of_forall_valuation_ne hz)

/-- No power of `z` with an exponent different from `0` has the value of an element of `M`. -/
theorem valuation_zpow_ne {n : ℤ} (hn : n ≠ 0) (a : M) :
    V.valuation z ^ n ≠ V.valuation (algebraMap M A a) := by
  have key (k : ℕ) (hk : k ≠ 0) (b : M) : V.valuation z ^ k ≠ V.valuation (algebraMap M A b) := by
    intro h
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (Nat.pos_of_ne_zero hk)
    rw [map_pow, map_pow] at h
    exact hz c ((pow_left_inj₀ zero_le zero_le hk).1 h)
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast key k (by simpa using hn) a
  · intro h
    refine key k (by simpa using hn) a⁻¹ ?_
    rw [map_inv₀, map_inv₀, ← h, zpow_neg, inv_inv, zpow_natCast]

/-- Nonzero monomials with different exponents have different values. -/
theorem valuation_mul_zpow_ne {a : M} (ha : a ≠ 0) (b : M) {m n : ℤ} (hmn : m ≠ n) :
    V.valuation (algebraMap M A a) * V.valuation z ^ m ≠
      V.valuation (algebraMap M A b) * V.valuation z ^ n := by
  intro h
  have hz₀ := V.valuation_ne_zero_of_forall_valuation_ne hz
  have ha₀ : V.valuation (algebraMap M A a) ≠ 0 := by simpa using ha
  refine V.valuation_zpow_ne hz (sub_ne_zero.2 hmn) (b / a) ?_
  rw [map_div₀, map_div₀, zpow_sub₀ hz₀, div_eq_div_iff (zpow_ne_zero _ hz₀) ha₀, mul_comm, h]

/-- `valuation_mul_zpow_ne` for natural exponents. -/
theorem valuation_mul_pow_ne {a : M} (ha : a ≠ 0) (b : M) {i j : ℕ} (hij : i ≠ j) :
    V.valuation (algebraMap M A a) * V.valuation z ^ i ≠
      V.valuation (algebraMap M A b) * V.valuation z ^ j := by
  exact_mod_cast V.valuation_mul_zpow_ne hz ha b (Nat.cast_injective.ne hij)

/-- The value of a sum of monomials is the maximum of the values of the monomials. -/
theorem valuation_sum_mul_pow (s : Finset ℕ) (a : ℕ → M) :
    V.valuation (∑ i ∈ s, algebraMap M A (a i) * z ^ i) =
      s.sup fun i => V.valuation (algebraMap M A (a i)) * V.valuation z ^ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih]
    by_cases ha : a i = 0
    · simp [ha]
    · rw [Valuation.map_add_of_distinct_val, map_mul, map_pow]
      rw [ih, map_mul, map_pow]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simp [bot_eq_zero, ha, V.ne_zero_of_forall_valuation_ne hz]
      · obtain ⟨j, hj, hj'⟩ := s.exists_mem_eq_sup hs
          fun i => V.valuation (algebraMap M A (a i)) * V.valuation z ^ i
        rw [hj']
        exact V.valuation_mul_pow_ne hz ha _ fun h => hi (h ▸ hj)

/-- The value of a polynomial in `z` is the maximum of the values of the monomials. -/
theorem valuation_aeval (P : M[X]) : V.valuation (aeval z P) =
    P.support.sup fun i => V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i := by
  rw [← V.valuation_sum_mul_pow hz, aeval_def, eval₂_eq_sum, Polynomial.sum]

/-- The monomial of a polynomial in `z` that determines its value. -/
theorem exists_valuation_aeval_eq {P : M[X]} (hP : aeval z P ≠ 0) : ∃ i, P.coeff i ≠ 0 ∧
    V.valuation (aeval z P) = V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i := by
  have hs : P.support.Nonempty := by
    rw [support_nonempty]
    rintro rfl
    exact hP (map_zero _)
  obtain ⟨i, hi, h⟩ := P.support.exists_mem_eq_sup hs
    fun i => V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i
  exact ⟨i, mem_support_iff.1 hi, (V.valuation_aeval hz P).trans h⟩

/-- The value of every nonzero element of `M⟮z⟯` is the value of a monomial. -/
theorem exists_valuation_eq_of_mem_adjoin {y : A} (hy : y ∈ M⟮z⟯) (hy0 : y ≠ 0) :
    ∃ (a : M) (n : ℤ), V.valuation y = V.valuation (algebraMap M A a) * V.valuation z ^ n := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff M y).1 hy
  rw [div_ne_zero_iff] at hy0
  obtain ⟨i, -, hi⟩ := V.exists_valuation_aeval_eq hz hy0.1
  obtain ⟨j, -, hj⟩ := V.exists_valuation_aeval_eq hz hy0.2
  have hz₀ := V.valuation_ne_zero_of_forall_valuation_ne hz
  refine ⟨P.coeff i / Q.coeff j, i - j, ?_⟩
  rw [map_div₀, hi, hj, map_div₀, map_div₀, zpow_sub₀ hz₀, zpow_natCast, zpow_natCast,
    mul_div_mul_comm]

/-- The value of a polynomial in `z` is not smaller than the values of its monomials. -/
theorem valuation_coeff_mul_pow_le (P : M[X]) (i : ℕ) :
    V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i ≤ V.valuation (aeval z P) := by
  by_cases hi : P.coeff i = 0
  · simp [hi]
  · rw [V.valuation_aeval hz]
    exact Finset.le_sup (f := fun i => V.valuation (algebraMap M A (P.coeff i)) * V.valuation z ^ i)
      (mem_support_iff.2 hi)

/-- Every element of the field `M⟮z⟯` that belongs to the valuation ring is congruent to an element
of `M` modulo the maximal ideal. -/
theorem exists_valuation_sub_lt_one_of_mem_adjoin {y : A} (hy : y ∈ M⟮z⟯)
    (hy1 : V.valuation y ≤ 1) : ∃ c : M, V.valuation (y - algebraMap M A c) < 1 := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff M y).1 hy
  by_cases hQ : aeval z Q = 0
  · exact ⟨0, by simp [hQ]⟩
  -- the dominating monomial of the denominator determines the element of `M`
  obtain ⟨j, hQj, hj⟩ := V.exists_valuation_aeval_eq hz hQ
  have hQ₀ : 0 < V.valuation (aeval z Q) := pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 hQ)
  have hPQ : V.valuation (aeval z P) ≤ V.valuation (aeval z Q) := by
    rwa [map_div₀, div_le_one₀ hQ₀] at hy1
  have hlt (R : M[X]) (hR : V.valuation (aeval z R) ≤ V.valuation (aeval z Q)) {i : ℕ}
      (hij : i ≠ j) :
      V.valuation (algebraMap M A (R.coeff i)) * V.valuation z ^ i < V.valuation (aeval z Q) :=
    ((V.valuation_coeff_mul_pow_le hz R i).trans hR).lt_of_ne
      (hj ▸ (V.valuation_mul_pow_ne hz hQj _ hij.symm).symm)
  set c := P.coeff j / Q.coeff j with hc
  have hc₁ : V.valuation (algebraMap M A c) ≤ 1 := by
    have h := (V.valuation_coeff_mul_pow_le hz P j).trans (hPQ.trans_eq hj)
    have hz₀ : 0 < V.valuation z ^ j :=
      pos_iff_ne_zero.2 (pow_ne_zero _ (V.valuation_ne_zero_of_forall_valuation_ne hz))
    rw [hc, map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using hQj))]
    exact le_of_mul_le_mul_right h hz₀
  refine ⟨c, ?_⟩
  have h : aeval z P / aeval z Q - algebraMap M A c = aeval z (P - C c * Q) / aeval z Q := by
    rw [map_sub, map_mul, aeval_C, sub_div, mul_div_cancel_right₀ _ hQ]
  have hbot : ⊥ < V.valuation (aeval z Q) := by rwa [bot_eq_zero]
  rw [h, map_div₀, div_lt_one₀ hQ₀, V.valuation_aeval hz, Finset.sup_lt_iff hbot]
  intro i _
  rw [coeff_sub, coeff_C_mul]
  rcases eq_or_ne i j with rfl | hij
  · rwa [hc, div_mul_cancel₀ _ hQj, sub_self, map_zero, map_zero, zero_mul]
  · rw [map_sub]
    rcases le_max_iff.1 (V.valuation.map_sub (algebraMap M A (P.coeff i))
      (algebraMap M A (c * Q.coeff i))) with h | h
    · exact (mul_le_mul_left h _).trans_lt (hlt P hPQ hij)
    · refine (mul_le_mul_left (h.trans ?_) _).trans_lt (hlt Q le_rfl hij)
      rw [map_mul, map_mul]
      exact mul_le_of_le_one_left' hc₁

omit hz in
/-- If a polynomial over `M` whose leading coefficient has the value `1` takes a value smaller than
`1` at `y`, then `y` is congruent to one of its roots. -/
theorem exists_valuation_sub_lt_one_of_aeval {y : A} {Q : M[X]}
    (hQ : V.valuation (algebraMap M A Q.leadingCoeff) = 1) (hy : V.valuation (aeval y Q) < 1) :
    ∃ c : M, V.valuation (y - algebraMap M A c) < 1 := by
  by_contra! h
  refine hy.not_ge ?_
  rw [(IsAlgClosed.splits Q).eq_prod_roots, map_mul, map_mul, aeval_C, hQ, one_mul,
    map_multiset_prod, map_multiset_prod]
  refine Multiset.one_le_prod_of_one_le fun v hv => ?_
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply] at hv
  obtain ⟨c, -, rfl⟩ := hv
  simpa using h c

/-- The residue field does not grow: if `y` is algebraic over `M⟮z⟯` and has the value `1`, then `y`
is congruent to an element of `M` modulo the maximal ideal of `V`. -/
theorem exists_valuation_sub_lt_one {y : A} (hy : IsAlgebraic M⟮z⟯ y) (hy1 : V.valuation y = 1) :
    ∃ c : M, V.valuation (y - algebraMap M A c) < 1 := by
  obtain ⟨P, hP, hPy⟩ := hy
  -- divide the equation by a coefficient of maximal value
  obtain ⟨m, hm, hmax⟩ := P.support.exists_max_image (fun i => V.valuation (P.coeff i : A))
    (support_nonempty.2 hP)
  have hPm : (P.coeff m : A) ≠ 0 := by simpa using hm
  -- the new coefficients are congruent to elements of `M`
  have key (i : ℕ) : ∃ c : M, V.valuation ((P.coeff i : A) / P.coeff m - algebraMap M A c) < 1 ∧
      (c ≠ 0 → V.valuation (algebraMap M A c) = 1) := by
    have hle : V.valuation ((P.coeff i : A) / P.coeff m) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 hPm))]
      by_cases hi : i ∈ P.support
      · exact hmax i hi
      · simp [notMem_support_iff.1 hi]
    rcases hle.lt_or_eq with hlt | heq
    · exact ⟨0, by simpa using hlt, fun h => absurd rfl h⟩
    · obtain ⟨c, hc⟩ := V.exists_valuation_sub_lt_one_of_mem_adjoin hz
        (div_mem (P.coeff i).2 (P.coeff m).2) hle
      refine ⟨c, hc, fun _ => ?_⟩
      rw [← heq] at hc ⊢
      rw [Valuation.map_sub_swap] at hc
      exact V.valuation.map_eq_of_sub_lt hc
  choose c hc hc₁ using key
  let Q : M[X] := ∑ i ∈ P.support, C (c i) * X ^ i
  have hcoeff (i : ℕ) : Q.coeff i = if i ∈ P.support then c i else 0 := by
    simp [Q]
  have hQ₀ : Q ≠ 0 := by
    intro h
    have h' := hcoeff m
    rw [h, ite_eq_left hm, coeff_zero] at h'
    simpa [← h', hPm] using hc m
  have hQ : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hQ₀
  refine V.exists_valuation_sub_lt_one_of_aeval (Q := Q) ?_ ?_
  · rw [leadingCoeff, hcoeff] at hQ ⊢
    split_ifs at hQ ⊢ with h
    exacts [hc₁ _ hQ, absurd rfl hQ]
  · have h₀ : ∑ i ∈ P.support, (P.coeff i : A) / P.coeff m * y ^ i = 0 := by
      have : ∑ i ∈ P.support, (P.coeff i : A) * y ^ i = 0 := by
        rw [← hPy, aeval_def, eval₂_eq_sum, Polynomial.sum]
        rfl
      rw [← zero_div (P.coeff m : A), ← this, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_right_comm]
    have h₁ : aeval y Q =
        -∑ i ∈ P.support, ((P.coeff i : A) / P.coeff m - algebraMap M A (c i)) * y ^ i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, h₀, zero_sub, neg_neg]
      simp [Q]
    rw [h₁, Valuation.map_neg]
    refine V.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, hy1, one_pow, mul_one]
    exact hc i

end

end ValuationSubring
