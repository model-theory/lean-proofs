module

public import Formalized.P0086.Tame.AlgebraicElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# P0086: elements with a new value

Let `N` be a field with a valuation `v` and let `C` be a subfield. An element `t` of `N` is value
transcendental over `C` if no positive power of `t` has the value of an element of `C`. Then the
value of a polynomial in `t` with coefficients in `C` is the greatest value of its monomials, and
the values of the elements of `C(t)` have the form `v c * v t ^ s` with a unique integer `s`, the
*exponent* (`ValuationSubring.HasExponent`). If `C` is algebraically closed, then a power of the
value of an element that is algebraic over `C(t)` has this form, and the integral elements that are
algebraic over `C(t)` have the residues of elements of `C`.
-/

@[expose] public section

open IsLocalRing Polynomial IntermediateField

/-- If `x` and `x'` have the same leading term, and `y` and `y'`, too, then the quotients have the
same leading term. -/
theorem Valuation.map_div_sub_div_lt {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation N Γ₀) {x x' y y' : N} (hx : v (x - x') < v x) (hy : v (y - y') < v y) :
    v (x / y - x' / y') < v (x / y) := by
  have hy0 : v y ≠ 0 := (zero_le.trans_lt hy).ne'
  have hx0 : v x ≠ 0 := (zero_le.trans_lt hx).ne'
  have h1 : v y' = v y := by
    rw [show y' = y - (y - y') by ring]
    exact v.map_sub_eq_of_lt_left hy
  have hyne : y ≠ 0 := v.ne_zero_iff.1 hy0
  have hyne' : y' ≠ 0 := v.ne_zero_iff.1 (h1 ▸ hy0)
  have h2 : x / y - x' / y' = ((x - x') * y - x * (y - y')) / (y * y') := by
    field_simp
    ring
  rw [h2, map_div₀, map_div₀, map_mul, h1, div_lt_iff₀ (pos_iff_ne_zero.2 (mul_ne_zero hy0 hy0)),
    ← mul_assoc, div_mul_cancel₀ _ hy0]
  refine v.map_sub_lt ?_ ?_
  · rw [map_mul]
    exact mul_lt_mul_of_pos_right hx (pos_iff_ne_zero.2 hy0)
  · rw [map_mul]
    exact mul_lt_mul_of_pos_left hy (pos_iff_ne_zero.2 hx0)

namespace ValuationSubring

variable {C N : Type*} [Field C] [Field N] [Algebra C N] (V : ValuationSubring N) (t : N)

variable (C) in
/-- **Value transcendental elements.** No positive power of `t` has the value of an element of
`C`. -/
def IsValueTranscendental : Prop :=
  ∀ (n : ℕ) (c : C), n ≠ 0 → V.valuation (t ^ n) ≠ V.valuation (algebraMap C N c)

variable (C) in
/-- The element `γ` of the value group has the *exponent* `s` if it is the value of `c * t ^ s` for
a nonzero element `c` of `C`. -/
def HasExponent (γ : V.ValueGroup) (s : ℤ) : Prop :=
  ∃ c : C, c ≠ 0 ∧ γ = V.valuation (algebraMap C N c * t ^ s)

variable {V t}

theorem IsValueTranscendental.ne_zero (h : V.IsValueTranscendental C t) : t ≠ 0 := by
  rintro rfl
  exact h 1 0 one_ne_zero (by simp)

theorem HasExponent.mul {γ δ : V.ValueGroup} {s r : ℤ} (ht : t ≠ 0) (h : V.HasExponent C t γ s)
    (h' : V.HasExponent C t δ r) : V.HasExponent C t (γ * δ) (s + r) := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨d, hd, rfl⟩ := h'
  refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
  rw [← map_mul, map_mul (algebraMap C N), zpow_add₀ ht]
  congr 1
  ring

theorem HasExponent.pow {γ : V.ValueGroup} {s : ℤ} (h : V.HasExponent C t γ s) (n : ℕ) :
    V.HasExponent C t (γ ^ n) (s * n) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c ^ n, pow_ne_zero n hc, ?_⟩
  rw [← map_pow, map_pow (algebraMap C N), zpow_mul, zpow_natCast, mul_pow]

/-- The exponent is unique. -/
theorem HasExponent.unique (ht : V.IsValueTranscendental C t) {γ : V.ValueGroup} {s r : ℤ}
    (h : V.HasExponent C t γ s) (h' : V.HasExponent C t γ r) : s = r := by
  have key : ∀ {s r : ℤ}, V.HasExponent C t γ s → V.HasExponent C t γ r → ¬ s < r := by
    rintro s r ⟨c, hc, rfl⟩ ⟨d, hd, h⟩ hlt
    have ht0 := ht.ne_zero
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
    refine ht n (c / d) (fun h0 => ?_) ?_
    · rw [h0] at hn
      exact hlt.ne (sub_eq_zero.1 hn).symm
    · have hd' : algebraMap C N d ≠ 0 := (_root_.map_ne_zero _).2 hd
      have h1 : (t ^ n : N) = t ^ r / t ^ s := by
        rw [← zpow_natCast, ← zpow_sub₀ ht0]
        exact congrArg _ hn.symm
      rw [h1, map_div₀, map_div₀ (algebraMap C N), map_div₀, div_eq_div_iff, ← map_mul, ← map_mul,
        mul_comm (t ^ r), h]
      · exact V.valuation.ne_zero_iff.2 (zpow_ne_zero s ht0)
      · exact V.valuation.ne_zero_iff.2 hd'
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- **The leading term of a polynomial.** -/
theorem IsValueTranscendental.exists_valuation_aeval_sub_lt (ht : V.IsValueTranscendental C t)
    {P : C[X]} (hP : P ≠ 0) : ∃ c : C, c ≠ 0 ∧ ∃ n : ℕ,
      V.valuation (aeval t P - algebraMap C N c * t ^ n) < V.valuation (aeval t P) := by
  classical
  have ht0 := ht.ne_zero
  let f (i : ℕ) : N := algebraMap C N (P.coeff i) * t ^ i
  have hf (i : ℕ) (hi : i ∈ P.support) : V.HasExponent C t (V.valuation (f i)) i :=
    ⟨P.coeff i, mem_support_iff.1 hi, by rw [zpow_natCast]⟩
  have hsum : aeval t P = ∑ i ∈ P.support, f i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  obtain ⟨n, hn, hmax⟩ := P.support.exists_max_image (fun i => V.valuation (f i))
    (support_nonempty.2 hP)
  have hlt (i : ℕ) (hi : i ∈ P.support \ {n}) : V.valuation (f i) < V.valuation (f n) := by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    refine lt_of_le_of_ne (hmax i hi.1) fun h => hi.2 ?_
    have h1 := hf i hi.1
    rw [h] at h1
    exact_mod_cast h1.unique ht (hf n hn)
  have hcn : P.coeff n ≠ 0 := mem_support_iff.1 hn
  have hfn : V.valuation (f n) ≠ 0 := V.valuation.ne_zero_iff.2
    (mul_ne_zero ((_root_.map_ne_zero _).2 hcn) (pow_ne_zero n ht0))
  refine ⟨P.coeff n, hcn, n, ?_⟩
  rw [hsum, V.valuation.map_sum_eq_of_lt hn hlt, Finset.sum_eq_add_sum_sdiff_singleton_of_mem hn,
    add_sub_cancel_left]
  exact V.valuation.map_sum_lt hfn hlt

/-- **The leading term of an element of `C(t)`.** -/
theorem IsValueTranscendental.exists_valuation_sub_lt (ht : V.IsValueTranscendental C t) {x : N}
    (hx : x ∈ C⟮t⟯) (hx0 : x ≠ 0) : ∃ c : C, c ≠ 0 ∧ ∃ s : ℤ,
      V.valuation (x - algebraMap C N c * t ^ s) < V.valuation x := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff C x).1 hx
  have hP : P ≠ 0 := by
    rintro rfl
    exact hx0 (by simp)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hx0 (by simp)
  obtain ⟨c, hc, n, hn⟩ := ht.exists_valuation_aeval_sub_lt hP
  obtain ⟨d, hd, m, hm⟩ := ht.exists_valuation_aeval_sub_lt hQ
  refine ⟨c / d, div_ne_zero hc hd, n - m, ?_⟩
  have h1 := V.valuation.map_div_sub_div_lt hn hm
  rwa [mul_div_mul_comm, ← map_div₀ (algebraMap C N), ← zpow_natCast, ← zpow_natCast,
    ← zpow_sub₀ ht.ne_zero] at h1

/-- The values of the elements of `C(t)`. -/
theorem IsValueTranscendental.exists_hasExponent (ht : V.IsValueTranscendental C t) {x : N}
    (hx : x ∈ C⟮t⟯) (hx0 : x ≠ 0) : ∃ s : ℤ, V.HasExponent C t (V.valuation x) s := by
  obtain ⟨c, hc, s, hs⟩ := ht.exists_valuation_sub_lt hx hx0
  refine ⟨s, c, hc, ?_⟩
  conv_rhs => rw [← sub_sub_cancel x (algebraMap C N c * t ^ s)]
  exact (V.valuation.map_sub_eq_of_lt_left hs).symm

/-- The residues of the elements of `C(t)`. -/
theorem IsValueTranscendental.exists_valuation_sub_lt_one (ht : V.IsValueTranscendental C t)
    {x : N} (hx : x ∈ C⟮t⟯) (hxV : x ∈ V) : ∃ c : C, V.valuation (x - algebraMap C N c) < 1 := by
  rcases ((V.valuation_le_one_iff x).2 hxV).lt_or_eq with h1 | h1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc, s, hs⟩ := ht.exists_valuation_sub_lt hx hx0
  have h2 : V.HasExponent C t 1 s := by
    refine ⟨c, hc, ?_⟩
    rw [← h1]
    conv_rhs => rw [← sub_sub_cancel x (algebraMap C N c * t ^ s)]
    exact (V.valuation.map_sub_eq_of_lt_left hs).symm
  have h3 : V.HasExponent C t 1 0 := ⟨1, one_ne_zero, by simp⟩
  rw [h2.unique ht h3, zpow_zero, mul_one, h1] at hs
  exact ⟨c, hs⟩

/-- **Values of elements that are algebraic over `C(t)`.** -/
theorem IsValueTranscendental.exists_hasExponent_pow (ht : V.IsValueTranscendental C t) {x : N}
    (hx : IsAlgebraic C⟮t⟯ x) (hx0 : x ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ s : ℤ, V.HasExponent C t (V.valuation x ^ n) s := by
  obtain ⟨n, hn, a, ha, h⟩ := V.valuation.exists_pow_eq_of_isAlgebraic hx hx0
  obtain ⟨s, hs⟩ := ht.exists_hasExponent a.2 fun h0 => ha (Subtype.ext h0)
  exact ⟨n, hn, s, h ▸ hs⟩

/-- **Residues of elements that are algebraic over `C(t)`**, if `C` is algebraically closed. -/
theorem IsValueTranscendental.exists_valuation_sub_lt_one_of_isAlgebraic [IsAlgClosed C]
    (ht : V.IsValueTranscendental C t) {x : N} (hx : IsAlgebraic C⟮t⟯ x) (hxV : x ∈ V) :
    ∃ c : C, V.valuation (x - algebraMap C N c) < 1 :=
  V.exists_valuation_sub_lt_one_of_isAlgebraic (algebraMap C N)
    (fun a ha => ht.exists_valuation_sub_lt_one a.2 ha) hx hxV

end ValuationSubring
