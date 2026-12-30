module

public import Formalized.P0102.PropertyU.Reembed.Valued
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.BigOperators.Field
import Formalized.Common.ValuedExtension
import Formalized.Common.ValueTranscendental.Basic
import Mathlib.FieldTheory.Minpoly.Finite
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Extension of a valuation ring with residue field `K` to a finite extension

Let `K` be algebraically closed, `E` an extension of `K` with a valuation ring `O₀` as in
`P0102.Reembed.IsFlag`, and `L` a finite extension of `E`.

* `P0102.Reembed.exists_isFlag_of_finite`: there is a valuation ring `O` of `L` as in
  `P0102.Reembed.IsFlag`, for the images of the same elements `z_i`.

Proof. There is a valuation ring `O` of `L` with `O ∩ E = O₀`
(`ValuationSubring.exists_comap_eq`), and the values of elements of `E` compare in the same way
for `O₀` and for `O`.

* Values (`P0102.Reembed.exists_valuation_pow_eq`). In the minimal equation of `x ≠ 0` over `E`
  two nonzero terms have the same value, so `v(x) ^ n = v(y)` for some `y ≠ 0` in `E` and some `n`
  with `1 ≤ n ≤ [L : E]`. So `v(x) ^ ([L : E]! q₀)` is a product of powers of the `v(z_i)`.
* Residue field (`P0102.Reembed.exists_valuation_sub_lt_one_of_isAlgebraic`). An element `u` of
  `O` satisfies an equation `∑ c_i u ^ i = 0` with `c_i` in `O₀`, one of them equal to `1`: divide
  by the coefficient with the largest value. Replace every `c_i` by an element of `K` that is
  congruent to it modulo the maximal ideal. This gives a nonzero polynomial `Q` over `K` such that
  `Q(u)` is in the maximal ideal of `O`. Since `K` is algebraically closed, `Q` is a product of
  linear factors, so `u - c` is in the maximal ideal for a root `c` of `Q`.
* Independence of the values of the `z_i` is the one in `E`.
-/

@[expose] public noncomputable section

universe w

open Polynomial

namespace P0102.Reembed

/-- Every nonzero element `x` of a finite extension `L` of `E` satisfies `v(x) ^ n = v(y)` for a
nonzero `y` in `E` and some `n` with `1 ≤ n ≤ [L : E]`. -/
theorem exists_valuation_pow_eq {E L : Type*} [Field E] [Field L] [Algebra E L]
    [FiniteDimensional E L] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)
    {x : L} (hx : x ≠ 0) :
    ∃ n, 0 < n ∧ n ≤ Module.finrank E L ∧
      ∃ y : E, y ≠ 0 ∧ v x ^ n = v (algebraMap E L y) := by
  have hvx : v x ≠ 0 := v.ne_zero_iff.2 hx
  have hsum : ∑ i ∈ Finset.range ((minpoly E x).natDegree + 1),
      algebraMap E L ((minpoly E x).coeff i) * x ^ i = 0 := by
    simpa only [aeval_eq_sum_range, Algebra.smul_def] using minpoly.aeval E x
  have hk : v (algebraMap E L ((minpoly E x).coeff (minpoly E x).natDegree) *
      x ^ (minpoly E x).natDegree) ≠ 0 := by
    rw [coeff_natDegree, minpoly.monic (IsIntegral.of_finite E x), map_one, one_mul, map_pow]
    exact pow_ne_zero _ hvx
  -- two terms of the minimal equation have the same value
  obtain ⟨i, hi, j, hj, hij, hi0, hj0, h⟩ :=
    v.exists_map_eq_of_map_sum_eq_zero (Finset.self_mem_range_succ _) hk (by rw [hsum, map_zero])
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hj0 hi0 h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hc : ∀ m, v (algebraMap E L ((minpoly E x).coeff m) * x ^ m) ≠ 0 →
      (minpoly E x).coeff m ≠ 0 := by
    rintro m hm h0
    simp [h0] at hm
  have hcj : v (algebraMap E L ((minpoly E x).coeff j)) ≠ 0 :=
    v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 (hc j hj0))
  refine ⟨j - i, by omega, ?_, (minpoly E x).coeff i / (minpoly E x).coeff j,
    div_ne_zero (hc i hi0) (hc j hj0), ?_⟩
  · have h1 := minpoly.natDegree_le (A := E) x
    have h2 := Finset.mem_range.1 hj
    omega
  · rw [map_div₀, map_div₀, eq_div_iff hcj]
    refine mul_right_cancel₀ (pow_ne_zero i hvx) ?_
    rw [map_mul, map_mul, map_pow, map_pow] at h
    rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel hlt.le, mul_comm]

section Residue

variable {K : Type w} {E L : Type*} [Field K] [Field E] [Field L] [Algebra K L] [Algebra E L]
  {O : ValuationSubring L}

/-- Let every element of `O ∩ E` be congruent to an element of `K` modulo the maximal ideal of
`O`, and let `u` in `O` be algebraic over `E`. Then there is a nonzero polynomial `Q` over `K` such
that `Q(u)` is in the maximal ideal of `O`. -/
theorem exists_valuation_aeval_lt_one
    (hres : ∀ e : E, algebraMap E L e ∈ O →
      ∃ c : K, O.valuation (algebraMap E L e - algebraMap K L c) < 1)
    {u : L} (hu : u ∈ O) (halg : IsAlgebraic E u) :
    ∃ Q : K[X], Q ≠ 0 ∧ O.valuation (aeval u Q) < 1 := by
  obtain ⟨p, hp0, hp⟩ := halg
  -- divide the equation by the coefficient with the largest value
  obtain ⟨k, hk, hk0, hdiv⟩ := (O.comap (algebraMap E L)).exists_ne_zero_and_div_mem
    (s := p.support) (g := p.coeff) (by
      obtain ⟨i, hi⟩ := support_nonempty.2 hp0
      exact ⟨i, hi, mem_support_iff.1 hi⟩)
  -- replace the coefficients by elements of `K`
  have hc : ∀ i, ∃ c : K, i ∈ p.support →
      O.valuation (algebraMap E L (p.coeff i / p.coeff k) - algebraMap K L c) < 1 := by
    intro i
    by_cases hi : i ∈ p.support
    · obtain ⟨c, hc⟩ := hres _ (hdiv i hi)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using hc
  refine ⟨∑ i ∈ p.support, monomial i (c i), fun h0 => ?_, ?_⟩
  · have h1 : c k = 0 := by
      have := congrArg (fun q => q.coeff k) h0
      simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, mem_support_iff.1 hk]
        using this
    have h2 := hc k hk
    rw [h1, div_self hk0, map_one, map_zero, sub_zero, map_one] at h2
    exact lt_irrefl _ h2
  · have h1 : ∑ i ∈ p.support, algebraMap E L (p.coeff i / p.coeff k) * u ^ i = 0 := by
      rw [aeval_def, eval₂_eq_sum, sum_def] at hp
      simp only [map_div₀, div_mul_eq_mul_div, ← Finset.sum_div, hp, zero_div]
    have h2 : aeval u (∑ i ∈ p.support, monomial i (c i)) = -∑ i ∈ p.support,
        (algebraMap E L (p.coeff i / p.coeff k) - algebraMap K L (c i)) * u ^ i := by
      simp only [sub_mul, Finset.sum_sub_distrib, h1, zero_sub, neg_neg, map_sum, aeval_monomial]
    rw [h2, Valuation.map_neg]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (hc i hi)
      (pow_le_one₀ zero_le ((O.valuation_le_one_iff u).2 hu))

/-- The residue field does not grow. Let `O` contain the algebraically closed field `K`, and let
every element of `O ∩ E` be congruent to an element of `K` modulo the maximal ideal of `O`. Then the
same holds for every element `u` of `O` that is algebraic over `E`. -/
theorem exists_valuation_sub_lt_one_of_isAlgebraic [IsAlgClosed K]
    (hK : ∀ c : K, algebraMap K L c ∈ O)
    (hres : ∀ e : E, algebraMap E L e ∈ O →
      ∃ c : K, O.valuation (algebraMap E L e - algebraMap K L c) < 1)
    {u : L} (hu : u ∈ O) (halg : IsAlgebraic E u) :
    ∃ c : K, O.valuation (u - algebraMap K L c) < 1 := by
  obtain ⟨Q, hQ, hQu⟩ := exists_valuation_aeval_lt_one hres hu halg
  refine O.exists_valuation_sub_lt_one_of_aeval ?_ hQu
  rw [O.valuation_eq_one_iff_mem_and_inv_mem
    ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hQ)), ← map_inv₀]
  exact ⟨hK _, hK _⟩

end Residue

/-- A valuation ring with residue field `K` extends to a finite extension of the field. -/
theorem exists_isFlag_of_finite {K : Type w} [Field K] [IsAlgClosed K] {E L : Type*} [Field E]
    [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [FiniteDimensional E L] {O₀ : ValuationSubring E} {d : ℕ} {z : Fin d → E} {q₀ : ℕ}
    (h : IsFlag K O₀ z q₀) :
    ∃ (O : ValuationSubring L) (q : ℕ), IsFlag K O (fun i => algebraMap E L (z i)) q := by
  obtain ⟨O, rfl⟩ := O₀.exists_comap_eq (algebraMap E L)
  obtain ⟨hK, hres, hq, hz, hval, hind⟩ := h
  have hKO : ∀ c : K, algebraMap K L c ∈ O := fun c => by
    simpa only [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] using hK c
  have hprod₀ : ∀ β : Fin d → ℤ, ∏ i, (O.comap (algebraMap E L)).valuation (z i) ^ β i =
      (O.comap (algebraMap E L)).valuation (∏ i, z i ^ β i) :=
    fun β => by simp only [map_prod, map_zpow₀]
  have hprod : ∀ β : Fin d → ℤ, ∏ i, O.valuation (algebraMap E L (z i)) ^ β i =
      O.valuation (algebraMap E L (∏ i, z i ^ β i)) :=
    fun β => by simp only [map_prod, map_zpow₀]
  refine ⟨O, (Module.finrank E L).factorial * q₀, hKO, fun u hu => ?_,
    Nat.mul_pos (Nat.factorial_pos _) hq, fun i => (_root_.map_ne_zero _).2 (hz i),
    fun x hx => ?_, fun β hβ => hind β ?_⟩
  · -- the residue field
    refine exists_valuation_sub_lt_one_of_isAlgebraic (E := E) hKO (fun e he => ?_) hu
      (Algebra.IsAlgebraic.isAlgebraic u)
    obtain ⟨c, hc⟩ := hres e he
    refine ⟨c, ?_⟩
    rwa [← map_one (O.comap (algebraMap E L)).valuation, ValuationSubring.valuation_comap_lt_iff,
      map_one, map_one, map_sub, ← IsScalarTower.algebraMap_apply] at hc
  · -- the values
    obtain ⟨n, hn, hnle, y, hy, hxy⟩ := exists_valuation_pow_eq (E := E) O.valuation hx
    obtain ⟨m, hm⟩ := Nat.dvd_factorial hn hnle
    obtain ⟨β, hβ⟩ := hval y hy
    rw [hprod₀, ← map_pow, ValuationSubring.valuation_comap_eq_iff, map_pow, map_pow, ← hprod,
      ← hxy] at hβ
    refine ⟨fun i => β i * m, ?_⟩
    rw [hm, mul_right_comm, pow_mul, pow_mul, hβ, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [zpow_mul, zpow_natCast]
  · -- the independence of the values of the `z i`
    rwa [hprod₀, ← map_one (O.comap (algebraMap E L)).valuation,
      ValuationSubring.valuation_comap_eq_iff, map_one, map_one, ← hprod]

end P0102.Reembed
