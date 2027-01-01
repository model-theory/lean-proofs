module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.FieldTheory.IntermediateField.Basic
import Formalized.Common.HahnField.NewValue
import Formalized.P0087.Elimination.Averaging
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Elements whose period is prime to the characteristic

Let `Ω` be an algebraically closed field of characteristic `p` that is algebraic over a subfield
`F`, and let `σ` be an automorphism of `Ω` over `F`. The elements of `Ω` that have a period under
`σ` that is prime to `p` form a field `P0087.primeToPart p σ`. It lies between the fixed field of
`σ` and `Ω`.

Let `q` be a power of `p`, and let `σ₁` and `σ₂` be two such automorphisms that preserve valuation
rings `V₁` and `V₂` and induce the map `x ↦ x ^ q` on the residue fields. Let `B₁` and `B₂` be the
fields that belong to them.

* `P0087.primeToPart_le_of_le`: if `B₁` is contained in `B₂`, then `B₁ = B₂`.
* `P0087.mem_valuationSubring_of_primeToPart_le`: if `B₂` is contained in `B₁`, then the elements of
  `B₂` that lie in `V₂` also lie in `V₁`. So the restriction of the valuation ring to this field
  depends only on the field.
-/

@[expose] public section

open Finset HahnField Polynomial

namespace P0087

/-! ### The field -/

section Field

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (p : ℕ) [Fact p.Prime]

/-- The field of all elements that have a period under `σ` that is prime to `p`. -/
def primeToPart (σ : Ω ≃ₐ[F] Ω) : IntermediateField F Ω where
  carrier := {x | ∃ n, ¬ p ∣ n ∧ σ^[n] x = x}
  mul_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim hn hm, ?_⟩
    rw [iterate_map_mul, (show Function.IsPeriodicPt σ n x from hx).mul_const m,
      (show Function.IsPeriodicPt σ m y from hy).const_mul n]
  one_mem' := ⟨1, (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, fun h => ((Fact.out : p.Prime).dvd_mul.1 h).elim hn hm, ?_⟩
    rw [iterate_map_add, (show Function.IsPeriodicPt σ n x from hx).mul_const m,
      (show Function.IsPeriodicPt σ m y from hy).const_mul n]
  zero_mem' := ⟨1, (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1, by simp⟩
  algebraMap_mem' r := ⟨1, (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1, by simp⟩
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have h1 (k : ℕ) : σ^[k] x⁻¹ = (σ^[k] x)⁻¹ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_inv₀]
    rw [h1, hx]

variable {p} {σ : Ω ≃ₐ[F] Ω} {x : Ω}

theorem mem_primeToPart : x ∈ primeToPart p σ ↔ ∃ n, ¬ p ∣ n ∧ σ^[n] x = x := Iff.rfl

theorem mem_primeToPart_of_apply_eq (h : σ x = x) : x ∈ primeToPart p σ :=
  ⟨1, (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1, h⟩

theorem apply_mem_primeToPart (h : x ∈ primeToPart p σ) : σ x ∈ primeToPart p σ := by
  obtain ⟨n, hn, hx⟩ := h
  exact ⟨n, hn, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]⟩

theorem apply_mem_primeToPart_conj_iff {g : Ω ≃ₐ[F] Ω} :
    g x ∈ primeToPart p (g * σ * g⁻¹) ↔ x ∈ primeToPart p σ := by
  have h1 (n : ℕ) : (g * σ * g⁻¹)^[n] (g x) = g (σ^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, AlgEquiv.mul_apply,
        AlgEquiv.mul_apply, show g⁻¹ (g (σ^[n] x)) = σ^[n] x from g.symm_apply_apply _]
  rw [mem_primeToPart, mem_primeToPart]
  simp only [h1, EmbeddingLike.apply_eq_iff_eq]

end Field

/-! ### Elements of finite fields -/

section Constants

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (p f : ℕ) [Fact p.Prime] [CharP Ω p]

/-- There is an element `ζ` with `ζ ^ (q ^ p) = ζ` and `ζ ^ q ≠ ζ`, where `q = p ^ f`. -/
theorem exists_pow_pow_eq_and_pow_ne (hf : 0 < f) :
    ∃ ζ : Ω, ζ ^ (p ^ f) ^ p = ζ ∧ ζ ^ p ^ f ≠ ζ := by
  have hp : p.Prime := Fact.out
  obtain ⟨J, _, c, ζ, -, hζ, h⟩ := exists_sum_mul_pow_eq_ite (A := Ω) p f hf hp.pos
  by_contra! hcon
  have h0 := h 0 hp.pos
  have h1 := h 1 hp.one_lt
  simp only [pow_zero, pow_one, hcon _ (hζ _)] at h0 h1
  rw [h1] at h0
  simp at h0

/-- There is an element `c` with `c ^ q = c`, where `q = p ^ f`, whose trace over the prime field is
not zero. -/
theorem exists_pow_eq_and_trace_ne_zero (hf : 0 < f) :
    ∃ c : Ω, c ^ p ^ f = c ∧ ∑ i ∈ range f, c ^ p ^ i ≠ 0 := by
  obtain ⟨J, _, a, ζ, -, hζ, h⟩ := exists_sum_mul_pow_eq_ite (A := Ω) p 1 one_pos hf
  simp only [pow_one] at hζ h
  by_contra! hcon
  have h1 : ∑ j, a j * ∑ i ∈ range f, ζ j ^ p ^ i = 1 := by
    simp only [mul_sum]
    rw [sum_comm, sum_congr rfl fun i hi => h i (mem_range.1 hi), sum_ite_eq' (range f) 0,
      ite_eq_left (mem_range.2 hf)]
  rw [sum_eq_zero fun j _ => by rw [hcon _ (hζ j), mul_zero]] at h1
  exact zero_ne_one h1

end Constants

/-! ### Two automorphisms -/

section Two

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
  {p f : ℕ} [Fact p.Prime] [CharP Ω p] {V₁ V₂ : ValuationSubring Ω} {σ₁ σ₂ : Ω ≃ₐ[F] Ω}

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The values under the iterates of `σ` of an element `ζ` of a finite field. -/
theorem iterate_apply_eq_pow {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω}
    (h : IsFrobeniusLift (p ^ f) V (σ : Ω ≃+* Ω)) {n : ℕ} (hn : 0 < n) {ζ : Ω} (hζ : ζ ^ p ^ n = ζ)
    (k : ℕ) : σ^[k] ζ = ζ ^ (p ^ f) ^ k := by
  have h1 : σ ζ = ζ ^ p ^ f := h.apply_eq_pow hn hζ
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_pow, h1, ← pow_mul, pow_succ']

/-- **The field determines itself.** If every element that has a period prime to `p` under `σ₁` also
has such a period under `σ₂`, then the converse holds as well. Let `x` have such a period under
`σ₂`, and let `N` be its period under `σ₁`. If `p` divides `N`, then there is an element `ζ` of a
finite field that has the period `p` under `σ₁` and `σ₂`. The polynomial of degree less than `N`
that maps `σ₁ ^ i x` to `σ₁ ^ i ζ` has coefficients that are fixed by `σ₁`. So `ζ` has a period
prime to `p` under `σ₂`, a contradiction. -/
theorem primeToPart_le_of_le (hf : 0 < f) (h₁ : IsFrobeniusLift (p ^ f) V₁ (σ₁ : Ω ≃+* Ω))
    (h₂ : IsFrobeniusLift (p ^ f) V₂ (σ₂ : Ω ≃+* Ω))
    (hle : primeToPart p σ₁ ≤ primeToPart p σ₂) : primeToPart p σ₂ ≤ primeToPart p σ₁ := by
  classical
  have hp : p.Prime := Fact.out
  intro x hx
  -- the period of `x` under `σ₁`
  let N := Function.minimalPeriod σ₁ x
  obtain ⟨r, hr, hr'⟩ := exists_iterate_eq_of_isAlgebraic (K := F) (σ₁ : Ω ≃+* Ω)
    (fun a => σ₁.commutes a) (Algebra.IsAlgebraic.isAlgebraic x)
  have hN : 0 < N := Function.IsPeriodicPt.minimalPeriod_pos hr hr'
  have hNx : σ₁^[N] x = x := Function.iterate_minimalPeriod
  refine ⟨N, fun hpN => ?_, hNx⟩
  obtain ⟨ζ, hζ, hζ'⟩ := exists_pow_pow_eq_and_pow_ne (Ω := Ω) p f hf
  have hζ1 : ζ ^ p ^ (f * p) = ζ := by rw [pow_mul]; exact hζ
  have hfp : 0 < f * p := Nat.mul_pos hf hp.pos
  have hζN : σ₁^[N] ζ = ζ := by
    obtain ⟨k, hk⟩ := hpN
    have h3 : Function.IsPeriodicPt σ₁ p ζ := by
      change σ₁^[p] ζ = ζ
      rw [iterate_apply_eq_pow h₁ hfp hζ1, hζ]
    rw [hk]
    exact h3.mul_const k
  -- the interpolation polynomial
  let v (i : ℕ) : Ω := σ₁^[i] x
  let T := Lagrange.interpolate (range N) v fun i => σ₁^[i] ζ
  have hv : Set.InjOn v (range N) := fun i hi j hj hij =>
    Function.iterate_injOn_Iio_minimalPeriod (mem_range.1 hi) (mem_range.1 hj) hij
  have hT (i : ℕ) (hi : i ∈ range N) : T.eval (v i) = σ₁^[i] ζ :=
    Lagrange.eval_interpolate_at_node _ hv hi
  have hTdeg : T.degree < #(range N) := Lagrange.degree_interpolate_lt _ hv
  have hTσ : T.map (σ₁ : Ω →+* Ω) = T := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (range N) hv
      ((degree_map_le).trans_lt hTdeg) hTdeg fun i hi => ?_
    have h3 (y : Ω) : (T.map (σ₁ : Ω →+* Ω)).eval (σ₁ y) = σ₁ (T.eval y) := by
      rw [eval_map]
      exact eval₂_at_apply (σ₁ : Ω →+* Ω) y
    rw [hT i hi]
    rcases i with _ | i
    · have h4 : v 0 = σ₁ (v (N - 1)) := by
        change x = σ₁ (σ₁^[N - 1] x)
        rw [← Function.iterate_succ_apply' σ₁, Nat.succ_eq_add_one, Nat.sub_add_cancel hN, hNx]
      rw [h4, h3, hT _ (mem_range.2 (by omega)), ← Function.iterate_succ_apply' σ₁,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hN, hζN]
      rfl
    · have h4 : v (i + 1) = σ₁ (v i) := Function.iterate_succ_apply' σ₁ i x
      have h5 := mem_range.1 hi
      rw [h4, h3, hT i (mem_range.2 (by omega)), ← Function.iterate_succ_apply' σ₁]
  -- so `ζ` lies in the field that belongs to `σ₂`
  have hζmem : ζ ∈ primeToPart p σ₂ := by
    have h3 : T.eval x = ζ := hT 0 (mem_range.2 hN)
    rw [← h3, eval_eq_sum_range]
    refine sum_mem fun k _ => mul_mem (hle (mem_primeToPart_of_apply_eq ?_)) (pow_mem hx k)
    have h4 := coeff_map (p := T) (σ₁ : Ω →+* Ω) k
    rw [hTσ] at h4
    exact h4.symm
  obtain ⟨m, hm, hζm⟩ := hζmem
  have h3 : Function.IsPeriodicPt σ₂ p ζ := by
    change σ₂^[p] ζ = ζ
    rw [iterate_apply_eq_pow h₂ hfp hζ1, hζ]
  have h4 := h3.gcd (show Function.IsPeriodicPt σ₂ m ζ from hζm)
  rw [(hp.coprime_iff_not_dvd.2 hm).gcd_eq_one] at h4
  have h5 : σ₂ ζ = ζ := h4
  rw [show σ₂ ζ = ζ ^ p ^ f from h₂.apply_eq_pow hfp hζ1] at h5
  exact hζ' h5

/-! ### The valuation ring -/

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The `n`-th iterate of `σ` induces the map `x ↦ x ^ (q ^ n)` on the residue field. -/
theorem valuation_iterate_sub_pow_lt_one {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω} {q : ℕ}
    (h : IsFrobeniusLift q V (σ : Ω ≃+* Ω)) {x : Ω} (hx : x ∈ V) (n : ℕ) :
    V.valuation (σ^[n] x - x ^ q ^ n) < 1 := by
  have hmem (n : ℕ) : σ^[n] x ∈ V := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact (h.mem_iff _).2 ih
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.lt_one _ (hmem n)
    have h2 := valuation_pow_sub_pow_lt_one ((V.valuation_le_one_iff _).2 (hmem n))
      ((V.valuation_le_one_iff _).2 (V.toSubring.pow_mem hx _)) ih q
    rw [Function.iterate_succ_apply', pow_succ, pow_mul,
      show σ (σ^[n] x) - (x ^ q ^ n) ^ q =
        (σ (σ^[n] x) - (σ^[n] x) ^ q) + ((σ^[n] x) ^ q - (x ^ q ^ n) ^ q) by ring]
    exact V.valuation.map_add_lt h1 h2

omit [IsAlgClosed Ω] [Fact p.Prime] [CharP Ω p] in
/-- An element `x ≠ 0` with `x ^ n = x` for some `n > 1` has the value `1`. -/
theorem valuation_eq_one_of_pow_eq (V : ValuationSubring Ω) {x : Ω} {n : ℕ} (hn : 1 < n)
    (hx : x ^ n = x) (h0 : x ≠ 0) : V.valuation x = 1 := by
  refine le_antisymm (valuation_le_one_of_pow_eq V hn hx) ?_
  have h1 := valuation_le_one_of_pow_eq V (ζ := x⁻¹) hn (by rw [inv_pow, hx])
  rwa [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 h0))] at h1

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- Let `c ^ q = c`, and let the trace of `c` over the prime field not be zero. If `y` lies in the
valuation ring and has a period under `σ` that is prime to `p`, then `y ^ p - y - c` is a unit,
because the residue of `y ^ p - y` has the trace `0` over the prime field. -/
theorem one_le_valuation_pow_sub_sub {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω}
    (h : IsFrobeniusLift (p ^ f) V (σ : Ω ≃+* Ω)) {c : Ω} (hc : c ^ p ^ f = c)
    (ht : ∑ i ∈ range f, c ^ p ^ i ≠ 0) {y : Ω} (hy : y ∈ V) (hyσ : y ∈ primeToPart p σ) :
    1 ≤ V.valuation (y ^ p - y - c) := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn, hyn⟩ := hyσ
  by_contra! hlt
  -- the trace of `c`
  set t := ∑ i ∈ range f, c ^ p ^ i with htdef
  have htp : t ^ p = t := by
    have h1 := sum_range_succ' (fun i => c ^ p ^ i) f
    rw [sum_range_succ, hc, pow_zero, pow_one, add_right_cancel_iff] at h1
    rw [htdef, sum_pow_char]
    exact (sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_succ]).trans h1.symm
  have hvt : V.valuation t = 1 := valuation_eq_one_of_pow_eq V hp.one_lt htp ht
  have hcn (k i : ℕ) : c ^ p ^ (f * k + i) = c ^ p ^ i := by
    have h1 : c ^ p ^ (f * k) = c := by
      induction k with
      | zero => simp
      | succ k ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hc]
    rw [pow_add, pow_mul, h1]
  have hsum : ∑ i ∈ range (f * n), c ^ p ^ i = n * t := by
    clear hyn hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_add, mul_one, sum_range_add, ih, sum_congr rfl fun i _ => hcn n i]
      push_cast
      ring
  have hvn : V.valuation (n : Ω) = 1 := by
    have h1 : (n : Ω) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff Ω p]
    exact valuation_eq_one_of_pow_eq V hp.one_lt (map_natCast (frobenius Ω p) n) h1
  -- the sum of the conjugates of `y ^ p - y - c`
  have h1 : ∑ i ∈ range (f * n), (y ^ p - y - c) ^ p ^ i =
      (y ^ (p ^ f) ^ n - σ^[n] y) - n * t := by
    have h2 (i : ℕ) : (y ^ p - y - c) ^ p ^ i = (y ^ p ^ (i + 1) - y ^ p ^ i) - c ^ p ^ i := by
      rw [sub_pow_char_pow, sub_pow_char_pow, ← pow_mul, ← pow_succ']
    rw [sum_congr rfl fun i _ => h2 i, sum_sub_distrib, hsum, sum_range_sub (fun i => y ^ p ^ i),
      pow_zero, pow_one, pow_mul, hyn]
  have h2 : V.valuation (∑ i ∈ range (f * n), (y ^ p - y - c) ^ p ^ i) < 1 :=
    V.valuation.map_sum_lt one_ne_zero fun i _ => by
      rw [map_pow]
      exact pow_lt_one₀ zero_le hlt (pow_ne_zero _ hp.ne_zero)
  have h3 : V.valuation (y ^ (p ^ f) ^ n - σ^[n] y) < 1 := by
    rw [V.valuation.map_sub_swap]
    exact valuation_iterate_sub_pow_lt_one h hy n
  have h4 : V.valuation ((n : Ω) * t) < 1 := by
    rw [show (n : Ω) * t = (y ^ (p ^ f) ^ n - σ^[n] y) -
      ∑ i ∈ range (f * n), (y ^ p - y - c) ^ p ^ i by rw [h1]; ring]
    exact V.valuation.map_sub_lt h3 h2
  rw [map_mul, hvn, hvt, one_mul] at h4
  exact lt_irrefl _ h4

omit [IsAlgClosed Ω] [CharP Ω p] in
/-- The product of the elements `y - a` for all `a` in the prime field is `y ^ p - y`. -/
theorem prod_sub_algebraMap_eq [Algebra (ZMod p) Ω] (y : Ω) :
    ∏ a : ZMod p, (y - algebraMap (ZMod p) Ω a) = y ^ p - y := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at h1
  have h2 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (p := (X ^ p - X : (ZMod p)[X]))
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp))
    (by rw [natDegree_X_pow_sub_X hp, h1]; simp)
  rw [h1] at h2
  have h3 := congrArg (aeval y) h2
  rw [map_sub, map_pow, aeval_X] at h3
  rw [← h3]
  change _ = aeval y (∏ a : ZMod p, (X - C a))
  rw [map_prod]
  exact prod_congr rfl fun a _ => by rw [map_sub, aeval_X, aeval_C]

omit [Algebra.IsAlgebraic F Ω] in
/-- Let `e` be an element of the maximal ideal that has a period under `σ` that is prime to `p`.
Then the equation `y ^ p - y = e` has a solution with such a period. -/
theorem exists_mem_primeToPart_pow_sub_eq {V : ValuationSubring Ω} {σ : Ω ≃ₐ[F] Ω} {q : ℕ}
    (h : IsFrobeniusLift q V (σ : Ω ≃+* Ω)) {e : Ω} (he : V.valuation e < 1)
    (heσ : e ∈ primeToPart p σ) : ∃ y ∈ primeToPart p σ, y ^ p - y = e := by
  have hp : p.Prime := Fact.out
  let := ZMod.algebra Ω p
  -- a solution in the maximal ideal
  obtain ⟨y, hyv, hy⟩ : ∃ y, V.valuation y < 1 ∧ y ^ p - y = e := by
    obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root (X ^ p - X - C e : Ω[X]) (by
      rw [sub_sub, degree_sub_eq_left_of_degree_lt]
      · rw [degree_X_pow]
        exact_mod_cast hp.ne_zero
      · rw [degree_X_pow]
        exact (degree_X_add_C e).trans_lt (by exact_mod_cast hp.one_lt))
    have h1 : y₀ ^ p - y₀ = e := by
      simpa [IsRoot, sub_eq_zero] using hy₀
    have h2 : ∏ a : ZMod p, (y₀ - algebraMap (ZMod p) Ω a) = e :=
      (prod_sub_algebraMap_eq y₀).trans h1
    obtain ⟨a, ha⟩ : ∃ a : ZMod p, V.valuation (y₀ - algebraMap (ZMod p) Ω a) < 1 := by
      by_contra! hcon
      rw [← h2, map_prod] at he
      exact he.not_ge (Finset.one_le_prod fun a _ => hcon a)
    refine ⟨_, ha, ?_⟩
    rw [sub_pow_char, ← map_pow, ZMod.pow_card, ← h1]
    ring
  -- it is the only one in the maximal ideal
  obtain ⟨n, hn, hen⟩ := heσ
  refine ⟨y, ⟨n, hn, ?_⟩, hy⟩
  have hvi (k : ℕ) : V.valuation (σ^[k] y) < 1 := by
    have h1 (x : Ω) : V.valuation (σ x) < 1 ↔ V.valuation x < 1 := by
      have h2 := h.valuation_le_iff 1 x
      rw [map_one, map_one] at h2
      exact not_le.symm.trans ((not_congr h2).trans not_le)
    induction k with
    | zero => exact hyv
    | succ k ih => rw [Function.iterate_succ_apply', h1]; exact ih
  by_contra hne
  have h1 : (σ^[n] y - y) ^ p = σ^[n] y - y := by
    have h2 : (σ^[n] y) ^ p - σ^[n] y = e := by
      rw [← iterate_map_pow, ← iterate_map_sub, hy, hen]
    rw [sub_pow_char, ← sub_eq_zero]
    linear_combination h2 - hy
  have h2 := valuation_eq_one_of_pow_eq V hp.one_lt h1 (sub_ne_zero.2 hne)
  exact (V.valuation.map_sub_lt (hvi n) hyv).ne h2

omit [Algebra.IsAlgebraic F Ω] in
/-- **The field determines the valuation ring.** Let every element that has a period prime to `p`
under `σ₂` also have such a period under `σ₁`. If such an element lies in `V₂`, then it lies in
`V₁`. To show this, we use the elements `1 / (y ^ p - y - c)`, where `c ^ q = c` and the trace of
`c` is not zero. If `y` has a period prime to `p` under `σ₁`, then this element lies in `V₁`. On the
other hand, every element `z` of the maximal ideal of `V₂` with a period prime to `p` under `σ₂` has
the form `1 / (y ^ p - y - c) + 1 / c` with an element `y` that has such a period. -/
theorem mem_valuationSubring_of_primeToPart_le (hf : 0 < f)
    (h₁ : IsFrobeniusLift (p ^ f) V₁ (σ₁ : Ω ≃+* Ω))
    (h₂ : IsFrobeniusLift (p ^ f) V₂ (σ₂ : Ω ≃+* Ω))
    (hle : primeToPart p σ₂ ≤ primeToPart p σ₁) {x : Ω} (hx : x ∈ primeToPart p σ₂)
    (hxV : x ∈ V₂) : x ∈ V₁ := by
  have hp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hp.one_lt
  obtain ⟨c, hc, ht⟩ := exists_pow_eq_and_trace_ne_zero (Ω := Ω) p f hf
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ht (sum_eq_zero fun i _ => zero_pow (pow_ne_zero _ hp.ne_zero))
  have hvc (V : ValuationSubring Ω) : V.valuation c = 1 := valuation_eq_one_of_pow_eq V hq hc hc0
  -- the elements `1 / (y ^ p - y - c)` lie in `V₁`
  have key₁ (y : Ω) (hy : y ∈ primeToPart p σ₁) : (y ^ p - y - c)⁻¹ ∈ V₁ := by
    rw [← V₁.valuation_le_one_iff, map_inv₀]
    suffices 1 ≤ V₁.valuation (y ^ p - y - c) from
      (inv_le_one₀ (zero_lt_one.trans_le this)).2 this
    by_cases hyV : y ∈ V₁
    · exact one_le_valuation_pow_sub_sub h₁ hc ht hyV hy
    · have h1 : 1 < V₁.valuation y := not_le.1 (mt (V₁.valuation_le_one_iff y).1 hyV)
      have h2 : V₁.valuation (y + c) < V₁.valuation (y ^ p) := by
        rw [map_pow]
        refine ((V₁.valuation.map_add _ _).trans_eq ?_).trans_lt (lt_self_pow₀ h1 hp.one_lt)
        rw [hvc, max_eq_left h1.le]
      rw [sub_sub, V₁.valuation.map_sub_eq_of_lt_left h2, map_pow]
      exact one_le_pow₀ h1.le
  -- the maximal ideal of `V₂`
  have key₂ (z : Ω) (hz : z ∈ primeToPart p σ₂) (hzv : V₂.valuation z < 1) : z ∈ V₁ := by
    have hcσ : c ∈ primeToPart p σ₂ :=
      mem_primeToPart_of_apply_eq ((h₂.apply_eq_pow hf hc).trans hc)
    have hvci : V₂.valuation c⁻¹ = 1 := by rw [map_inv₀, hvc, inv_one]
    have hw : V₂.valuation (z - c⁻¹) = 1 := by
      rw [V₂.valuation.map_sub_eq_of_lt_right (by rw [hvci]; exact hzv), hvci]
    have hw0 : z - c⁻¹ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hw
      exact zero_ne_one hw
    have he : (z - c⁻¹)⁻¹ + c = c * z * (z - c⁻¹)⁻¹ := by
      rw [show c * z = c * (z - c⁻¹) + c * c⁻¹ by ring, mul_inv_cancel₀ hc0, add_mul, mul_assoc,
        mul_inv_cancel₀ hw0, mul_one, one_mul, add_comm]
    obtain ⟨y, hyσ, hy⟩ := exists_mem_primeToPart_pow_sub_eq (p := p) h₂
      (e := (z - c⁻¹)⁻¹ + c) (by
        rw [he, map_mul, map_mul, map_inv₀, hw, hvc, inv_one, one_mul, mul_one]
        exact hzv) (add_mem (inv_mem (sub_mem hz (inv_mem hcσ))) hcσ)
    have h1 := key₁ y (hle hyσ)
    rw [hy, add_sub_cancel_right, inv_inv] at h1
    have h2 : c⁻¹ ∈ V₁ := by rw [← V₁.valuation_le_one_iff, map_inv₀, hvc, inv_one]
    have h3 := V₁.add_mem _ _ h1 h2
    rwa [sub_add_cancel] at h3
  -- the other elements of `V₂`
  by_contra hxV₁
  have h1 : 1 < V₁.valuation x := not_le.1 (mt (V₁.valuation_le_one_iff x).1 hxV₁)
  obtain ⟨n, hn, hxn⟩ := id hx
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have h2 : x ^ (p ^ f) ^ n - x ∈ V₁ := by
    refine key₂ _ (sub_mem (pow_mem hx _) hx) ?_
    have h3 := valuation_iterate_sub_pow_lt_one h₂ hxV n
    rwa [hxn, V₂.valuation.map_sub_swap] at h3
  have h3 : V₁.valuation x < V₁.valuation (x ^ (p ^ f) ^ n) := by
    rw [map_pow]
    exact lt_self_pow₀ h1 (Nat.one_lt_pow hn0 hq)
  rw [← V₁.valuation_le_one_iff, V₁.valuation.map_sub_eq_of_lt_left h3] at h2
  exact absurd (h1.trans h3) h2.not_gt

end Two

end P0087
