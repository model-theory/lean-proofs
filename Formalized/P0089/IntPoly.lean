module

public import Formalized.P0089.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Isaacs

/-!
# P0089: a polynomial with integer coefficients that has no zero

Let `k` be a field that does not contain the algebraic closure of its prime field. We show that
there is a monic polynomial `f` with integer coefficients and of degree at least `2` whose image in
`k[X]` is separable and has no zero in `k` (`P0089.exists_int_polynomial`).

Let `P` be the prime field of `k`, and let `E` be the field of all elements of `k` that are
algebraic over `P`. If every monic irreducible polynomial over `P` had a zero in `k`, then it would
have a zero in `E`, and `E` would be algebraically closed by a theorem of Isaacs. So some monic
irreducible polynomial `p` over `P` has no zero in `k`. It is separable, because `P` is perfect. Let
`d` be the degree of `p`, and let `b` be a common denominator of its coefficients. The polynomial
`b ^ d p(X / b)` is monic, and its coefficients are images of integers. Its zeros are the products
of `b` with the zeros of `p`. So it is separable and has no zero in `k`, and we can take for `f` a
monic polynomial with integer coefficients whose image in `k[X]` is this polynomial.

Fehm also starts with a monic irreducible polynomial over `P` that has no zero in `k` (*Existential
∅-definability of henselian valuation rings*, J. Symb. Log. 80 (2015), 301–307, Lemma 3.4). In the
paper on P0089, `p` is the minimal polynomial of a generator of a finite Galois extension of `P`
that is not contained in `k`.
-/

@[expose] public section

open Polynomial

namespace P0089

/-- If `k` does not contain the algebraic closure of its prime field, then there is a monic
irreducible polynomial over the prime field that has no zero in `k`. -/
theorem exists_irreducible_forall_aeval_ne_zero {k : Type*} [Field k]
    (hk : ¬ ContainsAlgClosurePrimeField k) :
    ∃ p : (⊥ : Subfield k)[X], p.Monic ∧ Irreducible p ∧ ∀ x : k, aeval x p ≠ 0 := by
  by_contra! h
  have : IsAlgClosure (⊥ : Subfield k) (algebraicClosure (⊥ : Subfield k) k) := by
    refine IsAlgClosure.of_exists_root fun p hp hirr => ?_
    obtain ⟨x, hx⟩ := h p hp hirr
    refine ⟨⟨x, mem_algebraicClosure_iff.2 ⟨p, hp.ne_zero, hx⟩⟩, ?_⟩
    exact (algebraMap _ k).injective (by rwa [← aeval_algebraMap_apply, map_zero])
  exact hk this.isAlgClosed

/-- The prime field of a field is perfect. -/
theorem perfectField_bot (k : Type*) [Field k] : PerfectField (⊥ : Subfield k) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp' | rfl
  · have := Fact.mk hp'
    have : Finite (⊥ : Subfield k) :=
      Nat.finite_of_card_ne_zero (by rw [Subfield.card_bot k p]; exact hp'.ne_zero)
    infer_instance
  · have := CharP.charP_to_charZero k
    infer_instance

/-- Every element of the prime field is a quotient of two integers. -/
theorem exists_int_mul_eq {k : Type*} [Field k] {x : k} (hx : x ∈ (⊥ : Subfield k)) :
    ∃ m l : ℤ, (l : k) ≠ 0 ∧ (l : k) * x = m := by
  rw [← Subfield.closure_empty, Subfield.mem_closure_iff, Subring.closure_empty] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  obtain ⟨m, rfl⟩ := Subring.mem_bot.1 hy
  obtain ⟨l, rfl⟩ := Subring.mem_bot.1 hz
  rcases eq_or_ne (l : k) 0 with hl | hl
  · exact ⟨0, 1, by simp, by simp [hl]⟩
  · exact ⟨m, l, hl, mul_div_cancel₀ _ hl⟩

/-- The coefficients of a polynomial `p` over the prime field have a common denominator: there is an
integer `b` that is not zero in `k` such that all coefficients of `b p` are integers. -/
theorem exists_int_forall_mul_coeff_eq {k : Type*} [Field k] (p : (⊥ : Subfield k)[X]) :
    ∃ b : ℤ, (b : k) ≠ 0 ∧ ∀ i, ∃ m : ℤ, (b : k) * p.coeff i = m := by
  choose m l hl h using fun i => exists_int_mul_eq (p.coeff i).2
  refine ⟨∏ i ∈ p.support, l i, ?_, fun i => ?_⟩
  · rw [Int.cast_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hl i
  · by_cases hi : i ∈ p.support
    · refine ⟨(∏ j ∈ p.support.erase i, l j) * m i, ?_⟩
      rw [← Finset.prod_erase_mul _ _ hi, Int.cast_mul, Int.cast_mul, mul_assoc, h]
    · exact ⟨0, by simp [notMem_support_iff.1 hi]⟩

/-- Let `p` be a separable polynomial over a field, and let `b` be a nonzero element of the field.
Then the polynomial whose zeros are the products of `b` with the zeros of `p` is separable, too. -/
theorem separable_scaleRoots {k : Type*} [Field k] {p : k[X]} (hp : p.Separable) {b : k}
    (hb : b ≠ 0) : (p.scaleRoots b).Separable := by
  let f := algebraMap k (AlgebraicClosure k)
  have hb' : f b ≠ 0 := (map_ne_zero f).2 hb
  rw [← nodup_aroots_iff_of_splits (K := AlgebraicClosure k) (scaleRoots_ne_zero hp.ne_zero b)
    (IsAlgClosed.splits _), aroots, map_scaleRoots _ _ _ (by simpa using hp.ne_zero),
    roots_scaleRoots _ hb'.isUnit]
  exact (nodup_roots hp.map).map (mul_right_injective₀ hb')

/-- A polynomial with integer coefficients does not have degree `1` if its leading coefficient is
not zero in the field `k` and it has no zero in `k`. -/
theorem natDegree_ne_one {k : Type*} [Field k] {f : ℤ[X]} (hf : (f.leadingCoeff : k) ≠ 0)
    (hz : ∀ x : k, aeval x f ≠ 0) : f.natDegree ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := exists_root_of_natDegree_eq_one (p := f.map (Int.castRingHom k))
    (by rwa [natDegree_map_of_leadingCoeff_ne_zero _ hf])
  exact hz x (by simpa [eval_map, aeval_def] using hx)

/-- Let `k` be a field that does not contain the algebraic closure of its prime field. Then there is
a monic polynomial `f` with integer coefficients and of degree at least `2` whose image in `k[X]` is
separable and has no zero in `k`. -/
theorem exists_int_polynomial (k : Type*) [Field k] (hk : ¬ ContainsAlgClosurePrimeField k) :
    ∃ f : ℤ[X], f.Monic ∧ 2 ≤ f.natDegree ∧ (f.map (Int.castRingHom k)).Separable ∧
      ∀ x : k, aeval x f ≠ 0 := by
  obtain ⟨p, hp, hirr, hz⟩ := exists_irreducible_forall_aeval_ne_zero hk
  obtain ⟨b, hb, hl⟩ := exists_int_forall_mul_coeff_eq p
  let q : k[X] := p.map (algebraMap (⊥ : Subfield k) k)
  have hq : q.Monic := hp.map _
  -- the polynomial `b ^ d q(X / b)`, where `d` is the degree of `q`, has integer coefficients
  have hlift : q.scaleRoots (b : k) ∈ lifts (Int.castRingHom k) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i q.natDegree with hi | rfl | hi
    · obtain ⟨m, hm⟩ := hl i
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hi
      refine ⟨m * b ^ j, ?_⟩
      rw [hj, show i + j + 1 - i = j + 1 by omega, pow_succ', ← mul_assoc, mul_comm (q.coeff i),
        coeff_map, map_mul, map_pow, eq_intCast, eq_intCast, ← hm]
      rfl
    · exact ⟨1, by simp [hq.coeff_natDegree]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt hi]⟩
  obtain ⟨f, hf, hd, hf'⟩ := lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 hq)
  have hz' (x : k) : aeval x f ≠ 0 := fun hx => by
    refine hz (x / b) ?_
    have h : (q.scaleRoots (b : k)).eval (b * (x / b)) = 0 := by
      rw [mul_div_cancel₀ _ hb, ← hf]
      simpa [eval_map, aeval_def] using hx
    rw [scaleRoots_eval_mul, mul_eq_zero, eval_map_algebraMap] at h
    exact h.resolve_left (pow_ne_zero _ hb)
  have := perfectField_bot k
  refine ⟨f, hf', ?_, ?_, hz'⟩
  · have h0 := hirr.natDegree_pos
    have h1 := natDegree_ne_one (by simp [hf'.leadingCoeff]) hz'
    rw [natDegree_scaleRoots, natDegree_map] at hd
    omega
  · rw [hf]
    exact separable_scaleRoots (PerfectField.separable_of_irreducible hirr).map hb

end P0089
