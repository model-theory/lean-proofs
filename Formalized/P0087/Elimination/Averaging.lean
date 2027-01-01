module

public import Formalized.Common.HahnField.FrobeniusLift
public import Mathlib.RingTheory.Algebraic.Basic
import Formalized.Common.HahnField.NewValue
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Fixed points of two automorphisms of a valued field

Let `B` be a field of characteristic `p` with a valuation `v`, and let `B` be algebraic over a
subfield `F`. Let `s` and `t` be automorphisms of `B` over `F`, and let all orbits of `t` have a
length that is prime to `p`. We show that every fixed point of `s` is conjugate over `F` to a fixed
point of `t`, in two cases.

* `P0087.exists_mem_closeAut_apply_eq`: `s x` and `t x` have the same leading term for all `x ≠ 0`,
  that is, the value of `s x - t x` is larger than the value of `x`.
* `P0087.exists_algEquiv_apply_eq`: `s` and `t` induce the map `x ↦ x ^ q` on the residue field, and
  there is an automorphism `e` over `F` that acts trivially on the residue field and for which
  `(e x / x) ^ (q - 1)` and `t (s⁻¹ x) / x` have the same residue for all `x ≠ 0`.

Let `W` be the group of all automorphisms `w` of `B` over `F` such that `w x` and `x` have the same
leading term for all `x ≠ 0`. In the first case, `s` and `t` generate the same subgroup modulo `W`,
and one could use the theorem of Schur and Zassenhaus. We give a direct proof. Let `y` be a fixed
point of `s`. Since all orbits of `t` have a length prime to `p`, we can form means over them. In
the orbit of `y` under `W` we take an element `y'` that is as close as possible to its mean. If `y'`
were not fixed by `t`, then a suitable element of `W` would move `y'` closer to this mean. In the
second case, `e⁻¹ s e` and `t` have the same leading terms.
-/

@[expose] public section

open Finset HahnField

namespace P0087

variable {F B : Type*} [Field F] [Field B] [Algebra F B] {V : ValuationSubring B}

/-! ### Automorphisms that preserve leading terms -/

/-- The group of all automorphisms `w` of `B` over `F` such that `w x` and `x` have the same leading
term for all `x ≠ 0`. (Values are written multiplicatively here, so small elements have small
values.) -/
def closeAut (F : Type*) {B : Type*} [Field F] [Field B] [Algebra F B] (V : ValuationSubring B) :
    Subgroup (B ≃ₐ[F] B) where
  carrier := {w | ∀ x, x ≠ 0 → V.valuation (w x - x) < V.valuation x}
  one_mem' x hx := by simpa [pos_iff_ne_zero] using hx
  mul_mem' {w w'} hw hw' x hx := by
    have h1 := hw' x hx
    have h2 := hw (w' x) (by simpa using hx)
    rw [V.valuation.map_eq_of_sub_lt h1] at h2
    have h3 : (w * w') x - x = (w (w' x) - w' x) + (w' x - x) := by
      rw [AlgEquiv.mul_apply]; ring
    rw [h3]
    exact V.valuation.map_add_lt h2 h1
  inv_mem' {w} hw x hx := by
    have h1 := hw (w⁻¹ x) (by simpa using hx)
    have h2 := V.valuation.map_eq_of_sub_lt h1
    rw [show w (w⁻¹ x) = x from w.apply_symm_apply x] at h1 h2
    rwa [V.valuation.map_sub_swap, h2]

theorem mem_closeAut_iff {w : B ≃ₐ[F] B} :
    w ∈ closeAut F V ↔ ∀ x, x ≠ 0 → V.valuation (w x - x) < V.valuation x := Iff.rfl

theorem valuation_apply_of_mem_closeAut {w : B ≃ₐ[F] B} (hw : w ∈ closeAut F V) (x : B) :
    V.valuation (w x) = V.valuation x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact V.valuation.map_eq_of_sub_lt (hw x hx)

/-- An automorphism that preserves all values normalizes the group `closeAut F V`. -/
theorem conj_mem_closeAut {t w : B ≃ₐ[F] B} (ht : ∀ x, V.valuation (t x) = V.valuation x)
    (hw : w ∈ closeAut F V) : t * w * t⁻¹ ∈ closeAut F V := by
  intro x hx
  have h1 := hw (t⁻¹ x) (by simpa using hx)
  have h2 : (t * w * t⁻¹) x - x = t (w (t⁻¹ x) - t⁻¹ x) := by
    rw [map_sub, show t (t⁻¹ x) = x from t.apply_symm_apply x]; rfl
  have h3 : V.valuation x = V.valuation (t⁻¹ x) :=
    (congrArg V.valuation (t.apply_symm_apply x)).symm.trans (ht _)
  rwa [h2, ht, h3]

/-- If `s` and `t` are equal modulo `closeAut F V`, then so are their powers. -/
theorem pow_mul_pow_inv_mem_closeAut {s t : B ≃ₐ[F] B}
    (ht : ∀ x, V.valuation (t x) = V.valuation x) (hst : t * s⁻¹ ∈ closeAut F V) (j : ℕ) :
    t ^ j * (s ^ j)⁻¹ ∈ closeAut F V := by
  induction j with
  | zero => simp [one_mem]
  | succ j ih =>
    have h1 := mul_mem (conj_mem_closeAut ht ih) hst
    convert h1 using 1
    rw [pow_succ', pow_succ]
    group

/-! ### A step towards the mean -/

theorem pow_apply_eq_iterate (t : B ≃ₐ[F] B) (j : ℕ) (x : B) : (t ^ j) x = t^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, ih, Function.iterate_succ_apply]

/-- Let `y` be fixed by `s`, where `s` and `t` are equal modulo `closeAut F V`, and let `m` be the
mean of `y, t y, …, t ^ (N - 1) y`, where `N` is prime to `p`. If `m` is fixed by `t` and different
from `y`, then an element of `closeAut F V` maps `y` to an element that is closer to `m`. -/
theorem exists_valuation_apply_sub_lt {s t : B ≃ₐ[F] B}
    (ht : ∀ x, V.valuation (t x) = V.valuation x) (hst : t * s⁻¹ ∈ closeAut F V) {y m : B}
    (hy : s y = y) (hm : t m = m) {N k : ℕ} (hN : (k : B) * N = 1)
    (hsum : ∑ j ∈ range N, t^[j] y = N * m) (hne : y ≠ m) :
    ∃ u ∈ closeAut F V, V.valuation (u y - m) < V.valuation (y - m) := by
  set d := y - m with hd
  have hd0 : 0 < V.valuation d := pos_iff_ne_zero.2 (V.valuation.ne_zero_iff.2 (sub_ne_zero.2 hne))
  -- the elements `z` that are differences `u y - y` up to a small error
  let S : AddSubmonoid B :=
    { carrier := {z | V.valuation z ≤ V.valuation d ∧
        ∃ u ∈ closeAut F V, V.valuation (u y - y - z) < V.valuation d}
      zero_mem' := ⟨by simp, 1, one_mem _, by simpa using hd0⟩
      add_mem' := by
        rintro z₁ z₂ ⟨hz₁, u₁, hu₁, h₁⟩ ⟨hz₂, u₂, hu₂, h₂⟩
        refine ⟨V.valuation.map_add_le hz₁ hz₂, u₁ * u₂, mul_mem hu₁ hu₂, ?_⟩
        have h3 : (u₁ * u₂) y - y - (z₁ + z₂) = (u₁ (u₂ y - y) - (u₂ y - y)) + (u₂ y - y - z₂) +
            (u₁ y - y - z₁) := by
          rw [AlgEquiv.mul_apply, map_sub]; ring
        rw [h3]
        refine V.valuation.map_add_lt (V.valuation.map_add_lt ?_ h₂) h₁
        rcases eq_or_ne (u₂ y - y) 0 with h0 | h0
        · rw [h0, map_zero, sub_zero, map_zero]; exact hd0
        · refine (hu₁ _ h0).trans_le ?_
          rw [show u₂ y - y = (u₂ y - y - z₂) + z₂ by ring]
          exact V.valuation.map_add_le h₂.le hz₂ }
  have hmi (j : ℕ) : t^[j] m = m := Function.iterate_fixed hm j
  have hvi (j : ℕ) (x : B) : V.valuation (t^[j] x) = V.valuation x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ht, ih]
  have hS (j : ℕ) : t^[j] y - y ∈ S := by
    refine ⟨?_, t ^ j * (s ^ j)⁻¹, pow_mul_pow_inv_mem_closeAut ht hst j, ?_⟩
    · have h1 : t^[j] y - y = t^[j] d - d := by
        rw [hd, iterate_map_sub, hmi]; ring
      rw [h1]
      exact V.valuation.map_sub_le (hvi j d).le le_rfl
    · have h1 : (s ^ j)⁻¹ y = y := by
        have h2 : (s ^ j) y = y := by rw [pow_apply_eq_iterate]; exact Function.iterate_fixed hy j
        exact (s ^ j).injective (((s ^ j).apply_symm_apply y).trans h2.symm)
      rw [AlgEquiv.mul_apply, h1, pow_apply_eq_iterate, sub_self, map_zero]
      exact hd0
  -- the sum of these differences
  have h1 : -d ∈ S := by
    have h2 := S.nsmul_mem (S.sum_mem fun j (_ : j ∈ range N) => hS j) k
    rw [sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_sub,
      ← mul_assoc, hN, one_mul] at h2
    rwa [hd, neg_sub]
  obtain ⟨-, u, hu, h2⟩ := h1
  exact ⟨u, hu, by rwa [show u y - y - -d = u y - m by rw [hd]; ring] at h2⟩

/-! ### Moving fixed points -/

/-- If every element of a finite set has a period under `t` that is prime to `p`, then there is a
common period that is prime to `p`. -/
theorem exists_not_dvd_forall_iterate_eq {X : Type*} {t : X → X} {p : ℕ} (hp : p.Prime) {S : Set X}
    (hS : S.Finite) (h : ∀ x ∈ S, ∃ n, ¬ p ∣ n ∧ t^[n] x = x) :
    ∃ N, ¬ p ∣ N ∧ ∀ x ∈ S, t^[N] x = x := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, hp.one_lt.ne' ∘ Nat.dvd_one.1, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨N, hN, hN'⟩ := ih fun x hx => h x (Set.mem_insert_of_mem a hx)
    obtain ⟨n, hn, hn'⟩ := h a (Set.mem_insert a S)
    refine ⟨N * n, fun hdvd => (hp.dvd_mul.1 hdvd).elim hN hn, ?_⟩
    rintro x (rfl | hx)
    · exact Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt t n x from hn') N
    · exact Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt t N x from hN' x hx) n

/-- **Fixed points, first case.** Let `s` and `t` be automorphisms of the valued field `B` over `F`
that are equal modulo `closeAut F V`, and let every element have a period under `t` that is prime to
the characteristic `p`. Then every fixed point `y` of `s` is mapped to a fixed point of `t` by an
element of `closeAut F V`. -/
theorem exists_mem_closeAut_apply_eq {p : ℕ} [Fact p.Prime] [CharP B p] [Algebra.IsAlgebraic F B]
    {s t : B ≃ₐ[F] B} (ht : ∀ x, V.valuation (t x) = V.valuation x)
    (hst : t * s⁻¹ ∈ closeAut F V) (hper : ∀ x, ∃ n, ¬ p ∣ n ∧ t^[n] x = x) {y : B}
    (hy : s y = y) : ∃ w ∈ closeAut F V, t (w y) = w y := by
  have hp : p.Prime := Fact.out
  -- the orbit of `y` is finite, and so its elements have a common period `N`
  let O : Set B := {x | ∃ w ∈ closeAut F V, w y = x}
  have hO : O.Finite := by
    refine ((minpoly F y).rootSet_finite B).subset ?_
    rintro _ ⟨w, -, rfl⟩
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsAlgebraic.isAlgebraic y).isIntegral, ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  obtain ⟨N, hN, hNO⟩ := exists_not_dvd_forall_iterate_eq hp hO fun x _ => hper x
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : B) * N = 1 := by
    obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((hp.coprime_iff_not_dvd.2 hN).symm) hp.one_lt
    exact ⟨k, by rw [← Nat.cast_mul, mul_comm, CharP.natCast_eq_natCast_mod B p, hk, Nat.cast_one]⟩
  -- the mean
  let M (x : B) : B := k * ∑ j ∈ range N, t^[j] x
  have hMsub (x z : B) : M (x - z) = M x - M z := by
    simp only [M, iterate_map_sub, sum_sub_distrib, mul_sub]
  have hMfix {x : B} (hx : t x = x) : M x = x := by
    have h1 (j : ℕ) : t^[j] x = x := Function.iterate_fixed hx j
    simp only [M, h1, sum_const, card_range, nsmul_eq_mul]
    rw [← mul_assoc, hk, one_mul]
  have hMt {x : B} (hx : x ∈ O) : t (M x) = M x := by
    have h1 := sum_range_succ' (fun j => t^[j] x) N
    rw [sum_range_succ, hNO x hx, Function.iterate_zero, id_eq, add_right_cancel_iff] at h1
    simp only [M, map_mul, map_natCast, map_sum]
    rw [h1]
    exact congrArg _ (sum_congr rfl fun j _ => (Function.iterate_succ_apply' t j x).symm)
  have hvi (j : ℕ) (x : B) : V.valuation (t^[j] x) = V.valuation x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ht, ih]
  have hMv (x : B) : V.valuation (M x) ≤ V.valuation x := by
    rw [map_mul]
    refine (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (natCast_mem V k))).trans ?_
    exact V.valuation.map_sum_le fun j _ => (hvi j x).le
  -- an element of the orbit that is as close as possible to its mean
  obtain ⟨_, ⟨w, hw, rfl⟩, hmin⟩ := Set.exists_min_image O (fun x => V.valuation (x - M x)) hO
    ⟨y, 1, one_mem _, rfl⟩
  refine ⟨w, hw, ?_⟩
  by_contra hne
  have hwO : w y ∈ O := ⟨w, hw, rfl⟩
  have hw' : w⁻¹ ∈ closeAut F V := inv_mem hw
  obtain ⟨u, hu, hlt⟩ := exists_valuation_apply_sub_lt (s := w * s * w⁻¹) (t := t) (y := w y)
    (m := M (w y)) ht (by
      have h1 := mul_mem (mul_mem (conj_mem_closeAut ht hw) hst) hw'
      convert h1 using 1
      group) (by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        show w⁻¹ (w y) = y from w.symm_apply_apply y, hy]) (hMt hwO) hk (by
      simp only [M]; rw [← mul_assoc, mul_comm (N : B), hk, one_mul])
      fun h => hne (by rw [h]; exact hMt hwO)
  have huO : u (w y) ∈ O := ⟨u * w, mul_mem hu hw, rfl⟩
  refine (hmin _ huO).not_gt (lt_of_le_of_lt ?_ hlt)
  have h1 : u (w y) - M (u (w y)) = (u (w y) - M (w y)) - M (u (w y) - M (w y)) := by
    rw [hMsub, hMfix (hMt hwO)]; ring
  change V.valuation (u (w y) - M (u (w y))) ≤ _
  rw [h1]
  exact V.valuation.map_sub_le le_rfl (hMv _)

/-! ### Two Frobenius lifts -/

/-- An automorphism over `F` that preserves `V` and induces `x ↦ x ^ q` on the residue field
preserves all values, because `B` is algebraic over `F`. -/
theorem valuation_apply_of_isFrobeniusLift [Algebra.IsAlgebraic F B] {q : ℕ} {g : B ≃ₐ[F] B}
    (hg : IsFrobeniusLift q V (g : B ≃+* B)) (x : B) : V.valuation (g x) = V.valuation x := by
  obtain ⟨r, hr, hr'⟩ := exists_iterate_eq_of_isAlgebraic (K := F) (g : B ≃+* B)
    (fun a => g.commutes a) (Algebra.IsAlgebraic.isAlgebraic x)
  exact hg.valuation_apply hr hr'

/-- The product of two elements of the valuation ring depends modulo the maximal ideal only on the
residues of the factors. -/
theorem valuation_mul_sub_mul_lt_one {a a' b b' : B} (ha : V.valuation a ≤ 1)
    (hb : V.valuation b' ≤ 1) (h1 : V.valuation (a - a') < 1) (h2 : V.valuation (b - b') < 1) :
    V.valuation (a * b - a' * b') < 1 := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  refine V.valuation.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ha).trans_lt h2
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb).trans_lt h1

theorem valuation_pow_sub_pow_lt_one {a a' : B} (ha : V.valuation a ≤ 1) (ha' : V.valuation a' ≤ 1)
    (h : V.valuation (a - a') < 1) (n : ℕ) : V.valuation (a ^ n - a' ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_lt_one (by rw [map_pow]; exact pow_le_one ha n) ha' ih h

/-- Let `e` act trivially on the residue field and preserve all values. Then the residue of
`e x / x` depends only on the value of `x`. -/
theorem valuation_div_sub_div_lt_one {e : B ≃ₐ[F] B} (he : IsFrobeniusLift 1 V (e : B ≃+* B))
    (hev : ∀ x, V.valuation (e x) = V.valuation x) {x z : B} (hx : x ≠ 0) (hz : z ≠ 0)
    (h : V.valuation z = V.valuation x) : V.valuation (e z / z - e x / x) < 1 := by
  have hvx : V.valuation x ≠ 0 := V.valuation.ne_zero_iff.2 hx
  have hc : V.valuation (z / x) = 1 := by rw [map_div₀, h, div_self hvx]
  have h1 : V.valuation (e (z / x) - z / x) < 1 := by
    simpa using he.lt_one (z / x) ((V.valuation_le_one_iff _).1 hc.le)
  have h2 : e z / z - e x / x = (e (z / x) - z / x) * (z / x)⁻¹ * (e x / x) := by
    have hx' : e x ≠ 0 := by simpa using hx
    rw [map_div₀]
    field_simp
  have h3 : V.valuation (e x / x) = 1 := by rw [map_div₀, hev, div_self hvx]
  rwa [h2, map_mul, map_mul, map_inv₀, hc, inv_one, mul_one, h3, mul_one]

/-- **Fixed points, second case.** Let `s` and `t` be automorphisms of the valued field `B` over `F`
that induce the map `x ↦ x ^ q` on the residue field. Let every element have a period under `t` that
is prime to the characteristic `p`. Suppose that there is an automorphism `e` of the valued field
`B` over `F` that acts trivially on the residue field and for which `(e x / x) ^ (q - 1)` and
`t (s⁻¹ x) / x` have the same residue, for all `x ≠ 0`. Then every fixed point of `s` is conjugate
over `F` to a fixed point of `t`. -/
theorem exists_algEquiv_apply_eq {p q : ℕ} [Fact p.Prime] [CharP B p] [Algebra.IsAlgebraic F B]
    (hq : q ≠ 0) {s t e : B ≃ₐ[F] B} (hs : IsFrobeniusLift q V (s : B ≃+* B))
    (ht : IsFrobeniusLift q V (t : B ≃+* B)) (he : IsFrobeniusLift 1 V (e : B ≃+* B))
    (hroot : ∀ x, x ≠ 0 → V.valuation ((e x / x) ^ (q - 1) - t (s⁻¹ x) / x) < 1)
    (hper : ∀ x, ∃ n, ¬ p ∣ n ∧ t^[n] x = x) {y : B} (hy : s y = y) :
    ∃ g : B ≃ₐ[F] B, t (g y) = g y := by
  have hsv := valuation_apply_of_isFrobeniusLift hs
  have htv := valuation_apply_of_isFrobeniusLift ht
  have hev := valuation_apply_of_isFrobeniusLift he
  -- `s (e x)` and `e (t x)` have the same leading term
  have key (x : B) (hx : x ≠ 0) : V.valuation (s (e x) - e (t x)) < V.valuation x := by
    have hvx : V.valuation x ≠ 0 := V.valuation.ne_zero_iff.2 hx
    have hsx : s x ≠ 0 := by simpa using hx
    have htx : t x ≠ 0 := by simpa using hx
    have ha : V.valuation (e x / x) = 1 := by rw [map_div₀, hev, div_self hvx]
    have h1 : V.valuation (s (e x) / s x - (e x / x) ^ q) < 1 := by
      rw [← map_div₀]
      exact hs.lt_one _ ((V.valuation_le_one_iff _).1 ha.le)
    have h2 : V.valuation (e (t x) / t x - e x / x) < 1 :=
      valuation_div_sub_div_lt_one he hev hx htx (htv x)
    have h3 : V.valuation ((e (s x) / s x) ^ (q - 1) - t x / s x) < 1 := by
      have h := hroot (s x) hsx
      rwa [show s⁻¹ (s x) = x from s.symm_apply_apply x] at h
    have ha' : V.valuation (e (s x) / s x) = 1 := by
      rw [map_div₀, hev, div_self (V.valuation.ne_zero_iff.2 hsx)]
    have h4 : V.valuation ((e (s x) / s x) ^ (q - 1) - (e x / x) ^ (q - 1)) < 1 :=
      valuation_pow_sub_pow_lt_one ha'.le ha.le
        (valuation_div_sub_div_lt_one he hev hx hsx (hsv x)) _
    have h5 : V.valuation (t x / s x - (e x / x) ^ (q - 1)) < 1 := by
      rw [show t x / s x - (e x / x) ^ (q - 1) =
        ((e (s x) / s x) ^ (q - 1) - (e x / x) ^ (q - 1)) -
          ((e (s x) / s x) ^ (q - 1) - t x / s x) by ring]
      exact V.valuation.map_sub_lt h4 h3
    have h6 : V.valuation (e (t x) / t x * (t x / s x) - e x / x * (e x / x) ^ (q - 1)) < 1 :=
      valuation_mul_sub_mul_lt_one
        (by rw [map_div₀, hev, div_self (V.valuation.ne_zero_iff.2 htx)])
        (by rw [map_pow, ha, one_pow]) h2 h5
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq), div_mul_div_cancel₀ htx]
      at h6
    have h7 : V.valuation ((s (e x) - e (t x)) / s x) < 1 := by
      rw [show (s (e x) - e (t x)) / s x =
        (s (e x) / s x - (e x / x) ^ q) - (e (t x) / s x - (e x / x) ^ q) by ring]
      exact V.valuation.map_sub_lt h1 h6
    rwa [map_div₀, hsv, div_lt_one₀ (pos_iff_ne_zero.2 hvx)] at h7
  -- so the first case can be applied to `e⁻¹ s e` and `t`
  have hst : t * (e⁻¹ * s * e)⁻¹ ∈ closeAut F V := by
    intro x hx
    let z := (e⁻¹ * s * e)⁻¹ x
    have hz : z ≠ 0 := by simpa [z] using hx
    have hxz : x = e⁻¹ (s (e z)) := ((e⁻¹ * s * e).apply_symm_apply x).symm
    have h1 : V.valuation x = V.valuation z := by
      have h2 := hev (e⁻¹ (s (e z)))
      rw [show e (e⁻¹ (s (e z))) = s (e z) from e.apply_symm_apply _, hsv, hev] at h2
      rw [hxz, h2]
    rw [h1, V.valuation.map_sub_swap]
    change V.valuation (x - t z) < _
    have h2 := key z hz
    have h3 : s (e z) - e (t z) = e (x - t z) := by
      rw [map_sub, hxz, show e (e⁻¹ (s (e z))) = s (e z) from e.apply_symm_apply _]
    rwa [h3, hev] at h2
  obtain ⟨w, -, hw⟩ := exists_mem_closeAut_apply_eq (p := p) htv hst hper (y := e⁻¹ y) (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, show e (e⁻¹ y) = y from e.apply_symm_apply y, hy])
  exact ⟨w * e⁻¹, hw⟩

end P0087
