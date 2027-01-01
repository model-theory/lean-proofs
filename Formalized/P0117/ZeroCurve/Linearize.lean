module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# P0117: linearization of a vector field along a curve of zeros

Let `R` be a ring with a derivation `t E`, where `E` is a derivation of `R` and `t` is an element of
`R`. We think of `R` as the local ring of a surface at the generic point of a curve `t = 0`. Then
the vector field `t E` vanishes along the curve. Let `ρ : R → κ` be a homomorphism to a field of
characteristic zero with `ρ t = 0`, for example the residue map, and let `l = ρ (E t)` be different
from zero.

* `P0117.exists_linearization`: there is a homomorphism `φ` from `R` to the ring of power series
  over `κ` with the constant coefficient `ρ`, such that `t E` becomes `l X d/dX`.

The coefficients of `φ` are given by a recursion. Let `φₙ(r)` be the coefficient of `φ(r)` at `Xⁿ`,
and let `τₙ = φₙ(t)`. Then `φ₀ = ρ`, `τ₁ = 1`, and the compatibility with the derivations is the
equation `n l φₙ(r) = ∑ τᵢ φₙ₋ᵢ(E r)`, where the sum is over `1 ≤ i ≤ n`. For `r = t` and `n ≥ 2`
this equation determines `τₙ`, because the factor of `τₙ` in it is `n l - l`. The product rule for
the numbers `φₙ(r)` follows by induction on `n`.
-/

@[expose] public section

open PowerSeries

namespace P0117

section Recursion

variable {k R κ : Type*} [CommRing k] [CommRing R] [Algebra k R] [Field κ] (ρ : R →+* κ)
  (E : Derivation k R R) (t : R)

/-- The coefficients of the linearization, by recursion. The second component of `linCoeff ρ E t n`
is the `n`-th coefficient map `R → κ`, and the first component is its value at `t`. -/
noncomputable def linCoeff (n : ℕ) : κ × (R → κ) :=
  if n = 0 then (0, ρ) else
    let S : R → κ := fun r => ∑ i : Fin n,
      if _h : 0 < (i : ℕ) then (linCoeff i).1 * (linCoeff (n - i)).2 r else 0
    let τ : κ := if n = 1 then 1 else (((n : κ) - 1) * ρ (E t))⁻¹ * S (E t)
    (τ, fun r => ((n : κ) * ρ (E t))⁻¹ * (τ * ρ (E r) + S (E r)))
termination_by n
decreasing_by
  · exact i.isLt
  · omega

/-- The linearization as a map to power series. -/
noncomputable def linSeries (r : R) : κ⟦X⟧ := mk fun n => (linCoeff ρ E t n).2 r

theorem linCoeff_zero : linCoeff ρ E t 0 = (0, ⇑ρ) := by rw [linCoeff, ite_eq_left rfl]

/-- The sums in the recursion, without the condition on the index. -/
theorem linCoeff_sum (n : ℕ) (r : R) : (∑ i : Fin n,
      if _h : 0 < (i : ℕ) then (linCoeff ρ E t i).1 * (linCoeff ρ E t (n - i)).2 r else 0) =
    ∑ i ∈ Finset.range n, (linCoeff ρ E t i).1 * (linCoeff ρ E t (n - i)).2 r := by
  rw [← Fin.sum_univ_eq_sum_range fun i => (linCoeff ρ E t i).1 * (linCoeff ρ E t (n - i)).2 r]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [Nat.eq_zero_of_not_pos h, linCoeff_zero, zero_mul]

theorem linCoeff_fst {n : ℕ} (hn : n ≠ 0) : (linCoeff ρ E t n).1 =
    if n = 1 then 1 else (((n : κ) - 1) * ρ (E t))⁻¹ *
      ∑ i ∈ Finset.range n, (linCoeff ρ E t i).1 * (linCoeff ρ E t (n - i)).2 (E t) := by
  rw [linCoeff, ite_eq_right hn]
  simp only [linCoeff_sum]

theorem linCoeff_snd {n : ℕ} (hn : n ≠ 0) (r : R) : (linCoeff ρ E t n).2 r =
    ((n : κ) * ρ (E t))⁻¹ * ((linCoeff ρ E t n).1 * ρ (E r) +
      ∑ i ∈ Finset.range n, (linCoeff ρ E t i).1 * (linCoeff ρ E t (n - i)).2 (E r)) := by
  rw [linCoeff_fst ρ E t hn, linCoeff, ite_eq_right hn]
  simp only [linCoeff_sum]

variable [CharZero κ] (hE : ρ (E t) ≠ 0)

include hE in
/-- The recursion in the form of an equation between coefficients of series. -/
theorem mul_linCoeff (n : ℕ) (r : R) : (n : κ) * ρ (E t) * (linCoeff ρ E t n).2 r =
    ∑ p ∈ Finset.antidiagonal n, (linCoeff ρ E t p.1).1 * (linCoeff ρ E t p.2).2 (E r) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self]
  by_cases hn : n = 0
  · subst hn
    simp [linCoeff_zero]
  · rw [linCoeff_snd ρ E t hn, mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.2 hn) hE),
      linCoeff_zero, add_comm]

include hE in
/-- The first component of the recursion is the coefficient of `t`. -/
theorem linCoeff_snd_self (ht : ρ t = 0) (n : ℕ) :
    (linCoeff ρ E t n).2 t = (linCoeff ρ E t n).1 := by
  by_cases hn : n = 0
  · subst hn
    rw [linCoeff_zero]
    exact ht
  by_cases hn1 : n = 1
  · subst hn1
    rw [linCoeff_snd ρ E t hn, linCoeff_fst ρ E t hn, ite_eq_left rfl, Finset.sum_range_one,
      linCoeff_zero, zero_mul, add_zero, Nat.cast_one, one_mul, inv_mul_cancel₀ hE]
  · have h1 : ((n : κ) - 1) * ρ (E t) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 (Nat.cast_ne_one.2 hn1)) hE
    have h2 := linCoeff_fst ρ E t hn
    rw [ite_eq_right hn1, eq_inv_mul_iff_mul_eq₀ h1] at h2
    rw [linCoeff_snd ρ E t hn, ← h2,
      inv_mul_eq_iff_eq_mul₀ (mul_ne_zero (Nat.cast_ne_zero.2 hn) hE)]
    ring

include hE in
theorem linCoeff_add (n : ℕ) : ∀ r s, (linCoeff ρ E t n).2 (r + s) =
    (linCoeff ρ E t n).2 r + (linCoeff ρ E t n).2 s := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r s
    by_cases hn : n = 0
    · subst hn
      rw [linCoeff_zero]
      exact map_add ρ r s
    · refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 hn) hE) ?_
      rw [mul_add, mul_linCoeff ρ E t hE, mul_linCoeff ρ E t hE, mul_linCoeff ρ E t hE,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, linCoeff_zero, zero_mul, zero_mul, zero_mul, add_zero]
      · have hp2 := Finset.mem_antidiagonal.1 hp
        rw [map_add, ih p.2 (by omega), mul_add]

include hE in
theorem linCoeff_algebraMap {n : ℕ} (hn : n ≠ 0) (c : k) :
    (linCoeff ρ E t n).2 (algebraMap k R c) = 0 := by
  have h0 (m : ℕ) : (linCoeff ρ E t m).2 0 = 0 := by
    have h := linCoeff_add ρ E t hE m 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  refine (mul_eq_zero.1 ((mul_linCoeff ρ E t hE n _).trans ?_)).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.2 hn) hE)
  exact Finset.sum_eq_zero fun p _ => by rw [E.map_algebraMap, h0, mul_zero]

omit [CharZero κ] in
theorem coeff_linSeries (n : ℕ) (r : R) :
    coeff n (linSeries ρ E t r) = (linCoeff ρ E t n).2 r := coeff_mk _ _

include hE in
/-- The linearization takes the derivation `t E` to the derivation that multiplies the `n`-th
coefficient by `n` and by the residue of `E t`. -/
theorem mul_coeff_linSeries (ht : ρ t = 0) (n : ℕ) (r : R) :
    (n : κ) * ρ (E t) * coeff n (linSeries ρ E t r) =
      coeff n (linSeries ρ E t t * linSeries ρ E t (E r)) := by
  rw [coeff_linSeries, mul_linCoeff ρ E t hE, coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_linSeries, coeff_linSeries, linCoeff_snd_self ρ E t hE ht]

omit [CharZero κ] in
/-- The product rule for the operator that multiplies the `n`-th coefficient by `n L`. -/
theorem mul_coeff_mul {L : κ} {A B A' B' : κ⟦X⟧}
    (hA : ∀ n : ℕ, (n : κ) * L * coeff n A = coeff n A')
    (hB : ∀ n : ℕ, (n : κ) * L * coeff n B = coeff n B') (n : ℕ) :
    (n : κ) * L * coeff n (A * B) = coeff n (A' * B + A * B') := by
  rw [map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← hA, ← hB, ← Finset.mem_antidiagonal.1 hp, Nat.cast_add]
  ring

include hE in
/-- The linearization is multiplicative. -/
theorem coeff_linSeries_mul (ht : ρ t = 0) (n : ℕ) : ∀ r s, coeff n (linSeries ρ E t (r * s)) =
    coeff n (linSeries ρ E t r * linSeries ρ E t s) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r s
    by_cases hn : n = 0
    · subst hn
      rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_linSeries,
        coeff_linSeries, coeff_linSeries, linCoeff_zero]
      exact map_mul ρ r s
    · refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 hn) hE) ?_
      rw [mul_coeff_linSeries ρ E t hE ht,
        mul_coeff_mul (fun n => mul_coeff_linSeries ρ E t hE ht n r)
          (fun n => mul_coeff_linSeries ρ E t hE ht n s), E.leibniz, smul_eq_mul, smul_eq_mul]
      have h1 : linSeries ρ E t t * linSeries ρ E t (E r) * linSeries ρ E t s +
          linSeries ρ E t r * (linSeries ρ E t t * linSeries ρ E t (E s)) =
          linSeries ρ E t t * (linSeries ρ E t r * linSeries ρ E t (E s) +
            linSeries ρ E t s * linSeries ρ E t (E r)) := by ring
      rw [h1, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp1 : p.1 = 0
      · rw [hp1, coeff_linSeries, linCoeff_zero]
        change ρ t * _ = ρ t * _
        rw [ht, zero_mul, zero_mul]
      · have hp2 := Finset.mem_antidiagonal.1 hp
        rw [map_add, ← ih p.2 (by omega), ← ih p.2 (by omega), coeff_linSeries, coeff_linSeries,
          coeff_linSeries, coeff_linSeries, linCoeff_add ρ E t hE]

/-- **Linearization.** Let `E` be a derivation of the ring `R`, and let `ρ` be a homomorphism from
`R` to a field `κ` of characteristic zero, such that `ρ t = 0` and `l = ρ (E t) ≠ 0`. Then there is
a homomorphism `φ` from `R` to the ring of power series over `κ` with constant coefficient `ρ`, such
that the derivation `t E` becomes `l X d/dX`. -/
theorem exists_linearization (ht : ρ t = 0) (hE : ρ (E t) ≠ 0) :
    ∃ φ : R →+* κ⟦X⟧, (∀ r, coeff 0 (φ r) = ρ r) ∧ coeff 1 (φ t) = 1 ∧
      (∀ c : k, φ (algebraMap k R c) = C (ρ (algebraMap k R c))) ∧
        ∀ (n : ℕ) (r : R), (n : κ) * ρ (E t) * coeff n (φ r) = coeff n (φ (t * E r)) := by
  have hmul (r s : R) : linSeries ρ E t (r * s) = linSeries ρ E t r * linSeries ρ E t s :=
    PowerSeries.ext fun n => coeff_linSeries_mul ρ E t hE ht n r s
  have hC (c : k) : linSeries ρ E t (algebraMap k R c) = C (ρ (algebraMap k R c)) := by
    ext n
    rw [coeff_linSeries, coeff_C]
    split_ifs with hn
    · subst hn
      rw [linCoeff_zero]
    · exact linCoeff_algebraMap ρ E t hE hn c
  let φ : R →+* κ⟦X⟧ :=
    { toFun := linSeries ρ E t
      map_one' := by simpa using hC 1
      map_mul' := hmul
      map_zero' := by simpa using hC 0
      map_add' := fun r s => PowerSeries.ext fun n => by
        rw [map_add, coeff_linSeries, coeff_linSeries, coeff_linSeries, linCoeff_add ρ E t hE] }
  refine ⟨φ, fun r => ?_, ?_, hC, fun n r => ?_⟩
  · change coeff 0 (linSeries ρ E t r) = _
    rw [coeff_linSeries, linCoeff_zero]
  · change coeff 1 (linSeries ρ E t t) = _
    rw [coeff_linSeries, linCoeff_snd_self ρ E t hE ht, linCoeff_fst ρ E t one_ne_zero,
      ite_eq_left rfl]
  · rw [map_mul]
    exact mul_coeff_linSeries ρ E t hE ht n r

end Recursion

end P0117
