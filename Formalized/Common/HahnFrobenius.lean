module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# The Frobenius map on Hahn series

Let `R` be a commutative ring of prime characteristic `p`. The `p`-th power of a Hahn series
`h = ∑ c_γ t ^ γ` over `R` is `∑ c_γ ^ p t ^ (p γ)`. We prove this for the coefficients at the
exponents `p γ` (`HahnSeries.coeff_pow_char_smul`). The exponents may come from any linearly ordered
commutative monoid with cancellation.

The usual proof writes a coefficient of `h ^ p` as a sum over `p`-tuples of exponents, on which the
cyclic group of order `p` acts. Here we avoid these sums: we write `h` as the sum of its part below
`γ`, its term at `γ` and its part above `γ`, and use that `x ↦ x ^ p` is additive. The first part
and the last part do not contribute to the coefficient of `h ^ p` at `p γ`.
-/

@[expose] public section

namespace HahnSeries

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

/-- If the exponents of `h` have the property `s 1`, and if the sum of an element of `s n` and an
element of `s 1` is always an element of `s (n + 1)`, then the exponents of `h ^ n` have the
property `s n`. -/
theorem of_coeff_pow_ne_zero [Semiring R] {h : R⟦Γ⟧} {s : ℕ → Γ → Prop}
    (h1 : ∀ γ, h.coeff γ ≠ 0 → s 1 γ) (hs : ∀ n i j, s n i → s 1 j → s (n + 1) (i + j))
    {n : ℕ} (hn : 1 ≤ n) : ∀ γ, (h ^ n).coeff γ ≠ 0 → s n γ := by
  induction n, hn using Nat.le_induction with
  | base => rwa [pow_one]
  | succ n _ ih =>
    intro γ hγ
    rw [pow_succ] at hγ
    obtain ⟨i, hi, j, hj, rfl⟩ := support_mul_subset ((mem_support _ _).2 hγ)
    exact hs n i j (ih i hi) (h1 j hj)

/-- In prime characteristic `p`, the coefficient of `h ^ p` at `p γ` is the `p`-th power of the
coefficient of `h` at `γ`. -/
theorem coeff_pow_char_smul (p : ℕ) [Fact p.Prime] [CommRing R] [CharP R p] (h : R⟦Γ⟧) (γ : Γ) :
    (h ^ p).coeff (p • γ) = h.coeff γ ^ p := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have : CharP R⟦Γ⟧ p := charP_of_injective_ringHom (C_injective (Γ := Γ) (R := R)) p
  let u := truncLT γ h
  let s := single γ (h.coeff γ)
  let w := h - u - s
  have hu : ∀ δ, u.coeff δ ≠ 0 → δ < 1 • γ := fun δ hδ => by
    by_contra hle
    simp_all [u]
  have hw : ∀ δ, w.coeff δ ≠ 0 → 1 • γ < δ := fun δ hδ => by
    by_contra hle
    rw [one_nsmul, not_lt] at hle
    refine hδ ?_
    rcases hle.lt_or_eq with h1 | h1
    · simp [w, u, s, h1, h1.ne]
    · simp [w, u, s, h1]
  have h1 : (u ^ p).coeff (p • γ) = 0 := by
    by_contra hne
    refine lt_irrefl _ (of_coeff_pow_ne_zero (s := fun n δ => δ < n • γ) hu ?_ hp _ hne)
    intro n i j hi hj
    rw [add_nsmul]
    exact add_lt_add hi hj
  have h2 : (w ^ p).coeff (p • γ) = 0 := by
    by_contra hne
    refine lt_irrefl _ (of_coeff_pow_ne_zero (s := fun n δ => n • γ < δ) hw ?_ hp _ hne)
    intro n i j hi hj
    rw [add_nsmul]
    exact add_lt_add hi hj
  have h3 : (s ^ p).coeff (p • γ) = h.coeff γ ^ p := by
    rw [single_pow, coeff_single_same]
  have e : h = u + s + w := by simp only [w]; ring
  calc (h ^ p).coeff (p • γ) = ((u + s + w) ^ p).coeff (p • γ) := by rw [← e]
    _ = h.coeff γ ^ p := by
      rw [add_pow_char, add_pow_char, coeff_add, coeff_add, h1, h2, h3, zero_add, add_zero]

end HahnSeries
