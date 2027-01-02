module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient

/-!
# Finite Fourier transforms and prime shifts

On the cyclic group of order `N` we use a positive sign in the character and divide the sum by
`N`. For `Q ∣ N`, the approximation `model Q` is the transform of the weight `Q / φ(Q)` on the
classes coprime to `Q`. The prime weights themselves need only give a uniform approximation.

`Overlap q r ε` is the estimate used to select two runs of primes. It supplies a probability
distribution on shifts that give a prime in the class `r` modulo `q`. Averaged over those shifts,
the intersection of a set with its translate is at least its expected size for a uniform shift,
up to an error linear in the size of the set.
-/

@[expose] public section

namespace P0151
noncomputable section

/-- The positive-sign Fourier transform, normalized by the order of the group. -/
def hat {N : ℕ} [NeZero N] (a : ZMod N → ℝ) (j : ZMod N) : ℂ :=
  (∑ u : ZMod N, (a u : ℂ) * ZMod.stdAddChar (u * j)) / (N : ℂ)

/-- Main term at a frequency with reduced denominator `b`. -/
def model {N : ℕ} [NeZero N] (Q : ℕ) (j : ZMod N) : ℂ :=
  let b := N / Nat.gcd N j.val
  if b ∣ Q then (ArithmeticFunction.moebius b : ℂ) / (b.totient : ℂ) else 0

/-- The modulus is divisible by all primes up to the cutoff. -/
def ContainsSmallPrimes (w q : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ w → p ∣ q

/-- The translated residue class has a prime representative above the modulus `q`. -/
def PrimeShift {q M : ℕ} [NeZero M] (r d : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ q < p ∧ p ≤ q * M ∧ p ≡ r + q * d [MOD q * M]

/-- A distribution of prime shifts giving a lower bound for the average overlap. -/
def Overlap {M : ℕ} [NeZero M] (q r : ℕ) (ε : ℝ) : Prop :=
  ∃ a : ZMod M → ℝ, (∀ d, 0 ≤ a d) ∧ (∑ d, a d) = 1 ∧
    (∀ d, a d ≠ 0 → PrimeShift (q := q) (M := M) r d.val) ∧
    ∀ B : Finset (ZMod M),
      (B.card : ℝ)^2 / M - ε * B.card ≤
        ∑ d, a d * ((B.filter fun x => x + d ∈ B).card : ℝ)

end
end P0151
