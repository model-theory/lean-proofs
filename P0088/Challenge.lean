module

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# One rational function defines all henselian valuation rings with a given finite residue field

Let `q` be a prime power. S. Anscombe and B. Boissonneau, *Elimination results for tame fields with
finite residue fields*, arXiv:2604.26129v1, Question 3.10, asked whether the valuation ring of the
henselian valued fields with residue field `𝔽_q` is defined by a *rational* formula, that is, by a
formula `∃ y, x = h(y)`, where `h` is a rational function. The formula has no parameters, so the
coefficients of `h` lie in the prime field.

The question is how simple a definition of the valuation ring can be. That it is defined by an
existential formula of the language of rings without parameters was proved by R. Cluckers,
J. Derakhshan, E. Leenknegt and A. Macintyre for the finite extensions of the fields `ℚ_p`, by
S. Anscombe and J. Koenigsmann for `𝔽_q[[t]]`, and by A. Fehm for all henselian valued fields with a
finite residue field. Anscombe and Boissonneau found a definition of the form `∃ y, g(x) = h(y)`
with a polynomial `g` and a rational function `h`.

The answer is yes. The function `h_q(Y) = Y / (1 + (Y ^ q - Y) ^ 2)` has integer coefficients, it
has no poles in any henselian valued field whose residue field has `q` elements, and its image is
the valuation ring. The characteristic of the field, the value group and the ramification are
arbitrary. The theorem gives one function for all these fields; it depends only on `q`.

* `P0088.range_eq_valuationRing` is this theorem.
* `P0088.exists_rational_function` is the answer in the words of the question: one rational function
  over the integers works for all these fields.

## How the notions are expressed in Mathlib

* A valued field is a field `K` together with its valuation ring `O`, a term of the type
  `ValuationSubring K`: a subring of `K` that contains `x` or `x⁻¹` for every `x` in `K`. Every
  valuation gives such a ring, and every such ring comes from a valuation; the value group can be
  any ordered abelian group. The trivial valuation, with `O = K`, is allowed.
* The valued field is henselian if `O` satisfies Hensel's lemma, `HenselianLocalRing O`: if a monic
  polynomial over `O` has a simple zero in the residue field, then this zero is the residue class of
  a zero in `O`.
* `Nat.card (ResidueField O)` is the number of elements of the residue field, and it is `0` if the
  residue field is infinite.
* In Mathlib `x / 0 = 0`. This convention plays no role here, because the theorems contain the
  statement that no denominator is `0`.
* `ℤ[X]` is the ring of polynomials in one variable over the integers, and `aeval y f` is the value
  `f(y)`. `Set.range h` is the image of the function `h`. `IsPrimePow q` says that `q` is a power of
  a prime number, with an exponent of at least `1`.
* The letter `u` in `Type u` is a parameter of Lean for the size of the fields. It is arbitrary.
-/

@[expose] public section

open IsLocalRing Polynomial

universe u

namespace P0088

/-- **Theorem.** Let `K` be a henselian valued field with the valuation ring `O`, and let the
residue field be finite with `q` elements. Then `1 + (y ^ q - y) ^ 2 ≠ 0` for every `y` in `K`, and
the image of the function `y ↦ y / (1 + (y ^ q - y) ^ 2)` on `K` is the valuation ring `O`. -/
theorem range_eq_valuationRing {K : Type u} [Field K] (O : ValuationSubring K)
    [HenselianLocalRing O] {q : ℕ} (hq : Nat.card (ResidueField O) = q) (hq₀ : q ≠ 0) :
    (∀ y : K, 1 + (y ^ q - y) ^ 2 ≠ 0) ∧
      Set.range (fun y : K => y / (1 + (y ^ q - y) ^ 2)) = (O : Set K) := by
  sorry

/-- **The answer to the question.** For every prime power `q` there are polynomials `f` and `g` with
integer coefficients such that the following holds for all henselian valued fields `K` whose residue
field has `q` elements: `g` has no zero in `K`, and the image of the rational function `f / g` on
`K` is the valuation ring. So the formula `∃ y, x = f(y) / g(y)` defines the valuation ring in all
these fields. -/
theorem exists_rational_function (q : ℕ) (hq : IsPrimePow q) :
    ∃ f g : ℤ[X], ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      Nat.card (ResidueField O) = q →
        (∀ y : K, aeval y g ≠ 0) ∧
          Set.range (fun y : K => aeval y f / aeval y g) = (O : Set K) := by
  sorry

end P0088
