module

public import Formalized.P0089.Negative
public import Formalized.P0089.PACSchemes
public import Formalized.P0089.Positive

/-!
# P0089: two quantifiers, but not one, define valuation rings with PAC residue field

Let `k` be a pseudo-algebraically closed (PAC) field that does not contain the algebraic closure of
its prime field. Consider all henselian valued fields `(K, v)` whose residue field is elementarily
equivalent to `k`. By a theorem of A. Fehm (*Existential ∅-definability of henselian valuation
rings*, J. Symb. Log. 80 (2015), 301–307, Theorem 3.5), there is an existential formula without
parameters that defines the valuation ring in all these fields. S. Anscombe and B. Boissonneau
state it in this form (*Elimination results for tame fields with finite residue fields*,
arXiv:2604.26129v1, Theorem 3.1). In Question 3.11 they ask whether two quantifiers suffice, or even
one:

1. Is there such a formula with two existential quantifiers?
2. Is there such a formula with one quantifier, or even a formula `∃ y, g(x) = h(y)`, where `g` is a
   polynomial and `h` is a rational function, both with coefficients in the prime field?

The answers are as follows.

1. Yes, for every such field `k`. There is even a monic polynomial `f` with integer coefficients
   that has no zero in any of these fields `K`, such that the valuation ring is the image of the
   rational function `z / (f(y) f(z))` (`P0089.exists_range_eq`). So the formula
   `∃ y z, x f(y) f(z) = z` defines the valuation ring.
2. No, for every such field `k`. It is enough to consider the single field `K = k((t))`. Its
   valuation ring `k[[t]]` is not even defined by a formula that is obtained by finitely many
   conjunctions and disjunctions from formulas with one quantifier, and these formulas may contain a
   symbol for the inverse.

So exactly two quantifiers are needed for every field `k` as in the question. This file proves the
first answer. The second answer is proved in the file `Formalized.P0089.All`, and the theorem
`P0089.answer` there contains both answers.

The present file also contains a weaker form of the second answer, with another proof: in every
characteristic there is a field `k` as in the question for which one quantifier does not suffice
(`P0089.exists_field_laurentSeries`, `P0089.question_3_11`).

## The notions in Lean

* `P0089.IsPAC k`: the field `k` is *pseudo-algebraically closed*, that is, every geometrically
  integral variety over `k` has a `k`-rational point. We use the usual form of this definition in
  terms of ideals: if an ideal of a polynomial ring over `k` generates a prime ideal over the
  algebraic closure of `k`, then it has a zero in `k`. The theorem `P0089.isPAC_iff_forall_scheme`
  shows that this is equivalent to the definition with varieties, that is, with geometrically
  integral, separated schemes of finite type over `k`.
* `P0089.ContainsAlgClosurePrimeField k`: the elements of `k` that are algebraic over the prime
  field form an algebraically closed field.
* A valued field is given by a field `K` and its valuation ring `O : ValuationSubring K`. It is
  henselian if `O` is a henselian local ring (`HenselianLocalRing O`), that is, if Hensel's lemma
  holds. There is no assumption on the characteristic of `K` or on the value group, and the trivial
  valuation (`O = K`) is allowed.
* `P0089.ElemEquiv k k'`: the fields `k` and `k'` are elementarily equivalent in the language of
  rings (Mathlib's `Language.ring`).
* A formula with two existential quantifiers is a formula `θ.ex.ex`, where `θ` is a quantifier-free
  formula (`θ.IsQF`) of the language of rings with one free variable `x` and two more variables.
  A formula with one quantifier is a formula `θ.ex` with one more variable. There are no parameters.
* `P0089.Defines k φ`: the formula `φ(x)` defines the valuation ring in all henselian valued fields
  whose residue field is elementarily equivalent to `k`.
* The rational function `h` in the second question is given as a quotient `h₁ / h₂` of two
  polynomials. In Lean, `a / 0 = 0`; this is also the convention of the paper. The coefficients in
  `P0089.question_3_11` are integers, because the formula has to be the same for fields of different
  characteristic. If `k` has characteristic `0`, then this is no restriction, because one can
  multiply the equation by a common denominator.
* `P0089.fieldLanguage`: the language of fields, that is, the language of rings together with a
  symbol for the inverse, where the inverse of `0` is `0`.
* `P0089.IsOneQuantifierComb Φ`: the formula `Φ(x)` is obtained by finitely many conjunctions and
  disjunctions from formulas `∃ y, θ(x, y)`, where `θ` is a quantifier-free formula of the language
  of fields without parameters. Up to equivalence, this class contains the formulas of the language
  of rings with one quantifier (`P0089.isOneQuantifierComb_onFormula`) and the formulas
  `∃ y, g(x) = h₁(y) / h₂(y)` with coefficients in the prime field, also with the other convention,
  where `y` must not be a zero of `h₂` (`P0089.exists_isQF_separated`).

## Main results

* `P0089.two_quantifiers`: the first answer.
* `P0089.range_eq_of_isPAC`: the more precise statement on the function `z / (f(y) f(z))`. It holds
  for every nonconstant polynomial `f` with integer coefficients whose leading coefficient is not
  zero in `k` and whose image in `k[X]` is separable and has no zero in `k`.
* `P0089.exists_range_eq`: there is such a polynomial `f`, and it can be chosen monic.
* `P0089.exists_field_laurentSeries` and `P0089.one_quantifier`: the weaker form of the second
  answer, for one field `k` in every characteristic. The first theorem is about the single valued
  field `k((t))`.
* `P0089.question_3_11`: the first answer together with the weaker form of the second one.
* `P0089.isPAC_iff_forall_scheme`: the definition of pseudo-algebraically closed fields used here is
  equivalent to the definition with varieties.

## The proof

The proof of the first answer follows the paper on P0089, *Two existential quantifiers, but not one,
define henselian valuation rings with pseudo-algebraically closed residue field*. Theorem 1.2 of the
paper is proved here in full: it is `P0089.range_eq_of_isPAC` together with
`P0089.exists_int_polynomial`. Theorem 1.3 is proved in the file `Formalized.P0089.All`. The first
part follows the approach of Fehm, who uses polynomials `f` of the same kind, but it does not use
Fehm's theorem. The weaker form of the second answer is Theorem 1.3 of version 1 of the paper. The
differences from the paper are the following.

* In the first part, the paper lifts a solution of `c f(a) f(b) = b` in the residue field to the
  valued field by applying Hensel's lemma to the variable `y`, and so it needs a solution with
  `f'(a) ≠ 0`. Here Hensel's lemma is applied to the variable `z`, and the condition is
  `c f(a) f'(b) ≠ 1`. We use other coordinates on the curve `c f(Y) f(Z) = Z`. Then every point
  over the residue field gives a solution with this property (`P0089.exists_simple_zero`), and
  Eisenstein's criterion can be applied directly. The paper needs a third variable to exclude some
  points, and a separate argument for the elements of the maximal ideal.
* The paper assumes that `f` is monic. Here it is enough that the leading coefficient of `f` is not
  zero in `k`.
* In the weaker form of the second answer, the field `k` is constructed by means of the
  Rasiowa–Sikorski lemma (`P0089.exists_isPAC`). Version 1 of the paper constructs it with tensor
  products of infinitely many algebras.
* The paper replaces formulas of the language of fields by equivalent formulas of the language of
  rings. Here they are treated directly. The reason why this works is that a term with one variable
  is given by a rational function, up to finitely many arguments (`P0089.isGenericValue_realize`).
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing LaurentSeries Polynomial

universe u v

namespace P0089

/-! ### Two quantifiers -/

/-- **Theorem.** Let `k` be a pseudo-algebraically closed field, and let `f` be a nonconstant
polynomial with integer coefficients whose leading coefficient does not vanish in `k` and whose
image in `k[X]` is separable and has no zero in `k`. Then in every henselian valued field whose
residue field is elementarily equivalent to `k`, the polynomial `f` has no zero, and the image of
the rational function `z / (f(y) f(z))` is the valuation ring. If `k` does not contain the algebraic
closure of its prime field, then there is such a polynomial `f`, by
`P0089.exists_int_polynomial`. -/
theorem range_eq_of_isPAC {k : Type u} [Field k] (hk : IsPAC k) {f : ℤ[X]} (hd : 0 < f.natDegree)
    (hf : (f.leadingCoeff : k) ≠ 0) (hs : (f.map (Int.castRingHom k)).Separable)
    (hz : ∀ x : k, aeval x f ≠ 0) {K : Type v} [Field K] (O : ValuationSubring K)
    [HenselianLocalRing O] (hO : ElemEquiv (ResidueField O) k) :
    (∀ y : K, aeval y f ≠ 0) ∧
      Set.range (fun p : K × K => p.2 / (aeval p.1 f * aeval p.2 f)) = O := by
  have := natDegree_ne_one hf hz
  exact range_eq O (by omega) ((hO.good_iff f).2 (good_of_isPAC hk hd hf hs hz))

/-- **Theorem.** Let `k` be a pseudo-algebraically closed field that does not contain the algebraic
closure of its prime field. Then there is a monic polynomial `f` with integer coefficients such that
in all henselian valued fields whose residue field is elementarily equivalent to `k`, the polynomial
`f` has no zero, and the image of the rational function `z / (f(y) f(z))` is the valuation ring. -/
theorem exists_range_eq (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    ∃ f : ℤ[X], f.Monic ∧ ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      ElemEquiv (ResidueField O) k → (∀ y : K, aeval y f ≠ 0) ∧
        Set.range (fun p : K × K => p.2 / (aeval p.1 f * aeval p.2 f)) = O := by
  obtain ⟨f, hf, hd, hs, hz⟩ := exists_int_polynomial k hk'
  exact ⟨f, hf, fun K _ O _ hO =>
    range_eq_of_isPAC hk (two_pos.trans_le hd) (by simp [hf.leadingCoeff]) hs hz O hO⟩

/-- **Answer to the first question.** Let `k` be a pseudo-algebraically closed field that does not
contain the algebraic closure of its prime field. Then there is an existential formula with two
quantifiers and without parameters that defines the valuation ring in all henselian valued fields
whose residue field is elementarily equivalent to `k`. It is the formula
`∃ y z, x f(y) f(z) = z` for a polynomial `f` as in `P0089.exists_range_eq`. -/
theorem two_quantifiers (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    ∃ θ : Language.ring.BoundedFormula (Fin 1) 2, θ.IsQF ∧ Defines.{u, v} k θ.ex.ex := by
  obtain ⟨f, -, hf⟩ := exists_defines_matrix hk hk'
  exact ⟨matrix f, isQF_matrix f, hf⟩

/-! ### One quantifier -/

/-- **The counterexample.** Let `p` be `0` or a prime number. There is a pseudo-algebraically closed
field `k` of characteristic `p` that does not contain the algebraic closure of its prime field, such
that the valuation ring `k[[t]]` of the field `k((t))` is not defined by any formula `Φ(x)` that is
obtained by finitely many conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where `θ` is a
quantifier-free formula of the language of fields. Here `x` and `y` are single variables, and there
are no parameters.

In particular, `k[[t]]` is not defined by a formula `∃ y, θ(x, y)` of the language of rings with `θ`
quantifier-free (`P0089.isOneQuantifierComb_onFormula`), and not by a formula
`∃ y, g(x) = h₁(y) / h₂(y)`, where `g`, `h₁` and `h₂` are polynomials with coefficients in the prime
field (`P0089.exists_isQF_separated`).

The field `k((t))` with this valuation ring is henselian, and its residue field is `k`, by
`LaurentSeries.henselianLocalRing_powerSeriesRing` and `LaurentSeries.residueFieldEquiv`. -/
theorem exists_field_laurentSeries (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsPAC k ∧ ¬ ContainsAlgClosurePrimeField k ∧
      ∀ Φ : fieldLanguage.Formula (Fin 1), IsOneQuantifierComb Φ →
        ¬ ∀ x : k⸨X⸩, Φ.Realize (fun _ => x) ↔ x ∈ powerSeriesRing k := by
  obtain ⟨P, _, k, _, _, hp, hk, hk', h⟩ := exists_field p hp
  exact ⟨k, _, hp, hk, hk', fun Φ hΦ => not_forall_realize_iff h hΦ⟩

/-- The residue field of `k((t))` is elementarily equivalent to `k`. In fact, it is isomorphic
to `k`. -/
theorem elemEquiv_residueField (k : Type u) [Field k] :
    ElemEquiv (ResidueField (powerSeriesRing k)) k := by
  let := compatibleRingOfRing (ResidueField (powerSeriesRing k))
  let := compatibleRingOfRing k
  exact Language.StrongHomClass.elementarilyEquivalent
    (languageEquivEquivRingEquiv.symm (residueFieldEquiv k))

/-- The value of a polynomial with integer coefficients does not change if the coefficients are
regarded as elements of the prime field. -/
theorem aeval_map_intCastRingHom {K : Type*} [Field K] (x : K) (g : ℤ[X]) :
    aeval x (g.map (Int.castRingHom (⊥ : Subfield K))) = aeval x g :=
  aeval_map_algebraMap _ x g

/-- **Answer to the second question.** In every characteristic there is a pseudo-algebraically
closed field `k` that does not contain the algebraic closure of its prime field, such that no
formula with one existential quantifier and without parameters defines the valuation ring in all
henselian valued fields whose residue field is elementarily equivalent to `k`, and no formula
`∃ y, g(x) = h₁(y) / h₂(y)` does, where `g`, `h₁` and `h₂` are polynomials with integer
coefficients. -/
theorem one_quantifier (p : ℕ) (hp : p = 0 ∨ p.Prime) :
    ∃ (k : Type) (_ : Field k), CharP k p ∧ IsPAC k ∧ ¬ ContainsAlgClosurePrimeField k ∧
      (∀ θ : Language.ring.BoundedFormula (Fin 1) 1, θ.IsQF → ¬ Defines.{0, 0} k θ.ex) ∧
      ∀ g h₁ h₂ : ℤ[X],
        ¬ ∀ (K : Type) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
          ElemEquiv (ResidueField O) k →
            ∀ x : K, (∃ y : K, aeval x g = aeval y h₁ / aeval y h₂) ↔ x ∈ O := by
  obtain ⟨k, _, hp, hk, hk', h⟩ := exists_field_laurentSeries p hp
  let := compatibleRingOfRing k⸨X⸩
  refine ⟨k, _, hp, hk, hk', fun θ hθ hall => ?_, fun g h₁ h₂ hall => ?_⟩
  · exact h _ (isOneQuantifierComb_onFormula hθ) fun x =>
      (ringToField.realize_onFormula θ.ex).trans
        (hall k⸨X⸩ (powerSeriesRing k) (elemEquiv_residueField k) x)
  · obtain ⟨θ, -, hθ, -, hθ', -⟩ := exists_isQF_separated (K := k⸨X⸩)
      (g.map (Int.castRingHom _)) (h₁.map (Int.castRingHom _)) (h₂.map (Int.castRingHom _))
    refine h _ (.ex hθ) fun x => ?_
    rw [realize_ex_iff]
    simpa only [hθ', aeval_map_intCastRingHom] using
      hall k⸨X⸩ (powerSeriesRing k) (elemEquiv_residueField k) x

/-! ### The answer to the question -/

/-- **Answer to Question 3.11 of Anscombe and Boissonneau.**

1. Let `k` be a pseudo-algebraically closed field that does not contain the algebraic closure of its
   prime field. Then there is a formula `∃ y z, θ(x, y, z)` with `θ` quantifier-free and without
   parameters that defines the valuation ring in all henselian valued fields whose residue field is
   elementarily equivalent to `k`.
2. In every characteristic there is such a field `k` for which no formula `∃ y, θ(x, y)` with `θ`
   quantifier-free and without parameters defines the valuation ring in all these valued fields, and
   no formula `∃ y, g(x) = h₁(y) / h₂(y)` does, where `g`, `h₁` and `h₂` are polynomials with
   integer coefficients.

More precise statements are `P0089.exists_range_eq` for the first part and
`P0089.exists_field_laurentSeries` for the second part. The second part holds for every field `k` as
in the first part; this is shown in the theorem `P0089.answer` in the file
`Formalized.P0089.All`. -/
theorem question_3_11 :
    (∀ (k : Type u) [Field k], IsPAC k → ¬ ContainsAlgClosurePrimeField k →
      ∃ θ : Language.ring.BoundedFormula (Fin 1) 2, θ.IsQF ∧ Defines.{u, v} k θ.ex.ex) ∧
    ∀ p : ℕ, p = 0 ∨ p.Prime →
      ∃ (k : Type) (_ : Field k), CharP k p ∧ IsPAC k ∧ ¬ ContainsAlgClosurePrimeField k ∧
        (∀ θ : Language.ring.BoundedFormula (Fin 1) 1, θ.IsQF → ¬ Defines.{0, 0} k θ.ex) ∧
        ∀ g h₁ h₂ : ℤ[X],
          ¬ ∀ (K : Type) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
            ElemEquiv (ResidueField O) k →
              ∀ x : K, (∃ y : K, aeval x g = aeval y h₁ / aeval y h₂) ↔ x ∈ O :=
  ⟨two_quantifiers, one_quantifier⟩

end P0089
