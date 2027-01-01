module

public import Formalized.P0087
public import Formalized.P0087.Elimination.Defs
public import Formalized.P0087.Elimination.Formulas
import Formalized.Common.HahnField.ModelComplete

/-!
# P0087: elimination down to additive formulas in Hahn fields over finite fields

Let `q` be a power of a prime `p`, and let `K = 𝔽_q((t^ℚ))` be the Hahn field with its natural
valuation `v`. The *additive fragment* `F₊` is the set of formulas of the language of rings that is
generated, under finite conjunctions, finite disjunctions and substitution, by the formulas

`∃ w, P(x, w) = y`,

where `P ∈ 𝔽_p[x, w]` is additive in `w`. Anscombe and Boissonneau (*Elimination results for tame
fields with finite residue fields*, arXiv:2604.26129v1, Question 5.8) asked: is every formula of the
language of valued fields with free variables from the field sort equivalent, modulo `Th(K, v)`, to
a formula in `F₊`?

The theorem `P0087.answer` is the complete answer. It depends on what substitution means.

* In the source, variables are substituted for variables. Then the answer is no, for every `q`.
* If terms may be substituted as well, then the answer is yes for `q = 2` and no for `q > 2`. This
  is true with and without negations.

The file `Formalized/P0087.lean` contains the negative results. The positive result for `q = 2` is
`P0087.exists_additiveConditions_of_natCard_eq_two` in `Formalized/P0087/Elimination/Two.lean`:
every formula is equivalent in `𝔽_2((t^ℚ))` to a finite disjunction of finite conjunctions of
formulas `∃ w, P(x, w) = g(x)`, where `P` and `g` are polynomials over `𝔽_2`, and `P` is additive
in `w`.

Three more files contain consequences and variants.

* `Formalized/P0087/BooleanCombinations.lean`: every formula is equivalent in `K` to a Boolean
  combination of formulas in `F₊` if and only if `q = 2`.
* `Formalized/P0087/Roots.lean`: for every `q`, every formula is equivalent in `K` to a finite
  disjunction of finite conjunctions of conditions of the same kind, if one may also use a function
  `r` that gives `(q - 1)`-th roots.
* `Formalized/P0087/QuantifierElimination.lean`: the field `K` has quantifier elimination in the
  language of rings with constants for the elements of `𝔽_q`, the function `r`, and relation symbols
  for the solvability of additive equations. For `q = 2`, the relation symbols are enough.

## The proof of the positive result

The paper on P0087, *Elimination down to additive formulas in Hahn fields over finite fields*, uses
the elimination theorem of Anscombe and Boissonneau, profinite groups, ramification theory and the
theorem of Schur and Zassenhaus. The proof here follows the same idea, but it needs none of these
theorems. The general part is proved for all `q`.

Let `k` be an algebraic closure of `𝔽_q`. The field `k((t^ℚ))` is algebraically closed, and `K` is
the fixed field of the automorphism that raises all coefficients to the power `q`. Ultrapowers of
`K` are fixed fields of automorphisms of the same kind. They preserve the valuation ring and induce
the map `x ↦ x ^ q` on the residue field. We compare two such automorphisms `σ₁` and `σ₂` of an
algebraically closed field `Ω` that is algebraic over a common subfield `F` of their fixed fields.

1. `P0087.exists_additive_equation`: for every `y` in `Ω` there is an equation
   `∑ i, c i * w ^ (p ^ i) = b` over `F` that has a solution in the fixed field of an automorphism
   `σ` if and only if some conjugate of `y` over `F` has a period under `σ` that is prime to `p`.
2. `P0087.primeToPart_le_of_le`, `P0087.mem_valuationSubring_of_primeToPart_le`: so if the same
   equations of this form are solvable in both fixed fields, then we may assume that the elements
   with a period prime to `p` are the same for both automorphisms. They form a field `B`, and the
   valuation ring of `B` does not depend on the automorphism.
3. `P0087.exists_root_of_isFrobeniusLift`, `P0087.exists_algEquiv_apply_eq`: every fixed point of
   `σ₁` has a conjugate over `F` that is fixed by `σ₂`. Here one takes means over the orbits of
   `σ₂` in `B`.
4. `P0087.exists_algEquiv_apply_eq_of_additive`: by a theorem of Isaacs, the fixed field of `σ₁` is
   isomorphic over `F` to a subfield of the fixed field of `σ₂`.
5. `P0087.exists_finset_condSet`: this gives the elimination, because the theory of `K` is model
   complete (`HahnField.isModelComplete_hahnTheory`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Ring TauCeti HahnField
open scoped HahnSeries

universe u

namespace P0087

/-- Let `K = F((t^ℚ))`, and let `v` be the natural valuation of `K`. For every `n` let `S n` be a
set of formulas `ψ(x₁, …, xₙ)` of the language of rings. The field `K` **eliminates to** `S` if
every formula `φ(x₁, …, xₙ)` of the language of valued fields is equivalent, modulo `Th(K, v)`, to a
formula in `S n`. -/
def EliminatesTo (F : Type*) [Field F] (S : ∀ n : ℕ, Set (Language.ring.Formula (Fin n))) : Prop :=
  letI := valuedFieldStructure F
  ∀ (n : ℕ) (φ : valLang.Formula (Fin n)), ∃ ψ ∈ S n,
    φ ⇔[valLang.completeTheory F⟦ℚ⟧] LHom.sumInl.onFormula ψ

/-- **The answer to Question 5.8 of Anscombe and Boissonneau.** Let `F` be a finite field with `q`
elements and characteristic `p`, and let `K = F((t^ℚ))` with its natural valuation `v`.

1. Not every formula of the language of valued fields is equivalent, modulo `Th(K, v)`, to a formula
   in the additive fragment `F₊`.
2. Every formula is equivalent to a formula that arises from the formulas `∃ w, P(x, w) = y`, where
   `P` is a polynomial over the prime field that is additive in `w`, by conjunctions, disjunctions
   and substitution of terms, if and only if `q = 2`.
3. The same is true if negations are allowed as well. -/
theorem answer (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    ¬ EliminatesTo F (fun _ => {ψ | AdditiveFragment p ψ}) ∧
      (EliminatesTo F (fun _ => {ψ | PositiveFragmentTerms p ψ}) ↔ Nat.card F = 2) ∧
        (EliminatesTo F (fun _ => {ψ | AdditiveFragmentTerms p ψ}) ↔ Nat.card F = 2) := by
  have hmono {S S' : ∀ n : ℕ, Set (Language.ring.Formula (Fin n))} (hS : ∀ n, S n ⊆ S' n)
      (h : EliminatesTo F S) : EliminatesTo F S' := fun n φ => by
    obtain ⟨ψ, hψ, h⟩ := h n φ
    exact ⟨ψ, hS n hψ, h⟩
  obtain ⟨⟨φ₁, h₁⟩, h₂⟩ := question_5_8_valuedField F p
  -- the negative results
  have hneg (h : EliminatesTo F fun _ => {ψ | AdditiveFragmentTerms p ψ}) : Nat.card F = 2 := by
    by_contra hF
    have h3 : 1 < Nat.card F := Finite.one_lt_card
    obtain ⟨φ₂, hφ₂⟩ := h₂ (by omega)
    obtain ⟨ψ, hψ, h⟩ := h 1 φ₂
    exact hφ₂ ψ hψ h
  -- the positive result
  have hpos (hF : Nat.card F = 2) : EliminatesTo F fun _ => {ψ | PositiveFragmentTerms p ψ} := by
    intro n φ
    let := compatibleRingOfRing F⟦ℚ⟧
    let := valuedFieldStructure F
    have := (HahnSeries.valuation ℚ F).valuationSubring.valStructure_isExpansionOn
    obtain rfl : p = 2 := by
      obtain ⟨p', f, hp', hFp', hf, hq⟩ := exists_charP_natCard_eq_pow F
      obtain rfl := CharP.eq F hFp' ‹CharP F p›
      have h1 : p' ∣ 2 := by rw [← hF, hq]; exact dvd_pow_self p' hf.ne'
      exact (Nat.prime_dvd_prime_iff_eq hp'.out Nat.prime_two).1 h1
    obtain ⟨ψ, hψ, h⟩ := exists_positiveFragmentTerms_of_natCard_eq_two F hF φ
    refine ⟨ψ, hψ, iff_completeTheory_of_forall_realize_iff fun x => (h x).trans ?_⟩
    exact (LHom.realize_onFormula _ ψ).symm
  refine ⟨fun h => ?_, ⟨fun h => hneg (hmono (fun _ _ => PositiveFragmentTerms.toTerms) h), hpos⟩,
    hneg, fun hF => hmono (fun _ _ => PositiveFragmentTerms.toTerms) (hpos hF)⟩
  obtain ⟨ψ, hψ, h⟩ := h 1 φ₁
  exact h₁ ψ hψ h

end P0087
