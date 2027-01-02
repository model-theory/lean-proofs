module

public import Formalized.P0025.Language
public import Mathlib.Computability.TuringDegree
import Formalized.P0025.Decode
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import PaperLib.Computability.Halting.Completeness
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.TuringDegree

/-!
# P0025: the theory `∀E₁(ℕ)` has no nonstandard computable model

Let `∀E₁(ℕ)` be the set of all sentences `∀ x₁ … xₙ, φ(x₁, …, xₙ)` that are true in `ℕ` and in which
`φ` is a bounded existential formula of the language `{0, S, +, ·, <}`. The question is:

Does `∀E₁(ℕ)` have a nonstandard computable model?

It is due to R. Kaye (*Diophantine induction*, Ann. Pure Appl. Logic 46 (1990), 1–40, Problem 6.6
and Proposition 6.7). See also P. D'Aquino, *Toward the limits of the Tennenbaum phenomenon*, Notre
Dame J. Formal Logic 38 (1997), 81–92, Theorem 1.2. By results of Kaye, the question is equivalent
to the same question for `IE₁⁻`, the theory of parameter-free induction for bounded existential
formulas. This equivalence is not used here. The answer for `IE₁⁻` is proved in
`Formalized.P0025.MainTheorems`.

The answer is no. In every nonstandard model of `∀E₁(ℕ)` with domain `ℕ`, the addition computes the
halting problem, and so does the multiplication.

## The notions in Lean

Languages, formulas, theories and models are those of Mathlib, and so are the notions of
computability. The definitions for the question are in `Formalized.P0025.Language`.

* `P0025.Question.lang` is the language `{0, S, +, ·, <}`, and `ℕ` is a structure for this language
  in the usual way.
* `P0025.Question.IsE₁` is the class of the bounded existential formulas, or `E₁` formulas. They
  have the form `∃ x₁ < t₁, …, ∃ xₘ < tₘ, θ` with a quantifier-free formula `θ`. The number `m` may
  be zero. The term `tᵢ` may contain free variables of the formula and the variables `xⱼ` with
  `j < i`, but not the variables `xⱼ` with `j ≥ i`.
* `P0025.Question.trueForallE₁` is the theory `∀E₁(ℕ)`.
* A model `M` is *nonstandard* if it is not isomorphic to `ℕ`, that is, `IsEmpty (ℕ ≃[lang] M)`.
* `P0025.Question.IsComputableModel M` means that the operations and the order of `M` are
  computable. Here the elements of `M` have codes in `ℕ`, and the set of all codes is primitive
  recursive; this is the meaning of `Primcodable M`. In the literature the domain of a computable
  model is the set `ℕ`, and every number is its own code. This is a special case, and so the theorem
  here is slightly more general.
* `P0025.haltingSet` is the halting problem, and `TuringReducible f g` means that the function `f`
  is computable with the oracle `g`. If an operation of a model is an oracle, then the domain of the
  model has to be the set `ℕ`. In Lean this is expressed by a bijection `e : M ≃ ℕ`, which
  identifies the elements of `M` with the natural numbers. We do not use the type `ℕ` itself as the
  domain of `M`, because this type already is a structure for the language, the standard model.

The theory has nonstandard models with a countable domain (`P0025.exists_nonstandard_model`), and
the standard model `ℕ` is a computable model of the theory (`P0025.Question.models_nat`,
`P0025.Question.isComputableModel_nat`). So the theorems below are not true for a trivial reason.

The proof uses the language `{0, 1, +, ·, ≤}` of ordered semirings. The `E₁` formulas and the theory
`∀E₁(ℕ)` for this language are defined in `Formalized.P0025.Defs`. The two languages are related as
follows. Every structure for the language `{0, S, +, ·, <}` is a structure for the language
`{0, 1, +, ·, ≤}`: `1` is `S(0)`, and `x ≤ y` means that `y < x` does not hold. The `E₁` formulas of
the language `{0, 1, +, ·, ≤}` can be translated into `E₁` formulas of the language
`{0, S, +, ·, <}`, where `∃ x ≤ t` becomes `∃ x < S(t)`. Therefore every model of `∀E₁(ℕ)` for the
language of the question is a model of `∀E₁(ℕ)` for the language of the proof.

## Main results

* `P0025.main`: the answer. The theory `∀E₁(ℕ)` has no nonstandard computable model.
* `P0025.haltingSet_turingReducible_add`, `P0025.haltingSet_turingReducible_mul`: the halting
  problem is Turing reducible to the addition of a nonstandard model of `∀E₁(ℕ)` with domain `ℕ`,
  and also to its multiplication.
* `P0025.nonempty_equiv_nat_of_computable_add`, `P0025.nonempty_equiv_nat_of_computable_mul`: if the
  addition or the multiplication of a model of `∀E₁(ℕ)` is computable, then the model is isomorphic
  to `ℕ`.
* `P0025.exists_nonstandard_model`: there are nonstandard models with a countable domain.

## The proof

The proof follows versions 2 to 4 of the paper on P0025, *The theory `∀E₁(ℕ)` has no nonstandard
computable model*. "The paper" means these versions below, and the numbers of theorems and remarks
are theirs. Since version 5 the paper has another proof and more theorems; see
`Formalized.P0025.MainTheorems`. Its title is now *Tennenbaum phenomena in weak arithmetic: a
dichotomy and a problem of Kaye*.

As in the proof of Tennenbaum's theorem, a nonstandard model has an element `c` that codes the
halting problem. The addition suffices to decode `c`, and the multiplication suffices to decode the
number `2 ^ c`. The difficulty is that the model need not be closed under exponentiation, and that
`c` must be found by means of bounded existential formulas. The proof is divided into the following
files.

* `Formalized.P0025.BDioph`: *bounded Diophantine* relations on `ℕ`, that is, relations defined by a
  polynomial equation in which the witnesses are bounded by a polynomial.
* `Formalized.P0025.Transfer`: a statement "for all `v` there is some `w ≤ t(v)` with `θ(v, w)`", in
  which `t` is a term and `θ` is a quantifier-free formula, holds in every model of `∀E₁(ℕ)` if it
  is true in `ℕ`. The statements about bounded Diophantine relations that we need have this form.
* `Formalized.P0025.CurvePoints` and `Formalized.P0025.Curve`: an elliptic curve and Pell equations
  give a bounded Diophantine relation between `x` and certain numbers `m` that have about the size
  of the square root of `log x`.
* `Formalized.P0025.Chain`: bounded Diophantine relations for iterated logarithms.
* `Formalized.P0025.Exp`: exponentiation is a bounded Diophantine relation, if there is an
  additional parameter that is very large in comparison with the base and the exponent.
* `Formalized.P0025.Digits` and `Formalized.P0025.Cert`: with such a parameter, it is also a bounded
  Diophantine relation that a polynomial equation has no solution below a given number.
* `Formalized.P0025.Code`: codes for recursively enumerable sets of natural numbers.
* `Formalized.P0025.Decode`: such codes exist in all nonstandard models, and they can be decoded
  with the addition, and also with the multiplication.

It differs from the proof in the paper in the following points.

* The paper uses the elliptic curve `y² = x³ - 2x`. The multiples of one point on it give the
  solutions of the equation `A⁴ - 2B⁴ = ±C²` in coprime numbers, and Fermat's method of descent
  shows that there are no others. Here we use the curve `y² = x³ - x + 1` and its canonical height,
  because TauCeti contains the theorems that the group of its rational points is infinite cyclic and
  that the canonical height is a quadratic function. Remark 3.8 of the paper mentions this variant.
* The paper has a theorem on arbitrary computable functions `F` (Theorem 1.6): every nonstandard
  model has an element with all `E₁` properties that the numbers `F(k)` have for all sufficiently
  large `k`. Here `k` is the stage of an enumeration of a recursively enumerable set, for example of
  the halting problem, and `F(k)` is a code for this stage (`P0025.exists_code_of_rePred`).
* In both proofs, `k` is chosen by means of a bound for the witnesses. In the paper, `k` is the
  largest number for which there are witnesses below the bound. This is a `Δ₀` property. The paper
  uses a version of the theorem of Matiyasevich, Robinson, Davis and Putnam that can be proved in
  the weak theory `IΔ₀ + exp`; see H. Gaifman and C. Dimitracopoulos, *Fragments of Peano's
  arithmetic and the MRDP theorem*, in: Logic and Algorithmic, Monogr. Enseign. Math. 30, 1982,
  187–206. Here only the theorem itself is used. There are witnesses below the bound for `k`, but
  not for `k + 1`, and the certificates of `Formalized.P0025.Cert` express that there are none for
  `k + 1`. Remark 4.5 of the paper mentions this variant.
* In the paper, a number `p` belongs to the coded set if `c` is divisible by the prime number with
  the index `p`. Here it belongs to the set if the binary digit of `c` with the index `p` is `1`.
* For the multiplication, the paper applies its theorem to the function `2 ^ F(k)`. Here the number
  `2 ^ c` is obtained from `c` by the bounded Diophantine definition of exponentiation, which the
  certificates need as well (`Formalized.P0025.Exp`).

The paper also describes the oracles that compute a nonstandard model of `∀E₁(ℕ)` (Theorem 1.5), and
it concludes that `IE₁⁻` has no nonstandard computable model (Corollary 1.4). Both results are
proved in `Formalized.P0025.MainTheorems`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

open Question

/-! ### The halting problem -/

/-- The halting problem: the set of all numbers `e` such that the program with the number `e` halts
on the input `e`. -/
def haltingSet : Set ℕ := {e | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom}

/-- The halting problem is recursively enumerable. -/
theorem rePred_haltingSet : REPred (· ∈ haltingSet) := by
  rw [haltingSet, ← Nat.Partrec.diagonalHaltingSet_def]
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

/-- The halting problem is not computable. -/
theorem not_computable_indicator_haltingSet :
    ¬ Computable (haltingSet.indicator 1 : ℕ → ℕ) := by
  intro h
  have h' : ComputablePred (· ∈ haltingSet) :=
    (Set.partrec_oracle_iff haltingSet).1 (by rw [Set.oracle_eq_indicator]; exact h.partrec)
  rw [haltingSet, ← Nat.Partrec.diagonalHaltingSet_def] at h'
  exact Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred h'

/-! ### Computations with the operations of a nonstandard model -/

section Model

variable {M : Type} [lang.Structure M]

/-- Let `M` be a nonstandard model of `∀E₁(ℕ)` whose elements are coded by natural numbers. Then the
halting problem can be computed with all oracles that compute the addition of `M`. -/
theorem computableIn_haltingSet_of_add [Primcodable M] (hM : M ⊨ Question.trueForallE₁)
    (hns : IsEmpty (ℕ ≃[lang] M)) {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O fun x y : M => funMap addSymb ![x, y]) :
    ComputableIn O (haltingSet.indicator 1 : ℕ → ℕ) := by
  let _ := arithmeticStructure M
  have hC := compatible_arithmeticStructure M
  exact computableIn_indicator_of_add (models_arithmetic hC hM)
    (not_nonempty_iff.1 fun e => not_nonempty_iff.2 hns (nonempty_equiv hC hM e)) h
    rePred_haltingSet

/-- Let `M` be a nonstandard model of `∀E₁(ℕ)` whose elements are coded by natural numbers. Then the
halting problem can be computed with all oracles that compute the multiplication of `M`. -/
theorem computableIn_haltingSet_of_mul [Primcodable M] (hM : M ⊨ Question.trueForallE₁)
    (hns : IsEmpty (ℕ ≃[lang] M)) {O : Set (ℕ →. ℕ)}
    (h : ComputableIn₂ O fun x y : M => funMap mulSymb ![x, y]) :
    ComputableIn O (haltingSet.indicator 1 : ℕ → ℕ) := by
  let _ := arithmeticStructure M
  have hC := compatible_arithmeticStructure M
  exact computableIn_indicator_of_mul (models_arithmetic hC hM)
    (not_nonempty_iff.1 fun e => not_nonempty_iff.2 hns (nonempty_equiv hC hM e)) h
    rePred_haltingSet

end Model

/-- An operation on a set `M` that is identified with `ℕ` by means of a bijection `e` can be
computed with the corresponding function on `ℕ` as an oracle. -/
theorem computableIn₂_oracle {M : Type*} (e : M ≃ ℕ) (f : M → M → M) :
    let _ := Primcodable.ofEquiv ℕ e
    ComputableIn₂ {fun n => Part.some (e (f (e.symm n.unpair.1) (e.symm n.unpair.2)))} f := by
  intro _
  let G : ℕ → ℕ := fun n => e (f (e.symm n.unpair.1) (e.symm n.unpair.2))
  have hG : ComputableIn {(G : ℕ →. ℕ)} G := RecursiveIn.oracle _ rfl
  have h := (Primrec.of_equiv_symm (e := e)).computableIn.comp (hG.comp (Primrec₂.natPair.comp
    ((Primrec.of_equiv (e := e)).comp Primrec.fst)
    ((Primrec.of_equiv (e := e)).comp Primrec.snd)).computableIn)
  refine RecursiveIn.of_eq h fun p => congrArg Part.some ?_
  simp [G]

/-! ### The main theorems -/

section Main

variable {M : Type} [lang.Structure M]

/-- **The addition computes the halting problem.** Let `M` be a nonstandard model of the theory
`∀E₁(ℕ)` whose domain is the set `ℕ`; more precisely, let `e` be a bijection between the domain and
`ℕ`. Then the halting problem is Turing reducible to the addition of `M`. As an oracle, the addition
is the function on `ℕ` that maps the code `n` of a pair of numbers to the sum of these two numbers
in `M`. -/
theorem haltingSet_turingReducible_add (hM : M ⊨ Question.trueForallE₁)
    (hns : IsEmpty (ℕ ≃[lang] M)) (e : M ≃ ℕ) :
    TuringReducible (haltingSet.indicator 1 : ℕ → ℕ) fun n =>
      Part.some (e (funMap addSymb ![e.symm n.unpair.1, e.symm n.unpair.2])) :=
  let _ := Primcodable.ofEquiv ℕ e
  computableIn_haltingSet_of_add hM hns
    (computableIn₂_oracle e fun x y => funMap addSymb ![x, y])

/-- **The multiplication computes the halting problem.** Let `M` be a nonstandard model of the
theory `∀E₁(ℕ)` whose domain is the set `ℕ`; more precisely, let `e` be a bijection between the
domain and `ℕ`. Then the halting problem is Turing reducible to the multiplication of `M`. As an
oracle, the multiplication is the function on `ℕ` that maps the code `n` of a pair of numbers to the
product of these two numbers in `M`. -/
theorem haltingSet_turingReducible_mul (hM : M ⊨ Question.trueForallE₁)
    (hns : IsEmpty (ℕ ≃[lang] M)) (e : M ≃ ℕ) :
    TuringReducible (haltingSet.indicator 1 : ℕ → ℕ) fun n =>
      Part.some (e (funMap mulSymb ![e.symm n.unpair.1, e.symm n.unpair.2])) :=
  let _ := Primcodable.ofEquiv ℕ e
  computableIn_haltingSet_of_mul hM hns
    (computableIn₂_oracle e fun x y => funMap mulSymb ![x, y])

variable [Primcodable M]

/-- If the addition of a model of `∀E₁(ℕ)` is computable, then the model is isomorphic to `ℕ`. -/
theorem nonempty_equiv_nat_of_computable_add (hM : M ⊨ Question.trueForallE₁)
    (h : Computable₂ fun x y : M => funMap addSymb ![x, y]) : Nonempty (ℕ ≃[lang] M) := by
  by_contra hns
  exact not_computable_indicator_haltingSet (TauCeti.computableIn_empty_iff.1
    (computableIn_haltingSet_of_add hM (not_nonempty_iff.1 hns)
      (TauCeti.computableIn₂_empty_iff.2 h)))

/-- If the multiplication of a model of `∀E₁(ℕ)` is computable, then the model is isomorphic to
`ℕ`. -/
theorem nonempty_equiv_nat_of_computable_mul (hM : M ⊨ Question.trueForallE₁)
    (h : Computable₂ fun x y : M => funMap mulSymb ![x, y]) : Nonempty (ℕ ≃[lang] M) := by
  by_contra hns
  exact not_computable_indicator_haltingSet (TauCeti.computableIn_empty_iff.1
    (computableIn_haltingSet_of_mul hM (not_nonempty_iff.1 hns)
      (TauCeti.computableIn₂_empty_iff.2 h)))

end Main

/-- **The answer to the question.** The theory `∀E₁(ℕ)` has no nonstandard computable model. -/
theorem main : ¬ ∃ (M : Type) (_ : Primcodable M) (_ : lang.Structure M),
    M ⊨ Question.trueForallE₁ ∧ Question.IsComputableModel M ∧ IsEmpty (ℕ ≃[lang] M) := by
  rintro ⟨M, _, _, hM, h, hns⟩
  exact not_nonempty_iff.2 hns (nonempty_equiv_nat_of_computable_add hM h.add)

/-! ### Nonstandard models exist -/

/-- The language `{0, S, +, ·, <}` is countable. -/
theorem countable_symbols : Countable lang.Symbols := by
  let f : lang.Symbols → ℕ
    | .inl ⟨_, .zero⟩ => 0
    | .inl ⟨_, .succ⟩ => 1
    | .inl ⟨_, .add⟩ => 2
    | .inl ⟨_, .mul⟩ => 3
    | .inr ⟨_, .lt⟩ => 4
  refine Function.Injective.countable (f := f) ?_
  rintro (⟨_, _ | _ | _ | _⟩ | ⟨_, ⟨⟩⟩) (⟨_, _ | _ | _ | _⟩ | ⟨_, ⟨⟩⟩) h <;> first | rfl | cases h

/-- The theory `∀E₁(ℕ)` has a nonstandard model with a countable domain. So the hypotheses of
`P0025.haltingSet_turingReducible_add` and `P0025.haltingSet_turingReducible_mul` can be
satisfied. The model in the proof even satisfies all sentences that are true in `ℕ`. -/
theorem exists_nonstandard_model : ∃ (M : Type) (_ : lang.Structure M),
    Nonempty (M ≃ ℕ) ∧ M ⊨ Question.trueForallE₁ ∧ IsEmpty (ℕ ≃[lang] M) := by
  have hL : lang.card ≤ ℵ₀ := @mk_le_aleph0 _ countable_symbols
  -- an uncountable model, and an element that is not a standard number
  obtain ⟨N, hN, hNcard⟩ := exists_elementarilyEquivalent_card_eq lang ℕ (aleph.{0} 1)
    (aleph0_le_aleph 1) (by simpa using hL.trans (aleph0_le_aleph 1))
  let num : ℕ → N := fun n => n.rec (funMap zeroSymb ![]) fun _ y => funMap succSymb ![y]
  obtain ⟨x, hx⟩ : ∃ x : N, x ∉ Set.range num := by
    by_contra! h
    have : Countable N := Set.countable_univ_iff.1
      ((Set.countable_range num).mono fun x _ => h x)
    exact absurd (hNcard ▸ mk_le_aleph0 (α := N)) (not_le.2 aleph0_lt_aleph_one)
  -- a countable elementary substructure that contains this element
  obtain ⟨S, hxS, hS⟩ := exists_elementarySubstructure_card_eq lang ({x} : Set N)
    aleph0.{0} le_rfl (by simp) (by simpa using hL) (by simp [hNcard])
  have hNmodel : N ⊨ Question.trueForallE₁ := (Theory.model_iff _).2 fun σ hσ =>
    (elementarilyEquivalent_iff.1 hN σ).1 hσ.1
  refine ⟨S, inferInstance, ?_, inferInstance, ⟨fun e => hx ?_⟩⟩
  · exact Cardinal.eq.1 (by simpa using hS)
  · -- an isomorphism maps the number `n` to the value of the term `S(…S(0)…)`
    have he : ∀ n, ((e n : S) : N) = num n := fun n => by
      induction n with
      | zero =>
        have h := congrArg (Subtype.val : S → N) (e.map_fun zeroSymb ![])
        exact h.trans (congrArg (funMap zeroSymb) (Subsingleton.elim _ _))
      | succ n ih =>
        have h := congrArg (Subtype.val : S → N) (e.map_fun succSymb ![n])
        refine h.trans (congrArg (funMap succSymb) (funext fun i => ?_))
        fin_cases i
        exact ih
    exact ⟨e.symm ⟨x, hxS rfl⟩, by rw [← he, Language.Equiv.apply_symm_apply]⟩

end P0025
