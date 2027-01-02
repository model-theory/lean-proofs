module

public import Formalized.P0026.Levels
public import Formalized.P0026.Sound
public import Formalized.P0026.Iso
public import Formalized.P0026.Relational
public import Formalized.P0026.Sanity

/-!
# P0026: truth classes that are correct for disjunctions of nonstandard length

Let `M` be a model of Peano arithmetic. The elements of `M` that `M` takes for the codes of
sentences are called the *sentences of `M`*. If `M` is nonstandard, then some of them have
nonstandard length. A *full truth class* on `M` is a set `T` of sentences of `M` that satisfies
Tarski's inductive clauses for truth for all sentences of `M`. It is *disjunctively correct* for a
set `Δ` of sentences of `M` if the following holds for every disjunction in `Δ`, also if the number
of its disjuncts is nonstandard: the disjunction belongs to `T` if and only if one of its disjuncts
does.

A. Enayat asks two questions in *Satisfaction classes with approximate disjunctive correctness*,
Rev. Symb. Log. 18 (2025), 545–562 (Question 3.7 in the version arXiv:2308.07463v3).

1. Does every countable recursively saturated model `M` of Peano arithmetic have a full truth class
   that is disjunctively correct for the set of all formulas of `M` with finitely many free
   variables? Here "finitely many" is meant from outside of `M`, and correctness for a set of
   formulas means correctness for all sentences that arise from these formulas if closed terms are
   substituted for the free variables.
2. More specifically, can the partial truth classes that are constructed in Theorems 3.3 and 3.4 of
   that paper be extended to full truth classes?

The answer depends on the language. The theorem `P0026.question_3_7` contains the answers to all
parts.

* **Function symbols.** Both answers are negative for the language with the symbols `0`, `1`, `+`
  and `·`. If `M` has a full truth class that is disjunctively correct for the sentences in which no
  closed term occurs, then `M` satisfies `Con(PA)`, the consistency of Peano arithmetic
  (`P0026.consistent_of_isFullTruthClass`). So every countable recursively saturated model of
  `PA + ¬Con(PA)` is a counterexample to 1, and there is such a model
  (`P0026.exists_model_without_truthClass`). It does not matter here whether one takes all formulas
  with finitely many free variables, or only those without closed terms, or the sentences with
  finitely many different closed terms (`P0026.not_exists_isFullTruthClass`). The partial truth
  classes in 2 do not extend to full ones, for any `M` (`P0026.not_exists_extension`). If `M` does
  not satisfy `Con(PA)`, then another construction does not help: no partial truth class with the
  properties that are stated in Theorems 3.3 and 3.4 extends to a full one
  (`P0026.not_exists_extension_of_not_consistent`).
* **Relational language.** In the first version of Enayat's paper (arXiv:2308.07463v1, Question 4.5)
  addition and multiplication are given by ternary relations, and the question is about sets of
  pairs that consist of a formula of `M` and an assignment of elements of `M` to its free variables.
  Here such a pair is written as a sentence with constants for elements of `M`. Then the first
  question is about the sentences in which only finitely many different constants occur, and the
  answer is positive (`P0026.exists_truthClass_relational`).

## The notions in Lean

Models of arithmetic, and the syntax inside of such a model, are taken from the libraries Foundation
and AlphaCentauri of the project Formalized Formal Logic.

* `ℒₒᵣ` is the language with the symbols `0`, `1`, `+`, `·`, `=` and `<`. A type `M` with these
  operations (`ORingStructure M`) is a structure for this language, and `M↓[ℒₒᵣ] ⊧* 𝗣𝗔` says that it
  is a model of Peano arithmetic. This means that `M` satisfies the axioms `𝗣𝗔⁻` of a discretely
  ordered semiring, and induction for all predicates that are definable with parameters
  (`P0026.models_peano_iff`).
* The formulas of `M` are elements of `M`. For example, `(ℒₒᵣ).IsSentence σ` says that `σ` is a
  sentence of `M`, and `(ℒₒᵣ).IsClosedTerm t` that `t` is a closed term of `M`. For `M = ℕ` these
  are the codes of the usual sentences and closed terms (`P0026.isSentence_nat_iff`,
  `P0026.isClosedTerm_nat_iff`). Formulas are built from atomic formulas, negated atomic formulas,
  `⊤` and `⊥` by `∧`, `∨`, `∀` and `∃`. The negation of a formula `φ` is the dual formula, written
  `neg ℒₒᵣ φ`.
* `P0026.IsFullTruthClass T`: the set `T` is a full truth class on `M`. In the clauses for the
  quantifiers, the numerals of the elements of `M` are substituted for the variable. This is the
  definition in Enayat's paper. On `ℕ` there is exactly one full truth class, the set of the codes
  of all true sentences (`P0026.isFullTruthClass_nat_iff`).
* `P0026.IsDisjunctionOf S δ`: the formula `δ` is a disjunction of the formulas in the set `S`,
  which is coded by an element of `M`. The order and the brackets are arbitrary, and a formula can
  occur more than once. `P0026.DisjunctivelyCorrect T Δ`: the set `T` is disjunctively correct for
  `Δ`.
* A formula is *frugal* if no closed term occurs in it. Every closed term contains `0` or `1`. So
  the frugal formulas are the formulas of the language `P0026.Lf` with the symbols `+`, `·`, `=`,
  `<`.
* `P0026.FormOmega M` is the set of the formulas of `M` with finitely many free variables, and
  `P0026.FrugOmega M` is the set of the frugal formulas among them. `P0026.Sent F` is the set of the
  sentences that arise from the formulas in `F` if closed terms are substituted for the free
  variables.
* `RecursivelySaturated ℒₒᵣ M`: the model `M` realizes every recursive type over finitely many of
  its elements that is finitely satisfied in `M`.
* `(𝗣𝗔 : ArithmeticTheory).Consistent M`: the model `M` satisfies `Con(PA)`, that is, no element of
  `M` is a proof of a contradiction from Peano arithmetic in the sense of `M`.
* `Completion T₀ M`: the complete theories with Henkin witnesses that contain `T₀` in the sense of
  `M` and are definable in `M`, by a `Σ₂`-formula with parameters. The arithmetized completeness
  theorem gives theories of this kind. Such a theory `C` has a model `C.Model`, whose elements are
  named by constants, and `C` is the set of the sentences with constants that are true in it.
  Enayat's construction begins with an isomorphism `f` from `M` onto such a model. It exists for
  every countable recursively saturated model `M` (`P0026.exists_completion_equiv`). The set
  `P0026.enayatClass C f F` is the partial truth class that Enayat defines from `C` and `f` for a
  set `F` of formulas. A sentence belongs to it if it arises from a formula in `F` by the
  substitution of closed terms, and if this formula is true, in the sense of `C`, at the images
  under `f` of the values of these terms. In Theorem 3.3 the set `F` is `P0026.FrugOmega M`, and in
  Theorem 3.4 it is larger.
* `P0026.Lr` is the relational language of arithmetic. `P0026.IsFullTruthClassWithConstants T`: the
  set `T` is a full truth class for the sentences of `M` in this language with constants for the
  elements of `M`. `P0026.FewConstants M` is the set of those sentences in which only finitely many
  different constants occur. The model `M` itself is still a structure for `ℒₒᵣ`. This makes no
  difference for the notions "model of Peano arithmetic" and "recursively saturated", because the
  symbols of each of the two languages can be defined in the other one.

## The proof for the language with function symbols

The main point is that sentences without closed terms can still speak about all elements of `M`. For
an arbitrary sentence `σ` of `M`, replace `0` and `1` by variables `x` and `y`. If `φ(x, y)` is the
result, then the sentence `∃ x y, (x + x = x ∧ y · y = y ∧ x ≠ y) ∧ φ(x, y)` is frugal, and it
belongs to a full truth class if and only if `σ` does (`P0026.Sharp`, `P0026.Sharp.mem_iff`).

* *Undefinability.* The frugal sentences in a full truth class are not a definable set
  (`P0026.not_definable_frugal`). Otherwise the whole class would be definable, against Tarski's
  theorem. The partial truth classes in 2 contain, for every frugal sentence `σ`, either `σ` or its
  negation, and the set of the frugal sentences in them is definable. So they do not extend
  (`P0026.not_exists_extension_of_definable`). It does not matter here by which formula this set is
  defined, or from which definable model the partial truth class comes.
* *Consistency.* Let `T` be a full truth class that is disjunctively correct for the frugal
  sentences. The proof follows two papers: C. Cieśliński, M. Łełyk and B. Wcisło, *The two halves of
  disjunctive correctness*, J. Math. Log. 23 (2023), 2250026, and B. Wcisło and M. Łełyk, *Notes on
  bounded induction for the compositional truth predicate*, Rev. Symb. Log. 10 (2017), 455–480.
  1. Let `σ_0, σ_1, …` be sentences of `M` that are given by a `Σ₁`-definable function on `M`. If
     `σ_0` belongs to `T`, and if `σ_(i + 1)` belongs to `T` whenever `σ_i` does, then all `σ_i`
     belong to `T` (`P0026.IsFullTruthClass.induction`). Theorem 8 of the first paper derives this
     from one half of disjunctive correctness for all sentences. Here only the disjunctions of
     frugal sentences are used.
  2. Consider the predicates `P` on `M` for which there is a formula `ψ` of `M` such that `P(a)`
     holds if and only if `ψ(a)` belongs to `T`. All of them satisfy induction
     (`P0026.isInductiveFamily_evaluated`).
  3. For every `c` in `M`, also for nonstandard `c`, one of these predicates satisfies Tarski's
     clauses for all sentences of complexity at most `c` (`P0026.exists_isTruthUpTo`).
  4. If `M` had a proof of a contradiction from Peano arithmetic, then the predicate for a large `c`
     would show, by induction along the proof, that the contradiction is true
     (`P0026.consistent_of_isTruthUpTo`).
* *The model.* A countable recursively saturated model of `PA + ¬Con(PA)` is obtained from the
  arithmetized completeness theorem, applied in a countable nonstandard model of true arithmetic
  (`P0026.exists_saturated_model_not_consistent`).

## The proof for the relational language

Let `M` be a countable recursively saturated model, and let `f` be an isomorphism from `M` onto the
model of a completion `C` that is definable in `M`.

1. Let `x` be a sentence with constants for which `M` contains a finite sequence, in the sense of
   `M`, that lists the values of `f` at the constants of `x`. Call `x` true if the sentence that
   arises from `x` by the replacement of the constants belongs to `C`. This gives a partial truth
   class. Its domain contains all sentences with finitely many different constants. It is correct
   for all disjunctions in its domain, because `C` is definable and `M` satisfies induction
   (`P0026.exists_markAxioms`).
2. The partial truth class extends to a full one in some structure that is elementarily equivalent
   to `M` together with this class (`P0026.exists_isFullTruth`). This is the method of A. Enayat and
   A. Visser, *New constructions of satisfaction classes*, in: Unifying the Philosophy of Truth,
   Springer, 2015, 321–335.
3. Countable recursively saturated structures are resplendent
   (`P0026.exists_marks_of_recursivelySaturated`). This is a theorem of J. Barwise and J. Schlipf,
   *An introduction to recursively saturated and resplendent models*, J. Symb. Log. 41 (1976),
   531–536. So `M` itself has such a full truth class.

## Differences from the paper

The proof follows the paper *Disjunctive correctness for sentences without closed terms implies the
consistency of Peano arithmetic*, with these differences.

* The language has the constant `1` and the relation `<` instead of the successor function.
* Formulas are in negation normal form, and `∧` and `∀` are not abbreviations. So there are clauses
  for all connectives and for both quantifiers.
* The paper also treats truth classes with another clause for the quantifiers, in which all closed
  terms take the place of the numerals. This variant is not formalized.
* The paper proves the undefinability and the consistency also for truth classes that are not full,
  if their domain contains all frugal sentences. Here the truth classes are full.
* `P0026.consistent_of_isFullTruthClass` assumes disjunctive correctness for the frugal sentences.
  The paper only assumes one half of it, for the disjunctions in which the brackets are grouped to
  the left: if such a disjunction belongs to `T`, then one of its disjuncts does.
* In the paper the elements of `M` are named in frugal sentences by the terms `S^a(z)`, where `z`
  has the value `0`, and the formulas for step 3 of the proof of consistency are frugal. Here these
  formulas may contain closed terms. The frugal companions of the sentences take the place of the
  terms `S^a(z)`. They are used in the proofs of step 1 and of the undefinability.
* Step 4 is about the sequent calculus of the library Foundation, by which `Con(PA)` is defined
  there. The paper uses a Hilbert calculus.
* In the paper the elements of the model `N` in Enayat's construction are named by numerals of `N`.
  Here `N` is `C.Model`, and its elements are named by the constants of `C`.
* If there are function symbols, then a sentence can arise from several formulas in `F`, and its
  truth value in Enayat's construction can depend on the choice of the formula (Remark 5.7 of the
  paper). The set `P0026.enayatClass C f F` contains a sentence if one of the choices makes it true,
  and so it can contain a sentence together with its negation. The proof does not use this. It only
  uses the frugal sentences, for which there is no choice. Therefore the answer is the same if one
  formula is fixed for every sentence (`P0026.not_exists_extension_of_definable`).
* The negative answer to 1 only uses that all frugal sentences are among the sentences in question
  (`P0026.mem_sent_formOmega`). The paper also shows that the sentences in question are all
  sentences of `M` (Lemma 5.1).
* The paper quotes the theorem that every countable recursively saturated model of `PA` has a full
  truth class for the language with function symbols. It also describes, by a theorem of
  C. Cieśliński, for which of these models the answer to 1 is positive. This is not formalized.
* The paper takes the following facts from the literature: the existence of `C` and `f`, the
  existence of countable recursively saturated models of `PA + ¬Con(PA)`, and the resplendence of
  countable recursively saturated models. They are proved here.
* The paper proves in the relational case that the full truth class can be chosen such that it
  extends one of the partial truth classes of the first version of Enayat's paper. This is not
  stated here.
* The results of the paper about induction for bounded formulas are not formalized.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {T Δ : Set M}

/-- A model with a full truth class that is disjunctively correct for the frugal sentences satisfies
`Con(𝗣𝗔)`. -/
theorem consistent_of_isFullTruthClass (hT : IsFullTruthClass T) (hD : DisjunctivelyCorrect T Δ)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) : (𝗣𝗔 : ArithmeticTheory).Consistent M :=
  consistent_of_isTruthUpTo (isInductiveFamily_evaluated hT hD hΔ) (exists_isTruthUpTo hT hD hΔ)

/-- Every model of `𝗣𝗔 + ¬Con(𝗣𝗔)` is a counterexample, for every set `Δ` that contains all frugal
sentences. For example, `Δ` can be the set of the sentences of `M` in which only finitely many
different closed terms occur. -/
theorem not_exists_isFullTruthClass (hM : ¬ (𝗣𝗔 : ArithmeticTheory).Consistent M)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) :
    ¬ ∃ T : Set M, IsFullTruthClass T ∧ DisjunctivelyCorrect T Δ :=
  fun ⟨_, hT, hD⟩ ↦ hM (consistent_of_isFullTruthClass hT hD hΔ)

/-- The disjuncts of a frugal sentence are frugal sentences. -/
theorem IsDisjunctionOf.isSentence_frugal {S δ : M} (h : IsDisjunctionOf S δ)
    (hδ : Lf.IsSentence δ) : ∀ σ ∈ S, Lf.IsSentence σ := by
  obtain ⟨d, hd, h⟩ := h
  have hle {S' ε : M} (h : ⟪S', ε⟫ ∈ d) : S' ≤ d :=
    (le_pair_left S' ε).trans (le_of_lt (lt_of_mem h))
  suffices H : ∀ ε, ∀ S' ≤ d, ⟪S', ε⟫ ∈ d → Lf.IsSentence ε → ∀ σ ∈ S', Lf.IsSentence σ from
    H δ S (hle hd) hd hδ
  intro ε
  induction ε using ISigma1.pi1_order_induction
  · definability
  case ind ε ih =>
    intro S' _ hS' hε
    rcases h S' ε hS' with rfl | ⟨S₁, ε₁, S₂, ε₂, h₁, h₂, rfl, rfl⟩
    · simp [hε]
    · have hε' : Lf.IsSentence ε₁ ∧ Lf.IsSentence ε₂ := by simpa using hε
      intro σ hσ
      rcases mem_cup_iff.mp hσ with hσ | hσ
      · exact ih ε₁ (by simp) S₁ (hle h₁) h₁ hε'.1 σ hσ
      · exact ih ε₂ (by simp) S₂ (hle h₂) h₂ hε'.2 σ hσ

/-- **Second part of the question, models of `𝗣𝗔 + ¬Con(𝗣𝗔)`.** Let `T₀` be any set that contains,
for every frugal sentence `σ`, exactly one of `σ` and its negation, and that is disjunctively
correct for a set `Δ` which contains all frugal sentences. These properties are among those that are
stated in Theorems 3.3 and 3.4 of Enayat's paper. If `Con(𝗣𝗔)` fails in `M`, then no full truth
class contains `T₀`. -/
theorem not_exists_extension_of_not_consistent (hM : ¬ (𝗣𝗔 : ArithmeticTheory).Consistent M)
    (hΔ : ∀ σ : M, Lf.IsSentence σ → σ ∈ Δ) {T₀ : Set M} (hD : DisjunctivelyCorrect T₀ Δ)
    (hneg : ∀ σ : M, Lf.IsSentence σ → (neg ℒₒᵣ σ ∈ T₀ ↔ σ ∉ T₀)) :
    ¬ ∃ T : Set M, IsFullTruthClass T ∧ T₀ ⊆ T := by
  rintro ⟨T, hT, hsub⟩
  have h₁ {σ : M} (hσ : Lf.IsSentence σ) : σ ∈ T ↔ σ ∈ T₀ := by
    refine ⟨fun h' ↦ by_contra fun h'' ↦ ?_, @hsub σ⟩
    exact (hT.neg_iff σ (isSentence_of_frugal hσ)).mp (hsub ((hneg σ hσ).mpr h'')) h'
  have h₂ : DisjunctivelyCorrect T {σ | Lf.IsSentence σ} := by
    intro δ hδ S hS
    rw [h₁ hδ, hD δ (hΔ δ hδ) S hS]
    exact exists_congr fun σ ↦ and_congr_right fun hσ ↦ (h₁ (hS.isSentence_frugal hδ σ hσ)).symm
  exact hM (consistent_of_isFullTruthClass hT h₂ fun _ ↦ id)

end

/-- **First part of the question, language with function symbols: no.** There is a countable
recursively saturated model `M` of `𝗣𝗔` such that no full truth class on `M` is disjunctively
correct for the formulas of `M` with finitely many free variables. The same holds for the frugal
formulas among them. -/
theorem exists_model_without_truthClass :
    ∃ (M : Type) (_ : ORingStructure M) (_ : M↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      Countable M ∧ RecursivelySaturated ℒₒᵣ M ∧
      (¬ ∃ T : Set M, IsFullTruthClass T ∧ DisjunctivelyCorrect T (Sent (FormOmega M))) ∧
      (¬ ∃ T : Set M, IsFullTruthClass T ∧ DisjunctivelyCorrect T (Sent (FrugOmega M))) := by
  obtain ⟨M, i, hPA, hc, hs, hM⟩ := exists_saturated_model_not_consistent
  exact ⟨M, i, hPA, hc, hs, not_exists_isFullTruthClass hM fun _ ↦ mem_sent_formOmega,
    not_exists_isFullTruthClass hM fun _ ↦ mem_sent_frugOmega⟩

/-- **The answer to Question 3.7 of Enayat's paper.** The variable `M` stands for the countable
recursively saturated models of Peano arithmetic.

1. Language with function symbols, first part: no. Not every `M` has a full truth class that is
   disjunctively correct for the formulas with finitely many free variables.
2. Language with function symbols, second part: no, for every `M`. Enayat's construction starts with
   a complete Henkin theory `C` that is definable in `M` and with an isomorphism `f` from `M` onto
   the model of `C`. Such `C` and `f` exist, and none of the partial truth classes that arise from
   them is contained in a full truth class. In Theorem 3.3 of the paper the set `F` is
   `FrugOmega M`, and in Theorem 3.4 it is larger.
3. Relational language with constants for the elements of `M`: yes. Every `M` has a full truth class
   that is disjunctively correct for the sentences with finitely many different constants. -/
theorem question_3_7 :
    (¬ ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M], RecursivelySaturated ℒₒᵣ M →
      ∃ T : Set M, IsFullTruthClass T ∧ DisjunctivelyCorrect T (Sent (FormOmega M))) ∧
    (∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M], RecursivelySaturated ℒₒᵣ M →
      (∃ C : Completion 𝗣𝗔⁻ M, Nonempty (M ≃ₛ[ℒₒᵣ] C.Model)) ∧
      ∀ (C : Completion 𝗣𝗔⁻ M) (f : M ≃ₛ[ℒₒᵣ] C.Model) (F : Set M), FrugOmega M ⊆ F →
        ¬ ∃ T : Set M, IsFullTruthClass T ∧ enayatClass C f F ⊆ T) ∧
    ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [Countable M], RecursivelySaturated ℒₒᵣ M →
      ∃ T : Set M, IsFullTruthClassWithConstants T ∧ DisjunctivelyCorrect T (FewConstants M) := by
  refine ⟨fun h ↦ ?_, fun M _ _ _ hM ↦ ⟨exists_completion_equiv hM, fun C f F hF ↦
    not_exists_extension C f hF⟩, fun M _ _ _ hM ↦ exists_truthClass_relational hM⟩
  obtain ⟨M, _, _, _, hM, hT, -⟩ := exists_model_without_truthClass
  exact hT (h M hM)

/-- Over `ℕ` there is exactly one full truth class, the set of the codes of the true sentences. -/
theorem isFullTruthClass_nat_iff {T : Set ℕ} :
    IsFullTruthClass T ↔ T = {n | ∃ σ : ArithmeticSentence, ⌜σ⌝ = n ∧ ℕ↓[ℒₒᵣ] ⊧ σ} := by
  constructor
  · intro hT
    ext n
    constructor
    · intro hn
      obtain ⟨σ, rfl⟩ := isSentence_nat_iff.mp (hT.isSentence n hn)
      exact ⟨σ, rfl, (hT.quote_mem_iff σ).mp hn⟩
    · rintro ⟨σ, rfl, hσ⟩
      exact (hT.quote_mem_iff σ).mpr hσ
  · rintro rfl
    exact isFullTruthClass_nat

end P0026
