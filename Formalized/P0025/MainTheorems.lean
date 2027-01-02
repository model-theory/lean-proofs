module

public import Formalized.P0025.Addition.Main
public import Formalized.P0025.Degrees.Forward
public import Formalized.P0025.Degrees.PAModel
public import Formalized.P0025.Degrees.TrueModel
public import Formalized.P0025.Dichotomy.Main
public import Formalized.P0025.ParameterFree.Main
public import Formalized.P0025.Sentences.Axioms
public import Formalized.P0025.Sentences.Main
public import Formalized.P0025.SlowFunction.Main
public import Formalized.P0025.Tennenbaum.Main
public import Formalized.P0025
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Computability.RecursiveIn

/-!
# P0025: the main theorems of the paper

Kaye asked whether the theory `∀E₁(ℕ)` has a nonstandard computable model. Here `∀E₁(ℕ)` is the set
of all true sentences of the language `{0, S, +, ·, <}` that consist of universal quantifiers
followed by a bounded existential formula. By `P0025.main` it has none. This file contains the other
main theorems of the paper. The definitions are in `Formalized.P0025.Dichotomy.Defs`.

* `P0025.dichotomy` (Theorem 1.2): every nonstandard model of `PA⁻` either has a nonstandard initial
  segment that satisfies Peano arithmetic, or it defines its standard part by the fixed `Δ₀` formula
  `P0025.phi`, and these two cases exclude each other.
* `P0025.hasPASegment_of_models_tau`, `P0025.hasPASegment_of_trueForallE₁` (Theorem 1.3): the first
  case holds in all nonstandard models of `PA⁻` in which the fixed true `∀E₁` sentence `P0025.tau`
  is true, and in particular in all nonstandard models of `∀E₁(ℕ)`.
* `P0025.not_computable_of_hasPASegment` (Proposition 2.3): in the first case neither the addition
  nor the multiplication of the model is computable.
* `P0025.hasPASegment_of_isModelIE₁Minus`, `P0025.not_exists_computable_model_IE₁Minus`
  (Corollary 1.4): the same is true for parameter-free bounded existential induction.
* `P0025.tfae_isPADegreeOver`, `P0025.tfae_isPADegree` (Corollary 1.5): the oracles from which a
  nonstandard model of one of the two theories can be computed.
* `P0025.isRecursivelySaturated_of_trueForallE₁`, `P0025.isRecursivelySaturated_of_isModelIE₁Minus`
  (Corollary 1.6): the addition of a nonstandard model of one of the two theories is recursively
  saturated.
* `P0025.exists_slow_function` (Theorem 1.7): a slowly growing function with a bounded existential
  definition.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u

namespace P0025

open Question

/-- **Theorem 1.2, the dichotomy.** For every nonstandard model `M` of `PA⁻` exactly one of the
following statements is true: `M` has a nonstandard initial segment that satisfies Peano arithmetic;
the formula `Φ` defines `ℕ` in `M`.

Here `Φ` is the formula `P0025.phi`. It is one fixed formula with a single free variable, which does
not depend on `M` (and not on the universe `u` either), and it is a `Δ₀` formula
(`P0025.isDelta0_phi`). -/
theorem dichotomy (M : Type u) [lang.Structure M] (hM : IsModelPAMinus M) (h : IsNonstandard M) :
    Xor (HasPASegment M) (DefinesStandard phi M) :=
  dichotomy_phi M hM h

/-- **Theorem 1.3.** Every nonstandard model of `PA⁻` in which the sentence `τ` is true has a
nonstandard initial segment that satisfies Peano arithmetic.

Here `τ` is the sentence `P0025.tau`. It is one fixed sentence, which does not depend on `M` (and
not on the universe `u` either), and it is a true `∀E₁` sentence (`P0025.tau_mem`). -/
theorem hasPASegment_of_models_tau (M : Type u) [lang.Structure M] (hM : IsModelPAMinus M)
    (hτ : M ⊨ tau) (h : IsNonstandard M) : HasPASegment M :=
  hasPASegment_of_tau M hM hτ h

/-- **Theorem 1.3, for the theory `∀E₁(ℕ)`.** Every nonstandard model of `∀E₁(ℕ)` has a nonstandard
initial segment that satisfies Peano arithmetic. (By `P0025.main`, the theory has no nonstandard
computable model.) -/
theorem hasPASegment_of_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) : HasPASegment M :=
  hasPASegment_of_tau M (isModelPAMinus_of_trueForallE₁ hM) (hM.realize_of_mem _ tau_mem) h

/-- **Proposition 2.3** (Tennenbaum's argument). Let `M` be a model of `PA⁻` with the universe `ℕ`
that has a nonstandard initial segment that satisfies Peano arithmetic. Then neither the addition
nor the multiplication of `M` is computable. -/
theorem not_computable_of_hasPASegment {M : Type} [lang.Structure M] (hM : IsModelPAMinus M)
    (h : HasPASegment M) (e : M ≃ ℕ) :
    ¬ (Computable₂ fun m n : ℕ => e (e.symm m +ₘ e.symm n)) ∧
      ¬ (Computable₂ fun m n : ℕ => e (e.symm m ·ₘ e.symm n)) := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM
  let _ := Primcodable.ofEquiv ℕ e
  have key {f : M → M → M} (hf : Computable₂ fun m n : ℕ => e (f (e.symm m) (e.symm n))) :
      Computable₂ f :=
    TauCeti.computableIn_empty_iff.1 (computableIn₂_of_equiv e
      (TauCeti.computableIn_empty_iff.2 hf))
  exact ⟨fun h' => (not_computable_of_segment h).1 (key h'),
    fun h' => (not_computable_of_segment h).2 (key h')⟩

/-- **Corollary 1.4.** Every nonstandard model of `IE₁⁻` has a nonstandard initial segment that
satisfies Peano arithmetic. -/
theorem hasPASegment_of_isModelIE₁Minus (M : Type u) [lang.Structure M]
    (hM : IsModelIE₁Minus M) (h : IsNonstandard M) : HasPASegment M := by
  obtain ⟨i, rfl⟩ := exists_paMinus hM.paMinus
  obtain ⟨y, hy⟩ := (isNonstandard_iff M).1 h
  exact hasPASegment_of_freeInduction (freeInduction_of_isModelIE₁Minus hM) hy

/-- **Corollary 1.4.** The theory `IE₁⁻` has no nonstandard computable model. -/
theorem not_exists_computable_model_IE₁Minus :
    ¬ ∃ (M : Type) (_ : Primcodable M) (_ : lang.Structure M),
      IsModelIE₁Minus M ∧ Question.IsComputableModel M ∧ IsEmpty (ℕ ≃[lang] M) := by
  rintro ⟨M, _, _, hM, hcomp, hns⟩
  obtain ⟨i, rfl⟩ := exists_paMinus hM.paMinus
  obtain ⟨y, hy⟩ := exists_nonstandard_of_isEmpty_equiv hns
  have h := hasPASegment_of_freeInduction (freeInduction_of_isModelIE₁Minus hM) hy
  exact (not_computable_of_segment h).1 (@IsComputableModel.add M _ (lstr M) hcomp)

/-- **Corollary 1.5, for `∀E₁(ℕ)`.** Let `K` be the halting problem and `B` a set of natural
numbers. The following are equivalent: `B` is of PA degree over `K`; there is a nonstandard model of
`∀E₁(ℕ)` with the universe `ℕ` whose addition is computable from `B`; the same for the
multiplication; the same for all operations and the order together. -/
theorem tfae_isPADegreeOver (B : Set ℕ) : List.TFAE [
    IsPADegreeOver B haltingSet,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      M ⊨ Question.trueForallE₁ ∧ IsNonstandard M ∧ ComputableFrom e B] := by
  tfae_have 1 → 4 := exists_model_of_isPADegreeOver
  tfae_have 4 → 2 := fun ⟨M, s, e, hM, hns, h⟩ => ⟨M, s, e, hM, hns, h.add⟩
  tfae_have 4 → 3 := fun ⟨M, s, e, hM, hns, h⟩ => ⟨M, s, e, hM, hns, h.mul⟩
  tfae_have 2 → 1 := fun ⟨_, _, e, hM, hns, h⟩ => isPADegreeOver_of_model hM hns e (.inl h)
  tfae_have 3 → 1 := fun ⟨_, _, e, hM, hns, h⟩ => isPADegreeOver_of_model hM hns e (.inr h)
  tfae_finish

/-- **Corollary 1.5, for `IE₁⁻`.** Let `B` be a set of natural numbers. The following are
equivalent: `B` is of PA degree; there is a nonstandard model of `IE₁⁻` with the universe `ℕ` whose
addition is computable from `B`; the same for the multiplication; the same for all operations and
the order together. -/
theorem tfae_isPADegree (B : Set ℕ) : List.TFAE [
    IsPADegree B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ AddComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ MulComputableFrom e B,
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ ComputableFrom e B] := by
  tfae_have 1 → 4 := exists_model_of_isPADegree
  tfae_have 4 → 2 := fun ⟨M, s, e, hM, hns, h⟩ => ⟨M, s, e, hM, hns, h.add⟩
  tfae_have 4 → 3 := fun ⟨M, s, e, hM, hns, h⟩ => ⟨M, s, e, hM, hns, h.mul⟩
  tfae_have 2 → 1 := fun ⟨_, _, e, hM, hns, h⟩ => isPADegree_of_model hM hns e (.inl h)
  tfae_have 3 → 1 := fun ⟨_, _, e, hM, hns, h⟩ => isPADegree_of_model hM hns e (.inr h)
  tfae_finish

/-- **Corollary 1.6, for `∀E₁(ℕ)`.** If `M` is a nonstandard model of `∀E₁(ℕ)`, then the structure
`(M, +)` is recursively saturated. -/
theorem isRecursivelySaturated_of_trueForallE₁ (M : Type u) [lang.Structure M]
    (hM : M ⊨ Question.trueForallE₁) (h : IsNonstandard M) :
    @IsRecursivelySaturated M (addStructure M) := by
  have hJ := hasPASegment_of_trueForallE₁ M hM h
  obtain ⟨i, rfl⟩ := exists_paMinus (isModelPAMinus_of_trueForallE₁ hM)
  exact isRecursivelySaturated_of_hasPASegment hJ
    (Fact.models_sentence.1 (hM.realize_of_mem _ factRem.sentence_mem))

/-- **Corollary 1.6, for `IE₁⁻`.** If `M` is a nonstandard model of `IE₁⁻`, then the structure
`(M, +)` is recursively saturated. -/
theorem isRecursivelySaturated_of_isModelIE₁Minus (M : Type u) [lang.Structure M]
    (hM : IsModelIE₁Minus M) (h : IsNonstandard M) :
    @IsRecursivelySaturated M (addStructure M) := by
  have hJ := hasPASegment_of_isModelIE₁Minus M hM h
  obtain ⟨i, rfl⟩ := exists_paMinus hM.paMinus
  exact isRecursivelySaturated_of_hasPASegment hJ
    (factRem_of_freeInduction (freeInduction_of_isModelIE₁Minus hM))

/-- **Theorem 1.7.** There are a real number `γ > 0` and a function `g` on `ℕ` such that the
relation `u = g(x)` is defined in `ℕ` by an `E₁` formula, and `g(x)` differs from `γ √(log x)` by a
bounded amount. -/
theorem exists_slow_function : ∃ (γ : ℝ) (g : ℕ → ℕ) (C : ℝ), 0 < γ ∧
    (∃ φ : lang.BoundedFormula Empty 2, Question.IsE₁ φ ∧
      ∀ x u : ℕ, φ.Realize default ![x, u] ↔ u = g x) ∧
    ∀ x : ℕ, 1 ≤ x → |(g x : ℝ) - γ * √(Real.log x)| ≤ C := by
  obtain ⟨γ, g, C, hγ, hg, hC⟩ := exists_slow_function_bdioph
  obtain ⟨φ, hφ, hφ'⟩ := exists_fml_of_bdioph hg
  refine ⟨γ, g, C, hγ, ⟨φ.toE₁, Fml.isE₁_toE₁ hφ, fun x u => ?_⟩, hC⟩
  rw [← lstr_nat]
  exact (Fml.realize_toE₁ hφ _ _).trans (hφ' _)

end P0025
