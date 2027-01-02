module

public import Formalized.P0026.Defs

/-!
# P0026: substitution of numerals

Let `p` be a formula of `M` in the variables `#0, …, #(k - 1)`, where `k` is a usual natural number,
and let `a` be a tuple of `k` elements of `M`. The sentence `substNumerals p a` arises from `p` if
the numerals of the elements `a i` are substituted for the variables. This file contains the simple
facts about these sentences that are needed to compare a truth predicate with the satisfaction
relation of `M`, for the usual formulas `p` of arithmetic.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : ℕ} (a : Fin k → M)

/-- The numerals of `a 0, …, a (k - 1)` are a vector of closed terms. -/
lemma isSemitermVec_numerals :
    IsSemitermVec ℒₒᵣ (k : M) 0 (matrixToVec fun i ↦ numeral (a i)) := by
  refine IsSemitermVec.iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  simp

/-- There are no free variables in this vector. -/
lemma termShiftVec_numerals :
    termShiftVec ℒₒᵣ (k : M) (matrixToVec fun i ↦ numeral (a i)) =
      matrixToVec fun i ↦ numeral (a i) := by
  have h := (isSemitermVec_numerals a).isUTerm
  apply nth_ext' (k : M) (len_termShiftVec h) (by simp)
  intro i hi
  obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
  rw [nth_termShiftVec h hi]
  simp

/-- If numerals are substituted for all variables of a formula, then the result is a sentence. -/
lemma isSentence_substNumerals {p : M} (hp : (ℒₒᵣ).IsSemisentence (k : M) p) :
    (ℒₒᵣ).IsSentence (substNumerals p a) :=
  hp.subst (isSemitermVec_numerals a) (termShiftVec_numerals a)

/-- The substitution of one numeral. -/
lemma substNumerals_one (p x : M) : substNumerals p ![x] = substs1 ℒₒᵣ (numeral x) p := by
  simp [substNumerals, substs1]

/-- The substitution of two numerals. -/
lemma substNumerals_two (p x y : M) :
    substNumerals p ![x, y] = subst ℒₒᵣ ?[numeral x, numeral y] p := by
  simp [substNumerals, Matrix.vecHead, Matrix.vecTail]

/-- The substitution of three numerals. -/
lemma substNumerals_three (p x y z : M) :
    substNumerals p ![x, y, z] = subst ℒₒᵣ ?[numeral x, numeral y, numeral z] p := by
  simp [substNumerals, Matrix.vecHead, Matrix.vecTail]

/-- Standard terms without free variables do not change if the free variables are shifted. -/
private lemma termShift_quote (t : ClosedSemiterm ℒₒᵣ k) :
    termShift ℒₒᵣ (⌜t⌝ : M) = ⌜t⌝ := by
  have h := Semisentence.shift_quote (V := M) (.rel Language.Eq.eq ![t, t])
  simpa [Arithmetic.qqEQ] using h

/-- A standard term becomes a closed term if numerals are substituted for its variables. -/
lemma isClosedTerm_termSubst (t : ClosedSemiterm ℒₒᵣ k) :
    (ℒₒᵣ).IsClosedTerm (termSubst ℒₒᵣ (matrixToVec fun i ↦ numeral (a i)) (⌜t⌝ : M)) := by
  have ht : IsSemiterm ℒₒᵣ (k : M) ⌜t⌝ := by simp [Semiterm.empty_quote_eq]
  have hw := isSemitermVec_numerals a
  refine .of_termShift_eq (hw.termSubst ht) ?_
  rw [termShift_termSubsts ht hw, termShiftVec_numerals, termShift_quote]

/-- The value of this closed term is the value of the term in the model. -/
lemma termVal_termSubst_quote (t : ClosedSemiterm ℒₒᵣ k) :
    termVal 0 (termSubst ℒₒᵣ (matrixToVec fun i ↦ numeral (a i)) (⌜t⌝ : M)) = t.valb a := by
  have ht : IsSemiterm ℒₒᵣ (k : M) ⌜t⌝ := by simp [Semiterm.empty_quote_eq]
  have hw := isSemitermVec_numerals a
  rw [termVal_termSubst hw ht, termValVec_eq_matrixToVec hw]
  simp [termVal_quote]

/-- Under a quantifier, a numeral can be substituted for the bound variable after the other
numerals or together with them. -/
lemma substs1_numeral_subst_qVec (φ : ArithmeticSemisentence (k + 1)) (x : M) :
    substs1 ℒₒᵣ (numeral x) (subst ℒₒᵣ (qVec ℒₒᵣ (matrixToVec fun i ↦ numeral (a i))) ⌜φ⌝) =
      substNumerals ⌜φ⌝ (x :> a) := by
  rw [substs1_subst_qVec (isSemitermVec_numerals a) (by simpa using Sentence.quote_isSemiformula φ)
    (by simp), substNumerals]
  simp [Matrix.vecHead, Matrix.vecTail, Function.comp_def]

end P0026
