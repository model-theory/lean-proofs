module

public import Formalized.P0028.SimpleTypes

/-!
# P0028: a recursive sequence of truth definitions

This file proves Lemma 9.3 of the paper. It defines formulas `P 0, P 1, …` in one variable, which
describe the truth of the formulas of arithmetic at arbitrary elements of a model of Peano
arithmetic (`P0028.Simple.truthFormula`). We write `⟪p, e⟫` for the pair of the Gödel number `p` of
a formula and of the code `e` of a finite sequence, whose entries are the values of the variables.

* The formula `P 0` is the truth definition for bounded formulas in the library Foundation. We need
  it only for atomic formulas and their negations.
* The formula `P (n + 1)` holds for `z` if and only if there is a step from `z` to an element `w`
  for which `P n` does not hold. There is a step from a disjunction to the negation of each of its
  two members, with the same values, and from `∃ q` with the values `e` to the negation of `q` with
  the values `x ∷ e`, for all elements `x`. From every other formula there is only the step to its
  negation, with the same values (`P0028.Simple.IsStep`).

If the formula `φ` has the complexity `c`, and if `2 * c + 1 ≤ n`, then `P n` holds for the pair of
the Gödel number of `φ` and of the code of the tuple `v` if and only if `φ` holds for `v`
(`P0028.Simple.eval_truthFormula_iff`). In this way we avoid prenex normal forms: in the notation of
the paper, `ν(σ)` can be any number that is large enough, and `μ(σ)` is the pair `⟪⌜σ⌝, 0⟫`.

The formula `P n` can be computed from `n` (`P0028.Simple.computable_truthFormula`). If an element
of the model codes the truth values of all formulas `P n` at all places below a nonstandard element,
then the model codes its theory (`P0028.Simple.codesTheory_of_table`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028.Simple

/-! ### The formulas -/

/-- There is a **step** from `z` to `w`. Here `z = ⟪p, e⟫` stands for the formula `p` at the values
`e`. From a disjunction there is a step to the negation of each of its two members, from `∃ q` to
the negation of `q` at the values `x ∷ e` for all `x`, and from every other formula to its negation.
So `z` is true if and only if there is a step from `z` to an element that is false. -/
def IsStep {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (z w : M) : Prop :=
  ∃ p e, z = ⟪p, e⟫ ∧ ((∃ q r, p = q ^⋎ r ∧ (w = ⟪neg ℒₒᵣ q, e⟫ ∨ w = ⟪neg ℒₒᵣ r, e⟫)) ∨
    (∃ q, p = ^∃ q ∧ ∃ x, w = ⟪neg ℒₒᵣ q, x ∷ e⟫) ∨
    ((¬∃ q r, p = q ^⋎ r) ∧ (¬∃ q, p = ^∃ q) ∧ w = ⟪neg ℒₒᵣ p, e⟫))

/-- The formula with the variables `z, w` that defines the relation `IsStep`. -/
noncomputable def stepFormula : ArithmeticSemisentence 2 :=
  “z w. ∃ p e, !pairDef z p e ∧
    ((∃ q r, !qqOrDef p q r ∧ ∃ q' r', !(negGraph ℒₒᵣ) q' q ∧ !(negGraph ℒₒᵣ) r' r ∧
        (!pairDef w q' e ∨ !pairDef w r' e)) ∨
      (∃ q, !qqExsDef p q ∧ ∃ q' x e', !(negGraph ℒₒᵣ) q' q ∧ !adjoinDef e' x e ∧
        !pairDef w q' e') ∨
      ((¬∃ q r, !qqOrDef p q r) ∧ (¬∃ q, !qqExsDef p q) ∧
        ∃ p', !(negGraph ℒₒᵣ) p' p ∧ !pairDef w p' e))”

/-- The formulas `P 0, P 1, …`. The formula `P 0` holds for `⟪p, e⟫` if and only if the bounded
formula `p` is true at the values `e`, and `P (n + 1)` holds for `z` if and only if there is a step
from `z` to an element `w` for which `P n` does not hold. -/
noncomputable def truthFormula : ℕ → ArithmeticSemisentence 1
  | 0 => “z. ∃ p e, !pairDef z p e ∧ !boundedSatisfied.val e p”
  | n + 1 => ∃¹ ((stepFormula ⇜ ![#1, #0]) ⋏ ∼(truthFormula n ⇜ ![#0]))

/-- A number of steps after which only atomic formulas and their negations are left, if we begin
with the formula `φ`. The first step from a conjunction or from a universal formula leads to its
negation. So these formulas need one more step than disjunctions and existential formulas. -/
def rank {k : ℕ} : ArithmeticSemisentence k → ℕ
  | .rel _ _ => 0
  | .nrel _ _ => 0
  | ⊤ => 0
  | ⊥ => 0
  | φ ⋏ ψ => 2 * max φ.complexity ψ.complexity + 3
  | φ ⋎ ψ => 2 * max φ.complexity ψ.complexity + 2
  | ∀¹ φ => 2 * φ.complexity + 3
  | ∃¹ φ => 2 * φ.complexity + 2

theorem rank_le {k : ℕ} (φ : ArithmeticSemisentence k) : rank φ ≤ 2 * φ.complexity + 1 := by
  cases φ using Semiformula.cases' <;> simp [rank] <;> omega

/-- The complexity of a formula is at most its Gödel number. -/
theorem complexity_le_quote {k : ℕ} (φ : ArithmeticSemisentence k) :
    φ.complexity ≤ (⌜φ⌝ : ℕ) := by
  induction φ using Semiformula.rec' with
  | hand φ ψ h₁ h₂ =>
    have h₃ := lt_K!_left (⌜φ⌝ : ℕ) ⌜ψ⌝
    have h₄ := lt_K!_right (⌜φ⌝ : ℕ) ⌜ψ⌝
    simp only [Semiformula.complexity_and, Sentence.quote_and]
    omega
  | hor φ ψ h₁ h₂ =>
    have h₃ := lt_or_left (⌜φ⌝ : ℕ) ⌜ψ⌝
    have h₄ := lt_or_right (⌜φ⌝ : ℕ) ⌜ψ⌝
    simp only [Semiformula.complexity_or, Sentence.quote_or]
    omega
  | hall φ h =>
    have h' := lt_forall (⌜φ⌝ : ℕ)
    simp only [Semiformula.complexity_all, Sentence.quote_all]
    omega
  | hexs φ h =>
    have h' := lt_exists (⌜φ⌝ : ℕ)
    simp only [Semiformula.complexity_exs, Sentence.quote_ex]
    omega
  | _ => simp

/-! ### The meaning of the formulas -/

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem eval_stepFormula (z w : M) : M ⊧/![z, w] stepFormula ↔ IsStep z w := by
  simp [stepFormula, IsStep]

theorem eval_truthFormula_zero (p e : M) :
    M ⊧/![⟪p, e⟫] (truthFormula 0) ↔ BoundedSatisfied e p := by
  simp [truthFormula]

/-- The recursion for the formulas `P n`. -/
theorem eval_truthFormula_succ (n : ℕ) (z : M) : M ⊧/![z] (truthFormula (n + 1)) ↔
    ∃ w, IsStep z w ∧ ¬M ⊧/![w] (truthFormula n) := by
  simp [truthFormula, Semiformula.eval_substs, eval_stepFormula]

theorem isStep_or_iff {q r e w : M} :
    IsStep ⟪q ^⋎ r, e⟫ w ↔ w = ⟪neg ℒₒᵣ q, e⟫ ∨ w = ⟪neg ℒₒᵣ r, e⟫ := by
  simp [IsStep, qqOr, qqExs]

theorem isStep_exs_iff {q e w : M} :
    IsStep ⟪^∃ q, e⟫ w ↔ ∃ x, w = ⟪neg ℒₒᵣ q, x ∷ e⟫ := by
  simp [IsStep, qqOr, qqExs]

theorem isStep_iff {p e w : M} (h : ¬∃ q r, p = q ^⋎ r) (h' : ¬∃ q, p = ^∃ q) :
    IsStep ⟪p, e⟫ w ↔ w = ⟪neg ℒₒᵣ p, e⟫ := by
  simp [IsStep] at h h' ⊢
  simp [h, h']

/-- **The formulas `P n` define truth.** If the rank of `φ` is at most `n`, then `P n` holds for the
pair of the Gödel number of `φ` and of the code of the tuple `v` if and only if `φ` holds for `v`.
The proof is by induction on `n`. -/
theorem eval_truthFormula_iff (n : ℕ) {k : ℕ} (φ : ArithmeticSemisentence k) (v : Fin k → M)
    (h : rank φ ≤ n) : M ⊧/![⟪⌜φ⌝, matrixToVec v⟫] (truthFormula n) ↔ M ⊧/v φ := by
  induction n generalizing k with
  | zero =>
    rw [eval_truthFormula_zero]
    refine boundedSatisfied_quote_iff ?_ v
    cases φ using Semiformula.cases' with
    | hrel R w => exact .rel R w
    | hnrel R w => exact .nrel R w
    | hverum => exact .verum _
    | hfalsum => exact .falsum _
    | _ => simp [rank] at h
  | succ n ih =>
    rw [eval_truthFormula_succ]
    -- the case of a formula that is neither a disjunction nor an existential formula
    have key (h₁ : ¬∃ q r, (⌜φ⌝ : M) = q ^⋎ r) (h₂ : ¬∃ q, (⌜φ⌝ : M) = ^∃ q)
        (h₃ : rank (∼φ) ≤ n) :
        (∃ w, IsStep ⟪⌜φ⌝, matrixToVec v⟫ w ∧ ¬M ⊧/![w] (truthFormula n)) ↔ M ⊧/v φ := by
      simp only [isStep_iff h₁ h₂, exists_eq_left, ← quote_neg_sentence]
      rw [ih _ _ h₃]
      simp
    cases φ using Semiformula.cases' with
    | hrel R w =>
      exact key (by simp [Sentence.quote_def, qqOr, qqRel])
        (by simp [Sentence.quote_def, qqExs, qqRel]) (by simp [rank])
    | hnrel R w =>
      exact key (by simp [Sentence.quote_def, qqOr, qqNRel])
        (by simp [Sentence.quote_def, qqExs, qqNRel]) (by simp [rank])
    | hverum =>
      exact key (by simp [Sentence.quote_verum, qqOr, qqVerum])
        (by simp [Sentence.quote_verum, qqExs, qqVerum]) (by simp [rank])
    | hfalsum =>
      exact key (by simp [Sentence.quote_falsum, qqOr, qqFalsum])
        (by simp [Sentence.quote_falsum, qqExs, qqFalsum]) (by simp [rank])
    | hand φ ψ =>
      exact key (by simp [qqOr, qqAnd]) (by simp [qqExs, qqAnd]) (by simp [rank] at h ⊢; omega)
    | hall φ =>
      exact key (by simp [qqOr, qqAll]) (by simp [qqExs, qqAll]) (by simp [rank] at h ⊢; omega)
    | hor φ ψ =>
      have h₁ : rank (∼φ) ≤ n := by
        have := rank_le (∼φ)
        simp [rank] at h this ⊢
        omega
      have h₂ : rank (∼ψ) ≤ n := by
        have := rank_le (∼ψ)
        simp [rank] at h this ⊢
        omega
      simp only [Sentence.quote_or, isStep_or_iff, ← quote_neg_sentence, or_and_right, exists_or,
        exists_eq_left]
      rw [ih _ _ h₁, ih _ _ h₂]
      simp
    | hexs φ =>
      have h₁ : rank (∼φ) ≤ n := by
        have := rank_le (∼φ)
        simp [rank] at h this ⊢
        omega
      have h₂ (x : M) : M ⊧/![⟪⌜∼φ⌝, x ∷ matrixToVec v⟫] (truthFormula n) ↔ ¬M ⊧/(x :> v) φ := by
        simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def] using ih _ (x :> v) h₁
      simp only [Sentence.quote_ex, isStep_exs_iff, ← quote_neg_sentence]
      simp only [← exists_and_right, exists_comm (α := M), exists_eq_left, h₂]
      simp

/-- Lemma 9.3 (iii) of the paper: a truth table for all formulas `P n` codes the theory of `M`. Here
`s` is the table, and `E(s,n,z)` is the formula with which we read it. The element `a` is
nonstandard, and the entries of the table are right at all places `z ≤ a`. -/
theorem codesTheory_of_table {E : ArithmeticSemisentence 3} {s a : M} (ha : ∀ k : ℕ, (k : M) < a)
    (h : ∀ n : ℕ, ∀ z ≤ a, (M ⊧/![s, (n : M), z] E ↔ M ⊧/![z] (truthFormula n))) :
    CodesTheory M := by
  -- the set of all `k < a` for which the table says that `P (2 * k + 1)` holds for `⟪k, 0⟫`
  have hP : ℒₒᵣ-predicate fun k : M => M ⊧/![s, 2 * k + 1, ⟪k, 0⟫] E :=
    (definable_eval₂ “k s. ∃ p, !pairDef p k 0 ∧ !E s (2 * k + 1) p” s).of_iff fun v => by simp
  obtain ⟨u, hu⟩ := exists_mem_iff_of_definable hP a
  refine ⟨u, fun σ => ?_⟩
  have h₁ := h (2 * (⌜σ⌝ : ℕ) + 1) ⟪⌜σ⌝, 0⟫ (by
    have := (ha ⟪(⌜σ⌝ : ℕ), 0⟫).le
    simpa [nat_cast_pair] using this)
  have h₂ := eval_truthFormula_iff (2 * (⌜σ⌝ : ℕ) + 1) σ (![] : Fin 0 → M) (by
    have := rank_le σ
    have := complexity_le_quote σ
    omega)
  have h₃ : (⌜σ⌝ : M) < a := by simpa using ha ⌜σ⌝
  rw [hu, and_iff_right h₃, models_iff]
  simp at h₁ h₂
  rw [h₁, h₂]

end

/-! ### The formulas form a recursive sequence -/

/-- The function that computes the Gödel number of `P (n + 1)` from the Gödel number of `P n`. -/
noncomputable def truthStep (p : ℕ) : ℕ :=
  ^∃ (subst ℒₒᵣ ?[^#1, ^#0] ⌜stepFormula⌝ ^⋏ neg ℒₒᵣ (subst ℒₒᵣ ?[^#0] p))

theorem quote_truthFormula_succ (n : ℕ) :
    (⌜truthFormula (n + 1)⌝ : ℕ) = truthStep ⌜truthFormula n⌝ := by
  have h₁ : (⌜(stepFormula ⇜ ![#1, #0] : ArithmeticSemisentence 2)⌝ : ℕ) =
      subst ℒₒᵣ ?[^#1, ^#0] ⌜stepFormula⌝ := by
    rw [Semisentence.quote_substs]
    simp [Matrix.vecHead, Matrix.vecTail]
  have h₂ : (⌜(truthFormula n ⇜ ![#0] : ArithmeticSemisentence 2)⌝ : ℕ) =
      subst ℒₒᵣ ?[^#0] ⌜truthFormula n⌝ := by
    rw [Semisentence.quote_substs]
    simp
  rw [truthFormula, truthStep, Sentence.quote_ex, Sentence.quote_and, quote_neg_sentence, h₁, h₂]

/-- The formula `P n` can be computed from `n`. -/
theorem computable_truthFormula : Computable truthFormula := by
  have h : 𝚺ᴬ₁-Function₁ truthStep := by
    unfold truthStep
    definability
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌜truthFormula 0⌝ := ⟨_, rfl⟩
  have h' : Computable fun n : ℕ => Nat.rec (motive := fun _ => ℕ) c (fun _ p => truthStep p) n :=
    Computable.nat_rec .id (.const c)
      ((computable_iff_sigma1.mpr h).comp (Computable.snd.comp .snd)).to₂
  refine Computable.encode_iff.mp (h'.of_eq fun n => ?_)
  rw [← Sentence.quote_eq_encode_nat]
  induction n with
  | zero => exact hc
  | succ n ih => rw [quote_truthFormula_succ, ← ih]

end P0028.Simple
