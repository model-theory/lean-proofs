module

public import Formalized.Common.EnumerableTypes
public import Formalized.Common.PeanoInduction
public import Formalized.P0028.Defs

/-!
# P0028: truth tables in recursively saturated models

Let `M` be a recursively saturated model of Peano arithmetic, let `F 0, F 1, …` be a recursive
sequence of formulas in one variable, and let `a` be an element of `M`. Then one element `x` of `M`
codes the truth values of all these formulas at all places `z ≤ a`: the pair `⟪n, z⟫` belongs to the
finite set with the code `x` if and only if `F n` holds for `z`
(`P0028.Simple.exists_table_of_recursivelySaturated`). This is Step 1 in the proof of Theorem 9.1 of
the paper. We use it also for Lemma 2.1 (i) and for Lemma 9.2.

The conditions on `x` are the formulas `tableFormula n (F n)`. They form a recursively enumerable
type with the parameter `a`, because the Gödel number of `tableFormula n φ` can be computed from `n`
and the Gödel number of `φ` (`P0028.Simple.computable_tableFormula`). Finitely many of them are
satisfied by the code of a finite set, because every bounded part of a definable set is coded
(`P0028.Simple.exists_mem_iff_of_definable`).
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028.Simple

variable {M : Type} [ORingStructure M]

/-! ### Definable sets and their codes -/

/-- The set of the elements that satisfy a formula of arithmetic is definable. -/
theorem definable_eval (φ : ArithmeticSemisentence 1) : ℒₒᵣ-predicate fun z : M => M ⊧/![z] φ :=
  ⟨Rewriting.emb φ, fun v => by simp [← Matrix.fun_eq_vec_one (v := v)]⟩

/-- The set of the elements that satisfy a formula of arithmetic with one parameter is definable. -/
theorem definable_eval₂ (φ : ArithmeticSemisentence 2) (s : M) :
    ℒₒᵣ-predicate fun z : M => M ⊧/![z, s] φ :=
  ⟨(Rewriting.emb φ : Semiformula ℒₒᵣ M 2) ⇜ ![#0, &s], fun v => by
    simp [Semiformula.eval_substs]⟩

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Every bounded part of a definable set is coded. -/
theorem exists_mem_iff_of_definable {P : M → Prop} (hP : ℒₒᵣ-predicate P) (b : M) :
    ∃ s : M, ∀ x, x ∈ s ↔ x < b ∧ P x := by
  classical
  have hS : ℒₒᵣ-predicate fun b : M => ∃ s : M, ∀ x, x ∈ s ↔ x < b ∧ P x := by
    have h₁ : ℒₒᵣ-relation fun x s : M => x ∈ s :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    have h₂ : ℒₒᵣ-relation fun x b : M => x < b := Language.Definable.lt
    apply Language.Definable.exs
    apply Language.Definable.all
    exact (h₁.retraction ![0, 1]).biconditional ((h₂.retraction ![0, 2]).and (hP.retraction ![0]))
  refine definable_induction hS ⟨∅, by simp⟩ ?_ b
  rintro b ⟨s, hs⟩
  by_cases hb : P b
  · refine ⟨insert b s, fun x => ?_⟩
    simp only [mem_bitInsert_iff, hs, lt_succ_iff_le, le_iff_eq_or_lt]
    constructor
    · rintro (rfl | h)
      · exact ⟨.inl rfl, hb⟩
      · exact ⟨.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact .inl rfl
      · exact .inr ⟨h, h'⟩
  · refine ⟨s, fun x => ?_⟩
    simp only [hs, lt_succ_iff_le, le_iff_eq_or_lt]
    constructor
    · exact fun h => ⟨.inr h.1, h.2⟩
    · rintro ⟨rfl | h, h'⟩
      · exact absurd h' hb
      · exact ⟨h, h'⟩

/-! ### The formulas of the type -/

/-- The formula with the variables `x, i, z` which says that the pair `⟪i, z⟫` belongs to `x`. -/
noncomputable def pairMem : ArithmeticSemisentence 3 := “x i z. ∃ p, !pairDef p i z ∧ p ∈ x”

theorem eval_pairMem (v : Fin 3 → M) : M ⊧/v pairMem ↔ ⟪v 1, v 2⟫ ∈ v 0 := by
  simp [pairMem]

/-- The formula with the variables `x, a` which says that for all `z ≤ a` the pair `⟪n, z⟫` belongs
to `x` if and only if `φ` holds for `z`. -/
noncomputable def tableFormula (n : ℕ) (φ : ArithmeticSemisentence 1) :
    ArithmeticSemisentence (1 + 1) :=
  ∀¹ ((“z x a. z ≤ a” : ArithmeticSemisentence 3) 🡒
    ((pairMem ⇜ ![#1, (↑n : ClosedSemiterm ℒₒᵣ 3), #0]) 🡘 (φ ⇜ ![#0])))

theorem eval_tableFormula (n : ℕ) (φ : ArithmeticSemisentence 1) (x a : M) :
    M ⊧/![x, a] (tableFormula n φ) ↔ ∀ z ≤ a, (⟪(n : M), z⟫ ∈ x ↔ M ⊧/![z] φ) := by
  simp [tableFormula, Semiformula.eval_substs, eval_pairMem]

/-- The function that computes the Gödel number of `tableFormula n φ` from `n` and the Gödel number
of `φ`. -/
noncomputable def tableCode (n p : ℕ) : ℕ :=
  let t : ℕ := subst ℒₒᵣ ?[^#1, numeral n, ^#0] ⌜pairMem⌝
  let q : ℕ := subst ℒₒᵣ ?[^#0] p
  ^∀ (imp ℒₒᵣ ⌜(“z x a. z ≤ a” : ArithmeticSemisentence 3)⌝ (imp ℒₒᵣ t q ^⋏ imp ℒₒᵣ q t))

theorem quote_tableFormula (n : ℕ) (φ : ArithmeticSemisentence 1) :
    (⌜tableFormula n φ⌝ : ℕ) = tableCode n ⌜φ⌝ := by
  have h₁ : (⌜(pairMem ⇜ ![#1, (↑n : ClosedSemiterm ℒₒᵣ 3), #0] : ArithmeticSemisentence 3)⌝ : ℕ) =
      subst ℒₒᵣ ?[^#1, numeral n, ^#0] ⌜pairMem⌝ := by
    rw [Semisentence.quote_substs]
    simp [Matrix.vecHead, Matrix.vecTail]
  have h₂ : (⌜(φ ⇜ ![#0] : ArithmeticSemisentence 3)⌝ : ℕ) = subst ℒₒᵣ ?[^#0] ⌜φ⌝ := by
    rw [Semisentence.quote_substs]
    simp
  simp [tableFormula, tableCode, LogicalConnective.iff, Semisentence.quote_imp, h₁, h₂]

theorem tableCode_definable : 𝚺ᴬ₁-Function₂ tableCode := by
  unfold tableCode
  definability

/-- The formula `tableFormula n φ` can be computed from `n` and `φ`. -/
theorem computable_tableFormula : Computable₂ tableFormula :=
  computable₂_iff_sigma1_simulate tableCode_definable fun n φ => by
    rw [← Sentence.quote_eq_encode_nat, ← Sentence.quote_eq_encode_nat, quote_tableFormula]
    rfl

/-! ### The truth tables -/

/-- For finitely many formulas there is a truth table in every model of Peano arithmetic. -/
theorem exists_table_finset (F : ℕ → ArithmeticSemisentence 1) (a : M) (s : Finset ℕ) :
    ∃ x : M, ∀ n ∈ s, ∀ z ≤ a, (⟪(n : M), z⟫ ∈ x ↔ M ⊧/![z] (F n)) := by
  have hP : ℒₒᵣ-predicate fun p : M => ∃ n ∈ s, ∃ z, p = ⟪(n : M), z⟫ ∧ M ⊧/![z] (F n) := by
    refine Language.Definable.fdisj s fun n => ?_
    have h : ℒₒᵣ-relation fun z p : M => p = ⟪(n : M), z⟫ :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    apply Language.Definable.exs
    exact (h.retraction ![0, 1]).and ((definable_eval (F n)).retraction ![0])
  obtain ⟨x, hx⟩ := exists_mem_iff_of_definable hP (⟪((s.sup id : ℕ) : M), a⟫ + 1)
  refine ⟨x, fun n hn z hz => ?_⟩
  have hb : ⟪(n : M), z⟫ < ⟪((s.sup id : ℕ) : M), a⟫ + 1 := by
    refine lt_succ_iff_le.mpr (pair_le_pair ?_ hz)
    exact_mod_cast Finset.le_sup (f := id) hn
  rw [hx]
  constructor
  · rintro ⟨-, m, -, z', h, h'⟩
    obtain ⟨h₁, rfl⟩ := by simpa using h
    rwa [h₁]
  · exact fun h => ⟨hb, n, hn, z, rfl, h⟩

/-- **Truth tables in recursively saturated models** (Step 1 in the proof of Theorem 9.1 of the
paper). Let `F 0, F 1, …` be a recursive sequence of formulas in one variable. In a recursively
saturated model of Peano arithmetic, for every `a` there is an element `x` such that for all natural
numbers `n` and all `z ≤ a` the pair `⟪n, z⟫` belongs to `x` if and only if `F n` holds for `z`. -/
theorem exists_table_of_recursivelySaturated (hM : RecursivelySaturated ℒₒᵣ M)
    {F : ℕ → ArithmeticSemisentence 1} (hF : Computable F) (a : M) :
    ∃ x : M, ∀ n : ℕ, ∀ z ≤ a, (⟪(n : M), z⟫ ∈ x ↔ M ⊧/![z] (F n)) := by
  classical
  have hre : REPred fun σ : ArithmeticSemisentence (1 + 1) => ∃ n, tableFormula n (F n) = σ :=
    ((PrimrecPred.computablePred Primrec.eq).to_re.comp
      ((computable_tableFormula.comp .snd (hF.comp .snd)).pair .fst)).projection
  have hv (x : Fin 1 → M) : Fin.append x ![a] = ![x 0, a] := by
    ext i
    match i with
    | 0 => rfl
    | 1 => rfl
  obtain ⟨x, hx⟩ := exists_realizes_of_rePred hM hre ![a] <| by
    intro s hs
    choose! f hf using hs
    obtain ⟨x, hx⟩ := exists_table_finset F a (s.image f)
    refine ⟨![x], fun σ hσ => ?_⟩
    rw [hv, ← hf σ hσ]
    exact (eval_tableFormula ..).mpr <| hx _ <| Finset.mem_image_of_mem f hσ
  refine ⟨x 0, fun n => ?_⟩
  have h := hx _ ⟨n, rfl⟩
  rw [hv] at h
  exact (eval_tableFormula ..).mp h

end P0028.Simple
