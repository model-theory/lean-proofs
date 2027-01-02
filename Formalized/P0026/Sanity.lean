module

public import Formalized.Common.PeanoInduction
public import Formalized.P0026.Defs

/-!
# P0026: the notions of Foundation and of this folder are the usual ones

The theorems of this file are not used in the proof. They are meant for the reader who wants to
check that the final theorems speak about the usual notions.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
  (numeral substNumerals substNumerals_app_quote)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

/-! ## Models -/

/-- `M` is a model of `𝗣𝗔` if and only if it satisfies the axioms of `𝗣𝗔⁻` (a discretely ordered
semiring) and induction for all predicates that are definable with parameters. -/
theorem models_peano_iff {M : Type*} [ORingStructure M] :
    M↓[ℒₒᵣ] ⊧* 𝗣𝗔 ↔ M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ ∧
      ∀ P : M → Prop, (ℒₒᵣ-predicate P) → P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x := by
  constructor
  · intro h
    exact ⟨models_of_ss h Set.subset_union_left, fun P hP ↦ definable_induction hP⟩
  · rintro ⟨h, hind⟩
    apply Semantics.ModelsSet.union_iff.mpr ⟨h, Semantics.modelsSet_iff.mpr ?_⟩
    rintro _ ⟨φ, -, rfl⟩
    have key : ∀ f : ℕ → M, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f := fun f ↦ by
      apply hind fun x ↦ φ.Eval ![x] f
      exact ⟨Rew.rewriteMap f ▹ φ, fun v ↦ by
        rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
        rfl⟩
    simpa [succInd, Matrix.constant_eq_singleton] using key

/-! ## Coded syntax over the standard model -/

/-- Over `ℕ` the coded sentences are the codes of the sentences. -/
theorem isSentence_nat_iff {L : Language} [L.Encodable] [L.LORDefinable] {n : ℕ} :
    L.IsSentence n ↔ ∃ σ : Sentence L, ⌜σ⌝ = n :=
  ⟨fun h ↦ Language.IsSemisentence.sound h, by rintro ⟨σ, rfl⟩; simp⟩

/-- Over `ℕ` the coded closed terms are the codes of the closed terms. -/
theorem isClosedTerm_nat_iff {n : ℕ} :
    (ℒₒᵣ).IsClosedTerm n ↔ ∃ t : ClosedSemiterm ℒₒᵣ 0, ⌜t⌝ = n := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := IsSemiterm.sound h.isSemiterm
    have h₁ : Rew.shift t = t := by
      have h₀ := h.termShift_eq
      rw [Semiterm.quote_def] at h₀
      have h₁ : (⌜Rew.shift t⌝ : Bootstrapping.Semiterm ℕ ℒₒᵣ 0) = ⌜t⌝ := by
        rw [Semiterm.typed_quote_shift]
        exact Bootstrapping.Semiterm.ext _ _ h₀
      exact Semiterm.typed_quote_inj h₁
    have h₂ : t.freeVariables = ∅ := by
      by_contra hne
      have hex : ∃ x, t.FVar? x := Finset.ne_empty_iff_nonempty.mp hne
      have hx : (Rew.shift t).FVar? (Nat.find hex) := by rw [h₁]; exact Nat.find_spec hex
      rcases Semiterm.fvar?_rew hx with ⟨i, hi⟩ | ⟨z, hz, hzx⟩
      · exact i.elim0
      · simp at hzx
        exact Nat.find_min hex (by omega) hz
    exact ⟨t.toEmpty h₂, by simp [Semiterm.empty_quote_def]⟩
  · rintro ⟨t, rfl⟩
    refine Language.IsClosedSemiterm.of_termShift_eq (by simp [Semiterm.empty_quote_eq]) ?_
    have h : (⌜Rew.shift (Rew.emb t : SyntacticSemiterm ℒₒᵣ 0)⌝ : Bootstrapping.Semiterm ℕ ℒₒᵣ 0) =
        ⌜(Rew.emb t : SyntacticSemiterm ℒₒᵣ 0)⌝ := by
      congr 1
      induction t with
      | bvar x => exact x.elim0
      | fvar x => exact x.elim
      | func f v ih => simpa [Rew.func, Function.comp_def] using funext ih
    rw [Semiterm.typed_quote_shift] at h
    exact congrArg Bootstrapping.Semiterm.val h

/-! ## Truth classes over the standard model -/

/-- Over `ℕ` the set of the codes of the true sentences is a full truth class. -/
theorem isFullTruthClass_nat :
    IsFullTruthClass {n : ℕ | ∃ σ : ArithmeticSentence, ⌜σ⌝ = n ∧ ℕ↓[ℒₒᵣ] ⊧ σ} := by
  have hsub (φ : ArithmeticSemisentence 1) (a : ℕ) : substs1 ℒₒᵣ (numeral a) (⌜φ⌝ : ℕ) =
      ⌜(Rew.subst (fun i ↦ (↑(![a] i) : ClosedSemiterm ℒₒᵣ 0)) ▹ φ : ArithmeticSentence)⌝ := by
    rw [← substNumerals_app_quote (V := ℕ) φ ![a]]
    simp [substNumerals, substs1]
  have hval (φ : ArithmeticSemisentence 1) (a : ℕ) :
      ℕ↓[ℒₒᵣ] ⊧ (Rew.subst (fun i ↦ (↑(![a] i) : ClosedSemiterm ℒₒᵣ 0)) ▹ φ : ArithmeticSentence) ↔
        ℕ ⊧/![a] φ := by
    simp [models_iff, Matrix.constant_eq_singleton]
  have key (σ : ArithmeticSentence) :
      (⌜σ⌝ : ℕ) ∈ {n : ℕ | ∃ σ : ArithmeticSentence, ⌜σ⌝ = n ∧ ℕ↓[ℒₒᵣ] ⊧ σ} ↔ ℕ↓[ℒₒᵣ] ⊧ σ :=
    ⟨by rintro ⟨τ, h, hτ⟩; rwa [Sentence.quote_inj_iff.mp h] at hτ, fun h ↦ ⟨σ, rfl, h⟩⟩
  constructor
  case isSentence =>
    rintro _ ⟨σ, rfl, -⟩
    simp
  case eq_iff =>
    intro s t hs ht
    obtain ⟨s, rfl⟩ := isClosedTerm_nat_iff.mp hs
    obtain ⟨t, rfl⟩ := isClosedTerm_nat_iff.mp ht
    have hs' := termVal_quote (V := ℕ) s ![]
    have ht' := termVal_quote (V := ℕ) t ![]
    rw [matrixToVec_nil] at hs' ht'
    rw [← Sentence.quote_equals, key, hs', ht']
    simp
  case lt_iff =>
    intro s t hs ht
    obtain ⟨s, rfl⟩ := isClosedTerm_nat_iff.mp hs
    obtain ⟨t, rfl⟩ := isClosedTerm_nat_iff.mp ht
    have hs' := termVal_quote (V := ℕ) s ![]
    have ht' := termVal_quote (V := ℕ) t ![]
    rw [matrixToVec_nil] at hs' ht'
    rw [← Sentence.quote_lessThan, key, hs', ht']
    simp
  case verum_mem => exact (key ⊤).mpr (by simp)
  case neg_iff =>
    intro σ hσ
    obtain ⟨σ, rfl⟩ := isSentence_nat_iff.mp hσ
    rw [← quote_neg_sentence, key, key]
    simp
  case and_iff =>
    intro σ τ hσ hτ
    obtain ⟨σ, rfl⟩ := isSentence_nat_iff.mp hσ
    obtain ⟨τ, rfl⟩ := isSentence_nat_iff.mp hτ
    rw [← Sentence.quote_and, key, key, key]
    simp
  case or_iff =>
    intro σ τ hσ hτ
    obtain ⟨σ, rfl⟩ := isSentence_nat_iff.mp hσ
    obtain ⟨τ, rfl⟩ := isSentence_nat_iff.mp hτ
    rw [← Sentence.quote_or, key, key, key]
    simp
  case all_iff =>
    intro φ hφ
    obtain ⟨φ, rfl⟩ := Language.IsSemisentence.sound (n := 1) hφ
    rw [← Sentence.quote_all, key]
    simp only [hsub, key, hval]
    simp [models_iff]
  case exs_iff =>
    intro φ hφ
    obtain ⟨φ, rfl⟩ := Language.IsSemisentence.sound (n := 1) hφ
    rw [← Sentence.quote_ex, key]
    simp only [hsub, key, hval]
    simp [models_iff]

/-! ## Disjunctions -/

section

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The recursive description of `IsDisjunctionOf`: `δ` is the disjunction of the set `{δ}`, and
`ε₁ ∨ ε₂` is a disjunction of `S₁ ∪ S₂` if `ε₁` is one of `S₁` and `ε₂` is one of `S₂`. -/
theorem isDisjunctionOf_iff {S δ : M} : IsDisjunctionOf S δ ↔ S = {δ} ∨ ∃ S₁ ε₁ S₂ ε₂ : M,
    IsDisjunctionOf S₁ ε₁ ∧ IsDisjunctionOf S₂ ε₂ ∧ S = S₁ ∪ S₂ ∧ δ = ε₁ ^⋎ ε₂ := by
  constructor
  · rintro ⟨d, hd, h⟩
    refine (h S δ hd).imp_right ?_
    rintro ⟨S₁, ε₁, S₂, ε₂, h₁, h₂, hS, hδ⟩
    exact ⟨S₁, ε₁, S₂, ε₂, ⟨d, h₁, h⟩, ⟨d, h₂, h⟩, hS, hδ⟩
  · rintro (rfl | ⟨S₁, ε₁, S₂, ε₂, ⟨d₁, hd₁, h₁⟩, ⟨d₂, hd₂, h₂⟩, rfl, rfl⟩)
    · refine ⟨{⟪{δ}, δ⟫}, by simp, fun S' ε h ↦ ?_⟩
      have := mem_singleton_iff.mp h
      left
      simp_all
    · refine ⟨insert ⟪S₁ ∪ S₂, ε₁ ^⋎ ε₂⟫ (d₁ ∪ d₂), by simp, fun S' ε h ↦ ?_⟩
      rcases mem_bitInsert_iff.mp h with h | h
      · right
        have : S' = S₁ ∪ S₂ ∧ ε = ε₁ ^⋎ ε₂ := by simpa using h
        exact ⟨S₁, ε₁, S₂, ε₂, by simp [hd₁], by simp [hd₂], this⟩
      · rcases mem_cup_iff.mp h with h | h
        · refine (h₁ S' ε h).imp_right ?_
          rintro ⟨T₁, η₁, T₂, η₂, k₁, k₂, e⟩
          exact ⟨T₁, η₁, T₂, η₂, by simp [k₁], by simp [k₂], e⟩
        · refine (h₂ S' ε h).imp_right ?_
          rintro ⟨T₁, η₁, T₂, η₂, k₁, k₂, e⟩
          exact ⟨T₁, η₁, T₂, η₂, by simp [k₁], by simp [k₂], e⟩

end

/-- Over `ℕ` every full truth class is disjunctively correct for all sentences, since there are only
disjunctions of finite length. Together with `isFullTruthClass_nat` this shows that the hypotheses
of the main theorem can be satisfied. -/
theorem disjunctivelyCorrect_nat {T : Set ℕ} (hT : IsFullTruthClass T) :
    DisjunctivelyCorrect T {σ | (ℒₒᵣ).IsSentence σ} := by
  intro δ
  induction δ using Nat.strongRec with
  | ind δ ih =>
    intro hδ S hS
    rcases isDisjunctionOf_iff.mp hS with rfl | ⟨S₁, ε₁, S₂, ε₂, h₁, h₂, rfl, rfl⟩
    · simp
    · obtain ⟨hε₁, hε₂⟩ := Language.IsSemisentence.or_iff.mp hδ
      rw [hT.or_iff ε₁ ε₂ hε₁ hε₂, ih ε₁ (lt_or_left _ _) hε₁ S₁ h₁,
        ih ε₂ (lt_or_right _ _) hε₂ S₂ h₂]
      simp only [mem_cup_iff, or_and_right, exists_or]

/-! ## Truth classes with constants over the standard model -/

/-- The structure for `Lr` on a type with addition and multiplication. -/
@[instance_reducible]
def relStructure (M : Type*) [ORingStructure M] : Tarski.Structure Lr M where
  func := fun _ f ↦ f.elim
  rel := fun _ r ↦ match r with
    | .eq => fun v ↦ v 0 = v 1
    | .add => fun v ↦ v 0 + v 1 = v 2
    | .mul => fun v ↦ v 0 * v 1 = v 2

/-- Over `ℕ` the codes of the true sentences with constants are a full truth class with constants.
The free variable `&a` is the constant for `a`. -/
theorem isFullTruthClassWithConstants_nat : IsFullTruthClassWithConstants
    {n : ℕ | ∃ φ : Proposition Lr, ⌜φ⌝ = n ∧ φ.Eval (s := relStructure ℕ) ![] id} := by
  have key (φ : Proposition Lr) :
      (⌜φ⌝ : ℕ) ∈ {n : ℕ | ∃ φ : Proposition Lr, ⌜φ⌝ = n ∧ φ.Eval (s := relStructure ℕ) ![] id} ↔
        φ.Eval (s := relStructure ℕ) ![] id :=
    ⟨by rintro ⟨τ, h, hτ⟩; rwa [Semiformula.quote_inj_iff.mp h] at hτ, fun h ↦ ⟨φ, rfl, h⟩⟩
  have key' (n : ℕ) (φ : Proposition Lr) (h : n = ⌜φ⌝) :
      n ∈ {n : ℕ | ∃ φ : Proposition Lr, ⌜φ⌝ = n ∧ φ.Eval (s := relStructure ℕ) ![] id} ↔
        φ.Eval (s := relStructure ℕ) ![] id := h ▸ key φ
  have hsub (φ : Semiproposition Lr 1) (a : ℕ) :
      substs1 Lr (^&a) (⌜φ⌝ : ℕ) = ⌜(φ/[&a] : Proposition Lr)⌝ := by
    simp [Semiformula.quote_def, substs1]
  constructor
  case isFormula =>
    rintro _ ⟨σ, rfl, -⟩
    simp
  case eq_iff =>
    intro a b
    have h : ^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] = (⌜(.rel Lr.eq ![&a, &b] : Proposition Lr)⌝ : ℕ) := by
      simp [Semiformula.quote_rel, Matrix.vecHead, Matrix.vecTail]
    refine (key' _ _ h).trans ?_
    simp only [Semiformula.eval_rel]
    exact Iff.rfl
  case add_iff =>
    intro a b c
    have h : ^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] =
        (⌜(.rel Lr.add ![&a, &b, &c] : Proposition Lr)⌝ : ℕ) := by
      simp [Semiformula.quote_rel, Matrix.vecHead, Matrix.vecTail]
    refine (key' _ _ h).trans ?_
    simp only [Semiformula.eval_rel]
    exact Iff.rfl
  case mul_iff =>
    intro a b c
    have h : ^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] =
        (⌜(.rel Lr.mul ![&a, &b, &c] : Proposition Lr)⌝ : ℕ) := by
      simp [Semiformula.quote_rel, Matrix.vecHead, Matrix.vecTail]
    refine (key' _ _ h).trans ?_
    simp only [Semiformula.eval_rel]
    exact Iff.rfl
  case verum_mem => exact (key ⊤).mpr (by simp)
  case neg_iff =>
    intro σ hσ
    obtain ⟨σ, rfl⟩ := IsSemiformula.sound (n := 0) hσ
    rw [← Semiformula.quote_neg, key, key]
    simp
  case and_iff =>
    intro σ τ hσ hτ
    obtain ⟨σ, rfl⟩ := IsSemiformula.sound (n := 0) hσ
    obtain ⟨τ, rfl⟩ := IsSemiformula.sound (n := 0) hτ
    rw [← Semiformula.quote_and, key, key, key]
    simp
  case or_iff =>
    intro σ τ hσ hτ
    obtain ⟨σ, rfl⟩ := IsSemiformula.sound (n := 0) hσ
    obtain ⟨τ, rfl⟩ := IsSemiformula.sound (n := 0) hτ
    rw [← Semiformula.quote_or, key, key, key]
    simp
  case all_iff =>
    intro φ hφ
    obtain ⟨φ, rfl⟩ := IsSemiformula.sound (n := 1) hφ
    rw [← Semiformula.quote_all, key]
    simp only [hsub, key]
    simp [Semiformula.eval_substs]
  case exs_iff =>
    intro φ hφ
    obtain ⟨φ, rfl⟩ := IsSemiformula.sound (n := 1) hφ
    rw [← Semiformula.quote_ex, key]
    simp only [hsub, key]
    simp [Semiformula.eval_substs]

end P0026
