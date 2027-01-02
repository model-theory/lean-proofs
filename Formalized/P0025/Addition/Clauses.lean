module

public import Formalized.P0025.Addition.Codes
import Mathlib.Algebra.BigOperators.Fin

/-!
# P0025: a computable set of clauses

Let `p` be a computable set of formulas `φ(y, x)` in the language of addition. We find a computable
set `Q` of clauses such that a tuple satisfies all formulas in `p` if and only if every clause in
`Q` has a member that is false for this tuple (`P0025.exists_computable_clauses`). The members of
the clauses are linear inequalities and congruences with standard coefficients.

A clause belongs to `Q` if and only if it follows from some formula in `p` in the structure `ℕ`.
This can be decided, because the theory of `ℕ` with the addition is decidable. By quantifier
elimination these clauses are sufficient.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

variable {k : ℕ}

/-! ### Formulas for inequalities and congruences -/

/-- The term `l₀ + l₁ z₁ + ⋯ + lₖ zₖ`, where the variable `zᵢ` has the number `e(i)`. -/
def linT (l : Lin k) {n : ℕ} (e : Fin k → Fin n) : Language.presburger.Term (Empty ⊕ Fin n) :=
  (List.finRange k).foldr (fun i t => l.2 i • (.var (.inr (e i))) + t) (l.1 • 1)

/-- The formula `∃ w, ∃ w', L + max(q, 1) w = L' + q w'`. If `q = 0`, then it says that `L ≤ L'`. If
`q > 0`, then it says that `L ≡ L'` modulo `q`. -/
def litF (a : Lit k) : Language.presburger.BoundedFormula Empty k :=
  (BoundedFormula.equal
    (linT a.2.1 (fun i => i.castSucc.castSucc) + max a.1 1 • (.var (.inr (Fin.last k).castSucc)))
    (linT a.2.2 (fun i => i.castSucc.castSucc) + a.1 • (.var (.inr (Fin.last (k + 1)))))).ex.ex

section

variable {M : Type u} [PAMinus M]

theorem realize_linT (l : Lin k) {n : ℕ} (e : Fin k → Fin n) (v : Empty → M) (z : Fin n → M) :
    (linT l e).realize (Sum.elim v z) = l.val (z ∘ e) := by
  have h (s : List (Fin k)) :
      (s.foldr (fun i t => l.2 i • (.var (.inr (e i))) + t) (l.1 • 1) :
        Language.presburger.Term (Empty ⊕ Fin n)).realize (Sum.elim v z) =
          l.1 + (s.map fun i => (l.2 i : M) * z (e i)).sum := by
    induction s with
    | nil => simp
    | cons i s ih =>
      rw [List.foldr_cons, presburger.realize_add, ih, presburger.realize_nsmul, nsmul_eq_mul,
        List.map_cons, List.sum_cons]
      exact add_left_comm _ _ _
  rw [linT, h, Lin.val, Fin.sum_univ_def]
  rfl

theorem realize_litF (a : Lit k) (z : Fin k → M) : (litF a).Realize default z ↔ a.Holds z := by
  have h₁ (w w' : M) : (Fin.snoc (Fin.snoc z w : Fin (k + 1) → M) w' : Fin (k + 2) → M) ∘
      (fun i : Fin k => i.castSucc.castSucc) = z := by
    funext i; simp
  have h₂ : (litF a).Realize default z ↔
      ∃ w w', a.2.1.val z + (max a.1 1 : ℕ) * w = a.2.2.val z + (a.1 : M) * w' := by
    refine BoundedFormula.realize_ex.trans (exists_congr fun w =>
      BoundedFormula.realize_ex.trans (exists_congr fun w' => ?_))
    change Term.realize _ _ = Term.realize _ _ ↔ _
    rw [presburger.realize_add, presburger.realize_add, realize_linT, realize_linT, h₁,
      presburger.realize_nsmul, presburger.realize_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    simp
  rw [h₂, Lit.Holds]
  rcases Nat.eq_zero_or_pos a.1 with h | h
  · simp only [h, Nat.cast_zero, zero_mul, add_zero, ne_eq, not_true_eq_false, false_and, or_false,
      true_and]
    refine ⟨fun ⟨w, _, hw⟩ => ?_, fun h' => ?_⟩
    · exact hw ▸ le_self_add
    · obtain ⟨w, hw⟩ := exists_add_of_le h'
      exact ⟨w, 0, by simpa using hw.symm⟩
  · rw [max_eq_left h]
    simp only [h.ne', ne_eq, not_false_eq_true, false_and, false_or, true_and]
    constructor
    · rintro ⟨w, w', hw⟩
      rcases le_total w w' with hle | hle
      · obtain ⟨d, rfl⟩ := exists_add_of_le hle
        refine ⟨d, .inr (add_right_cancel (b := (a.1 : M) * w) ?_)⟩
        rw [hw]; ring
      · obtain ⟨d, rfl⟩ := exists_add_of_le hle
        refine ⟨d, .inl (add_right_cancel (b := (a.1 : M) * w') ?_)⟩
        rw [← hw]; ring
    · rintro ⟨w, hw | hw⟩
      · exact ⟨w, 0, by rw [hw, mul_zero, add_zero]⟩
      · exact ⟨0, w, by rw [hw, mul_zero, add_zero]⟩

end

/-! ### The sentence which says that a clause follows from a formula -/

/-- The formula which says that not all inequalities and congruences in the clause are true. -/
def clauseF (c : List (Lit k)) : Language.presburger.BoundedFormula Empty k :=
  (c.map litF).foldr BoundedFormula.imp ⊥

/-- The sentence `∀ z, φ(z) → clause(z)`. -/
def clauseS (φ : Language.presburger.BoundedFormula Empty k) (c : List (Lit k)) :
    Language.presburger.Sentence := (φ.imp (clauseF c)).alls

section

variable {M : Type u} [PAMinus M]

theorem realize_clauseF (c : List (Lit k)) (z : Fin k → M) :
    (clauseF c).Realize default z ↔ ∃ a ∈ c, ¬ a.Holds z := by
  induction c with
  | nil => exact iff_of_false id fun ⟨a, ha, _⟩ => List.not_mem_nil ha
  | cons a c ih =>
    have h : (clauseF (a :: c)).Realize default z ↔
        ((litF a).Realize default z → (clauseF c).Realize default z) := Iff.rfl
    rw [h, ih, realize_litF, List.exists_mem_cons_iff, imp_iff_not_or]

theorem models_clauseS (φ : Language.presburger.BoundedFormula Empty k) (c : List (Lit k)) :
    M ⊨ clauseS φ c ↔ ∀ z : Fin k → M, φ.Realize default z → ∃ a ∈ c, ¬ a.Holds z := by
  refine BoundedFormula.realize_alls.trans (forall_congr' fun z => ?_)
  rw [BoundedFormula.realize_imp, ← realize_clauseF]

end

/-! ### The codes -/

/-- The code of the term `0`. -/
def zeroCode : ℕ := encodeTerm (0 : Language.presburger.Term (Empty ⊕ Fin 0))

/-- The code of the term `1`. -/
def oneCode : ℕ := encodeTerm (1 : Language.presburger.Term (Empty ⊕ Fin 0))

/-- The code of the term `n • t`, where `c` is the code of `t`. -/
def mulCode (c n : ℕ) : ℕ := Nat.rec zeroCode (fun _ d => addCode d c) n

/-- The code of a linear expression. -/
def linCode (l : Lin k) : ℕ :=
  (List.finRange k).foldr (fun (i : Fin k) d => addCode (mulCode (varNum i) (l.2 i)) d)
    (mulCode oneCode l.1)

/-- The code of an inequality or a congruence. -/
def litCode (a : Lit k) : ℕ :=
  exCode (exCode (equalCode (addCode (linCode a.2.1) (mulCode (varNum k) (max a.1 1)))
    (addCode (linCode a.2.2) (mulCode (varNum (k + 1)) a.1))))

theorem primrec₂_mulCode : Primrec₂ mulCode :=
  Primrec.nat_rec (Primrec.const zeroCode) (g := fun c p => addCode p.2 c)
    (primrec₂_addCode.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)

theorem primrec_linCode : Primrec (linCode (k := k)) := by
  refine Primrec.list_foldr
    (h := fun (l : Lin k) (p : Fin k × ℕ) => addCode (mulCode (varNum p.1) (l.2 p.1)) p.2)
    (Primrec.const (List.finRange k)) (primrec₂_mulCode.comp (Primrec.const _) Primrec.fst) ?_
  have h₁ : Primrec fun q : Lin k × (Fin k × ℕ) => q.2.1 := Primrec.fst.comp Primrec.snd
  exact primrec₂_addCode.comp (primrec₂_mulCode.comp (primrec_varNum.comp (Primrec.fin_val.comp h₁))
    (Primrec.fin_app.comp (Primrec.snd.comp Primrec.fst) h₁)) (Primrec.snd.comp Primrec.snd)

theorem primrec_litCode : Primrec (litCode (k := k)) := by
  have h₁ : Primrec fun a : Lit k => linCode a.2.1 :=
    primrec_linCode.comp (Primrec.fst.comp Primrec.snd)
  have h₂ : Primrec fun a : Lit k => linCode a.2.2 :=
    primrec_linCode.comp (Primrec.snd.comp Primrec.snd)
  have h₃ : Primrec fun a : Lit k => max a.1 1 :=
    Primrec.nat_max.comp Primrec.fst (Primrec.const 1)
  have h₄ : Primrec fun a : Lit k => mulCode (varNum k) (max a.1 1) :=
    primrec₂_mulCode.comp (Primrec.const _) h₃
  have h₅ : Primrec fun a : Lit k => mulCode (varNum (k + 1)) a.1 :=
    primrec₂_mulCode.comp (Primrec.const _) Primrec.fst
  exact primrec_exCode.comp (primrec_exCode.comp (primrec₂_equalCode.comp
    (primrec₂_addCode.comp h₁ h₄) (primrec₂_addCode.comp h₂ h₅)))

theorem encode_nsmul {n : ℕ} (t : Language.presburger.Term (Empty ⊕ Fin n)) (r : ℕ) :
    encodeTerm (r • t) = mulCode (encodeTerm t) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [presburger.succ_nsmul, encode_add, ih]; rfl

theorem encode_linT (l : Lin k) {n : ℕ} {e : Fin k → Fin n} (he : ∀ i, (e i : ℕ) = i) :
    encodeTerm (linT l e) = linCode l := by
  rw [linT, linCode]
  induction List.finRange k with
  | nil => exact encode_nsmul _ _
  | cons i s ih =>
    rw [List.foldr_cons, List.foldr_cons, encode_add, ih, encode_nsmul, encode_var, he]

theorem encode_litF (a : Lit k) : encodeBoundedFormula (litF a) = litCode a := by
  have he (i : Fin k) : (i.castSucc.castSucc : ℕ) = i := rfl
  rw [litF, encodeBoundedFormula_ex, encodeBoundedFormula_ex, encodeBoundedFormula_equal,
    encode_add, encode_add, encode_linT _ he, encode_linT _ he, encode_nsmul, encode_nsmul,
    encode_var, encode_var]
  rfl

theorem encode_alls : ∀ {n : ℕ} (φ : Language.presburger.BoundedFormula Empty n),
    encodeSentence φ.alls = allCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | n + 1, φ => (encode_alls φ.all).trans (Function.iterate_succ_apply allCode n _).symm

/-- The code of the sentence `P0025.clauseS`, where `d` is the code of the formula. -/
def clauseCode (k : ℕ) (d : ℕ) (c : List (Lit k)) : ℕ :=
  allCode^[k] (impCode d ((c.map litCode).foldr impCode falsumCode))

theorem encode_clauseS (φ : Language.presburger.BoundedFormula Empty k) (c : List (Lit k)) :
    encodeSentence (clauseS φ c) = clauseCode k (encodeBoundedFormula φ) c := by
  have h : encodeBoundedFormula (clauseF c) = (c.map litCode).foldr impCode falsumCode := by
    induction c with
    | nil => rfl
    | cons a c ih => rw [List.map_cons, List.foldr_cons, ← ih, ← encode_litF]; rfl
  rw [clauseS, encode_alls, encodeBoundedFormula_imp, h, clauseCode]

theorem primrec₂_clauseCode : Primrec₂ (clauseCode k) := by
  have h₁ : Primrec fun q : ℕ × List (Lit k) => (q.2.map litCode).foldr impCode falsumCode :=
    Primrec.list_foldr (h := fun _ p => impCode p.1 p.2)
      (Primrec.list_map Primrec.snd (primrec_litCode.comp Primrec.snd).to₂) (Primrec.const _)
        (primrec₂_impCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_iterate (Primrec.const k) (primrec₂_impCode.comp Primrec.fst h₁)
    (primrec_allCode.comp Primrec.snd).to₂

theorem computablePred_comp' {α β : Type*} [Primcodable α] [Primcodable β] {P : β → Prop}
    (hP : ComputablePred P) {f : α → β} (hf : Computable f) : ComputablePred fun a => P (f a) := by
  obtain ⟨inst, h⟩ := hP
  exact ⟨fun a => inst (f a), h.comp hf⟩

theorem computablePred_and {α : Type*} [Primcodable α] {P P' : α → Prop} (hP : ComputablePred P)
    (hP' : ComputablePred P') : ComputablePred fun a => P a ∧ P' a := by
  obtain ⟨_, h⟩ := hP
  obtain ⟨_, h'⟩ := hP'
  exact ⟨inferInstance, (Primrec.and.to_comp.comp h h').of_eq fun a =>
    (Bool.decide_and _ _).symm⟩

/-- **A computable set of clauses.** Let `p` be a computable set of formulas `φ(y, x)` in the
language of addition. There is a computable set `Q` of clauses with the following properties. Every
clause in `Q` follows from a formula in `p`. If every clause in `Q` has a member that is false for a
tuple, then all formulas in `p` are true for this tuple. -/
theorem exists_computable_clauses {m : ℕ} {p : Set (addLang.BoundedFormula (Fin m) 1)}
    (hp : ComputablePred fun c : ℕ => ∃ φ ∈ p, formulaCode φ = c) :
    ∃ Q : ℕ × List (Lit (m + 1)) → Prop, ComputablePred Q ∧
      (∀ c, Q c → ∃ φ ∈ p, ∀ (M : Type u) [PAMinus M], DivStd M → ∀ (b : Fin m → M) (x : M),
        @BoundedFormula.Realize addLang M (@addStructure M (lstr M)) _ _ φ b ![x] →
          ∃ a ∈ c.2, ¬ a.Holds (Fin.append b ![x])) ∧
      ∀ φ ∈ p, ∀ (M : Type u) [PAMinus M], DivStd M → ∀ (b : Fin m → M) (x : M),
        (∀ c, Q c → ∃ a ∈ c.2, ¬ a.Holds (Fin.append b ![x])) →
          @BoundedFormula.Realize addLang M (@addStructure M (lstr M)) _ _ φ b ![x] := by
  obtain ⟨F, hF, hF'⟩ := exists_primrec_trF m
  let T : Language.presburger.Theory := Language.presburger.completeTheory ℕ
  refine ⟨fun c => (∃ φ ∈ p, formulaCode φ = c.1) ∧
    T.consequenceCodes (clauseCode (m + 1) (F c.1) c.2), ?_, ?_, ?_⟩
  · have h₁ : Computable fun c : ℕ × List (Lit (m + 1)) => c.1 := Computable.fst
    have h₂ : Computable fun c : ℕ × List (Lit (m + 1)) => clauseCode (m + 1) (F c.1) c.2 :=
      (primrec₂_clauseCode.comp (hF.comp Primrec.fst) Primrec.snd).to_comp
    exact computablePred_and (computablePred_comp' hp h₁)
      (computablePred_comp' Language.presburger.completeTheory_nat_isDecidable h₂)
  · rintro ⟨u, c⟩ ⟨⟨φ, hφ, rfl⟩, σ, hσ, hσ'⟩
    refine ⟨φ, hφ, fun M _ hM b x hx => ?_⟩
    dsimp only at hσ' ⊢
    rw [← hF', ← encode_clauseS] at hσ'
    have h₁ : ℕ ⊨ clauseS (trF φ) c := encodeSentence_injective hσ' ▸ hσ.realize_sentence ℕ
    exact (models_clauseS _ _).1 (models_of_nat hM h₁) _ ((realize_trF b φ ![x]).2 hx)
  · intro φ hφ M _ hM b x h
    rw [← realize_trF, realize_iff_clauses hM]
    intro c hc
    refine h (formulaCode φ, c) ⟨⟨φ, hφ, rfl⟩, clauseS (trF φ) c, ?_, ?_⟩
    · refine Theory.models_sentence_of_mem (mem_completeTheory.2 ((models_clauseS _ _).2 ?_))
      exact fun z hz => (realize_iff_clauses divStd_nat _ z).1 hz c hc
    · rw [encode_clauseS, hF']

end P0025
