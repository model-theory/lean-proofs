module

public import Formalized.P0025.Addition.Presburger
public import Formalized.P0025.Dichotomy.Defs
public import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability

/-!
# P0025: formulas in the language of addition and their codes

We translate formulas `φ(y₀, …, yₘ₋₁, x₀, …, xₙ₋₁)` in the language with the single symbol `+` into
formulas of the language `{0, 1, +}` with the free variables `z₀, …, zₘ₊ₙ₋₁` (`P0025.trF`). The
translation is computable on the level of Gödel numbers (`P0025.exists_primrec_trF`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0025

open Question

/-! ### The translation -/

/-- The translation of terms. -/
def trT {m n : ℕ} : addLang.Term (Fin m ⊕ Fin n) →
    Language.presburger.Term (Empty ⊕ Fin (m + n))
  | .var (.inl i) => .var (.inr (Fin.castAdd n i))
  | .var (.inr j) => .var (.inr (Fin.natAdd m j))
  | .func .add t => trT (t 0) + trT (t 1)

/-- The translation of formulas. -/
def trF {m : ℕ} : {n : ℕ} → addLang.BoundedFormula (Fin m) n →
    Language.presburger.BoundedFormula Empty (m + n)
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (trT t₁) (trT t₂)
  | _, .rel R _ => nomatch R
  | _, .imp φ ψ => .imp (trF φ) (trF ψ)
  | n, .all φ => BoundedFormula.all (n := m + n) (trF (m := m) (n := n + 1) φ)

section

variable {M : Type u} [PAMinus M] {m : ℕ}

theorem realize_trT {n : ℕ} (b : Fin m → M) (x : Fin n → M) (t : addLang.Term (Fin m ⊕ Fin n)) :
    (trT t).realize (Sum.elim default (Fin.append b x)) =
      @Term.realize addLang M (@addStructure M (lstr M)) _ (Sum.elim b x) t := by
  induction t with
  | var a =>
    rcases a with i | j
    · exact Fin.append_left b x i
    · exact Fin.append_right b x j
  | func f t h =>
    cases f with
    | add =>
      rw [trT, presburger.realize_add, h, h]
      rfl

/-- The translation does not change the meaning of a formula. -/
theorem realize_trF (b : Fin m → M) {n : ℕ} (φ : addLang.BoundedFormula (Fin m) n) :
    ∀ x : Fin n → M, (trF φ).Realize default (Fin.append b x) ↔
      @BoundedFormula.Realize addLang M (@addStructure M (lstr M)) _ _ φ b x := by
  induction φ with
  | falsum => exact fun x => Iff.rfl
  | equal t₁ t₂ =>
    intro x
    change (trT t₁).realize _ = (trT t₂).realize _ ↔ _
    rw [realize_trT, realize_trT]
    rfl
  | rel R _ => exact R.elim
  | imp φ ψ h h' => exact fun x => imp_congr (h x) (h' x)
  | all φ h =>
    intro x
    refine forall_congr' fun a => ?_
    have h₁ : (Fin.snoc (Fin.append b x) a : Fin (m + _ + 1) → M) =
        Fin.append b (Fin.snoc x a) := (Fin.append_snoc b x a).symm
    rw [h₁]
    exact h _

end

/-! ### Recursion on codes -/

/-- The function that is given by the recursion `F(c) = G(c, [F(0), …, F(c - 1)])`. -/
def recOn (G : ℕ → List ℕ → ℕ) (c : ℕ) : ℕ :=
  G c ((List.range c).attach.map fun i => recOn G i.1)
termination_by c
decreasing_by exact List.mem_range.1 i.2

theorem recOn_eq (G : ℕ → List ℕ → ℕ) (c : ℕ) :
    recOn G c = G c ((List.range c).map (recOn G)) := by
  rw [recOn]
  exact congrArg (G c) List.attach_map_val

theorem primrec_recOn {G : ℕ → List ℕ → ℕ} (hG : Primrec₂ G) : Primrec (recOn G) := by
  have h : Primrec₂ fun (_ : Unit) c => recOn G c := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => some (G l.length l)) ?_ fun _ c => ?_
    · exact Primrec.option_some.comp (hG.comp (Primrec.list_length.comp Primrec.snd) Primrec.snd)
    · rw [List.length_map, List.length_range]
      exact congrArg some (recOn_eq G c).symm
  exact h.comp (Primrec.const ()) Primrec.id

theorem lt_pair (k x : ℕ) : x < Nat.pair (k + 1) x := by
  unfold Nat.pair
  split
  · nlinarith
  · nlinarith

theorem getD_range (F : ℕ → ℕ) {c i : ℕ} (h : i < c) : ((List.range c).map F).getD i 0 = F i := by
  simp [List.getD, h]

/-! ### The codes -/

/-- The code of the variable `zᵢ`. -/
def varNum (i : ℕ) : ℕ := varCode (2 * i + 1)

/-- The number of the symbol `+`. -/
def addNum : ℕ := ComputableLanguage.encodeFunc (L := Language.presburger) (n := 2)
  presburgerFunc.add

/-- The code of a sum. -/
def addCode (a b : ℕ) : ℕ := funcCode 2 addNum (Encodable.encode [a, b])

theorem primrec_varNum : Primrec varNum :=
  primrec_varCode.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id))

theorem primrec₂_addCode : Primrec₂ addCode :=
  primrec_funcCode.comp ((Primrec.const (2, addNum)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp Primrec.fst (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))

theorem encode_var {k : ℕ} (i : Fin k) :
    encodeTerm (.var (.inr i) : Language.presburger.Term (Empty ⊕ Fin k)) = varNum i := by
  rw [encodeTerm_var, Encodable.encode_inr]
  rfl

theorem encode_add {k : ℕ} (s t : Language.presburger.Term (Empty ⊕ Fin k)) :
    encodeTerm (s + t) = addCode (encodeTerm s) (encodeTerm t) :=
  (encodeTerm_func (L := Language.presburger) (n := 2) presburgerFunc.add ![s, t]).trans rfl

/-- The recursion for the codes of terms. -/
def stepT (m c : ℕ) (l : List ℕ) : ℕ :=
  if c.unpair.1 = 0 then varNum c.unpair.2 else
    if c.unpair.1 = 1 then varNum (m + c.unpair.2) else
      addCode (l.getD c.unpair.2.unpair.1 0) (l.getD c.unpair.2.unpair.2 0)

/-- The recursion for the codes of formulas. -/
def stepF (T : ℕ → ℕ) (c : ℕ) (l : List ℕ) : ℕ :=
  if c.unpair.1 = 0 then falsumCode else
    if c.unpair.1 = 1 then equalCode (T c.unpair.2.unpair.1) (T c.unpair.2.unpair.2) else
      if c.unpair.1 = 2 then
        impCode (l.getD c.unpair.2.unpair.1 0) (l.getD c.unpair.2.unpair.2 0) else
          allCode (l.getD c.unpair.2 0)

theorem primrec_stepT (m : ℕ) : Primrec₂ (stepT m) := by
  have h₁ : Primrec fun p : ℕ × List ℕ => p.1.unpair := Primrec.unpair.comp Primrec.fst
  have h₂ : Primrec fun p : ℕ × List ℕ => p.1.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp h₁)
  have hk (k : ℕ) : PrimrecPred fun p : ℕ × List ℕ => p.1.unpair.1 = k :=
    Primrec.eq.comp (Primrec.fst.comp h₁) (Primrec.const k)
  exact Primrec.ite (hk 0) (primrec_varNum.comp (Primrec.snd.comp h₁)) (Primrec.ite (hk 1)
    (primrec_varNum.comp (Primrec.nat_add.comp (Primrec.const m) (Primrec.snd.comp h₁)))
      (primrec₂_addCode.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.fst.comp h₂))
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp h₂))))

theorem primrec_stepF {T : ℕ → ℕ} (hT : Primrec T) : Primrec₂ (stepF T) := by
  have h₁ : Primrec fun p : ℕ × List ℕ => p.1.unpair := Primrec.unpair.comp Primrec.fst
  have h₂ : Primrec fun p : ℕ × List ℕ => p.1.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp h₁)
  have hk (k : ℕ) : PrimrecPred fun p : ℕ × List ℕ => p.1.unpair.1 = k :=
    Primrec.eq.comp (Primrec.fst.comp h₁) (Primrec.const k)
  exact Primrec.ite (hk 0) (Primrec.const _) (Primrec.ite (hk 1)
    (primrec₂_equalCode.comp (hT.comp (Primrec.fst.comp h₂)) (hT.comp (Primrec.snd.comp h₂)))
      (Primrec.ite (hk 2) (primrec₂_impCode.comp
        ((Primrec.list_getD 0).comp Primrec.snd (Primrec.fst.comp h₂))
          ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp h₂)))
            (primrec_allCode.comp ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp h₁)))))

theorem encode_trT {m n : ℕ} (t : addLang.Term (Fin m ⊕ Fin n)) :
    encodeTerm (trT t) = recOn (stepT m) (termCode t) := by
  induction t with
  | var a =>
    rcases a with i | j
    · rw [trT, encode_var, recOn_eq, termCode, stepT, Nat.unpair_pair, ite_eq_left rfl]
      rfl
    · rw [trT, encode_var, recOn_eq, termCode, stepT, Nat.unpair_pair, ite_eq_right one_ne_zero,
        ite_eq_left rfl]
      rfl
  | func f t h =>
    cases f with
    | add =>
      have h₁ := lt_pair 1 (Nat.pair (termCode (t 0)) (termCode (t 1)))
      rw [trT, encode_add, h, h, recOn_eq (stepT m) (termCode (.func .add t)), termCode, stepT,
        Nat.unpair_pair,
        ite_eq_right two_ne_zero, ite_eq_right (show ¬ 2 = 1 by decide), Nat.unpair_pair,
        getD_range _ ((Nat.left_le_pair _ _).trans_lt h₁),
        getD_range _ ((Nat.right_le_pair _ _).trans_lt h₁)]

theorem encode_trF {m n : ℕ} (φ : addLang.BoundedFormula (Fin m) n) :
    encodeBoundedFormula (trF φ) = recOn (stepF (recOn (stepT m))) (formulaCode φ) := by
  induction φ with
  | falsum =>
    rw [trF, recOn_eq, formulaCode, stepF, Nat.unpair_pair, ite_eq_left rfl]
    rfl
  | equal t₁ t₂ =>
    rw [trF, recOn_eq, formulaCode, stepF, Nat.unpair_pair, ite_eq_right one_ne_zero,
      ite_eq_left rfl, Nat.unpair_pair, encodeBoundedFormula_equal, encode_trT, encode_trT]
  | rel R _ => exact R.elim
  | imp φ ψ h h' =>
    have h₁ := lt_pair 1 (Nat.pair (formulaCode φ) (formulaCode ψ))
    rw [trF, encodeBoundedFormula_imp, h, h', recOn_eq (stepF _) (formulaCode (.imp φ ψ)),
      formulaCode, stepF, Nat.unpair_pair, ite_eq_right two_ne_zero,
      ite_eq_right (show ¬ 2 = 1 by decide), ite_eq_left rfl, Nat.unpair_pair,
      getD_range _ ((Nat.left_le_pair _ _).trans_lt h₁),
      getD_range _ ((Nat.right_le_pair _ _).trans_lt h₁)]
  | all φ h =>
    rw [trF, encodeBoundedFormula_all, h, recOn_eq (stepF _) (formulaCode (.all φ)), formulaCode,
      stepF, Nat.unpair_pair, ite_eq_right (show ¬ 3 = 0 by decide),
      ite_eq_right (show ¬ 3 = 1 by decide), ite_eq_right (show ¬ 3 = 2 by decide),
      getD_range _ (lt_pair 2 _)]

/-- The code of the translation can be computed from the code of the formula. -/
theorem exists_primrec_trF (m : ℕ) : ∃ F : ℕ → ℕ, Primrec F ∧
    ∀ {n : ℕ} (φ : addLang.BoundedFormula (Fin m) n),
      encodeBoundedFormula (trF φ) = F (formulaCode φ) :=
  ⟨_, primrec_recOn (primrec_stepF (primrec_recOn (primrec_stepT m))), encode_trF⟩

end P0025
