module

public import Formalized.P0025.Sentences.Axioms
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
import PaperLib.ModelTheory.Decidability.EffectiveProof

/-!
# P0025: a theory with constants for definable elements

We add constants `c₀, c₁, c₂, …` to the language `{0, S, +, ·, <}` and consider the theory
`P0025.defTheory`, which says the following.

* The axioms of `PA⁻` are true.
* The element `c₀` is larger than every numeral `S(S(⋯ S(0)))`.
* Let `p` be the code of a formula `φ(x₀, x₁)` of the language `{0, S, +, ·, <}`. If there is some
  `y` with `φ(c₀, y)`, then `cₚ₊₁` is the smallest such `y`. If there is none, then `cₚ₊₁ = 0`. If
  `p` is not the code of such a formula, then `cₚ₊₁ = 0`.

So `cₚ₊₁` is an element that is definable from `c₀`. The theory has a recursively enumerable set of
axioms (`P0025.isRE_defTheory`), and it is satisfiable (`P0025.isSatisfiable_defTheory`), because
every finite part of it is true in `ℕ` if `c₀` is a large number.

In order to avoid substitutions, `φ(c₀, y)` is expressed by `∀ x₀, x₀ = c₀ → φ(x₀, y)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

open Question

/-! ### The language -/

/-- The function symbols of the language `{0, S, +, ·, <}`, and constants `c₀, c₁, c₂, …`. -/
inductive CFunc : ℕ → Type
  | base {n : ℕ} (f : Func n) : CFunc n
  | const (k : ℕ) : CFunc 0

/-- The language `{0, S, +, ·, <}` with additional constants `c₀, c₁, c₂, …`. -/
abbrev langC : Language := ⟨CFunc, Rel⟩

/-- The number of a function symbol. -/
def funcNum : ∀ {n : ℕ}, Func n → ℕ
  | _, .zero => 0
  | _, .succ => 1
  | _, .add => 2
  | _, .mul => 3

/-- The number of a function symbol or of a constant. -/
def cfuncNum : ∀ {n : ℕ}, CFunc n → ℕ
  | _, .base f => funcNum f
  | _, .const k => k + 4

theorem funcNum_injective {n : ℕ} : Function.Injective (funcNum (n := n)) := by
  intro f g h
  cases f <;> cases g <;> first | rfl | cases h

theorem funcNum_lt {n : ℕ} (f : Func n) : funcNum f < 4 := by cases f <;> decide

theorem cfuncNum_injective {n : ℕ} : Function.Injective (cfuncNum (n := n)) := by
  intro f g h
  cases f with
  | base f =>
    cases g with
    | base g => exact congrArg CFunc.base (funcNum_injective h)
    | const k =>
      have h₁ := funcNum_lt f
      simp only [cfuncNum] at h
      omega
  | const k =>
    cases g with
    | base g =>
      have h₁ := funcNum_lt g
      simp only [cfuncNum] at h
      omega
    | const l =>
      simp only [cfuncNum, Nat.add_right_cancel_iff] at h
      rw [h]

theorem rel_eq {n : ℕ} (r r' : Rel n) : r = r' := by
  cases r
  cases r'
  rfl

theorem exists_funcNum_iff (p : ℕ × ℕ) : (∃ f : Func p.1, funcNum f = p.2) ↔
    (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ (p.2 = 2 ∨ p.2 = 3)) := by
  obtain ⟨n, k⟩ := p
  constructor
  · rintro ⟨f, h⟩
    dsimp only at f h ⊢
    subst h
    cases f <;> simp [funcNum]
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂ | h₂⟩) <;> dsimp only at h₁ h₂ <;> subst h₁ h₂
    exacts [⟨.zero, rfl⟩, ⟨.succ, rfl⟩, ⟨.add, rfl⟩, ⟨.mul, rfl⟩]

theorem primrecPred_funcNum : PrimrecPred fun p : ℕ × ℕ => ∃ f : Func p.1, funcNum f = p.2 := by
  have h₁ (k : ℕ) : PrimrecPred fun p : ℕ × ℕ => p.1 = k :=
    Primrec.eq.comp Primrec.fst (Primrec.const k)
  have h₂ (k : ℕ) : PrimrecPred fun p : ℕ × ℕ => p.2 = k :=
    Primrec.eq.comp Primrec.snd (Primrec.const k)
  exact (((h₁ 0).and (h₂ 0)).or (((h₁ 1).and (h₂ 1)).or ((h₁ 2).and ((h₂ 2).or (h₂ 3))))).of_eq
    fun p => (exists_funcNum_iff p).symm

theorem primrecPred_relNum : PrimrecPred fun p : ℕ × ℕ => ∃ _ : Rel p.1, 0 = p.2 := by
  refine ((Primrec.eq.comp Primrec.fst (Primrec.const 2)).and
    (Primrec.eq.comp Primrec.snd (Primrec.const 0))).of_eq fun p => ?_
  obtain ⟨n, k⟩ := p
  constructor
  · rintro ⟨h₁, h₂⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    exact ⟨.lt, rfl⟩
  · rintro ⟨r, h⟩
    cases r
    exact ⟨rfl, h.symm⟩

instance : ComputableLanguage lang where
  encodeFunc := funcNum
  encodeFunc_injective h := funcNum_injective h
  encodeRel _ := 0
  encodeRel_injective _ := rel_eq _ _
  computablePred_funcRange := primrecPred_funcNum.computablePred
  computablePred_relRange := primrecPred_relNum.computablePred

instance : ComputableLanguage langC where
  encodeFunc := cfuncNum
  encodeFunc_injective h := cfuncNum_injective h
  encodeRel _ := 0
  encodeRel_injective _ := rel_eq _ _
  computablePred_funcRange := by
    refine ((primrecPred_funcNum.or ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
      (Primrec.nat_le.comp (Primrec.const 4) Primrec.snd))).of_eq fun p => ?_).computablePred
    obtain ⟨n, k⟩ := p
    constructor
    · rintro (⟨f, h⟩ | ⟨h₁, h₂⟩)
      · exact ⟨.base f, h⟩
      · dsimp only at h₁ h₂
        subst h₁
        exact ⟨.const (k - 4), by rw [cfuncNum]; exact Nat.sub_add_cancel h₂⟩
    · rintro ⟨f, h⟩
      cases f with
      | base f => exact .inl ⟨f, h⟩
      | const l => exact .inr ⟨rfl, h ▸ Nat.le_add_left 4 l⟩
  computablePred_relRange := primrecPred_relNum.computablePred

/-- The symbols of the language `{0, S, +, ·, <}` are symbols of the larger language. -/
def liftC : lang →ᴸ langC where
  onFunction _ f := .base f
  onRelation _ r := r

theorem encodeTerm_lift {α : Type*} [Encodable α] (t : lang.Term α) :
    encodeTerm (liftC.onTerm t) = encodeTerm t := by
  induction t with
  | var a => rfl
  | @func n f ts ih =>
    rw [LHom.onTerm, encodeTerm_func, encodeTerm_func]
    exact congrArg (fun l : List ℕ => funcCode n (funcNum f) (Encodable.encode l))
      (congrArg List.ofFn (funext ih))

/-- The code of a formula does not change if we consider it as a formula of the larger language. -/
theorem encodeBoundedFormula_lift {n : ℕ} (φ : lang.BoundedFormula Empty n) :
    encodeBoundedFormula (liftC.onBoundedFormula φ) = encodeBoundedFormula φ := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    rw [LHom.onBoundedFormula, encodeBoundedFormula_equal]
    refine (encodeBoundedFormula_bdEqual _ _).trans ?_
    rw [encodeTerm_lift, encodeTerm_lift]
  | @rel n l R ts =>
    rw [LHom.onBoundedFormula, encodeBoundedFormula_rel]
    refine (encodeBoundedFormula_rel _ _).trans ?_
    exact congrArg (fun s : List ℕ => relCode l 0 (Encodable.encode s))
      (congrArg List.ofFn (funext fun i => encodeTerm_lift (ts i)))
  | imp φ ψ h h' =>
    rw [LHom.onBoundedFormula, encodeBoundedFormula_imp, encodeBoundedFormula_imp, h, h']
  | all φ h =>
    rw [LHom.onBoundedFormula, encodeBoundedFormula_all, encodeBoundedFormula_all, h]

/-! ### The axioms -/

/-- The constant `cₖ`. -/
def cT {n : ℕ} (k : ℕ) : langC.Term (Empty ⊕ Fin n) := .func (.const k) ![]

/-- The numeral `S(S(⋯ S(0)))` for the number `k`. -/
def numT {n : ℕ} (k : ℕ) : langC.Term (Empty ⊕ Fin n) :=
  Nat.rec (.func (.base .zero) ![]) (fun _ t => .func (.base .succ) ![t]) k

/-- The variable with the number `i`. -/
abbrev xT {n : ℕ} (i : Fin n) : langC.Term (Empty ⊕ Fin n) := .var (.inr i)

/-- The formula `s < t`. -/
def ltC {n : ℕ} (s t : langC.Term (Empty ⊕ Fin n)) : langC.BoundedFormula Empty n :=
  .rel Rel.lt ![s, t]

/-- The axiom which says that `c₀` is larger than the numeral for `k`. -/
def axLarge (k : ℕ) : langC.Sentence := ltC (n := 0) (numT k) (cT 0)

/-- The axiom which says that `φ(c₀, cₚ₊₁)` is true if there is some `y` with `φ(c₀, y)`. -/
def axHolds (p : ℕ) (φ : langC.BoundedFormula Empty 2) : langC.Sentence :=
  ((BoundedFormula.equal (xT 0) (cT 0)).imp ((φ.ex).imp
    ((BoundedFormula.equal (xT 1) (cT (p + 1))).imp φ).all) :
      langC.BoundedFormula Empty 1).all

/-- The axiom which says that `φ(c₀, y)` is false for all `y < cₚ₊₁`. -/
def axLeast (p : ℕ) (φ : langC.BoundedFormula Empty 2) : langC.Sentence :=
  ((BoundedFormula.equal (xT 0) (cT 0)).imp ((ltC (xT 1) (cT (p + 1))).imp φ.not).all :
    langC.BoundedFormula Empty 1).all

/-- The axiom which says that `cₚ₊₁ = 0` if there is no `y` with `φ(c₀, y)`. -/
def axZero (p : ℕ) (φ : langC.BoundedFormula Empty 2) : langC.Sentence :=
  ((BoundedFormula.equal (xT 0) (cT 0)).imp ((φ.ex).not.imp
    (BoundedFormula.equal (cT (p + 1)) (numT 0))) : langC.BoundedFormula Empty 1).all

/-- A sentence that is always true. -/
def axTrue : langC.Sentence := (⊥ : langC.BoundedFormula Empty 0).not

/-! ### The codes of the axioms -/

/-- The code of the constant `cₖ`. -/
def cCode (k : ℕ) : ℕ := funcCode 0 (k + 4) (Encodable.encode ([] : List ℕ))

/-- The code of the numeral for `k`. -/
def numCode (k : ℕ) : ℕ :=
  Nat.rec (funcCode 0 0 (Encodable.encode ([] : List ℕ)))
    (fun _ t => funcCode 1 1 (Encodable.encode [t])) k

theorem encode_cT {n : ℕ} (k : ℕ) : encodeTerm (cT (n := n) k) = cCode k := by
  rw [cT, encodeTerm_func, List.ofFn_zero]
  rfl

theorem encode_numT {n : ℕ} (k : ℕ) : encodeTerm (numT (n := n) k) = numCode k := by
  induction k with
  | zero =>
    change encodeTerm (Term.func _ _) = _
    rw [encodeTerm_func, List.ofFn_zero]
    rfl
  | succ k ih =>
    change encodeTerm (Term.func (CFunc.base Func.succ) ![numT k]) = _
    rw [encodeTerm_func]
    change funcCode 1 1 (Encodable.encode [encodeTerm (numT (n := n) k)]) = _
    rw [ih]
    rfl

theorem encode_equal {n : ℕ} (s t : langC.Term (Empty ⊕ Fin n)) :
    encodeBoundedFormula (BoundedFormula.equal s t) = equalCode (encodeTerm s) (encodeTerm t) :=
  encodeBoundedFormula_equal _ _

theorem encode_ltC {n : ℕ} (s t : langC.Term (Empty ⊕ Fin n)) :
    encodeBoundedFormula (ltC s t) =
      relCode 2 0 (Encodable.encode [encodeTerm s, encodeTerm t]) := by
  rw [ltC, encodeBoundedFormula_rel]
  rfl

/-- The code of the variable `xᵢ`. -/
def xCode (n : ℕ) (i : Fin n) : ℕ := encodeTerm (xT i)

theorem primrec_cCode : Primrec cCode :=
  primrec_funcCode.comp (((Primrec.const 0).pair (Primrec.nat_add.comp Primrec.id
    (Primrec.const 4))).pair (Primrec.const _))

theorem primrec_numCode : Primrec numCode := by
  refine Primrec.nat_rec₁ (f := fun _ t => funcCode 1 1 (Encodable.encode [t])) _ ?_
  exact primrec_funcCode.comp ((Primrec.const (1, 1)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))

theorem primrec_ltCode {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun p => relCode 2 0 (Encodable.encode [f p, g p]) :=
  primrec_relCode.comp ((Primrec.const (2, 0)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const [])))))

theorem primrec_axLarge : Primrec fun k => encodeSentence (axLarge k) := by
  refine (primrec_ltCode primrec_numCode (Primrec.const (cCode 0))).of_eq fun k => ?_
  exact ((encode_ltC _ _).trans (by rw [encode_numT, encode_cT])).symm

/-- The formula with the code `p`, as a formula of the larger language. -/
noncomputable def fmlOfCode {p : ℕ} (h : isBoundedFormulaCode lang 2 p) :
    langC.BoundedFormula Empty 2 := liftC.onBoundedFormula h.choose

theorem encode_fmlOfCode {p : ℕ} (h : isBoundedFormulaCode lang 2 p) :
    encodeBoundedFormula (fmlOfCode h) = p :=
  (encodeBoundedFormula_lift _).trans h.choose_spec

open Classical in
/-- The axiom `P0025.axHolds` for the formula with the code `p`, if `p` is a code. -/
noncomputable def defHolds (p : ℕ) : langC.Sentence :=
  if h : isBoundedFormulaCode lang 2 p then axHolds p (fmlOfCode h) else axTrue

open Classical in
/-- The axiom `P0025.axLeast` for the formula with the code `p`, if `p` is a code. -/
noncomputable def defLeast (p : ℕ) : langC.Sentence :=
  if h : isBoundedFormulaCode lang 2 p then axLeast p (fmlOfCode h) else axTrue

open Classical in
/-- The axiom `P0025.axZero` for the formula with the code `p`, if `p` is a code. Otherwise the
axiom says that `cₚ₊₁ = 0`. -/
noncomputable def defZero (p : ℕ) : langC.Sentence :=
  if h : isBoundedFormulaCode lang 2 p then axZero p (fmlOfCode h) else
    BoundedFormula.equal (n := 0) (cT (p + 1)) (numT 0)

/-- A sentence that is defined by cases on whether `p` is the code of a formula has a computable
code if this is true for both cases. -/
theorem computable_encode_of_cases {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g)
    {F : ℕ → langC.Sentence}
    (h₁ : ∀ p, isBoundedFormulaCode lang 2 p → encodeSentence (F p) = f p)
    (h₂ : ∀ p, ¬ isBoundedFormulaCode lang 2 p → encodeSentence (F p) = g p) :
    Computable fun p => encodeSentence (F p) := by
  obtain ⟨inst, hdec⟩ := computablePred_isBoundedFormulaCode lang
  refine (Computable.cond (hdec.comp ((Computable.const 2).pair Computable.id)) hf.to_comp
    hg.to_comp).of_eq fun p => ?_
  by_cases h : isBoundedFormulaCode lang 2 p
  · exact (congrArg (fun b => bif b then f p else g p)
      (@decide_eq_true _ (inst (2, p)) h)).trans (h₁ p h).symm
  · exact (congrArg (fun b => bif b then f p else g p)
      (@decide_eq_false _ (inst (2, p)) h)).trans (h₂ p h).symm

theorem primrec_eqCode : Primrec fun p => equalCode (xCode 2 1) (cCode (p + 1)) :=
  primrec₂_equalCode.comp (Primrec.const _) (primrec_cCode.comp Primrec.succ)

theorem computable_encode_defHolds : Computable fun p => encodeSentence (defHolds p) := by
  refine computable_encode_of_cases (primrec_allCode.comp (primrec₂_impCode.comp
    (Primrec.const (equalCode (xCode 1 0) (cCode 0))) (primrec₂_impCode.comp primrec_exCode
      (primrec_allCode.comp (primrec₂_impCode.comp primrec_eqCode Primrec.id)))))
        (Primrec.const (encodeSentence axTrue)) (fun p h => ?_) fun p h => ?_
  · rw [defHolds, dite_eq_left h]
    change encodeBoundedFormula (axHolds p (fmlOfCode h)) = _
    simp only [axHolds, encodeBoundedFormula_all, encodeBoundedFormula_imp,
      encodeBoundedFormula_ex, encode_equal, encode_cT, encode_fmlOfCode, xCode, id]
  · rw [defHolds, dite_eq_right h]

theorem computable_encode_defLeast : Computable fun p => encodeSentence (defLeast p) := by
  refine computable_encode_of_cases (primrec_allCode.comp (primrec₂_impCode.comp
    (Primrec.const (equalCode (xCode 1 0) (cCode 0))) (primrec_allCode.comp
      (primrec₂_impCode.comp (primrec_ltCode (Primrec.const (xCode 2 1))
        (primrec_cCode.comp Primrec.succ)) (primrec_negCode.comp Primrec.id)))))
          (Primrec.const (encodeSentence axTrue)) (fun p h => ?_) fun p h => ?_
  · rw [defLeast, dite_eq_left h]
    change encodeBoundedFormula (axLeast p (fmlOfCode h)) = _
    simp only [axLeast, encodeBoundedFormula_all, encodeBoundedFormula_imp,
      encodeBoundedFormula_not, encode_equal, encode_ltC, encode_cT, encode_fmlOfCode, xCode, id]
  · rw [defLeast, dite_eq_right h]

theorem computable_encode_defZero : Computable fun p => encodeSentence (defZero p) := by
  have hz : Primrec fun p => equalCode (cCode (p + 1)) (numCode 0) :=
    primrec₂_equalCode.comp (primrec_cCode.comp Primrec.succ) (Primrec.const _)
  refine computable_encode_of_cases (primrec_allCode.comp (primrec₂_impCode.comp
    (Primrec.const (equalCode (xCode 1 0) (cCode 0))) (primrec₂_impCode.comp
      (primrec_negCode.comp primrec_exCode) hz))) hz (fun p h => ?_) fun p h => ?_
  · rw [defZero, dite_eq_left h]
    change encodeBoundedFormula (axZero p (fmlOfCode h)) = _
    simp only [axZero, encodeBoundedFormula_all, encodeBoundedFormula_imp,
      encodeBoundedFormula_not, encodeBoundedFormula_ex, encode_equal, encode_cT, encode_numT,
      encode_fmlOfCode, xCode]
  · rw [defZero, dite_eq_right h]
    change encodeBoundedFormula (BoundedFormula.equal _ _) = _
    rw [encode_equal, encode_cT, encode_numT]

/-- The axioms that do not mention the numerals. -/
noncomputable def baseTheory : langC.Theory :=
  Set.range (fun i => liftC.onSentence (paSentence i)) ∪
    (Set.range defHolds ∪ (Set.range defLeast ∪ Set.range defZero))

/-- The theory with constants for definable elements. -/
noncomputable def defTheory : langC.Theory := baseTheory ∪ Set.range axLarge

theorem isRE_defTheory : defTheory.IsRE := by
  have hfin : (Set.range fun i => liftC.onSentence (paSentence i)).Finite := by
    refine ((Set.finite_Iic 17).image fun i => liftC.onSentence (paSentence i)).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ≤ 17
    · exact ⟨i, hi, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 17 := ⟨i - 17, by omega⟩
      exact ⟨17, Set.mem_Iic.2 le_rfl, rfl⟩
  exact ((Theory.IsRE.of_finite hfin).union ((Theory.IsRE.of_computable_range
    computable_encode_defHolds).union ((Theory.IsRE.of_computable_range
      computable_encode_defLeast).union (Theory.IsRE.of_computable_range
        computable_encode_defZero)))).union
          (Theory.IsRE.of_computable_range primrec_axLarge.to_comp)

end P0025
