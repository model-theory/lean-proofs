module

public import Formalized.P0025.Degrees.Definable
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
import Formalized.P0025.Degrees.Completion
import Formalized.P0025.Degrees.Quotient
import TauCeti.Computability.RecursiveIn

/-!
# P0025: models of `IE₁⁻` from oracles of PA degree

If `B` is of PA degree, then there is a nonstandard model of `IE₁⁻` with the universe `ℕ` such
that the operations and the order are computable from `B` (`P0025.exists_model_of_isPADegree`).

We take a model `N` of the theory with constants for definable elements such that the set of all
sentences that are true in `N` is computable from `B`. The values of the constants form the model
that we want. An element is given by the number of a constant. Then equality and order are
computable from `B`, and the sum of two elements is found by a search.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025

open Question

/-- The formula `cₖ = f(c_a, c_b)`. -/
def opSentence (f : Func 2) (a b k : ℕ) : langC.Sentence :=
  BoundedFormula.equal (n := 0) (.func (.base f) ![cT a, cT b]) (cT k)

/-- The formula `cₖ = S(c_a)`. -/
def succSentence (a k : ℕ) : langC.Sentence :=
  BoundedFormula.equal (n := 0) (.func (.base .succ) ![cT a]) (cT k)

theorem encode_opSentence (f : Func 2) (a b k : ℕ) : encodeSentence (opSentence f a b k) =
    equalCode (funcCode 2 (funcNum f) (Encodable.encode [cCode a, cCode b])) (cCode k) := by
  change encodeBoundedFormula (BoundedFormula.equal _ _) = _
  rw [encode_equal, encode_cT, encodeTerm_func]
  refine congrArg (fun l : List ℕ => equalCode (funcCode 2 (funcNum f) (Encodable.encode l)) _) ?_
  change [encodeTerm (cT (n := 0) a), encodeTerm (cT (n := 0) b)] = _
  rw [encode_cT, encode_cT]

theorem encode_succSentence (a k : ℕ) : encodeSentence (succSentence a k) =
    equalCode (funcCode 1 1 (Encodable.encode [cCode a])) (cCode k) := by
  change encodeBoundedFormula (BoundedFormula.equal _ _) = _
  rw [encode_equal, encode_cT, encodeTerm_func]
  refine congrArg (fun l : List ℕ => equalCode (funcCode 1 1 (Encodable.encode l)) _) ?_
  change [encodeTerm (cT (n := 0) a)] = _
  rw [encode_cT]

theorem primrec_opSentence (f : Func 2) :
    Primrec fun p : (ℕ × ℕ) × ℕ => encodeSentence (opSentence f p.1.1 p.1.2 p.2) := by
  refine (primrec₂_equalCode.comp (primrec_funcCode.comp ((Primrec.const (2, funcNum f)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp (primrec_cCode.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp (primrec_cCode.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const [])))))) (primrec_cCode.comp Primrec.snd)).of_eq fun p => ?_
  exact (encode_opSentence f _ _ _).symm

theorem primrec_succSentence : Primrec fun p : ℕ × ℕ => encodeSentence (succSentence p.1 p.2) := by
  refine (primrec₂_equalCode.comp (primrec_funcCode.comp ((Primrec.const (1, 1)).pair
    (Primrec.encode.comp (Primrec.list_cons.comp (primrec_cCode.comp Primrec.fst)
      (Primrec.const []))))) (primrec_cCode.comp Primrec.snd)).of_eq fun p => ?_
  exact (encode_succSentence _ _).symm

theorem primrec_eqSentence : Primrec fun p : ℕ × ℕ =>
    encodeSentence (BoundedFormula.equal (n := 0) (cT p.1) (cT p.2) : langC.Sentence) := by
  refine (primrec₂_equalCode.comp (primrec_cCode.comp Primrec.fst)
    (primrec_cCode.comp Primrec.snd)).of_eq fun p => ?_
  exact ((encode_equal _ _).trans (by rw [encode_cT, encode_cT])).symm

theorem primrec_ltSentence : Primrec fun p : ℕ × ℕ =>
    encodeSentence (ltC (n := 0) (cT p.1) (cT p.2) : langC.Sentence) := by
  refine (primrec_relCode.comp ((Primrec.const (2, 0)).pair (Primrec.encode.comp
    (Primrec.list_cons.comp (primrec_cCode.comp Primrec.fst) (Primrec.list_cons.comp
      (primrec_cCode.comp Primrec.snd) (Primrec.const [])))))).of_eq fun p => ?_
  exact ((encode_ltC _ _).trans (by rw [encode_cT, encode_cT])).symm

section

variable {N : Type} [langC.Structure N]

theorem models_opSentence (f : Func 2) (a b k : ℕ) : N ⊨ opSentence f a b k ↔
    @funMap lang N (baseStr N) 2 f ![con N a, con N b] = con N k := by
  change funMap (L := langC) (CFunc.base f) (fun i => (![cT a, cT b] i).realize _) =
    (cT k).realize _ ↔ _
  have h : (fun i => (![cT (n := 0) a, cT b] i).realize (Sum.elim default default)) =
      ![con N a, con N b] := by
    funext i
    fin_cases i <;> exact realize_cT _ _
  rw [realize_cT, h]
  rfl

theorem models_succSentence (a k : ℕ) : N ⊨ succSentence a k ↔
    @opSucc N (baseStr N) (con N a) = con N k := by
  change funMap (L := langC) (CFunc.base Func.succ) (fun i => (![cT a] i).realize _) =
    (cT k).realize _ ↔ _
  have h : (fun i => (![cT (n := 0) a] i).realize (Sum.elim default default)) = ![con N a] := by
    funext i
    fin_cases i
    exact realize_cT _ _
  rw [realize_cT, h]
  rfl

theorem models_eqSentence (a b : ℕ) :
    N ⊨ (BoundedFormula.equal (n := 0) (cT a) (cT b) : langC.Sentence) ↔ con N a = con N b := by
  change (cT a).realize _ = (cT b).realize _ ↔ _
  rw [realize_cT, realize_cT]

theorem models_ltSentence (a b : ℕ) : N ⊨ (ltC (n := 0) (cT a) (cT b) : langC.Sentence) ↔
    @opLt N (baseStr N) (con N a) (con N b) := by
  refine (realize_ltC _ _ _).trans ?_
  rw [realize_cT, realize_cT]

end

/-- **Models of `IE₁⁻` from oracles of PA degree.** If `B` is of PA degree, then there is a
nonstandard model of `IE₁⁻` that is computable from `B`. -/
theorem exists_model_of_isPADegree {B : Set ℕ} (hB : IsPADegree B) :
    ∃ (M : Type) (_ : lang.Structure M) (e : M ≃ ℕ),
      IsModelIE₁Minus M ∧ IsNonstandard M ∧ ComputableFrom e B := by
  classical
  obtain ⟨f, hf, N, _, hN, hfN⟩ := exists_complete_model isRE_defTheory isSatisfiable_defTheory hB
  let _ := baseStr N
  let q : ℕ → defElem hN := fun k => ⟨con N k, k, rfl⟩
  have hq : Function.Surjective q := fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩
  have hns := isNonstandard_defElem hN
  have hM := isModelIE₁Minus_defElem hN
  have hinf : Infinite (defElem hN) := by
    obtain ⟨i, _⟩ := exists_paMinus hM.paMinus
    exact Infinite.of_injective _ (Nat.cast_injective (R := defElem hN))
  -- truth of a sentence
  have hdec {α : Type} [Primcodable α] {σ : α → langC.Sentence}
      (hσ : Primrec fun a => encodeSentence (σ a)) {P : α → Prop} [DecidablePred P]
      (h : ∀ a, N ⊨ σ a ↔ P a) : ComputableIn (oracle B) fun a => decide (P a) := by
    refine (congrArg (ComputableIn (oracle B)) (funext fun a => ?_)).mp (hf.comp hσ.computableIn)
    rw [Bool.eq_iff_iff, decide_eq_true_eq, ← h, hfN]
  have hop (g : Func 2) : ∃ F : ℕ → ℕ → ℕ, ComputableIn₂ (oracle B) F ∧
      ∀ a b, q (F a b) = funMap (L := lang) g ![q a, q b] := by
    have hval (a b k : ℕ) : q k = funMap (L := lang) g ![q a, q b] ↔
        funMap (L := lang) g ![con N a, con N b] = con N k := by
      have h : ((funMap (L := lang) g ![q a, q b] : defElem hN) : N) =
          funMap (L := lang) g ![con N a, con N b] := by
        refine congrArg (funMap (M := N) (L := lang) g) (funext fun i => ?_)
        fin_cases i <;> rfl
      rw [Subtype.ext_iff, h]
      exact eq_comm
    have hex (p : ℕ × ℕ) : ∃ k, funMap (L := lang) g ![con N p.1, con N p.2] = con N k := by
      obtain ⟨k, hk⟩ := hq (funMap (L := lang) g ![q p.1, q p.2])
      exact ⟨k, (hval _ _ _).1 hk⟩
    have h := ComputableIn.find (hdec (primrec_opSentence g) fun p =>
      models_opSentence g p.1.1 p.1.2 p.2) hex
    exact ⟨fun a b => Nat.find (hex (a, b)), h, fun a b =>
      (hval _ _ _).2 (Nat.find_spec (hex (a, b)))⟩
  have hsucc : ∃ F : ℕ → ℕ, ComputableIn (oracle B) F ∧ ∀ a, q (F a) = opSucc (q a) := by
    have hval (a k : ℕ) : q k = opSucc (q a) ↔ opSucc (con N a) = con N k := by
      have h : ((opSucc (q a) : defElem hN) : N) = opSucc (con N a) := by
        refine congrArg (funMap (M := N) (L := lang) succSymb) (funext fun i => ?_)
        fin_cases i
        rfl
      rw [Subtype.ext_iff, h]
      exact eq_comm
    have hex (a : ℕ) : ∃ k, opSucc (con N a) = con N k := by
      obtain ⟨k, hk⟩ := hq (opSucc (q a))
      exact ⟨k, (hval _ _).1 hk⟩
    have h := ComputableIn.find (hdec primrec_succSentence fun p =>
      models_succSentence p.1 p.2) hex
    exact ⟨fun a => Nat.find (hex a), h, fun a => (hval _ _).2 (Nat.find_spec (hex a))⟩
  have heq : ComputableIn₂ (oracle B) fun a b : ℕ => decide (q a = q b) :=
    hdec primrec_eqSentence fun p => (models_eqSentence p.1 p.2).trans
      (Subtype.ext_iff (a1 := q p.1) (a2 := q p.2)).symm
  have hlt : ComputableIn₂ (oracle B) fun a b : ℕ => decide (q a <ₘ q b) := by
    refine hdec primrec_ltSentence fun p => (models_ltSentence p.1 p.2).trans ?_
    refine Iff.trans (iff_of_eq (congrArg (RelMap (M := N) ltSymb) (funext fun i => ?_)))
      ((defElem hN).subtype.map_rel ltSymb ![q p.1, q p.2])
    fin_cases i <;> rfl
  obtain ⟨e, he⟩ := exists_computableFrom hq (by convert heq) hsucc (hop .add) (hop .mul)
    (by convert hlt)
  exact ⟨_, _, e, hM, hns, he⟩

end P0025
