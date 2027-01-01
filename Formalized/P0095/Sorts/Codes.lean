module

public import Formalized.P0095.Sorts
public import Mathlib.Computability.RE

/-!
# P0095: undecidable theories, with explicit codes of formulas

Theorem 1.3 (iv) of the paper says that the theory of a structure is undecidable. In
`Formalized.P0095.Arithmetic` and `Formalized.P0095.Sorts` this is stated with the notions of
PaperLib. This file states it with definitions that need only Mathlib.

* `P0095.termCode`, `P0095.formulaCode`: the codes of terms and formulas. They are natural numbers.
* `P0095.HasUndecidableTheory L M`: for every numbering of the symbols of the finite language `L`,
  the set of the codes of all sentences that are true in the structure `M` is not computable.
* `P0095.hasUndecidableTheory_of_isUndecidable`: this follows from the statement with the notions of
  PaperLib.
* `P0095.IsDefinableRing.hasUndecidableTheory`: **Theorem 1.3 (iv)** in this form, for a field that
  is a definable subset of the structure, for example one of several sorts.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

universe w w'

namespace P0095

variable {L : Language.{0, 0}}

/-- The **code** of a term. The symbols of the language have numbers, given by `cF`, and the
variables are numbered by `Encodable.encode`. The code of a variable `a` is the code of the pair
`(0, a)`, and the code of `f(t₁, …, tₙ)` is the code of `(1, n, f, (t₁, …, tₙ))`. Here `Nat.pair` is
a computable bijection between pairs of natural numbers and natural numbers, and a list of natural
numbers is coded by `Encodable.encode`, too. -/
def termCode (cF : ∀ n, L.Functions n → ℕ) {α : Type} [Encodable α] : L.Term α → ℕ
  | .var a => Nat.pair 0 (Encodable.encode a)
  | .func (l := n) f ts => Nat.pair 1 (Nat.pair n (Nat.pair (cF n f)
      (Encodable.encode (List.ofFn fun i => termCode cF (ts i)))))

/-- The **code** of a formula. The symbols of the language have numbers, given by `cF` and `cR`. The
formulas `⊥`, `s = t`, `R(t₁, …, tₙ)`, `φ → ψ` and `∀ x φ` have codes that begin with `0`, `1`, `2`,
`3` and `4`. -/
def formulaCode (cF : ∀ n, L.Functions n → ℕ) (cR : ∀ n, L.Relations n → ℕ) {α : Type}
    [Encodable α] : ∀ {k : ℕ}, L.BoundedFormula α k → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal s t => Nat.pair 1 (Nat.pair (termCode cF s) (termCode cF t))
  | _, .rel (l := n) R ts => Nat.pair 2 (Nat.pair n (Nat.pair (cR n R)
      (Encodable.encode (List.ofFn fun i => termCode cF (ts i)))))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (formulaCode cF cR φ) (formulaCode cF cR ψ))
  | _, .all φ => Nat.pair 4 (formulaCode cF cR φ)

/-- The theory of the structure `M` is **undecidable**: if different symbols of the language have
different numbers, then no algorithm decides whether a natural number is the code of a sentence that
is true in `M`. The language is meant to be finite. Then any two numberings can be translated into
each other by an algorithm, and it does not matter which one is used. -/
def HasUndecidableTheory (L : Language.{0, 0}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (cF : ∀ n, L.Functions n → ℕ) (cR : ∀ n, L.Relations n → ℕ),
    (∀ n, Function.Injective (cF n)) → (∀ n, Function.Injective (cR n)) →
      ¬ComputablePred fun k : ℕ => ∃ σ : L.Sentence, M ⊨ σ ∧ formulaCode cF cR σ = k

/-- A finite set of pairs of natural numbers is computable. -/
private theorem computablePred_mem_finset (s : Finset (ℕ × ℕ)) : ComputablePred (· ∈ s) := by
  have h : PrimrecPred fun p : ℕ × ℕ => p ∈ s := by
    induction s using Finset.induction_on with
    | empty => exact (PrimrecPred.of_eq (p := fun _ => (0 : ℕ) = 1)
        (Primrec.eq.comp (.const 0) (.const 1)) (by simp))
    | insert a s _ ih => exact ((Primrec.eq.comp .id (.const a)).or ih).of_eq (by simp)
  exact h.computablePred

/-- The theory of `M` is undecidable in the sense of this file if it is undecidable in the sense of
PaperLib, for a finite language. -/
theorem hasUndecidableTheory_of_isUndecidable [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] {M : Type w} [L.Structure M] [Nonempty M]
    (h : ∀ [ComputableLanguage L], (L.completeTheory M).IsUndecidable) :
    HasUndecidableTheory L M := by
  intro cF cR hF hR hc
  have hrange {S : ℕ → Type} [Finite (Σ n, S n)] (c : ∀ n, S n → ℕ) :
      ComputablePred fun p : ℕ × ℕ => ∃ f : S p.1, c p.1 f = p.2 := by
    classical
    have hfin : (range fun q : Σ n, S n => (q.1, c q.1 q.2)).Finite := finite_range _
    refine (computablePred_mem_finset hfin.toFinset).of_eq fun p => ?_
    rw [Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨n, f⟩, rfl⟩
      exact ⟨f, rfl⟩
    · rintro ⟨f, hf⟩
      exact ⟨⟨p.1, f⟩, Prod.ext rfl hf⟩
  let _ : ComputableLanguage L :=
    { encodeFunc := fun {n} => cF n
      encodeFunc_injective := fun {n} => hF n
      encodeRel := fun {n} => cR n
      encodeRel_injective := fun {n} => hR n
      computablePred_funcRange := hrange cF
      computablePred_relRange := hrange cR }
  have hterm {α : Type} [Encodable α] (t : L.Term α) : encodeTerm t = termCode cF t := by
    induction t with
    | var a => rfl
    | func f ts ih => simp only [encodeTerm_func, termCode, ih]; rfl
  have hformula {k : ℕ} (φ : L.BoundedFormula Empty k) :
      encodeBoundedFormula φ = formulaCode cF cR φ := by
    induction φ with
    | falsum => rfl
    | equal s t => simp only [encodeBoundedFormula_equal, formulaCode, hterm]; rfl
    | rel R ts => simp only [encodeBoundedFormula_rel, formulaCode, hterm]; rfl
    | imp φ ψ ih₁ ih₂ => simp only [encodeBoundedFormula_imp, formulaCode, ih₁, ih₂]; rfl
    | all φ ih => simp only [encodeBoundedFormula_all, formulaCode, ih]; rfl
  refine h (hc.of_eq fun k => ?_)
  refine exists_congr fun σ => and_congr ?_ (Eq.congr_left (hformula σ).symm)
  exact (completeTheory.isComplete L M).realize_sentence_iff σ M

/-- **The theory is undecidable** (Theorem 1.3 (iv) of the paper). Let `L` be a finite language, let
`M` be a structure for `L`, and let the field `K` be a definable subset of `M` with definable
operations, for example one of several sorts. Suppose that `K` is not locally finite and that some
uniformly definable family of finite subsets of `K` is cofinal. Then the theory of `M` is
undecidable. -/
theorem IsDefinableRing.hasUndecidableTheory [Finite (Σ n, L.Functions n)]
    [Finite (Σ n, L.Relations n)] {M : Type w} [L.Structure M] {K : Type w'} [Field K] {e : K → M}
    (he : IsDefinableRing L e) (hK : ¬IsLocallyFinite K) (h : HasCofinalFamilyOn L (range e)) :
    HasUndecidableTheory L M :=
  have : Nonempty M := ⟨e 0⟩
  hasUndecidableTheory_of_isUndecidable (he.isUndecidable_completeTheory hK h)

end P0095
