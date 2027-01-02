module

public import Formalized.P0025.Defs
public import Mathlib.Computability.RE

/-!
# P0025: the notions of the question, and a change of the language

The question whether the theory `∀E₁(ℕ)` has a nonstandard computable model is stated for the
language `{0, S, +, ·, <}`. This file contains the definitions for this language.

* `P0025.Question.lang`: the language `{0, S, +, ·, <}`.
* `P0025.Question.IsE₁`: the bounded existential formulas, or `E₁` formulas.
* `P0025.Question.trueForallE₁`: the theory `∀E₁(ℕ)`.
* `P0025.Question.IsComputableModel`: computable structures.

The proof uses the language `{0, 1, +, ·, ≤}` of ordered semirings. The `E₁` formulas and the theory
`∀E₁(ℕ)` for that language are defined in `Formalized.P0025.Defs`. Every structure for the language
`{0, S, +, ·, <}` is a structure for the language `{0, 1, +, ·, ≤}`, if `1` is `S(0)` and `x ≤ y`
means that `y < x` does not hold (`P0025.Question.arithmeticStructure`). Here we show that in this
way a nonstandard model of `∀E₁(ℕ)` for the language of the question becomes a nonstandard model of
`∀E₁(ℕ)` for the language of the proof. The addition and the multiplication remain the same.

* `P0025.Question.exists_isE₁`: every `E₁` formula of the language `{0, 1, +, ·, ≤}` is equivalent
  to an `E₁` formula of the language `{0, S, +, ·, <}`. The quantifier `∃ x ≤ t` becomes
  `∃ x < S(t)`.
* `P0025.Question.models_arithmetic`: so a model of `∀E₁(ℕ)` for the language `{0, S, +, ·, <}` is a
  model of `∀E₁(ℕ)` for the language `{0, 1, +, ·, ≤}`.
* `P0025.Question.nonempty_equiv`: if it is isomorphic to `ℕ` for the language `{0, 1, +, ·, ≤}`,
  then also for the language `{0, S, +, ·, <}`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0025.Question

/-! ### The notions of the question -/

/-- The function symbols `0`, `S`, `+` and `·`. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | succ : Func 1
  | add : Func 2
  | mul : Func 2

/-- The relation symbol `<`. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The language `{0, S, +, ·, <}`. -/
abbrev lang : Language := ⟨Func, Rel⟩

/-- The symbol `0`. -/
abbrev zeroSymb : lang.Functions 0 := Func.zero

/-- The symbol `S`. -/
abbrev succSymb : lang.Functions 1 := Func.succ

/-- The symbol `+`. -/
abbrev addSymb : lang.Functions 2 := Func.add

/-- The symbol `·`. -/
abbrev mulSymb : lang.Functions 2 := Func.mul

/-- The symbol `<`. -/
abbrev ltSymb : lang.Relations 2 := Rel.lt

/-- The structure `ℕ` of the natural numbers: the symbols have their usual meaning. -/
instance instStructureNat : lang.Structure ℕ where
  funMap
    | .zero, _ => 0
    | .succ, v => v 0 + 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v => v 0 < v 1

/-- The formula `∃ x < t, φ`. The variable `x` does not occur in the term `t`. -/
def exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) (φ : lang.BoundedFormula Empty (n + 1)) :
    lang.BoundedFormula Empty n :=
  (ltSymb.boundedFormula₂ (.var (.inr (Fin.last n))) (t.relabel (Sum.map id Fin.castSucc)) ⊓ φ).ex

/-- `E₁` formulas, or *bounded existential* formulas: a block of bounded existential quantifiers
`∃ x < t` in front of a quantifier-free formula. Here `t` is a term in which the variable `x` does
not occur. The variables that are quantified before `x` may occur in `t`. -/
inductive IsE₁ : ∀ {n : ℕ}, lang.BoundedFormula Empty n → Prop
  /-- Every quantifier-free formula is an `E₁` formula. -/
  | of_isQF {n : ℕ} {φ : lang.BoundedFormula Empty n} (h : φ.IsQF) : IsE₁ φ
  /-- If `φ` is an `E₁` formula, then `∃ x < t, φ` is an `E₁` formula. -/
  | exLt {n : ℕ} (t : lang.Term (Empty ⊕ Fin n)) {φ : lang.BoundedFormula Empty (n + 1)}
      (h : IsE₁ φ) : IsE₁ (exLt t φ)

/-- The theory `∀E₁(ℕ)`: all sentences `∀ x₁ … xₙ, φ(x₁, …, xₙ)` that are true in `ℕ` and in which
`φ` is an `E₁` formula. -/
def trueForallE₁ : lang.Theory :=
  {σ | ℕ ⊨ σ ∧ ∃ (n : ℕ) (φ : lang.BoundedFormula Empty n), IsE₁ φ ∧ σ = φ.alls}

/-- A *computable structure*: its elements have codes in `ℕ`, the set of all codes is primitive
recursive (this is the meaning of `Primcodable`), and in terms of the codes the three operations and
the order are computable. -/
structure IsComputableModel (M : Type*) [Primcodable M] [lang.Structure M] : Prop where
  /-- The successor function is computable. -/
  succ : Computable fun x : M => funMap succSymb ![x]
  /-- The addition is computable. -/
  add : Computable₂ fun x y : M => funMap addSymb ![x, y]
  /-- The multiplication is computable. -/
  mul : Computable₂ fun x y : M => funMap mulSymb ![x, y]
  /-- The order is decidable. -/
  lt : ComputablePred fun z : M × M => RelMap ltSymb ![z.1, z.2]

/-- The structure `ℕ` is a model of the theory `∀E₁(ℕ)`. -/
theorem models_nat : ℕ ⊨ trueForallE₁ := (Theory.model_iff _).2 fun _ h => h.1

/-- The structure `ℕ` of the natural numbers is a computable structure. -/
theorem isComputableModel_nat : IsComputableModel ℕ where
  succ := Primrec.succ.to_comp
  add := Primrec.nat_add.to_comp
  mul := Primrec.nat_mul.to_comp
  lt := PrimrecPred.computablePred Primrec.nat_lt

/-! ### The translation of formulas -/

/-- Two structures on the same set, for the two languages, are *compatible* if `0`, `+` and `·` are
the same, if `1 = S(0)`, and if `x ≤ y` holds if and only if `y < x` does not hold. -/
structure Compatible (M : Type*) [lang.Structure M] [Language.arithmetic.Structure M] : Prop where
  /-- The constant `0` is the same. -/
  zero (v : Fin 0 → M) : funMap Arithmetic.zeroFunc v = funMap (M := M) zeroSymb ![]
  /-- The constant `1` is `S(0)`. -/
  one (v : Fin 0 → M) :
    funMap Arithmetic.oneFunc v = funMap (M := M) succSymb ![funMap zeroSymb ![] ]
  /-- The addition is the same. -/
  add (v : Fin 2 → M) : funMap Arithmetic.addFunc v = funMap addSymb ![v 0, v 1]
  /-- The multiplication is the same. -/
  mul (v : Fin 2 → M) : funMap Arithmetic.mulFunc v = funMap mulSymb ![v 0, v 1]
  /-- `x ≤ y` means that `y < x` does not hold. -/
  le (v : Fin 2 → M) :
    RelMap (leSymb : Language.arithmetic.Relations 2) v ↔ ¬ RelMap ltSymb ![v 1, v 0]

/-- The two structures on `ℕ` are compatible. -/
theorem compatible_nat : Compatible ℕ where
  zero := Arithmetic.funMap_zero
  one := Arithmetic.funMap_one
  add := Arithmetic.funMap_add
  mul := Arithmetic.funMap_mul
  le v := (Arithmetic.relMap_le v).trans not_lt.symm

/-- Every term of the language `{0, 1, +, ·, ≤}` has a translation, in which `1` is replaced by
`S(0)`. -/
theorem exists_term {α : Type} (t : Language.arithmetic.Term α) : ∃ s : lang.Term α,
    ∀ (M : Type) [lang.Structure M] [Language.arithmetic.Structure M], Compatible M →
      ∀ v : α → M, s.realize v = t.realize v := by
  induction t with
  | var a => exact ⟨.var a, fun _ _ _ _ _ => rfl⟩
  | func f ts ih =>
    choose s hs using ih
    rcases f with f | f
    · cases f with
      | zero =>
        refine ⟨.func zeroSymb ![], fun M _ _ hM v => Eq.trans ?_ (hM.zero _).symm⟩
        exact congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
      | one =>
        refine ⟨.func succSymb ![.func zeroSymb ![] ], fun M _ _ hM v =>
          Eq.trans ?_ (hM.one _).symm⟩
        refine congrArg (funMap succSymb) (funext fun i => ?_)
        fin_cases i
        exact congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
      | add =>
        refine ⟨.func addSymb ![s 0, s 1], fun M _ _ hM v => Eq.trans ?_ (hM.add _).symm⟩
        refine congrArg (funMap addSymb) (funext fun i => ?_)
        fin_cases i
        · exact hs 0 M hM v
        · exact hs 1 M hM v
      | mul =>
        refine ⟨.func mulSymb ![s 0, s 1], fun M _ _ hM v => Eq.trans ?_ (hM.mul _).symm⟩
        refine congrArg (funMap mulSymb) (funext fun i => ?_)
        fin_cases i
        · exact hs 0 M hM v
        · exact hs 1 M hM v
    · exact f.elim

/-- Every quantifier-free formula of the language `{0, 1, +, ·, ≤}` has a translation, in which
`x ≤ y` is replaced by `¬ y < x`. -/
theorem exists_isQF {n : ℕ} {φ : Language.arithmetic.BoundedFormula Empty n} (h : φ.IsQF) :
    ∃ ψ : lang.BoundedFormula Empty n, ψ.IsQF ∧
      ∀ (M : Type) [lang.Structure M] [Language.arithmetic.Structure M], Compatible M →
        ∀ (v : Empty → M) (xs : Fin n → M), ψ.Realize v xs ↔ φ.Realize v xs := by
  induction h with
  | falsum => exact ⟨⊥, .falsum, fun _ _ _ _ _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t₁ t₂ =>
      obtain ⟨s₁, h₁⟩ := exists_term t₁
      obtain ⟨s₂, h₂⟩ := exists_term t₂
      refine ⟨s₁.bdEqual s₂, .of_isAtomic (.equal _ _), fun M _ _ hM v xs => ?_⟩
      rw [BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual, h₁ M hM, h₂ M hM]
    | rel R ts =>
      choose s hs using fun i => exists_term (ts i)
      rcases R with R | R
      · exact R.elim
      · cases R
        refine ⟨(ltSymb.boundedFormula₂ (s 1) (s 0)).not,
          (BoundedFormula.IsQF.of_isAtomic (.rel _ _)).not, fun M _ _ hM v xs => ?_⟩
        rw [BoundedFormula.realize_not, BoundedFormula.realize_rel₂, hs 0 M hM, hs 1 M hM]
        exact (hM.le fun i => (ts i).realize (Sum.elim v xs)).symm
  | imp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨ψ₁, hψ₁, h₁'⟩ := ih₁
    obtain ⟨ψ₂, hψ₂, h₂'⟩ := ih₂
    exact ⟨ψ₁.imp ψ₂, hψ₁.imp hψ₂, fun M _ _ hM v xs =>
      imp_congr (h₁' M hM v xs) (h₂' M hM v xs)⟩

/-- The meaning of the formula `∃ x < t, φ`: there is an element that is smaller than the value of
`t` and satisfies `φ`. -/
theorem realize_exLt {M : Type*} [lang.Structure M] {n : ℕ} (t : lang.Term (Empty ⊕ Fin n))
    (φ : lang.BoundedFormula Empty (n + 1)) (v : Empty → M) (xs : Fin n → M) :
    (exLt t φ).Realize v xs ↔ ∃ x : M, RelMap ltSymb ![x, t.realize (Sum.elim v xs)] ∧
      φ.Realize v (Fin.snoc xs x) := by
  have h : ∀ x : M, Sum.elim v (Fin.snoc xs x : Fin (n + 1) → M) ∘ Sum.map id Fin.castSucc =
      Sum.elim v xs := fun x => funext fun
    | .inl _ => rfl
    | .inr i => by simp
  rw [exLt, BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_rel₂, Term.realize_relabel, h,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]

/-- Every `E₁` formula of the language `{0, 1, +, ·, ≤}` has a translation into an `E₁` formula, in
which `∃ x ≤ t` is replaced by `∃ x < S(t)`. The two formulas are equivalent in all structures in
which `x < S(y)` holds if and only if `y < x` does not hold. -/
theorem exists_isE₁ {n : ℕ} {φ : Language.arithmetic.BoundedFormula Empty n} (h : P0025.IsE₁ φ) :
    ∃ ψ : lang.BoundedFormula Empty n, IsE₁ ψ ∧
      ∀ (M : Type) [lang.Structure M] [Language.arithmetic.Structure M], Compatible M →
        (∀ x y : M, RelMap ltSymb ![x, funMap succSymb ![y] ] ↔ ¬ RelMap ltSymb ![y, x]) →
        ∀ (v : Empty → M) (xs : Fin n → M), ψ.Realize v xs ↔ φ.Realize v xs := by
  induction h with
  | of_isQF h =>
    obtain ⟨ψ, hψ, h'⟩ := exists_isQF h
    exact ⟨ψ, .of_isQF hψ, fun M _ _ hM _ => h' M hM⟩
  | bdExLe t h ih =>
    obtain ⟨ψ, hψ, h'⟩ := ih
    obtain ⟨s, hs⟩ := exists_term t
    refine ⟨exLt (.func succSymb ![s]) ψ, .exLt _ hψ, fun M _ _ hM hS v xs => ?_⟩
    let _ := Language.leOfStructure Language.arithmetic M
    rw [realize_exLt, BoundedFormula.realize_bdExLe]
    refine exists_congr fun x => and_congr ?_ (h' M hM hS v _)
    have hts : (Term.func succSymb ![s]).realize (Sum.elim v xs) =
        funMap succSymb ![t.realize (Sum.elim v xs)] := by
      refine congrArg (funMap succSymb) (funext fun i => ?_)
      fin_cases i
      exact hs M hM _
    rw [hts, hS]
    exact (hM.le ![x, _]).symm

/-! ### The translation of models -/

section Model

variable {M : Type} [lang.Structure M]

/-- True universal sentences hold in every model of `∀E₁(ℕ)`. -/
theorem realize_of_isQF (hM : M ⊨ trueForallE₁) {n : ℕ} {φ : lang.BoundedFormula Empty n}
    (hφ : φ.IsQF) (h : ∀ (v : Empty → ℕ) (xs : Fin n → ℕ), φ.Realize v xs) (v : Empty → M)
    (xs : Fin n → M) : φ.Realize v xs := by
  have hσ : M ⊨ φ.alls := hM.realize_of_mem φ.alls
    ⟨BoundedFormula.realize_alls.2 (h _), n, φ, .of_isQF hφ, rfl⟩
  rw [Subsingleton.elim v default]
  exact BoundedFormula.realize_alls.1 hσ xs

/-- In a model of `∀E₁(ℕ)`, `x < S(y)` holds if and only if `y < x` does not hold. -/
theorem lt_succ_iff (hM : M ⊨ trueForallE₁) (x y : M) :
    RelMap ltSymb ![x, funMap succSymb ![y] ] ↔ ¬ RelMap ltSymb ![y, x] := by
  let s : lang.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let t : lang.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let φ : lang.BoundedFormula Empty 2 := ltSymb.boundedFormula₂ s (succSymb.apply₁ t)
  let ψ : lang.BoundedFormula Empty 2 := (ltSymb.boundedFormula₂ t s).not
  have hφ : φ.IsQF := .of_isAtomic (.rel _ _)
  have hψ : ψ.IsQF := (BoundedFormula.IsQF.of_isAtomic (.rel _ _)).not
  have h := realize_of_isQF hM ((hφ.imp hψ).inf (hψ.imp hφ)) (fun _ xs => ?_) Empty.elim ![x, y]
  · rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_imp] at h
    simpa only [φ, ψ, s, t, BoundedFormula.realize_rel₂, BoundedFormula.realize_not,
      Term.realize_functions_apply₁, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one] using iff_iff_implies_and_implies.2 h
  · rw [BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      ← iff_iff_implies_and_implies]
    simp only [φ, ψ, s, t, BoundedFormula.realize_rel₂, BoundedFormula.realize_not,
      Term.realize_functions_apply₁, Term.realize_var, Sum.elim_inr]
    exact Nat.lt_succ_iff.trans not_lt.symm

/-- In a model of `∀E₁(ℕ)`, `S(x) = x + S(0)`. -/
theorem succ_eq (hM : M ⊨ trueForallE₁) (x : M) :
    funMap succSymb ![x] = funMap addSymb ![x, funMap succSymb ![funMap zeroSymb ![] ] ] := by
  let s : lang.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  have h₀ : ∀ {N : Type} [lang.Structure N] (v : Empty ⊕ Fin 1 → N),
      (Term.func zeroSymb ![] : lang.Term (Empty ⊕ Fin 1)).realize v = funMap zeroSymb ![] :=
    fun v => congrArg (funMap zeroSymb) (Subsingleton.elim _ _)
  have h := realize_of_isQF hM (φ := (succSymb.apply₁ s).bdEqual
    (addSymb.apply₂ s (succSymb.apply₁ (.func zeroSymb ![])))) (.of_isAtomic (.equal _ _))
    (fun _ xs => ?_) Empty.elim ![x]
  · simpa only [s, BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁,
      Term.realize_functions_apply₂, h₀, Term.realize_var, Sum.elim_inr,
      Matrix.cons_val_zero] using h
  · simp only [s, BoundedFormula.realize_bdEqual, Term.realize_functions_apply₁,
      Term.realize_functions_apply₂, h₀, Term.realize_var, Sum.elim_inr]
    rfl

variable [Language.arithmetic.Structure M]

/-- A model of the theory `∀E₁(ℕ)` for the language `{0, S, +, ·, <}` is also a model of the theory
`∀E₁(ℕ)` for the language `{0, 1, +, ·, ≤}`. -/
theorem models_arithmetic (hC : Compatible M) (hM : M ⊨ trueForallE₁) :
    M ⊨ P0025.trueForallE₁ := by
  refine (Theory.model_iff _).2 ?_
  rintro _ ⟨hσ, n, φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, h⟩ := exists_isE₁ hφ
  have hψ' : ψ.alls ∈ trueForallE₁ := by
    refine ⟨BoundedFormula.realize_alls.2 fun xs => ?_, n, ψ, hψ, rfl⟩
    exact (h ℕ compatible_nat (fun x y => Nat.lt_succ_iff.trans not_lt.symm) _ xs).2
      (BoundedFormula.realize_alls.1 hσ xs)
  exact BoundedFormula.realize_alls.2 fun xs => (h M hC (lt_succ_iff hM) _ xs).1
    (BoundedFormula.realize_alls.1 (hM.realize_of_mem _ hψ') xs)

/-- An isomorphism for the language `{0, 1, +, ·, ≤}` is an isomorphism for the language
`{0, S, +, ·, <}`. -/
theorem nonempty_equiv (hC : Compatible M) (hM : M ⊨ trueForallE₁)
    (h : Nonempty (ℕ ≃[Language.arithmetic] M)) : Nonempty (ℕ ≃[lang] M) := by
  obtain ⟨e⟩ := h
  have h₀ : e 0 = funMap zeroSymb ![] := (e.map_fun Arithmetic.zeroFunc ![]).trans (hC.zero _)
  have h₁ : e 1 = funMap succSymb ![funMap zeroSymb ![] ] :=
    (e.map_fun Arithmetic.oneFunc ![]).trans (hC.one _)
  have hadd : ∀ a b, e (a + b) = funMap addSymb ![e a, e b] := fun a b =>
    (e.map_fun Arithmetic.addFunc ![a, b]).trans (hC.add _)
  have hmul : ∀ a b, e (a * b) = funMap mulSymb ![e a, e b] := fun a b =>
    (e.map_fun Arithmetic.mulFunc ![a, b]).trans (hC.mul _)
  have hlt : ∀ a b, RelMap ltSymb ![e a, e b] ↔ a < b := fun a b => by
    have h₂ := (hC.le _).symm.trans (e.map_rel leSymb ![b, a])
    exact not_iff_not.1 (h₂.trans ((Arithmetic.relMap_le _).trans not_lt.symm))
  have h₂ : ∀ v : Fin 2 → ℕ, e ∘ v = ![e (v 0), e (v 1)] := fun v =>
    funext fun i => by fin_cases i <;> rfl
  have h₃ : ∀ v : Fin 1 → ℕ, e ∘ v = ![e (v 0)] := fun v =>
    funext fun i => by fin_cases i; rfl
  refine ⟨{ e.toEquiv with map_fun' := ?_, map_rel' := ?_ }⟩
  · intro n f v
    cases f with
    | zero => exact h₀.trans (congrArg (funMap zeroSymb) (Subsingleton.elim _ _))
    | succ =>
      refine Eq.trans ?_ (congrArg (funMap succSymb) (h₃ v)).symm
      rw [succ_eq hM, ← h₁]
      exact hadd _ _
    | add => exact (hadd _ _).trans (congrArg (funMap addSymb) (h₂ v)).symm
    | mul => exact (hmul _ _).trans (congrArg (funMap mulSymb) (h₂ v)).symm
  · intro n r v
    cases r
    exact (iff_of_eq (congrArg (RelMap ltSymb) (h₂ v))).trans (hlt _ _)

end Model

/-- Every structure for the language `{0, S, +, ·, <}` is a structure for the language
`{0, 1, +, ·, ≤}`: `1` is `S(0)`, and `x ≤ y` means that `y < x` does not hold. -/
@[instance_reducible]
def arithmeticStructure (M : Type*) [lang.Structure M] : Language.arithmetic.Structure M where
  funMap {_}
    | .inl .zero => fun _ => funMap zeroSymb ![]
    | .inl .one => fun _ => funMap succSymb ![funMap zeroSymb ![] ]
    | .inl .add => fun v => funMap addSymb ![v 0, v 1]
    | .inl .mul => fun v => funMap mulSymb ![v 0, v 1]
    | .inr f => f.elim
  RelMap {_}
    | .inl r => r.elim
    | .inr .le => fun v => ¬ RelMap ltSymb ![v 1, v 0]

/-- The two structures on `M` are compatible. -/
theorem compatible_arithmeticStructure (M : Type*) [lang.Structure M] :
    @Compatible M _ (arithmeticStructure M) :=
  let _ := arithmeticStructure M
  { zero := fun _ => rfl
    one := fun _ => rfl
    add := fun _ => rfl
    mul := fun _ => rfl
    le := fun _ => Iff.rfl }

end P0025.Question
