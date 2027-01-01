module

public import Formalized.P0092
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Order.Types.Defs
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The order types of nonstandard models of Peano arithmetic depend on the theory

The theorems of `P0092.Challenge` with their proofs.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace PA

/-! ### Peano arithmetic -/

/-- The function symbols `0`, `1`, `+` and `·`, with 0, 0, 2 and 2 arguments. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- The relation symbol `<`, with 2 arguments. -/
inductive Rel : ℕ → Type
  | lt : Rel 2

/-- The **language of arithmetic**, with the symbols `0`, `1`, `+`, `·` and `<`. -/
abbrev lang : Language := ⟨Func, Rel⟩

/-- Every set `M` with elements `0` and `1`, operations `+` and `·` and a relation `<` is a
structure for the language of arithmetic, in which the symbols have this meaning. As an `instance`,
this structure is meant whenever formulas are used in such a set `M`, also for `M = ℕ`. In Lean
`funMap` and `RelMap` give the meaning of the symbols, and `x 0` and `x 1` are the two entries of a
pair `x`. -/
instance instStructure (M : Type*) [Zero M] [One M] [Add M] [Mul M] [LT M] : lang.Structure M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, x => x 0 + x 1
    | .mul, x => x 0 * x 1
  RelMap
    | .lt, x => x 0 < x 1

/-- `M` is a **model of Peano arithmetic**. This means the following. `M` is a commutative semiring
(`CommSemiring`) with a linear order (`LinearOrder`). In `M` we have `0 ≠ 1`, `x < y` implies
`x + z < y + z`, and if `0 < z`, it also implies `x · z < y · z` (`IsStrictOrderedRing`). The
inequality `x ≤ y` holds if and only if `y = x + z` for some `z` (`CanonicallyOrderedAdd`). And `M`
satisfies the axioms of induction for all formulas with parameters.

(L. Galeotti and B. Löwe, Section 2.1. Their language has a symbol `s` for the function `x + 1`
instead of the symbol `1`, and further axioms say that `x + 1` is the next element after `x`. Here
this follows by induction.) -/
class Model (M : Type*) extends CommSemiring M, LinearOrder M, IsStrictOrderedRing M,
    CanonicallyOrderedAdd M where
  /-- **Induction.** Let `S` be a set that is definable with parameters. If `0` belongs to `S`, and
  `x + 1` belongs to `S` for every `x` in `S`, then all elements of `M` belong to `S`. -/
  induction (S : Set M) : (Set.univ : Set M).Definable₁ lang S → 0 ∈ S → (∀ x ∈ S, x + 1 ∈ S) →
    ∀ x, x ∈ S

/-- **Peano arithmetic** as a theory: the set of all sentences that are true in all models of Peano
arithmetic. By the completeness theorem, these are the sentences that can be proved from the axioms.
So `PA.theory ⊆ T` says that `T` is an extension of Peano arithmetic which contains, with the
axioms, also everything that follows from them. (In Lean the models in this definition belong to
`Type`. This is no restriction: by the theorem of Löwenheim and Skolem every model has a countable
elementary submodel, and a copy of it belongs to `Type`.) -/
def theory : lang.Theory := {φ | ∀ (M : Type) [Model M], M ⊨ φ}

/-- The **Gödel number** of a term in the variables `x 0, …, x (n - 1)`. It is computed by recursion
on the term. `Nat.pair a b` is the number of the pair `(a, b)`: it is `b ^ 2 + a` if `a < b`, and
`a ^ 2 + a + b` otherwise. In this way every natural number is the number of exactly one pair. The
first entry of the pair says how the term begins: 0 for a variable, 1 for the symbol `0`, 2 for the
symbol `1`, 3 for `+` and 4 for `·`. -/
def termNumber {n : ℕ} : lang.Term (Empty ⊕ Fin n) → ℕ
  | .var (.inr i) => Nat.pair 0 i
  | .func .zero _ => Nat.pair 1 0
  | .func .one _ => Nat.pair 2 0
  | .func .add t => Nat.pair 3 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))
  | .func .mul t => Nat.pair 4 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))

/-- The **Gödel number** of a formula. In Mathlib formulas are built from the false formula, the
equations `s = t` and the inequalities `s < t` by implications `φ → ψ` and by the quantifier `∀`;
the other connectives and `∃` are abbreviations. The variables are `x 0, …, x (n - 1)`, and in
`∀ φ` the quantifier binds the variable `x n` of `φ`. So a sentence is a formula with `n = 0`. -/
def goedelNumber : {n : ℕ} → lang.BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal s t => Nat.pair 1 (Nat.pair (termNumber s) (termNumber t))
  | _, .rel .lt t => Nat.pair 2 (Nat.pair (termNumber (t 0)) (termNumber (t 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (goedelNumber φ) (goedelNumber ψ))
  | _, .all φ => Nat.pair 4 (goedelNumber φ)

/-- The theory `T` is **arithmetical**: it has a set `A` of axioms whose Gödel numbers form a subset
of `ℕ` that is definable in the language of arithmetic, without parameters. That `A` is a set of
axioms for `T` means that the same sentences follow from `A` and from `T`. -/
def IsArithmetical (T : lang.Theory) : Prop :=
  ∃ A : lang.Theory, (∀ φ : lang.Sentence, A ⊨ᵇ φ ↔ T ⊨ᵇ φ) ∧
    (∅ : Set ℕ).Definable₁ lang {n | ∃ φ ∈ A, goedelNumber φ = n}

/-- The model `M` is **nonstandard**: it has an element that is larger than all natural numbers.
This holds if and only if `M` is not isomorphic to `ℕ`. -/
def IsNonstandard (M : Type*) [Model M] : Prop := ∃ c : M, ∀ n : ℕ, (n : M) < c

end PA

namespace P0092

/-- The class **`𝒪_T`** of the order types of all nonstandard models of `T`, for an extension `T` of
Peano arithmetic. (L. Galeotti and B. Löwe, Section 1.1. They do not say that the models have to be
nonstandard; see above. Here `M` ranges over all models of Peano arithmetic. If `PA.theory ⊆ T`,
then all models of `T` are of this kind, by the last theorem.) -/
def nonstandardOrderTypes (T : PA.lang.Theory) : Set OrderType.{u} :=
  {o | ∃ (M : Type u) (_ : PA.Model M), M ⊨ T ∧ PA.IsNonstandard M ∧ OrderType.type M = o}

open FirstOrder.Arithmetic

/-! ### The language of the library

The proofs in `Formalized.P0092` use the language `P0092.Lₐ`, which has the symbol `≤` instead of
`<`. Every structure for `PA.lang` is also a structure for `Lₐ`, in which `x ≤ y` says that `y < x`
is false. -/

section Translation

variable {α : Type*} {n : ℕ}

/-- The function symbols of the library as symbols of `PA.lang`. -/
def toFunc : {k : ℕ} → Lₐ.Functions k → PA.lang.Functions k
  | _, .inl .zero => PA.Func.zero
  | _, .inl .one => PA.Func.one
  | _, .inl .add => PA.Func.add
  | _, .inl .mul => PA.Func.mul
  | _, .inr f => f.elim

/-- The function symbols of `PA.lang` as symbols of the library. -/
def ofFunc : {k : ℕ} → PA.lang.Functions k → Lₐ.Functions k
  | _, .zero => .inl .zero
  | _, .one => .inl .one
  | _, .add => .inl .add
  | _, .mul => .inl .mul

/-- The terms of the library as terms of `PA.lang`. -/
def toTerm : Lₐ.Term α → PA.lang.Term α
  | .var x => .var x
  | .func f t => .func (toFunc f) fun i => toTerm (t i)

/-- The terms of `PA.lang` as terms of the library. -/
def ofTerm : PA.lang.Term α → Lₐ.Term α
  | .var x => .var x
  | .func f t => .func (ofFunc f) fun i => ofTerm (t i)

/-- The formulas of the library as formulas of `PA.lang`: `s ≤ t` becomes `¬ t < s`. -/
def toFormula : {n : ℕ} → Lₐ.BoundedFormula α n → PA.lang.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (toTerm s) (toTerm t)
  | _, .rel (.inl r) _ => r.elim
  | _, .rel (.inr .le) t => .imp (.rel PA.Rel.lt ![toTerm (t 1), toTerm (t 0)]) .falsum
  | _, .imp φ ψ => (toFormula φ).imp (toFormula ψ)
  | _, .all φ => (toFormula φ).all

/-- The formulas of `PA.lang` as formulas of the library: `s < t` becomes `¬ t ≤ s`. -/
def ofFormula : {n : ℕ} → PA.lang.BoundedFormula α n → Lₐ.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal s t => .equal (ofTerm s) (ofTerm t)
  | _, .rel .lt t => .imp (.rel leSymb ![ofTerm (t 1), ofTerm (t 0)]) .falsum
  | _, .imp φ ψ => (ofFormula φ).imp (ofFormula ψ)
  | _, .all φ => (ofFormula φ).all

/-- A structure for `PA.lang` as a structure for the language of the library. -/
@[instance_reducible]
def toLibrary (M : Type*) [PA.lang.Structure M] : Lₐ.Structure M where
  funMap f x := Structure.funMap (toFunc f) x
  RelMap
    | .inl r, _ => r.elim
    | .inr .le, x => ¬ Structure.RelMap (L := PA.lang) PA.Rel.lt ![x 1, x 0]

variable {M : Type*} [PA.lang.Structure M]

theorem realize_toTerm (t : Lₐ.Term α) (v : α → M) :
    (toTerm t).realize v = (letI := toLibrary M; t.realize v) := by
  induction t with
  | var => rfl
  | func f t ih => exact congrArg (Structure.funMap (toFunc f)) (funext ih)

theorem realize_ofTerm (t : PA.lang.Term α) (v : α → M) :
    (letI := toLibrary M; (ofTerm t).realize v) = t.realize v := by
  induction t with
  | var => rfl
  | func f t ih =>
    cases f <;> exact congrArg (Structure.funMap (L := PA.lang) _) (funext ih)

theorem realize_toFormula (φ : Lₐ.BoundedFormula α n) (v : α → M) (x : Fin n → M) :
    (toFormula φ).Realize v x ↔ (letI := toLibrary M; φ.Realize v x) := by
  induction φ with
  | falsum => rfl
  | equal s t => exact iff_of_eq (congrArg₂ Eq (realize_toTerm s _) (realize_toTerm t _))
  | rel r t =>
    obtain r | r := r
    · exact r.elim
    · cases r
      refine not_congr (iff_of_eq (congrArg (Structure.RelMap (L := PA.lang) PA.Rel.lt) ?_))
      funext i
      fin_cases i <;> exact realize_toTerm _ _
  | imp _ _ h₁ h₂ => exact imp_congr (h₁ x) (h₂ x)
  | all _ h => exact forall_congr' fun a => h (Fin.snoc x a)

theorem realize_ofFormula (φ : PA.lang.BoundedFormula α n) (v : α → M) (x : Fin n → M) :
    (letI := toLibrary M; (ofFormula φ).Realize v x) ↔ φ.Realize v x := by
  induction φ with
  | falsum => rfl
  | equal s t => exact iff_of_eq (congrArg₂ Eq (realize_ofTerm s _) (realize_ofTerm t _))
  | rel r t =>
    cases r
    refine Iff.trans not_not (iff_of_eq (congrArg (Structure.RelMap (L := PA.lang) PA.Rel.lt) ?_))
    funext i
    fin_cases i <;> exact realize_ofTerm _ _
  | imp _ _ h₁ h₂ => exact imp_congr (h₁ x) (h₂ x)
  | all _ h => exact forall_congr' fun a => h (Fin.snoc x a)

/-- The two languages have the same definable sets. -/
theorem definable_iff {A : Set M} {S : Set (α → M)} :
    A.Definable PA.lang S ↔ (letI := toLibrary M; A.Definable Lₐ S) := by
  let _ := toLibrary M
  rw [Set.definable_iff_exists_formula_sum, Set.definable_iff_exists_formula_sum]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨ofFormula φ, Set.ext fun v => (realize_ofFormula φ _ _).symm⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨toFormula φ, Set.ext fun v => (realize_toFormula φ _ _).symm⟩

end Translation


/-! ### The models of Peano arithmetic -/

section Models

variable (M : Type u)

/-- The operations and the order of `M` are compatible with the structure for the language of the
library that comes from the structure for `PA.lang`. -/
@[instance_reducible]
def compatible [Zero M] [One M] [Add M] [Mul M] [LinearOrder M] : CompatibleArithmetic M where
  toStructure := toLibrary M
  funMap_zero _ := rfl
  funMap_one _ := rfl
  funMap_add _ := rfl
  funMap_mul _ := rfl
  relMap_le _ := not_lt

/-- There is only one structure for the language of the library that is compatible with the
operations and the order of `M`. -/
theorem toLibrary_eq [Zero M] [One M] [Add M] [Mul M] [LinearOrder M] [CompatibleArithmetic M] :
    toLibrary M = CompatibleArithmetic.toStructure := by
  refine Structure.ext ?_ ?_
  · funext k f x
    obtain f | f := f
    · cases f
      · exact (funMap_zero x).symm
      · exact (funMap_one x).symm
      · exact (funMap_add x).symm
      · exact (funMap_mul x).symm
    · exact f.elim
  · funext k r x
    obtain r | r := r
    · exact r.elim
    · cases r
      exact propext (not_lt.trans (relMap_le x).symm)

variable {M}

/-- There is no element between `0` and `1` in a model of Peano arithmetic. -/
theorem one_le_of_pos [PA.Model M] {x : M} (hx : 0 < x) : 1 ≤ x := by
  have h : ∀ x : M, x = 0 ∨ 1 ≤ x := by
    refine PA.Model.induction {x | x = 0 ∨ 1 ≤ x} (definable_iff.2 ?_) (.inl rfl)
      fun x _ => .inr le_add_self
    let _ := compatible M
    refine (Set.empty_definable_iff.2 ⟨(Term.var (Sum.inl 0) =' 0) ⊔
      Term.le 1 (Term.var (Sum.inl 0)), ?_⟩).mono (Set.empty_subset _)
    ext v
    simp [Formula.Realize]
  exact (h x).resolve_left hx.ne'

/-- In a model of Peano arithmetic `x + 1` is the next element after `x`. -/
@[instance_reducible]
noncomputable def succAddOrder [PA.Model M] : SuccAddOrder M where
  __ := SuccOrder.ofSuccLeIff (· + 1) fun {a b} =>
    ⟨fun h => (lt_add_one a).trans_le h, fun h => by
      obtain ⟨c, rfl⟩ := exists_add_of_le h.le
      exact add_le_add le_rfl (one_le_of_pos (pos_of_lt_add_right h))⟩
  succ_eq_add_one _ := rfl

/-- A model of Peano arithmetic satisfies the axioms of the library. -/
theorem models_peanoTheory [PA.Model M] : (letI := toLibrary M; M ⊨ peanoTheory) := by
  let _ := compatible M
  let _ := succAddOrder (M := M)
  rw [peanoTheory_def, Theory.model_union_iff]
  refine ⟨models_paMinusTheory_of_discreteOrderedSemiring M, (Theory.model_iff _).2 ?_⟩
  rintro _ ⟨k, φ, rfl⟩
  rw [realize_inductionSentence]
  rintro w ⟨h0, hs⟩
  refine PA.Model.induction {x | φ.Realize default (Fin.snoc w x)} (definable_iff.2 ?_) h0 hs
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.toFormula.relabel (Sum.elim Empty.elim
    (Fin.lastCases (Sum.inr 0) fun i => Sum.inl ⟨w i, trivial⟩)), Set.ext fun v => ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Formula.realize_relabel,
    BoundedFormula.realize_toFormula]
  refine iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) (funext (Fin.lastCases ?_ fun i => ?_)))
  · simp
  · simp

/-- A model of the axioms of the library, with its operations and its order, is a model of Peano
arithmetic. -/
@[instance_reducible]
noncomputable def modelOfLibrary (M : Type u) [Lₐ.Structure M] [M ⊨ peanoTheory] : PA.Model M where
  toCommSemiring := commSemiringOfPaMinus M
  toLinearOrder := linearOrderOfPaMinus M
  toIsStrictOrderedRing := isStrictOrderedRingOfPaMinus M
  toCanonicallyOrderedAdd := canonicallyOrderedAddOfPaMinus M
  induction S hS h0 hs := by
    have h := definable_iff.1 hS
    rw [toLibrary_eq M] at h
    exact definable₁_induction h h0 hs

/-- The way back gives the same structure. -/
theorem toLibrary_modelOfLibrary (M : Type u) [i : Lₐ.Structure M] [M ⊨ peanoTheory] :
    (letI := modelOfLibrary M; toLibrary M) = i :=
  let _ := modelOfLibrary M
  toLibrary_eq M

end Models

/-! ### Truth in the two languages -/

section Truth

/-- Two structures satisfy the same sentences of the one language if and only if they satisfy the
same sentences of the other one. -/
theorem models_completeTheory_iff (K : Type*) (M : Type*) [PA.lang.Structure K]
    [PA.lang.Structure M] : M ⊨ PA.lang.completeTheory K ↔
      (letI := toLibrary K; letI := toLibrary M; M ⊨ Lₐ.completeTheory K) := by
  let _ := toLibrary K
  let _ := toLibrary M
  rw [Theory.model_iff, Theory.model_iff]
  exact ⟨fun h φ hφ => (realize_toFormula φ _ _).1 (h _ ((realize_toFormula φ _ _).2 hφ)),
    fun h φ hφ => (realize_ofFormula φ _ _).1 (h _ ((realize_ofFormula φ _ _).2 hφ))⟩

/-- A model of true arithmetic in the language of the library is a model of true arithmetic. -/
theorem models_trueArithmetic (M : Type u) [Lₐ.Structure M] [M ⊨ peanoTheory]
    (h : M ⊨ Lₐ.completeTheory ℕ) :
    (letI := modelOfLibrary M; M ⊨ PA.lang.completeTheory ℕ) := by
  let _ := modelOfLibrary M
  rw [models_completeTheory_iff, toLibrary_eq ℕ, toLibrary_modelOfLibrary]
  exact h

/-- If a structure for `PA.lang` satisfies the axioms of the library, then it is given by a model of
Peano arithmetic. -/
theorem exists_model_eq (M : Type u) [i : PA.lang.Structure M]
    (h : letI := toLibrary M; M ⊨ peanoTheory) : ∃ _ : PA.Model M, i = PA.instStructure M := by
  let _ := toLibrary M
  let _ := modelOfLibrary M
  have pair (x : Fin 2 → M) : x = ![x 0, x 1] := funext fun j => by fin_cases j <;> rfl
  refine ⟨inferInstance, Structure.ext ?_ ?_⟩
  · funext k f x
    cases f
    · exact congrArg (Structure.funMap (L := PA.lang) PA.Func.zero) (Subsingleton.elim _ _)
    · exact congrArg (Structure.funMap (L := PA.lang) PA.Func.one) (Subsingleton.elim _ _)
    · exact congrArg (Structure.funMap (L := PA.lang) PA.Func.add) (pair x)
    · exact congrArg (Structure.funMap (L := PA.lang) PA.Func.mul) (pair x)
  · funext k r x
    cases r
    have h1 : ¬¬Structure.RelMap (L := PA.lang) PA.Rel.lt ![x 0, x 1] ↔ x 0 < x 1 :=
      not_le (a := x 1) (b := x 0)
    exact propext ((iff_of_eq (congrArg (Structure.RelMap (L := PA.lang) PA.Rel.lt) (pair x))).trans
      (not_not.symm.trans h1))

/-- The sentences in `PA.theory` are true in every countable structure that is given by a model of
Peano arithmetic. -/
theorem realize_of_mem_theory {M : Type} [i : PA.lang.Structure M]
    (h : ∃ _ : PA.Model M, i = PA.instStructure M) {φ : PA.lang.Sentence} (hφ : φ ∈ PA.theory) :
    M ⊨ φ := by
  obtain ⟨_, rfl⟩ := h
  exact hφ M

instance countable_func (k : ℕ) : Countable (PA.Func k) :=
  Function.Injective.countable (f := fun f : PA.Func k => match f with
    | .zero => (0 : ℕ)
    | .one => 1
    | .add => 2
    | .mul => 3) fun f g h => by cases f <;> cases g <;> first | rfl | cases h

instance countable_rel (k : ℕ) : Countable (PA.Rel k) :=
  Function.Injective.countable (f := fun _ : PA.Rel k => (0 : ℕ)) fun f g _ => by
    cases f
    cases g
    rfl

/-- The language of arithmetic is countable. -/
theorem card_lang_le : PA.lang.card ≤ Cardinal.aleph0 := by
  have : Countable PA.lang.Symbols :=
    inferInstanceAs (Countable ((Σ k, PA.Func k) ⊕ Σ k, PA.Rel k))
  exact Cardinal.mk_le_aleph0

end Truth

/-! ### Theories in the two languages, and Gödel numbers -/

section Theories

/-- If the same sentences follow from two theories, then they have the same models. -/
theorem model_iff_of_forall_models_iff {L : Language.{0, 0}} {A T : L.Theory}
    (h : ∀ φ : L.Sentence, A ⊨ᵇ φ ↔ T ⊨ᵇ φ) (K : Type*) [L.Structure K] [Nonempty K] :
    K ⊨ A ↔ K ⊨ T := by
  constructor <;> intro hK <;> refine (Theory.model_iff _).2 fun φ hφ => ?_
  · exact ((h φ).2 (Theory.models_sentence_of_mem hφ)).realize_sentence K
  · exact ((h φ).1 (Theory.models_sentence_of_mem hφ)).realize_sentence K

/-- If two theories have the same countable models, then the same sentences follow from them. -/
theorem models_iff_of_forall_model_iff {L : Language.{0, 0}} {A T : L.Theory}
    (h : ∀ (K : Type) [L.Structure K] [Nonempty K], K ⊨ A ↔ K ⊨ T) (φ : L.Sentence) :
    A ⊨ᵇ φ ↔ T ⊨ᵇ φ := by
  rw [Theory.models_sentence_iff, Theory.models_sentence_iff]
  refine ⟨fun hA K => ?_, fun hT K => ?_⟩
  · have := (h K).2 K.is_model
    exact hA (.of A K)
  · have := (h K).1 K.is_model
    exact hT (.of T K)

/-- Every structure for the language of the library comes from a structure for `PA.lang`. -/
theorem exists_toLibrary_eq (K : Type*) [i : Lₐ.Structure K] :
    ∃ _ : PA.lang.Structure K, toLibrary K = i := by
  refine ⟨⟨fun f x => Structure.funMap (ofFunc f) x, fun
    | .lt, x => ¬ Structure.RelMap (leSymb : Lₐ.Relations 2) ![x 1, x 0]⟩, Structure.ext ?_ ?_⟩
  · funext k f x
    obtain f | f := f
    · cases f <;> rfl
    · exact f.elim
  · funext k r x
    obtain r | r := r
    · exact r.elim
    · cases r
      refine propext (not_not.trans (iff_of_eq (congrArg (Structure.RelMap _) ?_)))
      funext l
      fin_cases l <;> rfl

/-- The translation of a theory in the language `PA.lang` has the same models. -/
theorem model_ofFormula_iff (K : Type*) [PA.lang.Structure K] (A : PA.lang.Theory) :
    (letI := toLibrary K; K ⊨ (ofFormula '' A : Lₐ.Theory)) ↔ K ⊨ A := by
  let _ := toLibrary K
  rw [Theory.model_iff, Theory.model_iff, Set.forall_mem_image]
  exact forall₂_congr fun φ _ => realize_ofFormula φ _ _

/-- The translation of a theory in the language of the library has the same models. -/
theorem model_toFormula_iff (K : Type*) [PA.lang.Structure K] (A : Lₐ.Theory) :
    K ⊨ (toFormula '' A : PA.lang.Theory) ↔ (letI := toLibrary K; K ⊨ A) := by
  let _ := toLibrary K
  rw [Theory.model_iff, Theory.model_iff, Set.forall_mem_image]
  exact forall₂_congr fun φ _ => realize_toFormula φ _ _

end Theories

section Codes

/-- The step in the recursive definition of `transCode`: the value at the number `c` from the list
of the values at `0, …, c - 1`. -/
def transStep (l : List ℕ) : ℕ :=
  if l.length.unpair.1 = 2 then
    Nat.pair 3 (Nat.pair (Nat.pair 2 (Nat.pair l.length.unpair.2.unpair.2
      l.length.unpair.2.unpair.1)) (Nat.pair 0 0))
  else if l.length.unpair.1 = 3 then
    Nat.pair 3 (Nat.pair (l.getD l.length.unpair.2.unpair.1 0)
      (l.getD l.length.unpair.2.unpair.2 0))
  else if l.length.unpair.1 = 4 then Nat.pair 4 (l.getD l.length.unpair.2 0)
  else l.length

/-- The list of the first `c` values of `transCode`. -/
def transList (c : ℕ) : List ℕ := Nat.rec [] (fun _ l => l ++ [transStep l]) c

/-- The Gödel number of the translation of a formula as a function of the Gödel number of the
formula. The translation replaces `s < t` by `¬ t ≤ s`, or `s ≤ t` by `¬ t < s`. The numbers of
`s < t` and of `s ≤ t` are the same, and so this function belongs to both translations. -/
def transCode (c : ℕ) : ℕ := transStep (transList c)

theorem transList_eq (c : ℕ) : transList c = (List.range c).map transCode := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.range_succ, List.map_append, ← ih]
    rfl

theorem transCode_eq (c : ℕ) : transCode c = transStep ((List.range c).map transCode) := by
  rw [← transList_eq]
  rfl

theorem getD_map_transCode {c i : ℕ} (h : i < c) :
    ((List.range c).map transCode).getD i 0 = transCode i := by
  simp [List.getD, h]

theorem transCode_rel (a b : ℕ) : transCode (Nat.pair 2 (Nat.pair a b)) =
    Nat.pair 3 (Nat.pair (Nat.pair 2 (Nat.pair b a)) (Nat.pair 0 0)) := by
  rw [transCode_eq]
  simp [transStep]

theorem lt_pair {a : ℕ} (ha : 0 < a) (b : ℕ) : b < Nat.pair a b :=
  (Nat.lt_add_of_pos_left ha).trans_le (Nat.add_le_pair a b)

theorem transCode_imp (a b : ℕ) : transCode (Nat.pair 3 (Nat.pair a b)) =
    Nat.pair 3 (Nat.pair (transCode a) (transCode b)) := by
  have h : Nat.pair a b < Nat.pair 3 (Nat.pair a b) := lt_pair (by norm_num) _
  rw [transCode_eq]
  simp only [transStep, List.length_map, List.length_range, Nat.unpair_pair]
  rw [getD_map_transCode ((Nat.left_le_pair a b).trans_lt h),
    getD_map_transCode ((Nat.right_le_pair a b).trans_lt h)]
  simp

theorem transCode_all (a : ℕ) : transCode (Nat.pair 4 a) = Nat.pair 4 (transCode a) := by
  rw [transCode_eq]
  simp only [transStep, List.length_map, List.length_range, Nat.unpair_pair]
  rw [getD_map_transCode (lt_pair (by norm_num) _)]
  simp

theorem transCode_of_lt {a b : ℕ} (ha : a < 2) : transCode (Nat.pair a b) = Nat.pair a b := by
  rw [transCode_eq]
  simp only [transStep, List.length_map, List.length_range, Nat.unpair_pair]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The function `transCode` is primitive recursive. -/
theorem primrec_transCode : Primrec transCode := by
  have hlen : Primrec fun l : List ℕ => l.length := Primrec.list_length
  have ht : Primrec fun l : List ℕ => l.length.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hp : Primrec fun l : List ℕ => l.length.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hlen)
  have ha : Primrec fun l : List ℕ => l.length.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp hp)
  have hb : Primrec fun l : List ℕ => l.length.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hp)
  have hget : ∀ {f : List ℕ → ℕ}, Primrec f → Primrec fun l : List ℕ => l.getD (f l) 0 :=
    fun hf => (Primrec.list_getD 0).comp Primrec.id hf
  have hpair : ∀ {f g : List ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun l : List ℕ => Nat.pair (f l) (g l) := fun hf hg => Primrec₂.natPair.comp hf hg
  have hstep : Primrec transStep := by
    refine Primrec.ite (Primrec.eq.comp ht (.const 2))
      (hpair (.const 3) (hpair (hpair (.const 2) (hpair hb ha)) (.const _)))
      (Primrec.ite (Primrec.eq.comp ht (.const 3)) (hpair (.const 3) (hpair (hget ha) (hget hb)))
        (Primrec.ite (Primrec.eq.comp ht (.const 4)) (hpair (.const 4) (hget hp)) hlen))
  exact hstep.comp (Primrec.nat_rec₁ [] (Primrec.list_append.comp Primrec.snd
    (Primrec.list_cons.comp (hstep.comp Primrec.snd) (.const []))))

variable {n : ℕ}

theorem encodeTerm_ofTerm (t : PA.lang.Term (Empty ⊕ Fin n)) :
    encodeTerm (ofTerm t) = PA.termNumber t := by
  induction t with
  | var x =>
    obtain x | x := x
    · exact x.elim
    · rfl
  | func f t ih =>
    cases f
    · rfl
    · rfl
    · exact congrArg _ (congrArg₂ _ (ih 0) (ih 1))
    · exact congrArg _ (congrArg₂ _ (ih 0) (ih 1))

theorem termNumber_toTerm (t : Lₐ.Term (Empty ⊕ Fin n)) :
    PA.termNumber (toTerm t) = encodeTerm t := by
  induction t with
  | var x =>
    obtain x | x := x
    · exact x.elim
    · rfl
  | func f t ih =>
    obtain f | f := f
    · cases f
      · rfl
      · rfl
      · exact congrArg _ (congrArg₂ _ (ih 0) (ih 1))
      · exact congrArg _ (congrArg₂ _ (ih 0) (ih 1))
    · exact f.elim

theorem encode_ofFormula (φ : PA.lang.BoundedFormula Empty n) :
    encodeBoundedFormula (ofFormula φ) = transCode (PA.goedelNumber φ) := by
  induction φ with
  | falsum => exact (transCode_of_lt (by norm_num)).symm
  | equal s t =>
    rw [PA.goedelNumber, transCode_of_lt (by norm_num), ← encodeTerm_ofTerm, ← encodeTerm_ofTerm]
    rfl
  | rel r t =>
    cases r
    rw [PA.goedelNumber, transCode_rel, ← encodeTerm_ofTerm, ← encodeTerm_ofTerm]
    rfl
  | imp φ ψ h₁ h₂ =>
    rw [PA.goedelNumber, transCode_imp, ← h₁, ← h₂]
    rfl
  | all φ h =>
    rw [PA.goedelNumber, transCode_all, ← h]
    rfl

theorem goedelNumber_toFormula (φ : Lₐ.BoundedFormula Empty n) :
    PA.goedelNumber (toFormula φ) = transCode (encodeBoundedFormula φ) := by
  induction φ with
  | falsum => exact (transCode_of_lt (by norm_num)).symm
  | equal s t =>
    rw [encodeBoundedFormula, transCode_of_lt (by norm_num), ← termNumber_toTerm,
      ← termNumber_toTerm]
    rfl
  | rel r t =>
    obtain r | r := r
    · exact r.elim
    · cases r
      rw [encodeBoundedFormula, transCode_rel, ← termNumber_toTerm, ← termNumber_toTerm]
      rfl
  | imp φ ψ h₁ h₂ =>
    rw [encodeBoundedFormula, transCode_imp, ← h₁, ← h₂]
    rfl
  | all φ h =>
    rw [encodeBoundedFormula, transCode_all, ← h]
    rfl

/-- The numbers of the translations of the sentences in a theory. -/
theorem image_encodeSentence_ofFormula (A : PA.lang.Theory) :
    encodeSentence '' (ofFormula '' A : Lₐ.Theory) =
      transCode '' {n | ∃ φ ∈ A, PA.goedelNumber φ = n} := by
  ext m
  constructor <;> rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  · exact ⟨_, ⟨φ, hφ, rfl⟩, (encode_ofFormula φ).symm⟩
  · exact ⟨_, ⟨φ, hφ, rfl⟩, encode_ofFormula φ⟩

theorem goedelNumber_image_toFormula (B : Lₐ.Theory) :
    {n | ∃ φ ∈ (toFormula '' B : PA.lang.Theory), PA.goedelNumber φ = n} =
      transCode '' (encodeSentence '' B) := by
  ext m
  constructor <;> rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  · exact ⟨_, ⟨φ, hφ, rfl⟩, (goedelNumber_toFormula φ).symm⟩
  · exact ⟨_, ⟨φ, hφ, rfl⟩, goedelNumber_toFormula φ⟩

/-- The translation of numbers takes definable sets of natural numbers to definable sets. -/
theorem definable_image_transCode {S : Set ℕ} (hS : (∅ : Set ℕ).Definable₁ Lₐ S) :
    (∅ : Set ℕ).Definable₁ Lₐ (transCode '' S) := by
  have h₁ : Main.Arith fun n => n ∈ S := definable₁_iff.1 hS
  have h₂ : Main.Arith fun x => x.unpair.2 ∈ S ∧ transCode x.unpair.2 = x.unpair.1 :=
    (h₁.comp (Primrec.snd.comp Primrec.unpair)).and (PrimrecPred.arith (Primrec.eq.comp
      (primrec_transCode.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.fst.comp Primrec.unpair)))
  refine definable₁_iff.2 (h₂.ex.congr fun m => ?_)
  simp

/-- The two languages have the same definable sets of natural numbers. -/
theorem definable_nat_iff {S : Set ℕ} :
    (∅ : Set ℕ).Definable₁ PA.lang S ↔ (∅ : Set ℕ).Definable₁ Lₐ S := by
  have h := definable_iff (M := ℕ) (A := ∅) (S := {x : Fin 1 → ℕ | x 0 ∈ S})
  rw [toLibrary_eq ℕ] at h
  exact h

end Codes

/-! ### The theorems -/

/-- **The theory `PA.theory` and the models of Peano arithmetic.** A structure `M` for the language
of arithmetic is a model of the theory `PA.theory` if and only if it is given, as in
`PA.instStructure`, by the operations and the order of a model of Peano arithmetic. -/
theorem models_PA_iff (M : Type u) [i : PA.lang.Structure M] :
    M ⊨ PA.theory ↔ ∃ _ : PA.Model M, i = PA.instStructure M := by
  constructor
  · intro h
    refine exists_model_eq M ?_
    let _ := toLibrary M
    refine (Theory.model_iff _).2 fun φ hφ => (realize_toFormula φ _ _).1 (h.realize_of_mem _ ?_)
    intro N _
    let _ := toLibrary N
    exact (realize_toFormula φ _ _).2 ((models_peanoTheory (M := N)).realize_of_mem φ hφ)
  · rintro ⟨_, rfl⟩
    have : Infinite M := .of_injective (Nat.cast : ℕ → M) Nat.cast_injective
    -- a countable model with the same theory
    obtain ⟨N, hMN, -⟩ := exists_elementarilyEquivalent_card_eq PA.lang M (Cardinal.aleph0.{0})
      le_rfl
      (Cardinal.lift_le.2 card_lang_le |>.trans (by simp))
    refine (Theory.model_iff _).2 fun φ hφ => (hMN.realize_sentence φ).2
      (realize_of_mem_theory (exists_model_eq N ?_) hφ)
    let _ := toLibrary N
    let _ := toLibrary M
    exact (Theory.model_iff _).2 fun ψ hψ => (realize_toFormula ψ _ _).1
      ((hMN.realize_sentence _).1
        ((realize_toFormula ψ _ _).2 ((models_peanoTheory (M := M)).realize_of_mem ψ hψ)))

/-- A structure for `PA.lang` satisfies the theory `PA.theory` if and only if it satisfies the
axioms of the library. -/
theorem models_theory_iff (M : Type u) [PA.lang.Structure M] :
    M ⊨ PA.theory ↔ (letI := toLibrary M; M ⊨ peanoTheory) := by
  rw [models_PA_iff]
  constructor
  · rintro ⟨_, rfl⟩
    exact models_peanoTheory
  · exact exists_model_eq M

/-- **The main theorem.** Every consistent arithmetical extension `T` of Peano arithmetic has a
nonstandard model `M` of cardinality `2 ^ ℵ₀` such that the order of `M` is not isomorphic to the
order of any model `N` of true arithmetic. So `𝒪_T ≠ 𝒪_Th(ℕ)`. -/
theorem exists_forall_not_orderIso_of_isArithmetical (T : PA.lang.Theory) (hPA : PA.theory ⊆ T)
    (hT : T.IsSatisfiable) (hA : PA.IsArithmetical T) :
    ∃ (M : Type) (_ : PA.Model M), M ⊨ T ∧ PA.IsNonstandard M ∧
      Cardinal.mk M = Cardinal.continuum ∧
        ∀ (N : Type u) [PA.Model N], N ⊨ PA.lang.completeTheory ℕ → IsEmpty (M ≃o N) := by
  obtain ⟨A, hAT, hA⟩ := hA
  -- the translation of the axioms `A`, and the set of all sentences that follow from it
  let A' : Lₐ.Theory := ofFormula '' A
  let T' : Lₐ.Theory := {σ | A' ⊨ᵇ σ}
  have hmod : ∀ (K : Type) [PA.lang.Structure K],
      (letI := toLibrary K; K ⊨ A') ↔ K ⊨ T := fun K _ => by
    have : Nonempty K := ⟨Structure.funMap (L := PA.lang) PA.Func.zero ![]⟩
    exact (model_ofFormula_iff K A).trans (model_iff_of_forall_models_iff hAT K)
  have hT' : ∀ (K : Type) [Lₐ.Structure K] [Nonempty K], K ⊨ A' → K ⊨ T' :=
    fun K _ _ _ => (Theory.model_iff _).2 fun σ hσ =>
      Theory.ModelsBoundedFormula.realize_sentence hσ K
  have hA'T' : A' ⊆ T' := fun σ hσ => Theory.models_sentence_of_mem hσ
  have hPA' : peanoTheory ⊆ T' := fun σ hσ => Theory.models_sentence_iff.2 fun K => by
    obtain ⟨j, hj⟩ := exists_toLibrary_eq K
    have h := (hmod K).1 (by rw [hj]; exact K.is_model)
    have h' := (models_theory_iff K).1 (h.mono hPA)
    rw [hj] at h'
    exact h'.realize_of_mem σ hσ
  have hsat : T'.IsSatisfiable := by
    obtain ⟨K⟩ := hT
    let _ := toLibrary K
    have := hT' K ((hmod K).2 K.is_model)
    exact Theory.Model.isSatisfiable K
  have harith : Arithmetical T' := by
    refine ⟨A', models_iff_of_forall_model_iff fun K _ _ => ⟨hT' K, fun hK => hK.mono hA'T'⟩, ?_⟩
    rw [image_encodeSentence_ofFormula]
    exact definable_image_transCode (definable_nat_iff.1 hA)
  obtain ⟨M, _, hM, hns, hcard, h⟩ := main.{u} hPA' hsat harith
  have : M ⊨ peanoTheory := hM.mono hPA'
  refine ⟨M, modelOfLibrary M, ?_, nonstandard_iff.1 hns, hcard, fun N _ hN => ⟨fun e => ?_⟩⟩
  · let _ := modelOfLibrary M
    refine (hmod M).1 ?_
    rw [toLibrary_modelOfLibrary]
    exact hM.mono hA'T'
  · let _ := compatible N
    rw [models_completeTheory_iff, toLibrary_eq ℕ] at hN
    exact h N hN ⟨e.toEquiv, fun x y => (relMap_le (R := M) ![x, y]).trans
      (e.map_rel_iff.symm.trans (relMap_le (R := N) ![e x, e y]).symm)⟩

/-- Peano arithmetic is arithmetical. So the first theorem is a special case of the second one. -/
theorem isArithmetical_PA : PA.IsArithmetical PA.theory := by
  obtain ⟨B, hB, hdef⟩ := arithmetical_peanoTheory
  refine ⟨toFormula '' B, models_iff_of_forall_model_iff fun K _ _ => ?_, ?_⟩
  · let _ := toLibrary K
    rw [model_toFormula_iff, models_theory_iff, model_iff_of_forall_models_iff hB]
  · rw [goedelNumber_image_toFormula]
    exact definable_nat_iff.2 (definable_image_transCode hdef)

/-- **The main theorem, for Peano arithmetic.** There is a nonstandard model `M` of Peano arithmetic
of cardinality `2 ^ ℵ₀` such that the order of `M` is not isomorphic to the order of any model `N`
of true arithmetic. So the order type of `M` belongs to `𝒪_PA`, but not to `𝒪_Th(ℕ)`. -/
theorem exists_forall_not_orderIso :
    ∃ (M : Type) (_ : PA.Model M), PA.IsNonstandard M ∧ Cardinal.mk M = Cardinal.continuum ∧
      ∀ (N : Type u) [PA.Model N], N ⊨ PA.lang.completeTheory ℕ → IsEmpty (M ≃o N) := by
  have hs : PA.theory.IsSatisfiable := by
    have : ℕ ⊨ PA.theory := (models_theory_iff ℕ).2 (by rw [toLibrary_eq ℕ]; infer_instance)
    exact Theory.Model.isSatisfiable ℕ
  obtain ⟨M, i, -, h⟩ := exists_forall_not_orderIso_of_isArithmetical.{u} PA.theory subset_rfl hs
    isArithmetical_PA
  exact ⟨M, i, h⟩

/-- The theorem of the library, for models of Peano arithmetic as they are defined here. -/
theorem exists_library_model : ∃ T : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsComplete ∧
    ∃ (M : Type) (_ : Lₐ.Structure M) (_ : M ⊨ peanoTheory), M ⊨ Lₐ.completeTheory ℕ ∧
      Nonstandard M ∧ ∀ (N : Type u) [PA.Model N], N ⊨ T → IsEmpty (M ≃o N) := by
  obtain ⟨T, α, _, hT, hc, ⟨M, _, hM, hns, hα⟩, h⟩ := true_arithmetic.{u}
  have : M ⊨ peanoTheory := hM.mono peanoTheory_subset_completeTheory
  obtain ⟨K⟩ := hc.1
  have : K ⊨ peanoTheory := K.is_model.mono hT
  let _ := modelOfLibrary K
  refine ⟨PA.lang.completeTheory K, fun φ hφ => hφ K, completeTheory.isComplete PA.lang K, M,
    inferInstance, inferInstance, hM, hns, fun N _ hN => ⟨fun e => ?_⟩⟩
  let _ := compatible N
  rw [models_completeTheory_iff, toLibrary_modelOfLibrary K] at hN
  refine h N (hN.mono fun φ hφ => K.is_model.realize_of_mem φ hφ) ?_
  obtain ⟨f⟩ := hasOrder_iff.1 hα
  exact ⟨(e.symm.trans f).toEquiv, fun x y =>
    (relMap_le (R := N) ![x, y]).trans (e.symm.trans f).map_rel_iff.symm⟩

/-- The order of a nonstandard model of true arithmetic, as an order type of any size, belongs to
the classes for true arithmetic and for Peano arithmetic. -/
theorem mem_nonstandardOrderTypes (M : Type) [Lₐ.Structure M] (hM : M ⊨ Lₐ.completeTheory ℕ)
    (hns : Nonstandard M) {α : Type u} [LinearOrder α] (hα : HasOrder M α) :
    OrderType.type α ∈ nonstandardOrderTypes.{u} (PA.lang.completeTheory ℕ) ∧
      OrderType.type α ∈ nonstandardOrderTypes.{u} PA.theory := by
  obtain ⟨N, _, hN, hns', hNα⟩ := type_mem_orderTypes_iff.1 (type_mem_orderTypes hM hns hα)
  have : N ⊨ peanoTheory := hN.mono peanoTheory_subset_completeTheory
  obtain ⟨e⟩ := hasOrder_iff.1 hNα
  let _ := modelOfLibrary N
  exact ⟨⟨N, modelOfLibrary N, models_trueArithmetic N hN, nonstandard_iff.1 hns', e.type_congr⟩,
    ⟨N, modelOfLibrary N, (models_PA_iff N).2 ⟨_, rfl⟩, nonstandard_iff.1 hns', e.type_congr⟩⟩

/-- **The two other forms of the question.** There is an extension `T` of Peano arithmetic such that
`𝒪_T ≠ 𝒪_Th(ℕ)` and `𝒪_T ≠ 𝒪_PA`. The theory `T` can be complete. -/
theorem exists_isComplete_ne_trueArithmetic :
    ∃ T : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsComplete ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} (PA.lang.completeTheory ℕ) ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} PA.theory := by
  obtain ⟨T, hT, hc, M, _, _, hM, hns, h⟩ := exists_library_model.{u}
  have hmem := mem_nonstandardOrderTypes M hM hns (hasOrder_iff.2 ⟨ULift.orderIso.{u}.symm⟩)
  have hnot : OrderType.type (ULift.{u} M) ∉ nonstandardOrderTypes.{u} T := by
    rintro ⟨N, _, hN, -, hNM⟩
    obtain ⟨e⟩ := OrderType.type_eq_type.1 hNM
    exact (h N hN).false (ULift.orderIso.{u}.symm.trans e.symm)
  exact ⟨T, hT, hc, fun h => hnot (h ▸ hmem.1), fun h => hnot (h ▸ hmem.2)⟩

/-- **The answer to the question of Galeotti and Löwe is yes.** There are consistent extensions `T`
and `T'` of Peano arithmetic such that `𝒪_T ≠ 𝒪_T'`. -/
theorem exists_nonstandardOrderTypes_ne :
    ∃ T T' : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsSatisfiable ∧ PA.theory ⊆ T' ∧ T'.IsSatisfiable ∧
      nonstandardOrderTypes.{u} T ≠ nonstandardOrderTypes.{u} T' := by
  obtain ⟨T, hT, hc, -, h⟩ := exists_isComplete_ne_trueArithmetic.{u}
  exact ⟨T, PA.theory, hT, hc.1, subset_rfl, hc.1.mono hT, h⟩

/-- **A model of true arithmetic with a new order.** There are a complete extension `T` of Peano
arithmetic and a nonstandard model `M` of true arithmetic such that the order of `M` is not
isomorphic to the order of any model `N` of `T`. The model `M` is uncountable, because all countable
nonstandard models have isomorphic orders. -/
theorem exists_isComplete_forall_not_orderIso :
    ∃ T : PA.lang.Theory, PA.theory ⊆ T ∧ T.IsComplete ∧
      ∃ (M : Type) (_ : PA.Model M), M ⊨ PA.lang.completeTheory ℕ ∧ PA.IsNonstandard M ∧
        ∀ (N : Type u) [PA.Model N], N ⊨ T → IsEmpty (M ≃o N) := by
  obtain ⟨T, hT, hc, M, _, _, hM, hns, h⟩ := exists_library_model.{u}
  exact ⟨T, hT, hc, M, modelOfLibrary M, models_trueArithmetic M hM, nonstandard_iff.1 hns, h⟩

/-- **A long interval that does not embed in a short one.** There are a model `M` of true arithmetic
and an element `B` of `M` that is larger than all natural numbers with the following property: there
is no function `f` on `M`, definable or not, that takes the elements below `B²` to elements below
`B` and is strictly increasing on them. -/
theorem exists_sq_not_embeds :
    ∃ (M : Type) (_ : PA.Model M) (B : M),
      M ⊨ PA.lang.completeTheory ℕ ∧ (∀ n : ℕ, (n : M) < B) ∧
        ¬ ∃ f : M → M, ∀ x < B ^ 2, f x < B ∧ ∀ y < x, f y < f x := by
  obtain ⟨M, _, hM, _, B, hB, h, -⟩ := exists_model
  refine ⟨M, modelOfLibrary M, B, models_trueArithmetic M hM, hB, fun ⟨f, hf⟩ => h ⟨f, ?_, ?_⟩⟩
  · exact fun x _ y hy hxy => (hf y hy).2 x hxy
  · exact fun x hx => (hf x hx).1

end P0092
