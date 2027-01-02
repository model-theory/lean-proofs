module

public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.ArithmetizedCompleteness
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.Basic
public import Formalized.Vendor.AlphaCentauri.FirstOrder.Tarski.Type

/-!
# P0026: definitions

`M` is a model of `𝗣𝗔`. The formulas "in the sense of `M`" are the elements of `M` which satisfy the
arithmetized syntax of Foundation: `IsSemiformula L n p` says that `p` is a formula of the language
`L` whose bound variables `#i` that are not bound in `p` satisfy `i < n`; the free variables are
`&a` for `a : M`. Formulas are in negation normal form: they are built from atomic formulas and
negated atomic formulas by `⊤, ⊥, ∧, ∨, ∀, ∃`, and `neg L p` is the dual formula.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026

/-! ## Two more languages -/

/-- The function symbols of the language `{+, ·, =, <}`. -/
inductive FrugalFunc : ℕ → Type
  | add : FrugalFunc 2
  | mul : FrugalFunc 2

/-- The language `{+, ·, =, <}`: the language `ℒₒᵣ = {0, 1, +, ·, =, <}` without its constants.
A formula of `ℒₒᵣ` is *frugal* if no closed term occurs in it. Every closed term contains `0` or
`1`, so the frugal formulas are exactly the formulas of this language. -/
@[reducible] def Lf : Language where
  Func := FrugalFunc
  Rel := Language.ORing.Rel

instance : Lf.Eq := ⟨Language.ORing.Rel.eq⟩
instance : Lf.LT := ⟨Language.ORing.Rel.lt⟩
instance : Lf.Add := ⟨FrugalFunc.add⟩
instance : Lf.Mul := ⟨FrugalFunc.mul⟩

instance (k) : Encodable (Lf.Func k) where
  encode := fun x ↦ match x with
    | .add => 0
    | .mul => 1
  decode := fun e ↦ match k, e with
    | 2, 0 => some .add
    | 2, 1 => some .mul
    | _, _ => none
  encodek := fun x ↦ by rcases x <;> simp

instance (k) : Encodable (Lf.Rel k) := inferInstanceAs (Encodable ((ℒₒᵣ).Rel k))

instance : Lf.LORDefinable where
  func := .mkSigma “k f. (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1)”
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)”
  func_iff {k c} := by
    suffices c ∈ Set.range (Encodable.encode : Lf.Func k → ℕ) ↔
        (k = 2 ∧ c = 0) ∨ (k = 2 ∧ c = 1) by simpa using! this
    constructor
    · rintro ⟨f, rfl⟩
      rcases f with _ | _
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨FrugalFunc.add, rfl⟩
      · exact ⟨FrugalFunc.mul, rfl⟩
  rel_iff {k c} := by
    simpa using! Language.ORing.of_mem_range_encode_rel

/-- The relation symbols of the relational language of arithmetic. -/
inductive ArithRel : ℕ → Type
  | eq : ArithRel 2
  | add : ArithRel 3
  | mul : ArithRel 3

/-- The relational language of arithmetic: equality and the graphs of addition and
multiplication. It has no function symbols and no constants. -/
@[reducible] def Lr : Language where
  Func := fun _ ↦ Empty
  Rel := ArithRel

/-- The symbol of `Lr` for equality. -/
def Lr.eq : Lr.Rel 2 := ArithRel.eq

/-- The symbol of `Lr` for the graph of addition: `add(x, y, z)` means `x + y = z`. -/
def Lr.add : Lr.Rel 3 := ArithRel.add

/-- The symbol of `Lr` for the graph of multiplication: `mul(x, y, z)` means `x · y = z`. -/
def Lr.mul : Lr.Rel 3 := ArithRel.mul

instance (k) : Encodable (Lr.Func k) := IsEmpty.toEncodable

instance (k) : Encodable (Lr.Rel k) where
  encode := fun x ↦ match x with
    | .eq => 0
    | .add => 0
    | .mul => 1
  decode := fun e ↦ match k, e with
    | 2, 0 => some .eq
    | 3, 0 => some .add
    | 3, 1 => some .mul
    | _, _ => none
  encodek := fun x ↦ by rcases x <;> simp

instance : Lr.LORDefinable where
  func := .mkSigma “k f. k = 0 ∧ k = 1”
  rel := .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 3 ∧ r = 0) ∨ (k = 3 ∧ r = 1)”
  func_iff {k c} := by
    suffices c ∈ Set.range (Encodable.encode : Lr.Func k → ℕ) ↔ (k = 0 ∧ k = 1) by
      simpa using! this
    constructor
    · rintro ⟨f, rfl⟩
      exact f.elim
    · rintro ⟨rfl, h⟩
      exact absurd h (by decide)
  rel_iff {k c} := by
    suffices c ∈ Set.range (Encodable.encode : Lr.Rel k → ℕ) ↔
        (k = 2 ∧ c = 0) ∨ (k = 3 ∧ c = 0) ∨ (k = 3 ∧ c = 1) by simpa using! this
    constructor
    · rintro ⟨r, rfl⟩
      rcases r with _ | _ | _
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨ArithRel.eq, rfl⟩
      · exact ⟨ArithRel.add, rfl⟩
      · exact ⟨ArithRel.mul, rfl⟩

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-! The codes of the symbols of these languages (needed because the languages are reducible). -/

@[reducible] instance (k) : GödelQuote (Lf.Func k) M := gödelQuoteFunc k
@[reducible] instance (k) : GödelQuote (Lf.Rel k) M := gödelQuoteRel k
@[reducible] instance (k) : GödelQuote (Lr.Rel k) M := gödelQuoteRel k

/-! ## Disjunctions of arbitrary length -/

/-- `δ` is, in the sense of `M`, a disjunction of the formulas in the `M`-finite set `S`: it arises
from the elements of `S`, each used at least once, by applications of `∨`, in any order and with
any brackets. The set `d` is a record of the construction: every pair `(S', ε)` in `d` is either
`({ε}, ε)`, or `(S₁ ∪ S₂, ε₁ ∨ ε₂)` for pairs `(S₁, ε₁)` and `(S₂, ε₂)` in `d`. -/
def IsDisjunctionOf (S δ : M) : Prop :=
  ∃ d : M, ⟪S, δ⟫ ∈ d ∧ ∀ S' ε : M, ⟪S', ε⟫ ∈ d →
    S' = {ε} ∨ ∃ S₁ ε₁ S₂ ε₂ : M,
      ⟪S₁, ε₁⟫ ∈ d ∧ ⟪S₂, ε₂⟫ ∈ d ∧ S' = S₁ ∪ S₂ ∧ ε = ε₁ ^⋎ ε₂

/-- `T` is correct for all disjunctions in `Δ`, also for those of nonstandard length: such a
disjunction belongs to `T` if and only if one of its disjuncts does. -/
def DisjunctivelyCorrect (T Δ : Set M) : Prop :=
  ∀ δ ∈ Δ, ∀ S : M, IsDisjunctionOf S δ → (δ ∈ T ↔ ∃ σ : M, σ ∈ S ∧ σ ∈ T)

/-! ## Truth classes, language with function symbols -/

/-- `T` is a full truth class on `M`: a set of sentences of `M` which satisfies Tarski's inductive
clauses for all sentences of `M`. Here `termVal 0 t` is the value of the closed term `t` in `M`,
and `numeral a` is the numeral of `a`. -/
structure IsFullTruthClass (T : Set M) : Prop where
  isSentence : ∀ σ ∈ T, (ℒₒᵣ).IsSentence σ
  eq_iff : ∀ s t : M, (ℒₒᵣ).IsClosedTerm s → (ℒₒᵣ).IsClosedTerm t →
    ((s ^= t) ∈ T ↔ termVal 0 s = termVal 0 t)
  lt_iff : ∀ s t : M, (ℒₒᵣ).IsClosedTerm s → (ℒₒᵣ).IsClosedTerm t →
    ((s ^< t) ∈ T ↔ termVal 0 s < termVal 0 t)
  verum_mem : (^⊤ : M) ∈ T
  neg_iff : ∀ σ : M, (ℒₒᵣ).IsSentence σ → (neg ℒₒᵣ σ ∈ T ↔ σ ∉ T)
  and_iff : ∀ σ τ : M, (ℒₒᵣ).IsSentence σ → (ℒₒᵣ).IsSentence τ →
    (σ ^⋏ τ ∈ T ↔ σ ∈ T ∧ τ ∈ T)
  or_iff : ∀ σ τ : M, (ℒₒᵣ).IsSentence σ → (ℒₒᵣ).IsSentence τ →
    (σ ^⋎ τ ∈ T ↔ σ ∈ T ∨ τ ∈ T)
  all_iff : ∀ φ : M, (ℒₒᵣ).IsSemisentence 1 φ →
    (^∀ φ ∈ T ↔ ∀ a : M, substs1 ℒₒᵣ (numeral a) φ ∈ T)
  exs_iff : ∀ φ : M, (ℒₒᵣ).IsSemisentence 1 φ →
    (^∃ φ ∈ T ↔ ∃ a : M, substs1 ℒₒᵣ (numeral a) φ ∈ T)

/-- The formulas of `M` which have only finitely many free variables, counted from outside `M`. -/
def FormOmega (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Set M :=
  {φ | IsFormula ℒₒᵣ φ ∧ {x : M | x ∈ freeVariables ℒₒᵣ φ}.Finite}

/-- The frugal formulas of `M` which have only finitely many free variables. -/
def FrugOmega (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Set M :=
  {φ | IsFormula Lf φ ∧ {x : M | x ∈ freeVariables Lf φ}.Finite}

/-- The sentences of `M` which arise from a formula in `F` if closed terms are substituted for the
free variables: `w.[x]` is substituted for `&x`. -/
def Sent (F : Set M) : Set M :=
  {σ | ∃ φ ∈ F, ∃ w : M, (∀ i < len w, (ℒₒᵣ).IsClosedTerm w.[i]) ∧
    (∀ x : M, x ∈ freeVariables ℒₒᵣ φ → x < len w) ∧ σ = fvSubst ℒₒᵣ w φ}

/-! ## Enayat's partial truth classes -/

/-- The partial truth class which Enayat constructs in the proofs of Theorems 3.3 and 3.4. The
model `N = C.Model` and its truth class `C` are definable in `M`; the elements of `N` are named by
the constants `&u` of `C`. The class consists of all sentences `φ[t₁, …, t_k]`, for `φ` in `F` and
closed terms `t₁, …, t_k`, such that `φ[f(t₁°), …, f(t_k°)]` belongs to `C`. Here `t°` is the value
of `t`. A sentence can arise from several formulas in `F`. It belongs to the class if one of them
has this property. -/
def enayatClass {T₀ : ArithmeticTheory} [T₀.Presentation 𝚺 1] [𝗘𝗤 ℒₒᵣ ⪯ T₀]
    (C : Completion T₀ M) (f : M → C.Model) (F : Set M) : Set M :=
  {σ | ∃ φ ∈ F, ∃ w w' : M, len w' = len w ∧ (∀ i < len w, (ℒₒᵣ).IsClosedTerm w.[i]) ∧
    (∀ x : M, x ∈ freeVariables ℒₒᵣ φ → x < len w ∧ w'.[x] = ^&(f (termVal 0 w.[x])).val) ∧
    σ = fvSubst ℒₒᵣ w φ ∧ fvSubst ℒₒᵣ w' φ ∈ C}

/-! ## Truth classes with constants, relational language -/

/-- `T` is a full truth class with constants on `M`, for the relational language. The sentences with
constants from `M` are the formulas of `M` in the language `Lr`; the free variable `&a` is the
constant for the element `a` of `M`. -/
structure IsFullTruthClassWithConstants (T : Set M) : Prop where
  isFormula : ∀ σ ∈ T, IsFormula Lr σ
  eq_iff : ∀ a b : M, ^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] ∈ T ↔ a = b
  add_iff : ∀ a b c : M,
    ^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] ∈ T ↔ a + b = c
  mul_iff : ∀ a b c : M,
    ^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] ∈ T ↔ a * b = c
  verum_mem : (^⊤ : M) ∈ T
  neg_iff : ∀ σ : M, IsFormula Lr σ → (neg Lr σ ∈ T ↔ σ ∉ T)
  and_iff : ∀ σ τ : M, IsFormula Lr σ → IsFormula Lr τ → (σ ^⋏ τ ∈ T ↔ σ ∈ T ∧ τ ∈ T)
  or_iff : ∀ σ τ : M, IsFormula Lr σ → IsFormula Lr τ → (σ ^⋎ τ ∈ T ↔ σ ∈ T ∨ τ ∈ T)
  all_iff : ∀ φ : M, IsSemiformula Lr 1 φ → (^∀ φ ∈ T ↔ ∀ a : M, substs1 Lr ^&a φ ∈ T)
  exs_iff : ∀ φ : M, IsSemiformula Lr 1 φ → (^∃ φ ∈ T ↔ ∃ a : M, substs1 Lr ^&a φ ∈ T)

/-- The sentences with constants from `M` in which only finitely many different constants occur,
counted from outside `M`. -/
def FewConstants (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Set M :=
  {σ | IsFormula Lr σ ∧ {a : M | a ∈ freeVariables Lr σ}.Finite}

end P0026
