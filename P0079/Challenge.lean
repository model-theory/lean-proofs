module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability

/-!
# An unstable theory whose generic automorphisms are axiomatizable

Let `T` be a complete and model complete theory, and let `T_σ` be the theory of all models of `T`
with a distinguished automorphism `σ`. If `T_σ` has a model companion, then the models of the
companion are the existentially closed models of `T_σ`, that is, the pairs `(M, σ)` with a *generic*
automorphism `σ`. For the theory of algebraically closed fields of a given characteristic there is a
model companion, the theory ACFA. How far does this generalize? H. Kikyo and A. Pillay, *The
definable multiplicity property and generic automorphisms*, Ann. Pure Appl. Logic 106 (2000), page
264, write TA for the model companion of `T_σ` and say: "We conjecture that TA does not exist if T
is unstable." So the question is:

*If `T_σ` has a model companion, must `T` be stable?*

A second form is due to Pillay (see H. Kikyo and S. Shelah, *The strict order property and generic
automorphisms*, J. Symb. Log. 67 (2002), Section 1): if `T` has the finite cover property, does
`T_σ` always fail to have a model companion?

The answer was known to be yes if `T` does not have the independence property (H. Kikyo, *Model
companions of theories with an automorphism*, J. Symb. Log. 65 (2000), Theorem 3.1, and for stable
`T` in the second form Fact 3.5, a theorem of K. Zh. Kudaibergenov) and if `T` has the strict order
property (Kikyo and Shelah, Theorem 1). It was not known for all simple unstable theories (H. Kikyo,
*On generic predicates and automorphisms*, RIMS Kôkyûroku 1390 (2004), page 1).

In general the answer is no, to both forms of the question. A. B. Palabıyık has also proved this, in
*An unstable theory with an axiomatizable generic automorphism* (GitHub, 2026), with two spaces and
a pairing. The counterexample here was found independently and is similar. It is the theory of all
infinite symplectic spaces over the field with two elements, that is, of all infinite vector spaces
over this field with a nondegenerate alternating bilinear form.

* `P0079.exists_unstable_modelCompanion_withAut`: this theory `T` is complete, has quantifier
  elimination and is not stable, and `T_σ` has a model companion.
* `P0079.not_forall_modelCompanion_withAut_isStable`: the answer to the first form.
* `P0079.not_forall_fcp_not_modelCompanion_withAut`: the answer to the second form.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`. The tuples of length 0, 1 and 2 are written as
  `![]`, `![v]` and `![v, w]`.
* The textbooks define stability and the independence property in a monster model of a complete
  theory `T`. Here the tuples lie in some nonempty model of `T`. For complete theories this is the
  same, by compactness.
* `Type (max u v u₁ u₂)` and `Type (max u v)` are bounds of Lean for the size of the models. By the
  theorem of Löwenheim and Skolem they are no restriction. The numbers in `Language.{0, 0}` are
  bounds of the same kind for the size of a language, and `M : Type` says that `M` is a set of any
  size below such a bound.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`; `φ ⇔[T] ψ` says that `φ` and `ψ` are
  equivalent in all models of `T`; `ψ.IsQF` says that `ψ` has no quantifiers. The elements of
  `M ↪[L] N` are the embeddings of the structure `M` into `N`, and those of `ModelType T` are the
  nonempty models of `T`.
* `L.Functions n` and `L.Relations n` are the sets of the function symbols and of the relation
  symbols of `L` with `n` arguments. `funMap f x` is the value of the symbol `f` at the tuple `x` in
  a structure, and `RelMap R x` says that the relation `R` holds for `x`. `L.sum L'` is the disjoint
  union of two languages; its symbols are written with `Sum.inl` if they come from `L`, and with
  `Sum.inr` if they come from `L'`. `LHom.sumInl` is the inclusion of `L` in it.
* In the axioms of `T_σ`, `var (Sum.inr i)` is the variable `xᵢ`, `func f t` is the term
  `f(t₀, t₁, …)`, and `s.equal t`, `φ.imp ψ`, `φ.iff ψ` are the formulas `s = t`, `φ → ψ`, `φ ↔ ψ`.
  `Formula.iAlls (Fin n) φ` and `Formula.iExs (Fin n) φ` are the formulas `∀ x₀ … xₙ₋₁, φ` and
  `∃ x₀ … xₙ₋₁, φ`.
* `ZMod 2` is the field with two elements. `Module (ZMod 2) M` says that `M` is a vector space over
  it, and the elements of `LinearMap.BilinForm (ZMod 2) M` are the bilinear forms on `M`.
-/

@[expose] public noncomputable section

open FirstOrder

universe u v u₁ u₂ w

namespace FirstOrder.Language

open Structure

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Stability, the independence property and the finite cover property -/

namespace Formula

variable (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M]

/-- The formula `φ(x; y)` has the **order property** in `M`: there are tuples `a₀, a₁, a₂, …` and
`b₀, b₁, b₂, …` such that `φ(aᵢ; bⱼ)` is true if and only if `i < j`. (E. Casanovas, *Stable and
simple theories*, lecture notes, 2007, Definition 2.7.) -/
def HasOrderPropertyIn : Prop :=
  ∃ (a : ℕ → α → M) (b : ℕ → β → M), ∀ i j : ℕ, φ.Realize (Sum.elim (a i) (b j)) ↔ i < j

/-- There are `n` tuples `b₀, …, bₙ₋₁` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def HasIndependencePropertyAt (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

/-- There are `n` tuples `b₀, …, bₙ₋₁` in `M` such that no tuple satisfies all the formulas
`φ(x; b₀), …, φ(x; bₙ₋₁)`, but for every index `j` some tuple satisfies all of them with the
possible exception of `φ(x; bⱼ)`. -/
def HasFiniteCoverPropertyAt (n : ℕ) : Prop :=
  ∃ b : Fin n → β → M, (¬ ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i))) ∧
    ∀ j, ∃ a : α → M, ∀ i, i ≠ j → φ.Realize (Sum.elim a (b i))

end Formula

namespace Theory

/-- The formula `φ(x; y)` has the order property in some model of `T`. -/
def HasOrderProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasOrderPropertyIn M

/-- The formula `φ(x; y)` is stable in `T`: it does not have the order property. (E. Casanovas,
Proposition 2.10. The definition there, 2.4, is by the number of types.) -/
def IsStableFormula (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop := ¬ T.HasOrderProperty φ

/-- The theory `T` is **stable**: all formulas `φ(x; y)` in finitely many variables are stable in
`T`. (E. Casanovas, Definition 2.21.) -/
def IsStable (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), T.IsStableFormula φ

/-- The formula `φ(x; y)` has the **independence property** in `T`: for every `n` there are tuples
`b₀, …, bₙ₋₁` in a model of `T` such that every set of indices is the set of all `i` for which
`φ(a; bᵢ)` is true, for a suitable tuple `a`. (E. Casanovas, Definition 2.15 and Remark 2.16, where
`x` and `y` are exchanged.) -/
def HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The formula `φ(x; y)` has the **finite cover property** in `T`: for arbitrarily large `n` there
are tuples `b₀, …, bₙ₋₁` in a model of `T` such that the formulas `φ(x; b₀), …, φ(x; bₙ₋₁)` have no
common solution, but get one if any one of them is omitted. (S. Shelah, *Stability, the f.c.p., and
superstability*, Ann. Math. Logic 3 (1971), Definition 3.2.) -/
def HasFiniteCoverProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ m : ℕ, ∃ n ≥ m, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasFiniteCoverPropertyAt M n

/-- The theory `T` does not have the independence property: no formula `φ(x; y)` in finitely many
variables has it. -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

/-- The theory `T` does not have the finite cover property: no formula `φ(x; y)` in finitely many
variables has it. -/
def IsNFCP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasFiniteCoverProperty φ

end Theory

/-! ### The theory of all models of `T` with an automorphism -/

/-- The only symbol of `autLanguage`, a function symbol with one argument. -/
inductive AutFunction : ℕ → Type
  | aut : AutFunction 1

/-- The language that consists of a symbol `σ` for a function of one variable. -/
def autLanguage : Language.{0, 0} := ⟨AutFunction, fun _ => Empty⟩

/-- The language `L ∪ {σ}`. -/
abbrev withAut (L : Language.{u, v}) : Language.{u, v} := L.sum autLanguage

/-- The symbol `σ` of `L ∪ {σ}`. -/
def autSymbol : L.withAut.Functions 1 := Sum.inr AutFunction.aut

/-- The term `σ t`. -/
def Term.aut {α : Type*} (t : L.withAut.Term α) : L.withAut.Term α := func autSymbol ![t]

/-- The axiom `∀ x₀ x₁, σ x₀ = σ x₁ → x₀ = x₁`. -/
def autInjective : L.withAut.Sentence :=
  Formula.iAlls (Fin 2) <| ((var (Sum.inr 0) : L.withAut.Term (Empty ⊕ Fin 2)).aut.equal
    (var (Sum.inr 1) : L.withAut.Term (Empty ⊕ Fin 2)).aut).imp
      ((var (Sum.inr 0) : L.withAut.Term (Empty ⊕ Fin 2)).equal (var (Sum.inr 1)))

/-- The axiom `∀ y, ∃ x, σ x = y`. Here `x` is `var (Sum.inr 0)`, and `y` is the other variable. -/
def autSurjective : L.withAut.Sentence :=
  Formula.iAlls (Fin 1) <| Formula.iExs (Fin 1) <|
    (var (Sum.inr 0) : L.withAut.Term ((Empty ⊕ Fin 1) ⊕ Fin 1)).aut.equal
      (var (Sum.inl (Sum.inr 0)))

/-- The axiom `∀ x, σ (f x) = f (σ x)` for a function symbol `f` of `L` with `n` arguments. Here `x`
is a tuple of length `n`, and `σ x` is the tuple of the values of `σ` at its entries. -/
def autFunctionAxiom {n : ℕ} (f : L.Functions n) : L.withAut.Sentence :=
  Formula.iAlls (Fin n) <|
    (func (LHom.sumInl.onFunction f) fun i => var (Sum.inr i) :
        L.withAut.Term (Empty ⊕ Fin n)).aut.equal
      (func (LHom.sumInl.onFunction f) fun i => (var (Sum.inr i) : L.withAut.Term _).aut)

/-- The axiom `∀ x, R (σ x) ↔ R x` for a relation symbol `R` of `L` with `n` arguments. -/
def autRelationAxiom {n : ℕ} (R : L.Relations n) : L.withAut.Sentence :=
  Formula.iAlls (Fin n) <|
    (Relations.formula (L := L.withAut) (LHom.sumInl.onRelation R)
      fun i => (var (Sum.inr i) : L.withAut.Term (Empty ⊕ Fin n)).aut).iff
    (Relations.formula (L := L.withAut) (LHom.sumInl.onRelation R)
      fun i => (var (Sum.inr i) : L.withAut.Term (Empty ⊕ Fin n)))

/-- The theory **`T_σ`** of all models of `T` with a distinguished automorphism `σ`. Its axioms are
those of `T` and the axioms above, for all symbols of `L`. They say that `σ` is an automorphism.
(H. Kikyo, *Model companions of theories with an automorphism*, Section 3.) -/
def Theory.withAut (T : L.Theory) : L.withAut.Theory :=
  LHom.sumInl.onTheory T ∪ {autInjective, autSurjective} ∪
    ((⋃ n, Set.range (autFunctionAxiom (L := L) (n := n))) ∪
      ⋃ n, Set.range (autRelationAxiom (L := L) (n := n)))

/-! ### Model companions -/

namespace Theory

/-- The theory `T` is **model complete**: every embedding between nonempty models of `T` is
elementary, that is, it preserves the truth of all formulas. (H. Kikyo, Section 2.) -/
def IsModelComplete (T : L.Theory) : Prop :=
  ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
    [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → M),
    φ.Realize (f ∘ x) ↔ φ.Realize x

/-- The condition `S.IsModelCompanion T` says that the theory `S` is a **model companion** of the
theory `T` in the same language. (H. Kikyo, Definition 2.1.) -/
structure IsModelCompanion (S T : L.Theory) : Prop where
  /-- `S` is model complete. -/
  isModelComplete : S.IsModelComplete
  /-- Every model of `T` can be embedded into a model of `S`. -/
  exists_embedding_companion (M : ModelType.{u, v, max u v} T) :
    ∃ N : ModelType.{u, v, max u v} S, Nonempty (M ↪[L] N)
  /-- Every model of `S` can be embedded into a model of `T`. -/
  exists_embedding_original (M : ModelType.{u, v, max u v} S) :
    ∃ N : ModelType.{u, v, max u v} T, Nonempty (M ↪[L] N)

end Theory

end FirstOrder.Language

/-! ### The example and the theorems -/

namespace P0079

open FirstOrder.Language Structure

/-- The function symbols of the language of the example: `zero` for the vector `0`, and `add` for
the addition of two vectors. -/
inductive SympFunc : ℕ → Type
  | zero : SympFunc 0
  | add : SympFunc 2

/-- The only relation symbol of the language of the example. It has two arguments. -/
inductive SympRel : ℕ → Type
  | one : SympRel 2

/-- The language of the example, with the symbols `zero`, `add` and `one`. -/
def sympLanguage : Language.{0, 0} := ⟨SympFunc, SympRel⟩

/-- The structure `M` is a **symplectic space** over the field with two elements: it is a vector
space over this field with a bilinear form `B` that is alternating (`B v v = 0` for all `v`) and
nondegenerate (for every `v ≠ 0` there is some `w` with `B v w ≠ 0`). The symbols `zero` and `add`
have their usual meaning, and `one` is the relation `B v w = 1`. -/
def IsSymplecticSpace (M : Type*) [sympLanguage.Structure M] : Prop :=
  ∃ (_ : AddCommGroup M) (_ : Module (ZMod 2) M) (B : LinearMap.BilinForm (ZMod 2) M),
    (∀ v, B v v = 0) ∧ (∀ v, v ≠ 0 → ∃ w, B v w ≠ 0) ∧
    funMap (L := sympLanguage) (M := M) SympFunc.zero ![] = 0 ∧
    (∀ v w : M, funMap (L := sympLanguage) SympFunc.add ![v, w] = v + w) ∧
    ∀ v w : M, RelMap (L := sympLanguage) SympRel.one ![v, w] ↔ B v w = 1

/-- **The counterexample.** There is a theory `T` whose models are exactly the infinite symplectic
spaces over the field with two elements. It is complete, it has quantifier elimination, it is model
complete, and it is not stable; it has the independence property and the finite cover property. The
theory `T_σ` of all models of `T` with a distinguished automorphism has a model companion `S`, and
`S` is complete. -/
theorem exists_unstable_modelCompanion_withAut :
    ∃ T : sympLanguage.Theory,
      (∀ (M : Type) [sympLanguage.Structure M], M ⊨ T ↔ Infinite M ∧ IsSymplecticSpace M) ∧
      T.IsComplete ∧
      (∀ (n : ℕ) (φ : sympLanguage.Formula (Fin n)),
        ∃ ψ : sympLanguage.Formula (Fin n), ψ.IsQF ∧ φ ⇔[T] ψ) ∧
      T.IsModelComplete ∧ ¬ T.IsStable ∧ ¬ T.IsNIP ∧ ¬ T.IsNFCP ∧
      ∃ S : sympLanguage.withAut.Theory, S.IsModelCompanion T.withAut ∧ S.IsComplete := by
  sorry

/-- **The conjecture of Kikyo and Pillay is false.** It is not true that every complete and model
complete theory `T` for which `T_σ` has a model companion is stable. -/
theorem not_forall_modelCompanion_withAut_isStable :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete →
      (∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut) → T.IsStable := by
  sorry

/-- **The conjecture in the form with the finite cover property is false.** It is not true that for
every complete and model complete theory `T` with the finite cover property the theory `T_σ` has no
model companion. -/
theorem not_forall_fcp_not_modelCompanion_withAut :
    ¬ ∀ (L : Language.{0, 0}) (T : L.Theory), T.IsComplete → T.IsModelComplete → ¬ T.IsNFCP →
      ¬ ∃ S : L.withAut.Theory, S.IsModelCompanion T.withAut := by
  sorry

end P0079
