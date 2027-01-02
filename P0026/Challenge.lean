module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability

/-!
# Disjunctive correctness for sentences without closed terms

A. Enayat, *Satisfaction classes with approximate disjunctive correctness*, Question 3.7 of
arXiv:2308.07463v3, asks whether every countable recursively saturated model of Peano
arithmetic has a full truth class correct for certain disjunctions, even of nonstandard
length. He also asks whether the partial truth classes of his Theorems 3.3 and 3.4 extend
to full ones. In the language with function symbols both answers are negative. In the
relational language of Question 4.5 in arXiv:2308.07463v1 the first answer is positive.

The main results are at the end of this file. They follow the paper *Disjunctive correctness
for sentences without closed terms implies the consistency of Peano arithmetic*, version 3
of 1 January 2027. We use the numeral clause for quantifiers. The language with functions
has constants `0` and `1`, functions `+` and `·`, equality and the strict order. The relational
language has equality, the graphs of `+` and `·`, and a name for each element of the model.

There are two levels of syntax.
* Standard formulas in Mathlib define induction, recursive saturation and the meaning of
  definability with parameters from the whole model. The codes `PA.code` are ordinary
  natural numbers and are used only in the definition of recursive saturation.
* In `P0026.Coded`, sentences, terms, lists and finite sets inside the model are elements
  of `M`. The constructors use arithmetic in `M`. To specify recursive operations even at
  nonstandard inputs, we require their graphs to be definable and give equations on every
  appropriate input. We prove that the operations exist and that their choices do not
  affect the conclusions. The truth classes themselves are arbitrary sets of codes.
-/

@[expose] public section

section

open FirstOrder FirstOrder.Language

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

/-! ### Recursive saturation -/

/-- The Gödel number of a term in the variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. Here `Nat.pair` is
a bijection from `ℕ × ℕ` to `ℕ`. -/
def termCode {m n : ℕ} : lang.Term (Fin m ⊕ Fin n) → ℕ
  | .var (.inl i) => Nat.pair 0 i
  | .var (.inr i) => Nat.pair 1 i
  | .func .zero _ => Nat.pair 2 0
  | .func .one _ => Nat.pair 3 0
  | .func .add t => Nat.pair 4 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | .func .mul t => Nat.pair 5 (Nat.pair (termCode (t 0)) (termCode (t 1)))

/-- The **Gödel number** of a formula with the free variables `v₀, …, vₘ₋₁` and `x₀, …, xₙ₋₁`. In
Mathlib formulas are built from `⊥`, equations and relations with `→` and `∀`. -/
def code {m : ℕ} : {n : ℕ} → lang.BoundedFormula (Fin m) n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t₁ t₂ => Nat.pair 1 (Nat.pair (termCode t₁) (termCode t₂))
  | _, .rel .lt t => Nat.pair 2 (Nat.pair (termCode (t 0)) (termCode (t 1)))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (code φ) (code ψ))
  | _, .all φ => Nat.pair 4 (code φ)

/-- The structure `M` is **recursively saturated**. Let `a` be a finite tuple of elements of `M`,
and let `p` be a recursive set of formulas `φ(v, x)`. This means that the set of the Gödel numbers
of the formulas in `p` is computable. If for every finite subset `s` of `p` some element `x` of `M`
satisfies `φ(a, x)` for all `φ` in `s`, then some element `x` of `M` satisfies `φ(a, x)` for all `φ`
in `p`. -/
def IsRecursivelySaturated (M : Type*) [lang.Structure M] : Prop :=
  ∀ (m : ℕ) (a : Fin m → M) (p : Set (lang.BoundedFormula (Fin m) 1)),
    ComputablePred (fun c : ℕ => ∃ φ ∈ p, code φ = c) →
    (∀ s : Finset (lang.BoundedFormula (Fin m) 1), ↑s ⊆ p → ∃ x : M, ∀ φ ∈ s, φ.Realize a ![x]) →
    ∃ x : M, ∀ φ ∈ p, φ.Realize a ![x]

end PA

end

namespace P0026.Coded

variable {M : Type} [Zero M] [One M] [Add M] [Mul M] [LT M]

/-! ## Codes and definability -/

/-- A standard number as a numeral of the model. -/
def tag (n : ℕ) : M := Nat.rec 0 (fun _ x => x + 1) n

open Classical in
/-- Pairing in a model of PA, by the same formula as Mathlib's `Nat.pair`. -/
noncomputable def pair (x y : M) : M := if x < y then y * y + x else x * x + x + y

/-- The code of a disjunction. -/
noncomputable def lor (p q : M) : M := pair (tag 5) (pair p q) + 1

/-- A definable binary relation, with parameters from the model. -/
def D₂ (R : M → M → Prop) : Prop :=
  (Set.univ : Set M).Definable₂ PA.lang {v : M × M | R v.1 v.2}

/-- A definable ternary relation, with parameters from the model. -/
def D₃ (R : M → M → M → Prop) : Prop :=
  (Set.univ : Set M).Definable PA.lang {v : Fin 3 → M | R (v 0) (v 1) (v 2)}

/-- A definable quaternary relation, with parameters from the model. -/
def D₄ (R : M → M → M → M → Prop) : Prop :=
  (Set.univ : Set M).Definable PA.lang {v : Fin 4 → M | R (v 0) (v 1) (v 2) (v 3)}

/-- Bound variable number `i`. Index zero refers to the innermost quantifier. -/
noncomputable def bv (i : M) : M := pair 0 i + 1

/-- The name of the element `x`, represented by a free variable. -/
noncomputable def fv (x : M) : M := pair 1 x + 1

/-- The list of two arguments. Each entry is paired with the tail and one is added. -/
noncomputable def vec2 (x y : M) : M := pair x (pair y 0 + 1) + 1

/-- The list of three arguments. -/
noncomputable def vec3 (x y z : M) : M := pair x (vec2 y z) + 1

/-- An atomic formula (`true`) or its negation (`false`), with arity `k`, relation index `r`
and argument list `v`. -/
noncomputable def atom (b : Bool) (k r v : M) : M :=
  pair (if b then 0 else 1) (pair k (pair r v)) + 1

/-- The truth constant. -/
noncomputable def topC : M := pair (tag 2) 0 + 1

/-- The falsehood constant. -/
noncomputable def botC : M := pair (tag 3) 0 + 1

/-- The code of a conjunction. -/
noncomputable def land (p q : M) : M := pair (tag 4) (pair p q) + 1

/-- Universal quantification. -/
noncomputable def allQ (p : M) : M := pair (tag 6) p + 1

/-- Existential quantification. -/
noncomputable def exQ (p : M) : M := pair (tag 7) p + 1

/-! ## Finite sets and disjunctions inside the model -/

/-- The digit of `s` at binary position `i` is one. An odd number has a one at position zero.
A one at position `j` of `t` gives a one at position `j + 1` of both `2t` and `2t + 1`. The least
definable relation closed under these rules gives the digits even at nonstandard positions.
Thus `s` codes the set of all `i` such that `bit i s`. -/
def bit (i s : M) : Prop :=
  ∀ B : Set (M × M), (Set.univ : Set M).Definable₂ PA.lang B →
    (∀ t : M, (0, t + t + 1) ∈ B) →
    (∀ j t : M, (j, t) ∈ B → (j + 1, t + t) ∈ B ∧ (j + 1, t + t + 1) ∈ B) →
    (i, s) ∈ B

/-- The formula `δ` is a disjunction of the formulas in the set coded by `s`. The number `d`
records its construction inside `M`. Each node records its formula and the set of its leaves.
Brackets and order are arbitrary, and a leaf can occur more than once. -/
def disj (s δ : M) : Prop :=
  ∃ d : M, bit (pair s δ) d ∧ ∀ u ε : M, bit (pair u ε) d →
    (∀ i, bit i u ↔ i = ε) ∨ ∃ u₁ ε₁ u₂ ε₂ : M,
      bit (pair u₁ ε₁) d ∧ bit (pair u₂ ε₂) d ∧
      (∀ i, bit i u ↔ bit i u₁ ∨ bit i u₂) ∧ ε = lor ε₁ ε₂

/-- Disjunctive correctness for `Δ`, including disjunctions of nonstandard length. -/
def dc (T Δ : Set M) : Prop :=
  ∀ δ ∈ Δ, ∀ s : M, disj s δ → (δ ∈ T ↔ ∃ σ : M, bit σ s ∧ σ ∈ T)

/-! ## Arithmetic terms and formulas -/

/-- The constant symbol zero, a nullary function of index zero. -/
noncomputable def zeroC : M := pair (tag 2) (pair 0 (pair 0 0)) + 1

/-- The constant symbol one, a nullary function of index one. -/
noncomputable def oneC : M := pair (tag 2) (pair 0 (pair 1 0)) + 1

/-- Application of addition (index zero) or multiplication (index one). -/
noncomputable def op (f x y : M) : M := pair (tag 2) (pair (tag 2) (pair f (vec2 x y))) + 1

/-- A literal for equality (index zero) or strict order (index one). -/
noncomputable def literal (b : Bool) (r x y : M) : M := atom b (tag 2) r (vec2 x y)

/-- The grammar in the model. The index `n` allows bound variables below `n`. With flag
`false` arbitrary free variables and both constants are allowed. With flag `true` all three
are excluded, so at depth zero these are the frugal sentences. Since every closed term
contains a constant, this excludes exactly the sentences containing closed terms.
The recursion is required to be definable even for nonstandard codes and depths. -/
structure Grammar (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M] where
  term : Bool → M → M → Prop
  form : Bool → M → M → Prop
  term_def : ∀ f, D₂ (term f)
  form_def : ∀ f, D₂ (form f)
  terms : ∀ f n t, term f n t ↔
    (∃ i < n, t = bv i) ∨ (f = false ∧ (t = zeroC ∨ t = oneC ∨ ∃ a, t = fv a)) ∨
    ∃ r x y, (r = 0 ∨ r = 1) ∧ term f n x ∧ term f n y ∧ t = op r x y
  formulas : ∀ f n p, form f n p ↔
    (∃ b r x y, (r = 0 ∨ r = 1) ∧ term f n x ∧ term f n y ∧ p = literal b r x y) ∨
    p = topC ∨ p = botC ∨
    (∃ q r, form f n q ∧ form f n r ∧ p = land q r) ∨
    (∃ q r, form f n q ∧ form f n r ∧ p = lor q r) ∨
    (∃ q, form f (n + 1) q ∧ p = allQ q) ∨
    (∃ q, form f (n + 1) q ∧ p = exQ q)

/-- A term in the full language, without a bound on its variable indices. -/
def Grammar.anyTerm (g : Grammar M) (t : M) : Prop := ∃ n, g.term false n t

/-- A formula in the full language, without a bound on its variable indices. -/
def Grammar.anyForm (g : Grammar M) (p : M) : Prop := ∃ n, g.form false n p

/-- A transformation of terms. It applies the maps `b` and `f` to bound and free indices. -/
structure TermMap (g : Grammar M) (u b f : M → M) : Prop where
  bound : ∀ i, u (bv i) = b i
  param : ∀ a, u (fv a) = f a
  zero : u zeroC = zeroC
  one : u oneC = oneC
  app : ∀ r x y, r = 0 ∨ r = 1 → g.anyTerm x → g.anyTerm y →
    u (op r x y) = op r (u x) (u y)

/-- A transformation of formulas using a map `t` on terms, with `v` as the transformation
to use under the next quantifier. -/
structure FormMap (g : Grammar M) (u t v : M → M) : Prop where
  atom : ∀ b r x y, r = 0 ∨ r = 1 → g.anyTerm x → g.anyTerm y →
    u (literal b r x y) = literal b r (t x) (t y)
  top : u topC = topC
  bot : u botC = botC
  conj : ∀ p q, g.anyForm p → g.anyForm q → u (land p q) = land (u p) (u q)
  disj : ∀ p q, g.anyForm p → g.anyForm q → u (lor p q) = lor (u p) (u q)
  univ : ∀ p, g.anyForm p → u (allQ p) = allQ (v p)
  ex : ∀ p, g.anyForm p → u (exQ p) = exQ (v p)

/-- A list with head `t` and tail `w`. The empty list has code zero. -/
noncomputable def cons (t w : M) : M := pair t w + 1

/-- Arithmetic syntax in the model. Each operation has a definable graph and is specified
by recursion on the corresponding codes. `dual` negates a formula in negation normal form.
`shiftT` and `shift` increase all free indices. `up` increases all bound indices in a term.
In `replace w p`, the entries of `w` replace the bound variables of `p`. Under a quantifier
the replacement list begins with bound variable zero and its other entries are lifted
by `up`. This is capture-free simultaneous substitution. -/
structure ArithSyntax (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M] extends Grammar M where
  size : M → M
  entry : M → M → M
  num : M → M
  val : M → M
  dual : M → M
  up : M → M
  shiftT : M → M
  shift : M → M
  replaceT : M → M → M
  replace : M → M → M
  close : M → M → M
  size_def : D₂ fun y w => y = size w
  entry_def : D₃ fun y w i => y = entry w i
  num_def : D₂ fun y a => y = num a
  val_def : D₂ fun y t => y = val t
  dual_def : D₂ fun y p => y = dual p
  up_def : D₂ fun y t => y = up t
  shiftT_def : D₂ fun y t => y = shiftT t
  shift_def : D₂ fun y p => y = shift p
  replaceT_def : D₃ fun y w t => y = replaceT w t
  replace_def : D₃ fun y w p => y = replace w p
  close_def : D₃ fun y p n => y = close p n
  size_nil : size 0 = 0
  size_cons : ∀ t w, size (cons t w) = size w + 1
  entry_nil : ∀ i, entry 0 i = 0
  entry_head : ∀ t w, entry (cons t w) 0 = t
  entry_tail : ∀ t w i, entry (cons t w) (i + 1) = entry w i
  num_zero : num 0 = zeroC
  num_one : num 1 = oneC
  num_succ : ∀ a, 0 < a → num (a + 1) = op 0 (num a) oneC
  val_bound : ∀ i, val (bv i) = 0
  val_param : ∀ a, val (fv a) = 0
  val_zero : val zeroC = 0
  val_one : val oneC = 1
  val_add : ∀ x y, toGrammar.anyTerm x → toGrammar.anyTerm y →
    val (op 0 x y) = val x + val y
  val_mul : ∀ x y, toGrammar.anyTerm x → toGrammar.anyTerm y →
    val (op 1 x y) = val x * val y
  dual_atom : ∀ b r x y, r = 0 ∨ r = 1 → toGrammar.anyTerm x → toGrammar.anyTerm y →
    dual (literal b r x y) = literal (!b) r x y
  dual_top : dual topC = botC
  dual_bot : dual botC = topC
  dual_and : ∀ p q, toGrammar.anyForm p → toGrammar.anyForm q →
    dual (land p q) = lor (dual p) (dual q)
  dual_or : ∀ p q, toGrammar.anyForm p → toGrammar.anyForm q →
    dual (lor p q) = land (dual p) (dual q)
  dual_all : ∀ p, toGrammar.anyForm p → dual (allQ p) = exQ (dual p)
  dual_ex : ∀ p, toGrammar.anyForm p → dual (exQ p) = allQ (dual p)
  lift_terms : TermMap toGrammar up (fun i => bv (i + 1)) fv
  shift_terms : TermMap toGrammar shiftT bv (fun a => fv (a + 1))
  shift_forms : FormMap toGrammar shift shiftT shift
  replace_terms : ∀ w, TermMap toGrammar (replaceT w) (entry w) fv
  replace_forms : ∀ w v, (∀ i < size w, toGrammar.anyTerm (entry w i)) →
    size v = size w + 1 → entry v 0 = bv 0 →
    (∀ i < size w, entry v (i + 1) = up (entry w i)) →
    FormMap toGrammar (replace w) (replaceT w) (replace v)
  close_zero : ∀ p, close p 0 = p
  close_succ : ∀ p n, close p (n + 1) = allQ (close p n)

/-- A closed term. Shifting the free variables fixes a term exactly when there are none. -/
def ArithSyntax.closed (s : ArithSyntax M) (t : M) : Prop :=
  s.term false 0 t ∧ s.shiftT t = t

/-- A sentence in the full language. -/
def ArithSyntax.sent (s : ArithSyntax M) (p : M) : Prop :=
  s.form false 0 p ∧ s.shift p = p

/-- A sentence without closed terms. -/
def ArithSyntax.frugal (s : ArithSyntax M) : Set M := {p | s.form true 0 p}

/-- Substitute `t` for variable zero in the body of a quantifier. -/
noncomputable def ArithSyntax.sub (s : ArithSyntax M) (t p : M) : M := s.replace (cons t 0) p

/-- A full truth class in the language with functions. Quantifiers use the numeral of each
element as its name. The class itself need not be definable or closed under replacement of
equal-valued closed terms. -/
structure Full (s : ArithSyntax M) (T : Set M) : Prop where
  sent : ∀ p ∈ T, s.sent p
  eq_iff : ∀ x y, s.closed x → s.closed y → (literal true 0 x y ∈ T ↔ s.val x = s.val y)
  lt_iff : ∀ x y, s.closed x → s.closed y → (literal true 1 x y ∈ T ↔ s.val x < s.val y)
  top_mem : topC ∈ T
  neg_iff : ∀ p, s.sent p → (s.dual p ∈ T ↔ p ∉ T)
  and_iff : ∀ p q, s.sent p → s.sent q → (land p q ∈ T ↔ p ∈ T ∧ q ∈ T)
  or_iff : ∀ p q, s.sent p → s.sent q → (lor p q ∈ T ↔ p ∈ T ∨ q ∈ T)
  all_iff : ∀ p, s.form false 1 p → s.shift p = p →
    (allQ p ∈ T ↔ ∀ a, s.sub (s.num a) p ∈ T)
  ex_iff : ∀ p, s.form false 1 p → s.shift p = p →
    (exQ p ∈ T ↔ ∃ a, s.sub (s.num a) p ∈ T)

/-! ## Three sets of sentences and a restricted correctness condition -/

/-- Instances of formulas with a standard finite list of variables, given by their
placeholders at depth `n`. With flag `true` the template must be frugal. With either
flag there are no other free variables. The substituted closed terms may be nonstandard. -/
def ArithSyntax.instances (s : ArithSyntax M) (f : Bool) : Set M :=
  {p | ∃ (n : ℕ) (q w : M), s.form f (tag n) q ∧ s.shift q = q ∧
    s.size w = tag n ∧ (∀ i < tag n, s.closed (s.entry w i)) ∧ p = s.replace w q}

namespace ArithSyntax

/-- The closed term `t` occurs in the sentence `p`. Take all definable pairs of sets of term
and formula codes that contain `p` on the formula side and are closed under passage to
immediate constituents. The term must belong to the term side of every such pair.
Definability allows this test to reach even occurrences at nonstandard depth. -/
def hasClosedTerm (s : ArithSyntax M) (p t : M) : Prop :=
  s.sent p ∧ s.closed t ∧ ∀ A B : Set M,
    (Set.univ : Set M).Definable₁ PA.lang A → (Set.univ : Set M).Definable₁ PA.lang B →
    p ∈ B →
    (∀ r x y, r = 0 ∨ r = 1 → op r x y ∈ A → x ∈ A ∧ y ∈ A) →
    (∀ b r x y, r = 0 ∨ r = 1 → literal b r x y ∈ B → x ∈ A ∧ y ∈ A) →
    (∀ q u, land q u ∈ B → q ∈ B ∧ u ∈ B) →
    (∀ q u, lor q u ∈ B → q ∈ B ∧ u ∈ B) →
    (∀ q, allQ q ∈ B → q ∈ B) → (∀ q, exQ q ∈ B → q ∈ B) → t ∈ A

/-- Sentences with only finitely many distinct closed terms, counted outside the model. -/
def few (s : ArithSyntax M) : Set M := {p | s.sent p ∧ {t | s.hasClosedTerm p t}.Finite}

end ArithSyntax

/-- One direction of disjunctive correctness for the frugal sentences, with parentheses
grouped to the left. The first disjunct is the head of `v`. The next `m` disjuncts are
the entries of `u`. The list `v` records the successive disjunctions. -/
def leftOut (s : ArithSyntax M) (T : Set M) : Prop :=
  ∀ m u v : M, s.size u = m → s.size v = m + 1 → s.entry v 0 ∈ s.frugal →
    (∀ i < m, s.entry u i ∈ s.frugal) →
    (∀ i < m, s.entry v (i + 1) = lor (s.entry v i) (s.entry u i)) →
    s.entry v m ∈ T → s.entry v 0 ∈ T ∨ ∃ i < m, s.entry u i ∈ T

/-! ## Definable diagrams and partial truth classes -/

open Classical in
/-- Free variables in the language with functions. The relation `occurs a p` detects
free index `a` in `p`. The operation `assign w p` replaces each free index below the
length of `w` by the corresponding entry, keeping all other variables unchanged.
The applications below use terms with no bound variables, so `w` stays the same under
a quantifier. The suffix `T` indicates the analogous operations on terms. -/
structure Free (s : ArithSyntax M) where
  occursT : M → M → Prop
  occurs : M → M → Prop
  assignT : M → M → M
  assign : M → M → M
  occursT_def : D₂ occursT
  occurs_def : D₂ occurs
  assignT_def : D₃ fun y w t => y = assignT w t
  assign_def : D₃ fun y w p => y = assign w p
  bound : ∀ a i, ¬occursT a (bv i)
  param : ∀ a b, occursT a (fv b) ↔ a = b
  zero : ∀ a, ¬occursT a zeroC
  one : ∀ a, ¬occursT a oneC
  app : ∀ a r x y, r = 0 ∨ r = 1 → s.toGrammar.anyTerm x → s.toGrammar.anyTerm y →
    (occursT a (op r x y) ↔ occursT a x ∨ occursT a y)
  atom : ∀ a b r x y, r = 0 ∨ r = 1 → s.toGrammar.anyTerm x → s.toGrammar.anyTerm y →
    (occurs a (literal b r x y) ↔ occursT a x ∨ occursT a y)
  top : ∀ a, ¬occurs a topC
  bot : ∀ a, ¬occurs a botC
  conj : ∀ a p q, s.toGrammar.anyForm p → s.toGrammar.anyForm q →
    (occurs a (land p q) ↔ occurs a p ∨ occurs a q)
  disj : ∀ a p q, s.toGrammar.anyForm p → s.toGrammar.anyForm q →
    (occurs a (lor p q) ↔ occurs a p ∨ occurs a q)
  univ : ∀ a p, s.toGrammar.anyForm p → (occurs a (allQ p) ↔ occurs a p)
  ex : ∀ a p, s.toGrammar.anyForm p → (occurs a (exQ p) ↔ occurs a p)
  terms : ∀ w, TermMap s.toGrammar (assignT w) bv
    (fun a => if a < s.size w then s.entry w a else fv a)
  forms : ∀ w, FormMap s.toGrammar (assign w) (assignT w) (assign w)

/-- The properties of a definable diagram used here. The index `c a` names the image of
`a` in the represented model. All free indices are read as names. The diagram itself must
be definable in `M`. The map `c` need not be definable. -/
structure Diagram (s : ArithSyntax M) (C : Set M) (c : M → M) : Prop where
  definable : (Set.univ : Set M).Definable₁ PA.lang C
  neg_iff : ∀ p, s.form false 0 p → (s.dual p ∈ C ↔ p ∉ C)
  or_iff : ∀ p q, s.form false 0 p → s.form false 0 q → (lor p q ∈ C ↔ p ∈ C ∨ q ∈ C)
  ex_iff : ∀ p, s.form false 1 p → (exQ p ∈ C ↔ ∃ a, s.sub (fv (c a)) p ∈ C)
  bot : botC ∉ C
  eq_iff : ∀ a b, literal true 0 (fv (c a)) (fv (c b)) ∈ C ↔ a = b
  add_iff : ∀ a b d, literal true 0 (op 0 (fv (c a)) (fv (c b))) (fv (c d)) ∈ C ↔ a + b = d
  mul_iff : ∀ a b d, literal true 0 (op 1 (fv (c a)) (fv (c b))) (fv (c d)) ∈ C ↔ a * b = d

/-- Enayat's construction on a family `F` of formulas. A sentence is included if some
presentation of it as an instance of `q ∈ F` succeeds. The list `w` contains the closed terms
of that presentation. At each index used by `q`, the list `v` contains the name of the value
of the corresponding term. Both lists must exist in the model. -/
def Free.generated {s : ArithSyntax M} (u : Free s) (C : Set M) (c : M → M)
    (F : Set M) : Set M :=
  {p | ∃ q ∈ F, s.form false 0 q ∧ ∃ w v : M, s.size v = s.size w ∧
    (∀ i < s.size w, s.closed (s.entry w i)) ∧
    (∀ x, u.occurs x q → x < s.size w ∧ s.entry v x = fv (c (s.val (s.entry w x)))) ∧
    p = u.assign w q ∧ u.assign v q ∈ C}

/-! ## The internal consistency statement -/

/-- The codes of the axioms of PA without induction. The first nine are reflexivity, symmetry,
transitivity, and congruence for the four functions and the two relations. The other seventeen
describe a discretely ordered commutative semiring. Implications are written as disjunctions
with negated premises. `a` denotes the innermost bound variable, then come `b`, `c`, and `d`.
For example, the fourth arithmetic axiom is `∀ x y, x < y → ∃ z < y + 1, x + z = y`. -/
noncomputable def minusCodes : List M :=
  let a := bv (0 : M)
  let b := bv (tag 1 : M)
  let c := bv (tag 2 : M)
  let d := bv (tag 3 : M)
  let eq := literal true (0 : M)
  let ne := literal false (0 : M)
  let lt := literal true (1 : M)
  let nlt := literal false (1 : M)
  let add := op (0 : M)
  let mul := op (1 : M)
  let two := fun p : M => allQ (allQ p)
  let three := fun p : M => allQ (two p)
  let four := fun p : M => allQ (three p)
  let diff := lor (ne a c) (lor (ne b d) botC)
  [allQ (eq a a),
   two (lor (ne b a) (eq a b)),
   three (lor (ne c b) (lor (ne b a) (eq c a))),
   lor botC (eq zeroC zeroC),
   lor botC (eq oneC oneC),
   four (lor diff (eq (add a b) (add c d))),
   four (lor diff (eq (mul a b) (mul c d))),
   four (lor diff (lor (ne a b) (eq c d))),
   four (lor diff (lor (nlt a b) (lt c d))),
   allQ (eq (add a zeroC) a),
   three (eq (add (add c b) a) (add c (add b a))),
   two (eq (add b a) (add a b)),
   two (lor (nlt b a) (exQ (land (lt a (add b oneC)) (eq (add c a) b)))),
   allQ (lor (eq zeroC a) (lt zeroC a)),
   lt zeroC oneC,
   allQ (lor (nlt zeroC a) (lor (eq oneC a) (lt oneC a))),
   three (lor (nlt c b) (lt (add c a) (add b a))),
   allQ (eq (mul a zeroC) zeroC),
   allQ (eq (mul a oneC) a),
   three (eq (mul (mul c b) a) (mul c (mul b a))),
   two (eq (mul b a) (mul a b)),
   three (lor (lor (nlt c b) (nlt zeroC a)) (lt (mul c a) (mul b a))),
   three (eq (mul c (add b a)) (add (mul c b) (mul c a))),
   allQ (nlt a a),
   three (lor (lor (nlt c b) (nlt b a)) (lt c a)),
   two (lor (lt b a) (lor (eq b a) (lt a b)))]

/-- Membership in the finite list of axioms of PA without induction. -/
def minusAx (p : M) : Prop := p ∈ minusCodes

/-- The syntax and axioms of a one-sided sequent calculus. Terms and formulas can have free
variables. The operation `shift` raises every free index by one, and `sub t p` substitutes
the term `t` for bound variable zero in `p`. Only sentences count as axioms. -/
structure Calculus (M : Type) where
  term : M → Prop
  form : M → Prop
  neg : M → M
  shift : M → M
  sub : M → M → M
  ax : M → Prop

/-- Some sequent in `K` consists of exactly the formulas satisfying `P`. A sequent is a set
of formulas coded by an element of the model. It is read as their disjunction. -/
def hasSeq (K : Set M) (P : M → Prop) : Prop :=
  ∃ s ∈ K, ∀ i, bit i s ↔ P i

/-- The ten rules with conclusion `s`. The principal formula stays in the context in each
introduction rule. For the universal rule, shifting the free indices of the context and of
the body makes free variable zero available as a fresh variable. -/
structure SeqRules (c : Calculus M) (K : Set M) (s : M) : Prop where
  initial : ∀ p, bit p s → bit (c.neg p) s → s ∈ K
  truth : bit topC s → s ∈ K
  conj : ∀ p q, bit (land p q) s →
    hasSeq K (fun i => i = p ∨ bit i s) → hasSeq K (fun i => i = q ∨ bit i s) → s ∈ K
  disj : ∀ p q, bit (lor p q) s → hasSeq K (fun i => i = p ∨ i = q ∨ bit i s) → s ∈ K
  univ : ∀ p, bit (allQ p) s →
    hasSeq K (fun i => i = c.sub (fv 0) (c.shift p) ∨ ∃ j, bit j s ∧ i = c.shift j) → s ∈ K
  ex : ∀ p t, bit (exQ p) s → c.term t → hasSeq K (fun i => i = c.sub t p ∨ bit i s) → s ∈ K
  weaken : ∀ u ∈ K, (∀ i, bit i u → bit i s) → s ∈ K
  rename : ∀ u ∈ K, (∀ p, bit p u → c.form p) →
    (∀ i, bit i s ↔ ∃ j, bit j u ∧ i = c.shift j) → s ∈ K
  cut : ∀ p, c.form p → hasSeq K (fun i => i = p ∨ bit i s) →
    hasSeq K (fun i => i = c.neg p ∨ bit i s) → s ∈ K
  theory : ∀ p, bit p s → c.ax p → s ∈ K

/-- Internal consistency. Some definable set of sequents is closed under every rule and
omits the singleton sequent consisting of falsehood. The derivable sequents form such a set
if there is no proof of falsehood in the model. Conversely, induction in the model on proof
codes shows that every such set contains every derivable sequent. -/
def consistent (c : Calculus M) : Prop :=
  ∃ K : Set M, (Set.univ : Set M).Definable₁ PA.lang K ∧
    (∀ s ∈ K, ∀ p, bit p s → c.form p) ∧
    (∀ s, (∀ p, bit p s → c.form p) → SeqRules c K s) ∧
    ¬hasSeq K (fun i => i = botC)

/-- Implication in negation normal form. -/
noncomputable def ArithSyntax.arrow (s : ArithSyntax M) (p q : M) : M := lor (s.dual p) q

/-- Induction on the variable of the one-place formula `k`, which may also have parameters.
The sentence before taking the universal closure is
`k(0) → (∀ x, k(x) → k(x + 1)) → ∀ x, k(x)`. -/
noncomputable def ArithSyntax.inductionBody (s : ArithSyntax M) (k : M) : M :=
  s.arrow (s.sub zeroC k) (s.arrow (allQ (s.arrow k (s.sub (op 0 (bv 0) oneC) k))) (allQ k))

/-- A universally closed instance of induction. Here `n` is the least depth at which `b`
is a formula. Replacing these `n` variables by the free variables of the same indices
recovers the induction formula with its parameters. Both `n` and `k` may be nonstandard. -/
def ArithSyntax.inductionAx (s : ArithSyntax M) (p : M) : Prop :=
  ∃ n b k w, p = s.close b n ∧ s.form false n b ∧ (∀ j < n, ¬s.form false j b) ∧
    s.form false 1 k ∧ s.size w = n ∧ (∀ i < n, s.entry w i = fv i) ∧
    s.replace w b = s.inductionBody k

/-- Peano arithmetic with the finite axioms and the full induction scheme, inside `M`. -/
noncomputable def ArithSyntax.pa (s : ArithSyntax M) : Calculus M where
  term := s.term false 0
  form := s.form false 0
  neg := s.dual
  shift := s.shift
  sub := s.sub
  ax p := s.sent p ∧ (minusAx p ∨ s.inductionAx p)

/-! ## Relational language with constants -/

/-- A term in the relational language is either a bound variable below the current depth
or a constant naming an element of the model. -/
def RelTerm (n t : M) : Prop := (∃ i < n, t = bv i) ∨ ∃ a, t = fv a

open Classical in
/-- Replace bound variable number `n` by the name of `a` in a term. -/
noncomputable def relPut (n a t : M) : M := if t = bv n then fv a else t

/-- The two kinds of literals. The binary symbol is equality, the ternary symbols are
the graphs of addition and multiplication. Either sign is allowed. -/
def RelLiteral (n p : M) : Prop :=
  (∃ b x y, RelTerm n x ∧ RelTerm n y ∧ p = atom b (tag 2) 0 (vec2 x y)) ∨
  ∃ b r x y z, (r = 0 ∨ r = 1) ∧ RelTerm n x ∧ RelTerm n y ∧ RelTerm n z ∧
    p = atom b (tag 3) r (vec3 x y z)

/-- Syntax of the relational language in `M`. The recursion for `form` gives formulas at
each depth. On such formulas `dual` computes negation, `occurs` detects constants and
`put n a` replaces bound variable number `n` by the name of `a`. Its index increases
under a quantifier. The definability conditions apply to the entire relations and graphs,
so induction in the model determines the answers also on nonstandard formulas. -/
structure RelSyntax (M : Type) [Zero M] [One M] [Add M] [Mul M] [LT M] where
  form : M → M → Prop
  dual : M → M
  occurs : M → M → Prop
  put : M → M → M → M
  form_def : D₂ form
  dual_def : D₂ fun y p => y = dual p
  occurs_def : D₂ occurs
  put_def : D₄ fun y n a p => y = put n a p
  grammar : ∀ n p, form n p ↔
    RelLiteral n p ∨ p = topC ∨ p = botC ∨
    (∃ q r, form n q ∧ form n r ∧ p = land q r) ∨
    (∃ q r, form n q ∧ form n r ∧ p = lor q r) ∨
    (∃ q, form (n + 1) q ∧ p = allQ q) ∨
    (∃ q, form (n + 1) q ∧ p = exQ q)
  dual_eq : ∀ n b x y, RelTerm n x → RelTerm n y →
    dual (atom b (tag 2) 0 (vec2 x y)) = atom (!b) (tag 2) 0 (vec2 x y)
  dual_graph : ∀ n b r x y z, r = 0 ∨ r = 1 → RelTerm n x → RelTerm n y → RelTerm n z →
    dual (atom b (tag 3) r (vec3 x y z)) = atom (!b) (tag 3) r (vec3 x y z)
  dual_top : dual topC = botC
  dual_bot : dual botC = topC
  dual_and : ∀ n p q, form n p → form n q → dual (land p q) = lor (dual p) (dual q)
  dual_or : ∀ n p q, form n p → form n q → dual (lor p q) = land (dual p) (dual q)
  dual_all : ∀ n p, form (n + 1) p → dual (allQ p) = exQ (dual p)
  dual_ex : ∀ n p, form (n + 1) p → dual (exQ p) = allQ (dual p)
  occurs_eq : ∀ n b x y a, RelTerm n x → RelTerm n y →
    (occurs a (atom b (tag 2) 0 (vec2 x y)) ↔ x = fv a ∨ y = fv a)
  occurs_graph : ∀ n b r x y z a, r = 0 ∨ r = 1 → RelTerm n x → RelTerm n y → RelTerm n z →
    (occurs a (atom b (tag 3) r (vec3 x y z)) ↔ x = fv a ∨ y = fv a ∨ z = fv a)
  occurs_top : ∀ a, ¬occurs a topC
  occurs_bot : ∀ a, ¬occurs a botC
  occurs_and : ∀ n p q a, form n p → form n q → (occurs a (land p q) ↔ occurs a p ∨ occurs a q)
  occurs_or : ∀ n p q a, form n p → form n q → (occurs a (lor p q) ↔ occurs a p ∨ occurs a q)
  occurs_all : ∀ n p a, form (n + 1) p → (occurs a (allQ p) ↔ occurs a p)
  occurs_ex : ∀ n p a, form (n + 1) p → (occurs a (exQ p) ↔ occurs a p)
  put_eq : ∀ n b x y a, RelTerm (n + 1) x → RelTerm (n + 1) y →
    put n a (atom b (tag 2) 0 (vec2 x y)) = atom b (tag 2) 0 (vec2 (relPut n a x) (relPut n a y))
  put_graph : ∀ n b r x y z a, r = 0 ∨ r = 1 →
    RelTerm (n + 1) x → RelTerm (n + 1) y → RelTerm (n + 1) z →
    put n a (atom b (tag 3) r (vec3 x y z)) =
      atom b (tag 3) r (vec3 (relPut n a x) (relPut n a y) (relPut n a z))
  put_top : ∀ n a, put n a topC = topC
  put_bot : ∀ n a, put n a botC = botC
  put_and : ∀ n p q a, form (n + 1) p → form (n + 1) q →
    put n a (land p q) = land (put n a p) (put n a q)
  put_or : ∀ n p q a, form (n + 1) p → form (n + 1) q →
    put n a (lor p q) = lor (put n a p) (put n a q)
  put_all : ∀ n p a, form (n + 1 + 1) p → put n a (allQ p) = allQ (put (n + 1) a p)
  put_ex : ∀ n p a, form (n + 1 + 1) p → put n a (exQ p) = exQ (put (n + 1) a p)

/-- A full truth class for the relational language with a name for each element. -/
structure RelFull (s : RelSyntax M) (T : Set M) : Prop where
  sent : ∀ p ∈ T, s.form 0 p
  eq_iff : ∀ a b, atom true (tag 2) 0 (vec2 (fv a) (fv b)) ∈ T ↔ a = b
  add_iff : ∀ a b c, atom true (tag 3) 0 (vec3 (fv a) (fv b) (fv c)) ∈ T ↔ a + b = c
  mul_iff : ∀ a b c, atom true (tag 3) 1 (vec3 (fv a) (fv b) (fv c)) ∈ T ↔ a * b = c
  top_mem : topC ∈ T
  neg_iff : ∀ p, s.form 0 p → (s.dual p ∈ T ↔ p ∉ T)
  and_iff : ∀ p q, s.form 0 p → s.form 0 q → (land p q ∈ T ↔ p ∈ T ∧ q ∈ T)
  or_iff : ∀ p q, s.form 0 p → s.form 0 q → (lor p q ∈ T ↔ p ∈ T ∨ q ∈ T)
  all_iff : ∀ p, s.form 1 p → (allQ p ∈ T ↔ ∀ a, s.put 0 a p ∈ T)
  ex_iff : ∀ p, s.form 1 p → (exQ p ∈ T ↔ ∃ a, s.put 0 a p ∈ T)

/-- Sentences in which the set of distinct names is finite when counted from outside `M`. -/
def RelFew (s : RelSyntax M) : Set M :=
  {p | s.form 0 p ∧ {a | s.occurs a p}.Finite}

end P0026.Coded

namespace P0026

open Coded

/-! ## Results -/

/-- Each kind of syntax exists in every model, even when the model is nonstandard. -/
theorem syntax_exists (M : Type) [PA.Model M] :
    Nonempty (ArithSyntax M) ∧ Nonempty (RelSyntax M) ∧
      ∀ s : ArithSyntax M, Nonempty (Free s) := by sorry

/-- The conclusions are independent of the choices of the definable operations. -/
theorem syntax_invariant {M : Type} [PA.Model M] (s s' : ArithSyntax M)
    (u : Free s) (u' : Free s') (r r' : RelSyntax M) (T : Set M) :
    (Full s T ↔ Full s' T) ∧ (leftOut s T ↔ leftOut s' T) ∧ s.frugal = s'.frugal ∧
    s.few = s'.few ∧ (consistent s.pa ↔ consistent s'.pa) ∧
    (∀ C c F, u.generated C c F = u'.generated C c F) ∧
    (RelFull r T ↔ RelFull r' T) ∧ RelFew r = RelFew r' := by sorry

/-- **The first three readings.** Both kinds of instance give every sentence. In fact the
two constants suffice as terms for substitution in frugal templates. All three sets include
the frugal sentences, even the set defined by counting distinct closed terms. -/
theorem readings {M : Type} [PA.Model M] (s : ArithSyntax M) :
    (∀ f, s.instances f = {p | s.sent p}) ∧
    (∀ p, s.sent p ↔ ∃ q, s.form true (tag 2) q ∧ p = s.replace (vec2 zeroC oneC) q) ∧
    (∀ f, s.frugal ⊆ s.instances f) ∧ s.frugal ⊆ s.few := by sorry

/-- **Consistency.** The outward direction just for left-associated disjunctions of frugal
sentences suffices to force the model to satisfy the consistency sentence for PA. -/
theorem consistency {M : Type} [PA.Model M] (s : ArithSyntax M) (T : Set M)
    (hT : Full s T) (hD : leftOut s T) : consistent s.pa := by sorry

/-- **Disjunctive correctness.** The same conclusion holds for every set of sentences
that includes all frugal sentences. -/
theorem consistency_of_dc {M : Type} [PA.Model M] (s : ArithSyntax M) (T Δ : Set M)
    (hT : Full s T) (hD : dc T Δ) (hΔ : s.frugal ⊆ Δ) : consistent s.pa := by sorry

/-- **Negative answer in the language with functions.** There is a countable recursively
saturated model of PA in which consistency fails. No full truth class on it can satisfy
even the outward direction, hence none works for any of the first three readings. -/
theorem counterexample :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      ∀ s : ArithSyntax M, ¬consistent s.pa ∧
        (¬∃ T : Set M, Full s T ∧ leftOut s T) ∧
        ∀ Δ : Set M, s.frugal ⊆ Δ → ¬∃ T : Set M, Full s T ∧ dc T Δ := by sorry

/-- **Undefinability.** In every full truth class the set of its frugal sentences is
undefinable, even with parameters from the model. -/
theorem undefinability {M : Type} [PA.Model M] (s : ArithSyntax M) (T : Set M)
    (hT : Full s T) : ¬(Set.univ : Set M).Definable₁ PA.lang (s.frugal ∩ T) := by sorry

/-- A definable set `C` contains a decision for every frugal sentence. If `S` contains all
frugal sentences in `C`, then no full truth class can extend `S`. -/
theorem no_extension_definable {M : Type} [PA.Model M] (s : ArithSyntax M) (C S : Set M)
    (hC : (Set.univ : Set M).Definable₁ PA.lang C)
    (hn : ∀ p ∈ s.frugal, p ∈ C ∨ s.dual p ∈ C) (hs : s.frugal ∩ C ⊆ S) :
    ¬∃ T, Full s T ∧ S ⊆ T := by sorry

/-- The data for Enayat's construction are available on every countable recursively
saturated model of PA. -/
theorem diagram_exists {M : Type} [PA.Model M] [Countable M] (h : PA.IsRecursivelySaturated M)
    (s : ArithSyntax M) : ∃ (C : Set M) (c : M → M), Diagram s C c := by sorry

/-- **Negative answer for Enayat's construction.** No choice of the data yields a partial
class contained in a full truth class, for any family of formulas that includes all frugal
sentences. In particular this applies with either of the cuts of Theorems 3.3 and 3.4. -/
theorem no_extension_generated {M : Type} [PA.Model M] (s : ArithSyntax M) (u : Free s)
    (C : Set M) (c : M → M) (F : Set M) (hC : Diagram s C c) (hf : s.frugal ⊆ F) :
    ¬∃ T, Full s T ∧ u.generated C c F ⊆ T := by sorry

/-- **Other constructions.** In a model in which consistency fails, a set which decides
each frugal sentence exactly once and satisfies the outward direction on frugal sentences
has no extension to a full truth class. -/
theorem no_extension_inconsistent {M : Type} [PA.Model M] (s : ArithSyntax M)
    (h : ¬consistent s.pa) (S : Set M) (hD : leftOut s S)
    (hn : ∀ p ∈ s.frugal, s.dual p ∈ S ↔ p ∉ S) :
    ¬∃ T, Full s T ∧ S ⊆ T := by sorry

/-- **Positive answer in the relational language.** Every countable recursively saturated
model has a full truth class with constants, disjunctively correct on all sentences in which
only finitely many different constants occur. -/
theorem relational {M : Type} [PA.Model M] [Countable M] (h : PA.IsRecursivelySaturated M)
    (r : RelSyntax M) : ∃ T : Set M, RelFull r T ∧ dc T (RelFew r) := by sorry

/-- On the standard natural numbers there is exactly one full truth class in the language
with functions. -/
theorem standard_truth (s : ArithSyntax ℕ) : ∃! T : Set ℕ, Full s T := by sorry

end P0026
