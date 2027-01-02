module

public import Formalized.Common.PeanoMathlib.Saturation
public import Formalized.P0026
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Computability.RE
public import Mathlib.ModelTheory.Definability

/-!
# Disjunctive correctness for sentences without closed terms

The statements are explained in `P0026/Challenge.lean`. The model and recursive saturation
are interpreted by `Formalized.Common.PeanoMathlib.Saturation`. The proof uses the formal
arithmetic of Foundation and the truth classes of `Formalized.P0026`.

The definitions below agree with those of the statement file. The proofs identify all the
syntax operations on their intended domains by induction in the model. They also compare
the sequent calculus with the internal proof predicate. The last part of the proof uses
a left-associated sequence of negations. The outward implication alone yields induction
for sequences of sentences and hence consistency.
-/

@[expose] public section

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

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem pair_eq (x y : M) : pair x y = ⟪x, y⟫ := by
  unfold pair FFL.FirstOrder.Arithmetic.pair
  split <;> simp_all

theorem lor_eq (p q : M) : lor p q = p ^⋎ q := by
  simp only [lor, pair_eq, qqOr]
  rfl

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem bv_eq (i : M) : bv i = ^#i := by simp only [bv, pair_eq, qqBvar]

theorem fv_eq (x : M) : fv x = ^&x := by simp only [fv, pair_eq, qqFvar]

theorem vec2_eq (x y : M) : vec2 x y = ?[x, y] := by simp only [vec2, pair_eq, adjoin_def]

theorem vec3_eq (x y z : M) : vec3 x y z = ?[x, y, z] := by
  simp only [vec3, vec2_eq, pair_eq, adjoin_def]

theorem atom_eq (k r v : M) : atom true k r v = ^rel k r v := by
  simp only [atom, pair_eq, qqRel, ↓reduceIte]

theorem natom_eq (k r v : M) : atom false k r v = ^nrel k r v := by
  simp only [atom, pair_eq, qqNRel, Bool.false_eq_true, ↓reduceIte]

theorem topC_eq : (topC : M) = ^⊤ := by rw [topC, pair_eq]; rfl
theorem botC_eq : (botC : M) = ^⊥ := by rw [botC, pair_eq]; rfl
theorem land_eq (p q : M) : land p q = p ^⋏ q := by simp only [land, pair_eq]; rfl
theorem allQ_eq (p : M) : allQ p = ^∀ p := by rw [allQ, pair_eq]; rfl
theorem exQ_eq (p : M) : exQ p = ^∃ p := by rw [exQ, pair_eq]; rfl

theorem tag_two : (tag 2 : M) = 2 := rfl
theorem tag_three : (tag 3 : M) = 3 := rfl

/-- To replace the variable outside `n` quantifiers, keep the inner `n` variables. -/
noncomputable def place (n t : M) : M := concat (bvarVec 0 n) t

instance place_definable : 𝚺ᴬ₁-Function₂ (place : M → M → M) := by
  unfold place
  definability

@[simp] theorem len_place (n t : M) : len (place n t) = n + 1 := by simp [place]

theorem nth_place_lt {n i : M} (t : M) (h : i < n) : (place n t).[i] = ^#i := by
  rw [place, concat_nth_lt _ _ (by simpa using h), nth_bvarVec 0 n i h, zero_add]

theorem nth_place_self (n t : M) : (place n t).[n] = t := by
  rw [place, concat_nth_len' _ _ (by simp)]

theorem place_zero (t : M) : place 0 t = ?[t] := by simp [place]

variable {L : Language} [L.Encodable] [L.LORDefinable] {t : M}

theorem ut_place (ht : IsSemiterm L 0 t) (n : M) : IsUTermVec L (n + 1) (place n t) := by
  refine ⟨(len_place n t).symm, fun i hi => ?_⟩
  rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hi | rfl
  · rw [nth_place_lt t hi]
    simp
  · rw [nth_place_self]
    exact ht.isUTerm

/-- Under one new quantifier the substitution vector gains one bound variable. -/
theorem qVec_place (ht : IsSemiterm L 0 t) (n : M) :
    qVec L (place n t) = place (n + 1) t := by
  have hw := ut_place ht n
  apply nth_ext' (n + 1 + 1) (len_qVec hw) (len_place _ _)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i, rfl⟩
  · rw [nth_qVec_zero, nth_place_lt _ (by simp)]
  · have hi : i < n + 1 := by simpa using hi
    rw [nth_qVec_succ hw hi]
    rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hi | rfl
    · rw [nth_place_lt _ hi, nth_place_lt _ (by simpa using hi), termBShift_bvar]
    · rw [nth_place_self, nth_place_self, termBShift_zero ht]

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The binary digit relation is exactly membership in the coded sets of Foundation. -/
theorem bit_iff (i s : M) : bit i s ↔ i ∈ s := by
  simp only [bit, ←two_mul]
  have hd : ℒₒᵣ-relation fun i s : M ↦ i ∈ s :=
    definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
  constructor
  · intro h
    exact h {z | z.1 ∈ z.2} (PA.definable₂_iff.mpr hd)
      zero_mem_double_add_one fun _ _ h' ↦
        ⟨succ_mem_two_mul_iff.mpr h', succ_mem_two_mul_succ_iff.mpr h'⟩
  · intro h B hB h₀ hs
    have hr := hd.imp (PA.definable₂_iff.mp hB)
    have hp : ℒₒᵣ-predicate fun j : M ↦ ∀ t, j ∈ t → (j, t) ∈ B := by
      apply Language.Definable.all
      exact hr.retraction ![1, 0]
    refine definable_induction hp ?_ ?_ i s h
    · intro t ht
      obtain ⟨u, rfl | rfl⟩ := even_or_odd t
      · exact absurd ht (zero_not_mem _)
      · exact h₀ u
    · intro j ih t ht
      obtain ⟨u, rfl | rfl⟩ := even_or_odd t
      · exact (hs j u (ih u (succ_mem_two_mul_iff.mp ht))).1
      · exact (hs j u (ih u (succ_mem_two_mul_succ_iff.mp ht))).2

/-- The two records of disjunctions agree by extensionality of the coded sets. -/
theorem disj_iff (s δ : M) : disj s δ ↔ P0026.IsDisjunctionOf s δ := by
  have single (a b : M) : a = {b} ↔ ∀ i, i ∈ a ↔ i = b := by
    rw [mem_ext_iff]
    simp only [mem_singleton_iff]
  have union (a b c : M) : a = b ∪ c ↔ ∀ i, i ∈ a ↔ i ∈ b ∨ i ∈ c := by
    rw [mem_ext_iff]
    simp only [mem_cup_iff]
  simp only [disj, bit_iff, pair_eq, lor_eq, IsDisjunctionOf, single, union]

/-- Disjunctive correctness is the same for all choices of the two sets of codes. -/
theorem dc_iff (T Δ : Set M) : dc T Δ ↔ P0026.DisjunctivelyCorrect T Δ := by
  simp only [dc, DisjunctivelyCorrect, disj_iff, bit_iff]

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem zeroC_eq : (zeroC : M) = 𝟎 := by
  simp only [zeroC, pair_eq, qqZero_eq_qqFunc]
  rfl

theorem oneC_eq : (oneC : M) = 𝟏 := by
  simp only [oneC, pair_eq, qqOne_eq_qqFunc, show (oneIndex : M) = 1 by simp [oneIndex]; rfl]
  rfl

theorem op_eq (f x y : M) : op f x y = ^func 2 f ?[x, y] := by
  simp only [op, pair_eq, vec2_eq, tag_two, qqFunc]

theorem op_add (x y : M) : op 0 x y = x ^+ y := by rw [op_eq]; rfl
theorem op_mul (x y : M) : op 1 x y = x ^* y := by
  rw [op_eq, qqMul, show (mulIndex : M) = 1 by simp [mulIndex]; rfl]

theorem lit_eq (x y : M) : literal true 0 x y = (x ^= y) := by
  rw [literal, atom_eq, vec2_eq]
  rfl

theorem lit_ne (x y : M) : literal false 0 x y = (x ^≠ y) := by
  rw [literal, natom_eq, vec2_eq]
  rfl

theorem lit_lt (x y : M) : literal true 1 x y = (x ^< y) := by
  rw [literal, atom_eq, vec2_eq]
  rw [tag_two, qqLT, show (ltIndex : M) = 1 by simp [ltIndex]; rfl]

theorem lit_nlt (x y : M) : literal false 1 x y = (x ^≮ y) := by
  rw [literal, natom_eq, vec2_eq]
  rw [tag_two, qqNLT, show (ltIndex : M) = 1 by simp [ltIndex]; rfl]

end P0026.Coded

end

/-!
# The two arithmetic grammars

Without the flag, the indices of bound variables are bounded by the depth argument and
the indices of free variables are arbitrary. With the flag, the language has no constants
and there are no free variables. We verify both sets of recursion equations and show
that definability determines the predicates on all codes of the model.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k r n t p v : M}

theorem arithFunc_iff : (ℒₒᵣ).IsFunc k r ↔
    (k = 0 ∧ (r = 0 ∨ r = 1)) ∨ (k = 2 ∧ (r = 0 ∨ r = 1)) := by
  have e : (ℒₒᵣ).isFunc = .mkSigma
    “k f. (k = 0 ∧ f = 0) ∨ (k = 0 ∧ f = 1) ∨ (k = 2 ∧ f = 0) ∨ (k = 2 ∧ f = 1)” := rfl
  rw [isFunc_def, e]
  simp [and_or_left, or_assoc]

theorem frugalFunc_iff : Lf.IsFunc k r ↔ k = 2 ∧ (r = 0 ∨ r = 1) := by
  rw [isFunc_frugal_iff, show (addIndex : M) = 0 from rfl,
    show (mulIndex : M) = 1 by simp [mulIndex]; rfl, and_or_left]

theorem arithRel_iff : (ℒₒᵣ).IsRel k r ↔ k = 2 ∧ (r = 0 ∨ r = 1) := by
  have e : (ℒₒᵣ).isRel = .mkSigma “k r. (k = 2 ∧ r = 0) ∨ (k = 2 ∧ r = 1)” := rfl
  rw [isRel_def, e]
  simp [and_or_left]

private lemma closed_two {x y : M} (hx : Lf.IsClosedSemiterm n x)
    (hy : Lf.IsClosedSemiterm n y) : ∀ i < 2, Lf.IsClosedSemiterm n (?[x, y] : M).[i] := by
  intro i hi
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl
  · simpa using hx
  · simpa using hy

private lemma raw_terms (n t : M) : IsSemiterm ℒₒᵣ n t ↔
    (∃ i < n, t = bv i) ∨ (t = zeroC ∨ t = oneC ∨ ∃ a, t = fv a) ∨
    ∃ r x y, (r = 0 ∨ r = 1) ∧ IsSemiterm ℒₒᵣ n x ∧ IsSemiterm ℒₒᵣ n y ∧ t = op r x y := by
  simp only [bv_eq, fv_eq, zeroC_eq, oneC_eq, op_eq]
  constructor
  · intro h
    rcases h.case with h | h | ⟨k, r, v, hr, hv, rfl⟩
    · exact .inl h
    · exact .inr (.inl (.inr (.inr h)))
    rcases arithFunc_iff.mp hr with ⟨rfl, hr'⟩ | ⟨rfl, hr'⟩
    · obtain rfl : v = 0 := by simpa using hv.lh
      rcases hr' with rfl | rfl
      · exact .inr (.inl (.inl (qqZero_eq_qqFunc.symm)))
      · refine .inr (.inl (.inr (.inl ?_)))
        rw [qqOne_eq_qqFunc, show (oneIndex : M) = 1 by simp [oneIndex]; rfl]
    · obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      obtain ⟨hx, hy⟩ := IsSemitermVec.doubleton.mp hv
      exact .inr (.inr ⟨r, x, y, hr', hx, hy, rfl⟩)
  · rintro (⟨i, hi, rfl⟩ | (rfl | rfl | ⟨a, rfl⟩) | ⟨r, x, y, hr, hx, hy, rfl⟩)
    · simpa using hi
    · simp [qqZero_eq_qqFunc]
    · simp [qqOne_eq_qqFunc]
    · simp
    · exact IsSemiterm.func.mpr ⟨arithFunc_iff.mpr (.inr ⟨rfl, hr⟩),
        IsSemitermVec.doubleton.mpr ⟨hx, hy⟩⟩

private lemma frugal_terms (n t : M) : Lf.IsClosedSemiterm n t ↔
    (∃ i < n, t = bv i) ∨
    ∃ r x y, (r = 0 ∨ r = 1) ∧ Lf.IsClosedSemiterm n x ∧ Lf.IsClosedSemiterm n y ∧
      t = op r x y := by
  simp only [bv_eq, op_eq]
  constructor
  · intro h
    rcases h.isSemiterm.case with h | ⟨a, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩
    · exact .inl h
    · exact absurd h (Language.IsClosedSemiterm.not_fvar a)
    obtain ⟨rfl, hr'⟩ := frugalFunc_iff.mp hr
    obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
    have hc := (Language.IsClosedSemiterm.func_iff hr hv.isUTerm).mp h
    exact .inr ⟨r, x, y, hr', by simpa using hc 0 (by simp),
      by simpa using hc 1 (by simp), rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨r, x, y, hr, hx, hy, rfl⟩)
    · simpa using hi
    · exact (Language.IsClosedSemiterm.func_iff (frugalFunc_iff.mpr ⟨rfl, hr⟩)
        (IsSemitermVec.doubleton.mpr ⟨hx.isSemiterm, hy.isSemiterm⟩).isUTerm).mpr
        (closed_two hx hy)

private lemma raw_atoms :
    (∃ b r x y, (r = 0 ∨ r = 1) ∧ IsSemiterm ℒₒᵣ n x ∧ IsSemiterm ℒₒᵣ n y ∧
      p = literal b r x y) ↔
    (∃ k r v, (ℒₒᵣ).IsRel k r ∧ IsSemitermVec ℒₒᵣ k n v ∧ p = ^rel k r v) ∨
    ∃ k r v, (ℒₒᵣ).IsRel k r ∧ IsSemitermVec ℒₒᵣ k n v ∧ p = ^nrel k r v := by
  simp only [literal, vec2_eq, tag_two]
  constructor
  · rintro ⟨b, r, x, y, hr, hx, hy, rfl⟩
    have hv := IsSemitermVec.doubleton.mpr ⟨hx, hy⟩
    cases b
    · exact .inr ⟨2, r, _, arithRel_iff.mpr ⟨rfl, hr⟩, hv, natom_eq ..⟩
    · exact .inl ⟨2, r, _, arithRel_iff.mpr ⟨rfl, hr⟩, hv, atom_eq ..⟩
  · rintro (⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩)
    all_goals
      obtain ⟨rfl, hr'⟩ := arithRel_iff.mp hr
      obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      obtain ⟨hx, hy⟩ := IsSemitermVec.doubleton.mp hv
    · exact ⟨true, r, x, y, hr', hx, hy, (atom_eq ..).symm⟩
    · exact ⟨false, r, x, y, hr', hx, hy, (natom_eq ..).symm⟩

private lemma frugal_formulas (n p : M) : Lf.IsSemisentence n p ↔
    (∃ b r x y, (r = 0 ∨ r = 1) ∧ Lf.IsClosedSemiterm n x ∧ Lf.IsClosedSemiterm n y ∧
      p = literal b r x y) ∨
    p = topC ∨ p = botC ∨
    (∃ q r, Lf.IsSemisentence n q ∧ Lf.IsSemisentence n r ∧ p = land q r) ∨
    (∃ q r, Lf.IsSemisentence n q ∧ Lf.IsSemisentence n r ∧ p = lor q r) ∨
    (∃ q, Lf.IsSemisentence (n + 1) q ∧ p = allQ q) ∨
    (∃ q, Lf.IsSemisentence (n + 1) q ∧ p = exQ q) := by
  simp only [literal, tag_two, vec2_eq, topC_eq, botC_eq, land_eq, lor_eq, allQ_eq, exQ_eq]
  constructor
  · intro h
    rcases IsSemiformula.case_iff.mp h.isSemiformula with
      ⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩ | rfl | rfl |
      ⟨q, r, -, -, rfl⟩ | ⟨q, r, -, -, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
    · obtain ⟨rfl, hr'⟩ := arithRel_iff.mp (isRel_frugal_iff.mp hr)
      obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hc := (isSemisentence_rel_iff.mp h).2.2
      exact .inl ⟨true, r, x, y, hr', by simpa using hc 0 (by simp),
        by simpa using hc 1 (by simp), (atom_eq ..).symm⟩
    · obtain ⟨rfl, hr'⟩ := arithRel_iff.mp (isRel_frugal_iff.mp hr)
      obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.lh
      have hc := (isSemisentence_nrel_iff.mp h).2.2
      exact .inl ⟨false, r, x, y, hr', by simpa using hc 0 (by simp),
        by simpa using hc 1 (by simp), (natom_eq ..).symm⟩
    · disj 2; rfl
    · disj 3; rfl
    · disj 4
      obtain ⟨hq, hr⟩ := Language.IsSemisentence.and_iff.mp h
      exact ⟨q, r, hq, hr, rfl⟩
    · disj 5
      obtain ⟨hq, hr⟩ := Language.IsSemisentence.or_iff.mp h
      exact ⟨q, r, hq, hr, rfl⟩
    · disj 6; exact ⟨q, Language.IsSemisentence.all_iff.mp h, rfl⟩
    · disj 7; exact ⟨q, Language.IsSemisentence.exs_iff.mp h, rfl⟩
  · rintro (⟨b, r, x, y, hr, hx, hy, rfl⟩ | rfl | rfl | ⟨q, r, hq, hr, rfl⟩ |
      ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · have hr' := isRel_frugal_iff.mpr (arithRel_iff.mpr ⟨rfl, hr⟩)
      cases b
      · rw [natom_eq]
        exact isSemisentence_nrel_iff.mpr ⟨hr', by simp [one_add_one_eq_two], closed_two hx hy⟩
      · rw [atom_eq]
        exact isSemisentence_rel_iff.mpr ⟨hr', by simp [one_add_one_eq_two], closed_two hx hy⟩
    all_goals simp [*]

end

/-- Foundation gives a grammar satisfying the arithmetic and frugal recursions. -/
noncomputable def grammar (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Grammar M where
  term f := if f then Lf.IsClosedSemiterm else IsSemiterm ℒₒᵣ
  form f := if f then Lf.IsSemisentence else IsSemiformula ℒₒᵣ
  term_def f := by
    cases f
    · exact PA.definable_iff.mpr (definable_of_hierarchy
        (show 𝚫ᴬ₁-Relation (IsSemiterm ℒₒᵣ : M → M → Prop) by definability))
    · exact PA.definable_iff.mpr (definable_of_hierarchy
        (show 𝚫ᴬ₁-Relation (Lf.IsClosedSemiterm : M → M → Prop) by definability))
  form_def f := by
    cases f
    · exact PA.definable_iff.mpr (definable_of_hierarchy
        (show 𝚫ᴬ₁-Relation (IsSemiformula ℒₒᵣ : M → M → Prop) by definability))
    · exact PA.definable_iff.mpr (definable_of_hierarchy
        (show 𝚫ᴬ₁-Relation (Lf.IsSemisentence : M → M → Prop) by definability))
  terms f n t := by
    cases f
    · simpa only [Bool.false_eq_true, ↓reduceIte, true_and] using raw_terms n t
    · simpa only [Bool.true_eq_false, ↓reduceIte, false_and, false_or] using frugal_terms n t
  formulas f n p := by
    cases f
    · simp only [Bool.false_eq_true, ↓reduceIte, raw_atoms, topC_eq, botC_eq, land_eq, lor_eq,
        allQ_eq, exQ_eq]
      rw [or_assoc]
      exact IsSemiformula.case_iff
    · exact frugal_formulas n p

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Both arguments have smaller codes than their application. -/
theorem op_lt (r x y : M) : x < op r x y ∧ y < op r x y := by
  rw [op_eq]
  refine ⟨lt_trans ?_ (terms_lt_qqFunc ..), lt_trans ?_ (terms_lt_qqFunc ..)⟩
  · simp
  · exact lt_trans (lt_adjoin _ _) (lt_adjoin' _ _)

/-- Both terms of a literal have smaller codes than the literal. -/
theorem literal_lt (b : Bool) (r x y : M) :
    x < literal b r x y ∧ y < literal b r x y := by
  have h : (?[x, y] : M) < literal b r x y := by
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq]
  exact ⟨lt_trans (lt_adjoin _ _) h, lt_trans (lt_trans (lt_adjoin _ _) (lt_adjoin' _ _)) h⟩

namespace Grammar

variable (g u : Grammar M)

/-- Strong induction on the code, simultaneously for all depths. -/
theorem terms_agree (f : Bool) : ∀ t n, g.term f n t ↔ u.term f n t := by
  have hd : ℒₒᵣ-predicate fun t => ∀ n, g.term f n t ↔ u.term f n t := by
    apply Language.Definable.all
    exact (PA.definable_iff.mp (g.term_def f)).biconditional (PA.definable_iff.mp (u.term_def f))
  refine isInductiveFamily_definable.strong_induction hd fun t ih n => ?_
  rw [g.terms, u.terms]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  refine exists_congr fun r => exists_congr fun x => exists_congr fun y => and_congr_right
    fun _ => ?_
  rw [← and_assoc, ← and_assoc]
  refine and_congr_left fun h => ?_
  subst t
  exact and_congr (ih x (op_lt r x y).1 n) (ih y (op_lt r x y).2 n)

/-- The same argument for formulas uses the agreement on terms at every literal. -/
theorem formulas_agree (f : Bool) : ∀ p n, g.form f n p ↔ u.form f n p := by
  have hd : ℒₒᵣ-predicate fun p => ∀ n, g.form f n p ↔ u.form f n p := by
    apply Language.Definable.all
    exact (PA.definable_iff.mp (g.form_def f)).biconditional (PA.definable_iff.mp (u.form_def f))
  refine isInductiveFamily_definable.strong_induction hd fun p ih n => ?_
  rw [g.formulas, u.formulas]
  refine or_congr ?_ (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))))
  · simp only [g.terms_agree u f]
  · refine exists_congr fun x => exists_congr fun y => ?_
    rw [← and_assoc, ← and_assoc]
    refine and_congr_left fun h => ?_
    subst p
    exact and_congr (ih x (by simp [land_eq]) n) (ih y (by simp [land_eq]) n)
  · refine exists_congr fun x => exists_congr fun y => ?_
    rw [← and_assoc, ← and_assoc]
    refine and_congr_left fun h => ?_
    subst p
    exact and_congr (ih x (by simp [lor_eq]) n) (ih y (by simp [lor_eq]) n)
  · refine exists_congr fun x => and_congr_left fun h => ?_
    subst p
    exact ih x (by simp [allQ_eq]) _
  · refine exists_congr fun x => and_congr_left fun h => ?_
    subst p
    exact ih x (by simp [exQ_eq]) _

theorem unique : g = u := by
  have ht : g.term = u.term := by
    funext f n t
    exact propext (g.terms_agree u f t n)
  have hf : g.form = u.form := by
    funext f n p
    exact propext (g.formulas_agree u f p n)
  cases g
  cases u
  congr

theorem term_iff (n t : M) : g.term false n t ↔ IsSemiterm ℒₒᵣ n t :=
  g.terms_agree (grammar M) false t n

theorem frugalTerm_iff (n t : M) : g.term true n t ↔ Lf.IsClosedSemiterm n t :=
  g.terms_agree (grammar M) true t n

theorem form_iff (n p : M) : g.form false n p ↔ IsSemiformula ℒₒᵣ n p :=
  g.formulas_agree (grammar M) false p n

theorem frugalForm_iff (n p : M) : g.form true n p ↔ Lf.IsSemisentence n p :=
  g.formulas_agree (grammar M) true p n

theorem anyTerm_iff (t : M) : g.anyTerm t ↔ IsUTerm ℒₒᵣ t := by
  simp only [anyTerm, g.term_iff]
  exact ⟨fun ⟨_, h⟩ => h.isUTerm, fun h => ⟨_, h.isSemiterm⟩⟩

theorem anyForm_iff (p : M) : g.anyForm p ↔ IsUFormula ℒₒᵣ p := by
  simp only [anyForm, g.form_iff]
  exact ⟨fun ⟨_, h⟩ => h.isUFormula, fun h => ⟨_, h.isSemiformula⟩⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem anyTerm_definable : ℒₒᵣ-predicate g.anyTerm := by
  apply Language.Definable.exs
  exact PA.definable_iff.mp (g.term_def false)

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem anyForm_definable : ℒₒᵣ-predicate g.anyForm := by
  apply Language.Definable.exs
  exact PA.definable_iff.mp (g.form_def false)

/-- Structural induction on arbitrary terms of the model, with a definable predicate. -/
theorem anyTerm_induction {P : M → Prop} (hd : ℒₒᵣ-predicate P)
    (bound : ∀ i, P (bv i))
    (param : ∀ a, P (fv a))
    (zero : P zeroC) (one : P oneC)
    (app : ∀ r x y, r = 0 ∨ r = 1 → g.anyTerm x → g.anyTerm y → P x → P y → P (op r x y)) :
    ∀ t, g.anyTerm t → P t := by
  refine isInductiveFamily_definable.strong_induction (g.anyTerm_definable.imp hd)
    fun t ih ht => ?_
  obtain ⟨n, ht⟩ := ht
  rcases (g.terms false n t).mp ht with
    ⟨i, -, rfl⟩ | ⟨-, rfl | rfl | ⟨a, rfl⟩⟩ | ⟨r, x, y, hr, hx, hy, rfl⟩
  · exact bound i
  · exact zero
  · exact one
  · exact param a
  · exact app r x y hr ⟨n, hx⟩ ⟨n, hy⟩ (ih x (op_lt r x y).1 ⟨n, hx⟩)
      (ih y (op_lt r x y).2 ⟨n, hy⟩)

/-- Structural induction on arbitrary formulas of the model, with a definable predicate. -/
theorem anyForm_induction {P : M → Prop} (hd : ℒₒᵣ-predicate P)
    (atom : ∀ b r x y, r = 0 ∨ r = 1 → g.anyTerm x → g.anyTerm y → P (literal b r x y))
    (top : P topC) (bot : P botC)
    (conj : ∀ p q, g.anyForm p → g.anyForm q → P p → P q → P (land p q))
    (disj : ∀ p q, g.anyForm p → g.anyForm q → P p → P q → P (lor p q))
    (univ : ∀ p, g.anyForm p → P p → P (allQ p))
    (ex : ∀ p, g.anyForm p → P p → P (exQ p)) : ∀ p, g.anyForm p → P p := by
  refine isInductiveFamily_definable.strong_induction (g.anyForm_definable.imp hd)
    fun p ih hp => ?_
  obtain ⟨n, hp⟩ := hp
  rcases (g.formulas false n p).mp hp with
    ⟨b, r, x, y, hr, hx, hy, rfl⟩ | rfl | rfl | ⟨q, r, hq, hr, rfl⟩ |
    ⟨q, r, hq, hr, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact atom b r x y hr ⟨n, hx⟩ ⟨n, hy⟩
  · exact top
  · exact bot
  · exact conj q r ⟨n, hq⟩ ⟨n, hr⟩ (ih q (by simp [land_eq]) ⟨n, hq⟩)
      (ih r (by simp [land_eq]) ⟨n, hr⟩)
  · exact disj q r ⟨n, hq⟩ ⟨n, hr⟩ (ih q (by simp [lor_eq]) ⟨n, hq⟩)
      (ih r (by simp [lor_eq]) ⟨n, hr⟩)
  · exact univ q ⟨n + 1, hq⟩ (ih q (by simp [allQ_eq]) ⟨n + 1, hq⟩)
  · exact ex q ⟨n + 1, hq⟩ (ih q (by simp [exQ_eq]) ⟨n + 1, hq⟩)

end Grammar

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem cons_eq (t w : M) : cons t w = t ∷ w := by simp only [cons, pair_eq, adjoin_def]

variable (g : Grammar M) (ht : ∀ t, g.anyTerm t ↔ IsUTerm ℒₒᵣ t)
    (hp : ∀ p, g.anyForm p ↔ IsUFormula ℒₒᵣ p)

include ht in
theorem lift_map : TermMap g (termBShift ℒₒᵣ) (fun i => bv (i + 1)) fv where
  bound i := by simp [bv_eq]
  param x := by simp [fv_eq]
  zero := by rw [zeroC_eq, termBShift_zero zero_semiterm]
  one := by rw [oneC_eq, termBShift_zero one_semiterm]
  app r x y hr hx hy := by
    have h : (ℒₒᵣ).IsFunc 2 r := arithFunc_iff.mpr (.inr ⟨rfl, hr⟩)
    have h₁ := (ht x).mp hx
    have h₂ := (ht y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) := IsUTermVec.two_iff.mpr ⟨x,y,h₁,h₂,rfl⟩
    simp only [op_eq, termBShift_func h hv, termBShiftVec_cons₂ h₁ h₂]

include ht in
theorem shift_map : TermMap g (termShift ℒₒᵣ) bv (fun i => fv (i + 1)) where
  bound i := by simp [bv_eq]
  param x := by simp [fv_eq]
  zero := by rw [zeroC_eq, ← numeral_zero, numeral_shift]
  one := by rw [oneC_eq, ← numeral_one, numeral_shift]
  app r x y hr hx hy := by
    have h : (ℒₒᵣ).IsFunc 2 r := arithFunc_iff.mpr (.inr ⟨rfl, hr⟩)
    have h₁ := (ht x).mp hx
    have h₂ := (ht y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) := IsUTermVec.two_iff.mpr ⟨x,y,h₁,h₂,rfl⟩
    simp only [op_eq, termShift_func h hv, termShiftVec_cons₂ h₁ h₂]

include ht in
theorem sub_map (w : M) : TermMap g (termSubst ℒₒᵣ w) (nth w) fv where
  bound i := by simp [bv_eq]
  param x := by simp [fv_eq]
  zero := by rw [zeroC_eq, termSubst_zero zero_semiterm]
  one := by rw [oneC_eq, termSubst_zero one_semiterm]
  app r x y hr hx hy := by
    have h : (ℒₒᵣ).IsFunc 2 r := arithFunc_iff.mpr (.inr ⟨rfl, hr⟩)
    have h₁ := (ht x).mp hx
    have h₂ := (ht y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) := IsUTermVec.two_iff.mpr ⟨x,y,h₁,h₂,rfl⟩
    simp only [op_eq, termSubst_func h hv, termSubstVec_cons₂ h₁ h₂]

include ht hp in
theorem shift_form_map : FormMap g (shift ℒₒᵣ) (termShift ℒₒᵣ) (shift ℒₒᵣ) where
  atom b r x y hr hx hy := by
    have h : (ℒₒᵣ).IsRel 2 r := arithRel_iff.mpr ⟨rfl,hr⟩
    have h₁ := (ht x).mp hx
    have h₂ := (ht y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) := IsUTermVec.two_iff.mpr ⟨x,y,h₁,h₂,rfl⟩
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq, tag_two, h, hv,
      termShiftVec_cons₂ h₁ h₂]
  top := by simp [topC_eq]
  bot := by simp [botC_eq]
  conj p q h₁ h₂ := by simp [land_eq, (hp p).mp h₁, (hp q).mp h₂]
  disj p q h₁ h₂ := by simp [lor_eq, (hp p).mp h₁, (hp q).mp h₂]
  univ p h := by simp [allQ_eq, (hp p).mp h]
  ex p h := by simp [exQ_eq, (hp p).mp h]

include ht hp in
theorem sub_form_map (w : M) :
    FormMap g (subst ℒₒᵣ w) (termSubst ℒₒᵣ w) (subst ℒₒᵣ (qVec ℒₒᵣ w)) where
  atom b r x y hr hx hy := by
    have h : (ℒₒᵣ).IsRel 2 r := arithRel_iff.mpr ⟨rfl,hr⟩
    have h₁ := (ht x).mp hx
    have h₂ := (ht y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) := IsUTermVec.two_iff.mpr ⟨x,y,h₁,h₂,rfl⟩
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq, tag_two, h, hv,
      termSubstVec_cons₂ h₁ h₂]
  top := by simp [topC_eq]
  bot := by simp [botC_eq]
  conj p q h₁ h₂ := by simp [land_eq, (hp p).mp h₁, (hp q).mp h₂]
  disj p q h₁ h₂ := by simp [lor_eq, (hp p).mp h₁, (hp q).mp h₂]
  univ p h := by simp [allQ_eq, (hp p).mp h]
  ex p h := by simp [exQ_eq, (hp p).mp h]

/-- The arithmetized syntax operations satisfy the recursive specification. -/
noncomputable def syntaxOf (g : Grammar M) : ArithSyntax M where
  toGrammar := g
  size := len
  entry := nth
  num := numeral
  val := termVal 0
  dual := neg ℒₒᵣ
  up := termBShift ℒₒᵣ
  shiftT := termShift ℒₒᵣ
  shift := shift ℒₒᵣ
  replaceT := termSubst ℒₒᵣ
  replace := subst ℒₒᵣ
  close := qqAlls
  size_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  entry_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  num_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  val_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  dual_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  up_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  shiftT_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  shift_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  replaceT_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  replace_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  close_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  size_nil := by simp
  size_cons t w := by simp [cons_eq]
  entry_nil i := by simp
  entry_head t w := by simp [cons_eq]
  entry_tail t w i := by simp [cons_eq]
  num_zero := by simp [zeroC_eq]
  num_one := by simp [oneC_eq]
  num_succ a ha := by rw [numeral_succ_pos ha, op_add, oneC_eq]
  val_bound i := by simp [bv_eq]
  val_param a := by simp [fv_eq]
  val_zero := by simp [zeroC_eq]
  val_one := by simp [oneC_eq]
  val_add x y hx hy := by
    rw [op_add, termVal_add ((g.anyTerm_iff x).mp hx) ((g.anyTerm_iff y).mp hy)]
  val_mul x y hx hy := by
    rw [op_mul, termVal_mul ((g.anyTerm_iff x).mp hx) ((g.anyTerm_iff y).mp hy)]
  dual_atom b r x y hr hx hy := by
    have h : (ℒₒᵣ).IsRel 2 r := arithRel_iff.mpr ⟨rfl,hr⟩
    have hv : IsUTermVec ℒₒᵣ 2 (?[x,y] : M) :=
      IsUTermVec.two_iff.mpr ⟨x,y,(g.anyTerm_iff x).mp hx,(g.anyTerm_iff y).mp hy,rfl⟩
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq, tag_two, h, hv]
  dual_top := by simp [topC_eq, botC_eq]
  dual_bot := by simp [topC_eq, botC_eq]
  dual_and p q h₁ h₂ := by
    simp [land_eq, lor_eq, (g.anyForm_iff p).mp h₁, (g.anyForm_iff q).mp h₂]
  dual_or p q h₁ h₂ := by
    simp [land_eq, lor_eq, (g.anyForm_iff p).mp h₁, (g.anyForm_iff q).mp h₂]
  dual_all p h := by simp [allQ_eq, exQ_eq, (g.anyForm_iff p).mp h]
  dual_ex p h := by simp [allQ_eq, exQ_eq, (g.anyForm_iff p).mp h]
  lift_terms := lift_map g g.anyTerm_iff
  shift_terms := shift_map g g.anyTerm_iff
  shift_forms := shift_form_map g g.anyTerm_iff g.anyForm_iff
  replace_terms := sub_map g g.anyTerm_iff
  replace_forms w v h h₁ h₂ h₃ := by
    have hw : IsUTermVec ℒₒᵣ (len w) w := ⟨rfl, fun i hi => (g.anyTerm_iff _).mp (h i hi)⟩
    have he : v = qVec ℒₒᵣ w := by
      apply nth_ext' (len w + 1) h₁ (len_qVec hw)
      intro i hi
      rcases zero_or_succ i with rfl | ⟨i,rfl⟩
      · rw [h₂, bv_eq, nth_qVec_zero]
      · have hi : i < len w := by simpa using hi
        rw [h₃ i hi, nth_qVec_succ hw hi]
    rw [he]
    exact sub_form_map g g.anyTerm_iff g.anyForm_iff w
  close_zero := qqAlls_zero
  close_succ p n := by rw [allQ_eq, qqAlls_succ]

end P0026.Coded

end

/-!
# Agreement of the operations on arbitrary, possibly nonstandard codes

The derivation of uniqueness only uses induction on predicates definable with parameters.
For the formula substitution we quantify over all replacement lists in the inductive claim.
This permits a different list in the induction hypothesis under a quantifier.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Both term transformations act in the same way on terms whose lengths belong to the model. -/
theorem TermMap.agree {g : Grammar M} {u v b f : M → M} (hu : TermMap g u b f)
    (hv : TermMap g v b f) (du : ℒₒᵣ-function₁ u) (dv : ℒₒᵣ-function₁ v) :
    ∀ t, g.anyTerm t → u t = v t := by
  have hd : ℒₒᵣ-predicate fun t => u t = v t := by definability
  refine g.anyTerm_induction hd (fun i => (hu.bound i).trans (hv.bound i).symm)
    (fun a => (hu.param a).trans (hv.param a).symm) (hu.zero.trans hv.zero.symm)
    (hu.one.trans hv.one.symm) ?_
  intro r x y hr hx hy ihx ihy
  rw [hu.app r x y hr hx hy, hv.app r x y hr hx hy, ihx, ihy]

namespace ArithSyntax

variable (s : ArithSyntax M)

/-- Every code of a list has the length computed by the arithmetization. -/
theorem size_eq : ∀ w, s.size w = len w := by
  have hd : ℒₒᵣ-predicate fun w => s.size w = (syntaxOf s.toGrammar).size w := by
    have : ℒₒᵣ-function₁ s.size := PA.definable_iff.mp s.size_def
    have : ℒₒᵣ-function₁ (syntaxOf s.toGrammar).size :=
      PA.definable_iff.mp (syntaxOf s.toGrammar).size_def
    definability
  change ℒₒᵣ-predicate fun w => s.size w = len w at hd
  refine isInductiveFamily_definable.strong_induction hd fun w ih => ?_
  rcases nil_or_adjoin w with rfl | ⟨t,w,rfl⟩
  · simp [s.size_nil]
  · rw [← cons_eq, s.size_cons, ih w (by simp), cons_eq, len_adjoin]

/-- Entries agree, including the default zero outside the list. -/
theorem entry_eq : ∀ w i, s.entry w i = w.[i] := by
  have hd : ℒₒᵣ-predicate fun w => ∀ i, s.entry w i = (syntaxOf s.toGrammar).entry w i := by
    have : ℒₒᵣ-function₂ s.entry := PA.definable_iff.mp s.entry_def
    have : ℒₒᵣ-function₂ (syntaxOf s.toGrammar).entry :=
      PA.definable_iff.mp (syntaxOf s.toGrammar).entry_def
    definability
  change ℒₒᵣ-predicate fun w => ∀ i, s.entry w i = w.[i] at hd
  refine isInductiveFamily_definable.strong_induction hd fun w ih i => ?_
  rcases nil_or_adjoin w with rfl | ⟨t,w,rfl⟩
  · simp [s.entry_nil]
  · rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [← cons_eq, s.entry_head, cons_eq, nth_adjoin_zero]
    · rw [← cons_eq, s.entry_tail, ih w (by simp), cons_eq, nth_adjoin_succ]

theorem num_eq : ∀ a, s.num a = numeral a := by
  have hd : ℒₒᵣ-predicate fun a => s.num a = (syntaxOf s.toGrammar).num a := by
    have : ℒₒᵣ-function₁ s.num := PA.definable_iff.mp s.num_def
    have : ℒₒᵣ-function₁ (syntaxOf s.toGrammar).num :=
      PA.definable_iff.mp (syntaxOf s.toGrammar).num_def
    definability
  change ℒₒᵣ-predicate fun a => s.num a = numeral a at hd
  refine definable_induction hd (by rw [s.num_zero, zeroC_eq, numeral_zero]) fun a ih => ?_
  rcases eq_zero_or_pos a with rfl | ha
  · simp [s.num_one, oneC_eq]
  · rw [s.num_succ a ha, op_add, ih, oneC_eq, numeral_succ_pos ha]

theorem close_eq (p : M) : ∀ n, s.close p n = qqAlls p n := by
  have hd : ℒₒᵣ-predicate fun n => s.close p n = (syntaxOf s.toGrammar).close p n := by
    have : ℒₒᵣ-function₂ s.close := PA.definable_iff.mp s.close_def
    have : ℒₒᵣ-function₂ (syntaxOf s.toGrammar).close :=
      PA.definable_iff.mp (syntaxOf s.toGrammar).close_def
    definability
  change ℒₒᵣ-predicate fun n => s.close p n = qqAlls p n at hd
  refine definable_induction hd (by rw [s.close_zero, qqAlls_zero]) fun n ih => ?_
  rw [s.close_succ, ih, allQ_eq, qqAlls_succ]

theorem val_eq : ∀ t, s.toGrammar.anyTerm t → s.val t = termVal 0 t := by
  let u := syntaxOf s.toGrammar
  have hd : ℒₒᵣ-predicate fun t => s.val t = u.val t := by
    have : ℒₒᵣ-function₁ s.val := PA.definable_iff.mp s.val_def
    have : ℒₒᵣ-function₁ u.val := PA.definable_iff.mp u.val_def
    definability
  change ∀ t, s.toGrammar.anyTerm t → s.val t = u.val t
  refine s.toGrammar.anyTerm_induction hd (fun i => (s.val_bound i).trans (u.val_bound i).symm)
    (fun a => (s.val_param a).trans (u.val_param a).symm) (s.val_zero.trans u.val_zero.symm)
    (s.val_one.trans u.val_one.symm) ?_
  rintro r x y (rfl | rfl) hx hy ihx ihy
  · rw [s.val_add x y hx hy, u.val_add x y hx hy, ihx, ihy]
  · rw [s.val_mul x y hx hy, u.val_mul x y hx hy, ihx, ihy]

theorem up_eq : ∀ t, s.toGrammar.anyTerm t → s.up t = termBShift ℒₒᵣ t :=
  s.lift_terms.agree (syntaxOf s.toGrammar).lift_terms (PA.definable_iff.mp s.up_def)
    (PA.definable_iff.mp (syntaxOf s.toGrammar).up_def)

theorem shiftT_eq : ∀ t, s.toGrammar.anyTerm t → s.shiftT t = termShift ℒₒᵣ t :=
  s.shift_terms.agree (syntaxOf s.toGrammar).shift_terms (PA.definable_iff.mp s.shiftT_def)
    (PA.definable_iff.mp (syntaxOf s.toGrammar).shiftT_def)

theorem replaceT_eq (w : M) :
    ∀ t, s.toGrammar.anyTerm t → s.replaceT w t = termSubst ℒₒᵣ w t := by
  let u := syntaxOf s.toGrammar
  have h : TermMap s.toGrammar (s.replaceT w) (nth w) fv := by
    have h := s.replace_terms w
    rwa [show s.entry w = nth w from funext (s.entry_eq w)] at h
  apply h.agree (u.replace_terms w)
  · have : ℒₒᵣ-function₂ s.replaceT := PA.definable_iff.mp s.replaceT_def
    definability
  · have : ℒₒᵣ-function₂ u.replaceT := PA.definable_iff.mp u.replaceT_def
    definability

theorem dual_eq : ∀ p, s.toGrammar.anyForm p → s.dual p = neg ℒₒᵣ p := by
  let u := syntaxOf s.toGrammar
  have hd : ℒₒᵣ-predicate fun p => s.dual p = u.dual p := by
    have : ℒₒᵣ-function₁ s.dual := PA.definable_iff.mp s.dual_def
    have : ℒₒᵣ-function₁ u.dual := PA.definable_iff.mp u.dual_def
    definability
  change ∀ p, s.toGrammar.anyForm p → s.dual p = u.dual p
  refine s.toGrammar.anyForm_induction hd ?_ (s.dual_top.trans u.dual_top.symm)
    (s.dual_bot.trans u.dual_bot.symm) ?_ ?_ ?_ ?_
  · intro b r x y hr hx hy
    rw [s.dual_atom b r x y hr hx hy, u.dual_atom b r x y hr hx hy]
  · intro p q hp hq ihp ihq
    rw [s.dual_and p q hp hq, u.dual_and p q hp hq, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [s.dual_or p q hp hq, u.dual_or p q hp hq, ihp, ihq]
  · intro p hp ih
    rw [s.dual_all p hp, u.dual_all p hp, ih]
  · intro p hp ih
    rw [s.dual_ex p hp, u.dual_ex p hp, ih]

theorem shift_eq : ∀ p, s.toGrammar.anyForm p → s.shift p = Bootstrapping.shift ℒₒᵣ p := by
  let u := syntaxOf s.toGrammar
  have hd : ℒₒᵣ-predicate fun p => s.shift p = u.shift p := by
    have : ℒₒᵣ-function₁ s.shift := PA.definable_iff.mp s.shift_def
    have : ℒₒᵣ-function₁ u.shift := PA.definable_iff.mp u.shift_def
    definability
  change ∀ p, s.toGrammar.anyForm p → s.shift p = u.shift p
  have h : ∀ t, s.toGrammar.anyTerm t → s.shiftT t = u.shiftT t := s.shiftT_eq
  have hs := s.shift_forms
  have hu := u.shift_forms
  refine s.toGrammar.anyForm_induction hd ?_ (hs.top.trans hu.top.symm)
    (hs.bot.trans hu.bot.symm) ?_ ?_ ?_ ?_
  · intro b r x y hr hx hy
    rw [hs.atom b r x y hr hx hy, hu.atom b r x y hr hx hy, h x hx, h y hy]
  · intro p q hp hq ihp ihq
    rw [hs.conj p q hp hq, hu.conj p q hp hq, ihp, ihq]
  · intro p q hp hq ihp ihq
    rw [hs.disj p q hp hq, hu.disj p q hp hq, ihp, ihq]
  · intro p hp ih
    rw [hs.univ p hp, hu.univ p hp, ih]
  · intro p hp ih
    rw [hs.ex p hp, hu.ex p hp, ih]

/-- The list under a quantifier is determined by its length and its entries. -/
theorem replace_map {w : M} (hw : IsUTermVec ℒₒᵣ (len w) w) :
    FormMap s.toGrammar (s.replace w) (s.replaceT w) (s.replace (qVec ℒₒᵣ w)) := by
  apply s.replace_forms
  · rw [s.size_eq]
    intro i hi
    rw [s.entry_eq]
    exact (s.toGrammar.anyTerm_iff _).mpr (hw.nth hi)
  · rw [s.size_eq, s.size_eq, len_qVec hw]
  · rw [s.entry_eq, bv_eq, nth_qVec_zero]
  · rw [s.size_eq]
    intro i hi
    rw [s.entry_eq, s.entry_eq, nth_qVec_succ hw hi,
      s.up_eq _ ((s.toGrammar.anyTerm_iff _).mpr (hw.nth hi))]

theorem replace_eq : ∀ p, s.toGrammar.anyForm p → ∀ w, IsUTermVec ℒₒᵣ (len w) w →
    s.replace w p = subst ℒₒᵣ w p := by
  let u := syntaxOf s.toGrammar
  have hd : ℒₒᵣ-predicate fun p =>
      ∀ w, IsUTermVec ℒₒᵣ (len w) w → s.replace w p = u.replace w p := by
    have hv : ℒₒᵣ-predicate fun w : M => IsUTermVec ℒₒᵣ (len w) w :=
      definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability)
    have : ℒₒᵣ-function₂ s.replace := PA.definable_iff.mp s.replace_def
    have : ℒₒᵣ-function₂ u.replace := PA.definable_iff.mp u.replace_def
    apply Language.Definable.all
    refine (hv.retraction ![0]).imp ?_
    definability
  have h : ∀ w t, s.toGrammar.anyTerm t → s.replaceT w t = u.replaceT w t := s.replaceT_eq
  have hqv {w : M} (hw : IsUTermVec ℒₒᵣ (len w) w) :
      IsUTermVec ℒₒᵣ (len (qVec ℒₒᵣ w)) (qVec ℒₒᵣ w) := by
    rw [len_qVec hw]
    exact hw.qVec
  change ∀ p, s.toGrammar.anyForm p → ∀ w, IsUTermVec ℒₒᵣ (len w) w →
    s.replace w p = u.replace w p
  refine s.toGrammar.anyForm_induction hd ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b r x y hr hx hy w hw
    rw [(s.replace_map hw).atom b r x y hr hx hy, (u.replace_map hw).atom b r x y hr hx hy,
      h w x hx, h w y hy]
  · intro w hw
    rw [(s.replace_map hw).top, (u.replace_map hw).top]
  · intro w hw
    rw [(s.replace_map hw).bot, (u.replace_map hw).bot]
  · intro p q hp hq ihp ihq w hw
    rw [(s.replace_map hw).conj p q hp hq, (u.replace_map hw).conj p q hp hq,
      ihp w hw, ihq w hw]
  · intro p q hp hq ihp ihq w hw
    rw [(s.replace_map hw).disj p q hp hq, (u.replace_map hw).disj p q hp hq,
      ihp w hw, ihq w hw]
  · intro p hp ih w hw
    rw [(s.replace_map hw).univ p hp, (u.replace_map hw).univ p hp, ih _ (hqv hw)]
  · intro p hp ih w hw
    rw [(s.replace_map hw).ex p hp, (u.replace_map hw).ex p hp, ih _ (hqv hw)]

theorem sub_eq {t p : M} (ht : IsUTerm ℒₒᵣ t) (hp : IsUFormula ℒₒᵣ p) :
    s.sub t p = substs1 ℒₒᵣ t p := by
  rw [sub, cons_eq, s.replace_eq _ ((s.toGrammar.anyForm_iff _).mpr hp) _ (by simp [ht])]
  rfl

end ArithSyntax
end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

open FFL.FirstOrder.Arithmetic.PeanoMinus.Axiom

/-- All the standard axioms, in the order of `minusCodes`. -/
private def minusAxioms : List ArithmeticSentence :=
  [Theory.Eq.refl ℒₒᵣ, Theory.Eq.symm ℒₒᵣ, Theory.Eq.trans ℒₒᵣ,
   Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.zero,
   Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.one,
   Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.add,
   Theory.Eq.funcExt (L := ℒₒᵣ) Language.ORing.Func.mul,
   Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.eq,
   Theory.Eq.relExt (L := ℒₒᵣ) Language.ORing.Rel.lt,
   addZero, addAssoc, addComm, addEqOfLt, zeroLe, zeroLtOne, oneLeOfZeroLt, addLtAdd,
   mulZero, mulOne, mulAssoc, mulComm, mulLtMul, distr, ltIrrefl, ltTrans, ltTri]

private theorem minusAxioms_sound : ∀ σ ∈ minusAxioms, σ ∈ 𝗣𝗔⁻ := by
  simp only [minusAxioms, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  and_intros
  · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.refl
  · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.symm
  · exact IsPeanoMinusAxiom.equal _ Theory.IsEqAxiom.trans
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.funcExt _)
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.relExt _)
  · exact IsPeanoMinusAxiom.equal _ (Theory.IsEqAxiom.relExt _)
  · exact IsPeanoMinusAxiom.addZero
  · exact IsPeanoMinusAxiom.addAssoc
  · exact IsPeanoMinusAxiom.addComm
  · exact IsPeanoMinusAxiom.addEqOfLt
  · exact IsPeanoMinusAxiom.zeroLe
  · exact IsPeanoMinusAxiom.zeroLtOne
  · exact IsPeanoMinusAxiom.oneLeOfZeroLt
  · exact IsPeanoMinusAxiom.addLtAdd
  · exact IsPeanoMinusAxiom.mulZero
  · exact IsPeanoMinusAxiom.mulOne
  · exact IsPeanoMinusAxiom.mulAssoc
  · exact IsPeanoMinusAxiom.mulComm
  · exact IsPeanoMinusAxiom.mulLtMul
  · exact IsPeanoMinusAxiom.distr
  · exact IsPeanoMinusAxiom.ltIrrefl
  · exact IsPeanoMinusAxiom.ltTrans
  · exact IsPeanoMinusAxiom.ltTri

private theorem minusAxioms_complete {σ : ArithmeticSentence} (h : σ ∈ 𝗣𝗔⁻) :
    σ ∈ minusAxioms := by
  simp only [minusAxioms, List.mem_cons, List.not_mem_nil]
  change IsPeanoMinusAxiom σ at h
  cases h
  case' equal hφ =>
    change Theory.IsEqAxiom ℒₒᵣ σ at hφ
    cases hφ
    case' funcExt k f => cases f
    case' relExt k r => cases r
  all_goals repeat' first | exact Or.inl rfl | apply Or.inr

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem minusCodes_eq :
    (minusCodes : List M) = minusAxioms.map (fun σ ↦ (⌜σ⌝ : M)) := by
  simp only [minusCodes, bv_eq, lit_eq, lit_ne, lit_lt, lit_nlt, op_add, op_mul, zeroC_eq,
    oneC_eq, qqZero_eq_qqFunc, qqOne_eq_qqFunc, land_eq, lor_eq, allQ_eq, exQ_eq, botC_eq]
  rfl

/-- The explicitly listed codes give the whole internal axiom class of PA⁻. -/
theorem minusAx_iff (p : M) : minusAx p ↔ p ∈ (𝗣𝗔⁻ : ArithmeticTheory).axiomClass := by
  rw [minusAx, minusCodes_eq, List.mem_map, mem_peanoMinus_axiomClass_iff]
  exact exists_congr fun σ ↦ and_congr ⟨minusAxioms_sound σ, minusAxioms_complete⟩ eq_comm

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

/-- The operations and axioms used by the arithmetized sequent calculus of Foundation. -/
noncomputable def calculus (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Calculus M :=
  ⟨IsTerm ℒₒᵣ, IsFormula ℒₒᵣ, neg ℒₒᵣ, shift ℒₒᵣ, substs1 ℒₒᵣ,
    fun p ↦ (ℒₒᵣ).IsSentence p ∧ p ∈ (𝗣𝗔 : ArithmeticTheory).axiomClass⟩

section

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {K : Set M} {p q s : M}

private lemma seq_iff {P : M → Prop} (h : ∀ i, i ∈ s ↔ P i) : hasSeq K P ↔ s ∈ K := by
  simp only [hasSeq, bit_iff]
  constructor
  · rintro ⟨u, hu, e⟩
    exact mem_ext (fun i ↦ (e i).trans (h i).symm) ▸ hu
  · exact fun hs ↦ ⟨s, hs, h⟩

private lemma seq_bot_iff :
    hasSeq K (fun i ↦ i = botC) ↔ ({(^⊥ : M)} : M) ∈ K :=
  seq_iff (by simp [botC_eq])

private lemma seq_add_iff :
    hasSeq K (fun i ↦ i = p ∨ bit i s) ↔ insert p s ∈ K :=
  seq_iff (by simp [bit_iff])

private lemma seq_two_iff :
    hasSeq K (fun i ↦ i = p ∨ i = q ∨ bit i s) ↔ insert p (insert q s) ∈ K :=
  seq_iff (by simp [bit_iff])

private lemma seq_fresh_iff :
    hasSeq K (fun i ↦ i = (calculus M).sub (fv 0) ((calculus M).shift p) ∨
      ∃ j, bit j s ∧ i = (calculus M).shift j) ↔ insert (free ℒₒᵣ p) (setShift ℒₒᵣ s) ∈ K :=
  seq_iff (by
    intro i
    simp only [mem_bitInsert_iff, mem_setShift_iff, bit_iff, calculus, free, fv_eq])

private lemma seq_rename_iff {u : M} :
    (∀ i, bit i s ↔ ∃ j, bit j u ∧ i = (calculus M).shift j) ↔ s = setShift ℒₒᵣ u := by
  simp only [mem_ext_iff (a := s) (b := setShift ℒₒᵣ u), bit_iff, mem_setShift_iff, calculus]

/-- The set of derivable sequents is closed under the ten rules. -/
private lemma derivable_rules (hs : IsFormulaSet ℒₒᵣ s) :
    SeqRules (calculus M) {u | Derivable 𝗣𝗔 u} s where
  initial p hp hn := Derivable.em hs p ((bit_iff _ _).mp hp) ((bit_iff _ _).mp hn)
  truth h := Derivable.verum hs (by simpa only [bit_iff, topC_eq] using h)
  conj p q h hp hq := Derivable.and_m (p := p) (q := q)
    (by simpa only [bit_iff, land_eq] using h) (seq_add_iff.mp hp) (seq_add_iff.mp hq)
  disj p q h hpq := Derivable.or_m (p := p) (q := q)
    (by simpa only [bit_iff, lor_eq] using h) (seq_two_iff.mp hpq)
  univ p h hp := Derivable.all_m (p := p)
    (by simpa only [bit_iff, allQ_eq] using h) (seq_fresh_iff.mp hp)
  ex p t h ht hp := Derivable.ex_m (p := p)
    (by simpa only [bit_iff, exQ_eq] using h) ht (seq_add_iff.mp hp)
  weaken u hu h := Derivable.wk hs (subset_iff.mpr (by simpa only [bit_iff] using h)) hu
  rename u hu _ h := (seq_rename_iff.mp h).symm ▸ Derivable.shift hu
  cut p _ h₁ h₂ := Derivable.cut p (seq_add_iff.mp h₁) (seq_add_iff.mp h₂)
  theory p hp h := Derivable.by_axm hs p ((bit_iff _ _).mp hp) h.1 h.2

/-- Induction in the model, using that membership in K is definable. -/
private lemma contains_derivable (hK : (Set.univ : Set M).Definable₁ PA.lang K)
    (hrules : ∀ s, (∀ p, bit p s → (calculus M).form p) → SeqRules (calculus M) K s) :
    ∀ d : M, Derivation 𝗣𝗔 d → fstIdx d ∈ K := by
  have hD : 𝚫ᴬ₁-Predicate fun d : M ↦ Derivation 𝗣𝗔 d := by definability
  have hF : 𝚺ᴬ₁-Function₁ (fstIdx : M → M) := by definability
  have hP : ℒₒᵣ-predicate fun d : M ↦ Derivation 𝗣𝗔 d → fstIdx d ∈ K :=
    (definable_of_hierarchy hD).imp
      (isInductiveFamily_definable.comp (definable_of_hierarchy hF) (PA.definable₁_iff.mp hK))
  refine isInductiveFamily_definable.strong_induction
    (P := fun d : M ↦ Derivation 𝗣𝗔 d → fstIdx d ∈ K) hP fun d ih hd ↦ ?_
  have usePremise : ∀ e < d, ∀ u, DerivationOf 𝗣𝗔 e u → u ∈ K := by
    rintro e he u ⟨rfl, hu⟩
    exact ih e he hu
  have R := hrules (fstIdx d) fun p hp ↦ hd.isFormulaSet p ((bit_iff p _).mp hp)
  rcases hd.case.2 with (⟨s, p, rfl, hp, hn⟩ | ⟨s, rfl, ht⟩ |
    ⟨s, p, q, dp, dq, rfl, hpq, hdp, hdq⟩ | ⟨s, p, q, e, rfl, hpq, he⟩ |
    ⟨s, p, e, rfl, hp, he⟩ | ⟨s, p, t, e, rfl, hp, ht, he⟩ |
    ⟨s, e, rfl, hsub, he⟩ | ⟨s, e, rfl, rfl, he⟩ | ⟨s, p, e, f, rfl, he, hf⟩ |
    ⟨s, p, w, rfl, hp, hps, hw⟩)
  all_goals simp only [fstIdx_axL, fstIdx_verumIntro, fstIdx_andIntro, fstIdx_orIntro,
    fstIdx_allIntro, fstIdx_exsIntro, fstIdx_wkRule, fstIdx_shiftRule, fstIdx_cutRule,
    fstIdx_axm] at R ⊢
  · exact R.initial p ((bit_iff _ _).mpr hp) ((bit_iff _ _).mpr hn)
  · exact R.truth (by simpa only [bit_iff, topC_eq] using ht)
  · exact R.conj p q (by simpa only [bit_iff, land_eq] using hpq)
      (seq_add_iff.mpr (usePremise dp (dp_lt_andIntro _ _ _ _ _) _ hdp))
      (seq_add_iff.mpr (usePremise dq (dq_lt_andIntro _ _ _ _ _) _ hdq))
  · exact R.disj p q (by simpa only [bit_iff, lor_eq] using hpq)
      (seq_two_iff.mpr (usePremise e (d_lt_orIntro _ _ _ _) _ he))
  · exact R.univ p (by simpa only [bit_iff, allQ_eq] using hp)
      (seq_fresh_iff.mpr (usePremise e (s_lt_allIntro _ _ _) _ he))
  · exact R.ex p t (by simpa only [bit_iff, exQ_eq] using hp) ht
      (seq_add_iff.mpr (usePremise e (d_lt_exsIntro _ _ _ _) _ he))
  · exact R.weaken _ (ih e (d_lt_wkRule _ _) he)
      (by simpa only [bit_iff] using subset_iff.mp hsub)
  · exact R.rename _ (ih e (d_lt_shiftRule _ _) he)
      (fun p hp ↦ he.isFormulaSet p ((bit_iff _ _).mp hp)) (seq_rename_iff.mpr rfl)
  · exact R.cut p (he.isFormulaSet p (by simp))
      (seq_add_iff.mpr (usePremise e (d₁_lt_cutRule _ _ _ _) _ he))
      (seq_add_iff.mpr (usePremise f (d₂_lt_cutRule _ _ _ _) _ hf))
  · exact R.theory p ((bit_iff _ _).mpr hp) ⟨hps, Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩⟩

end

/-- The closure formulation of consistency is equivalent to the internal assertion that
there is no coded proof of falsehood from PA. -/
theorem consistent_iff (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    consistent (calculus M) ↔ (𝗣𝗔 : ArithmeticTheory).Consistent M := by
  rw [Theory.Consistent, Sentence.quote_falsum]
  change consistent (calculus M) ↔ ¬Derivable 𝗣𝗔 ({(^⊥ : M)} : M)
  constructor
  · rintro ⟨K, hK, _, hrules, hbot⟩ ⟨d, e, hd⟩
    exact hbot (seq_bot_iff.mpr (e ▸ contains_derivable hK hrules d hd))
  · intro h
    refine ⟨{s | Derivable 𝗣𝗔 s}, ?_, ?_, ?_, fun h' ↦ h (seq_bot_iff.mp h')⟩
    · exact PA.definable₁_iff.mpr
        (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (Derivable.definable (T := 𝗣𝗔)))
    · intro s hs p hp
      exact Derivable.isFormulaSet hs p ((bit_iff _ _).mp hp)
    · exact fun s hs ↦ derivable_rules fun p hp ↦ hs p ((bit_iff _ _).mpr hp)

/-- Closure under the rules depends on the syntax operations only on well-formed inputs. -/
private lemma consistent_of_agree {M : Type} [Zero M] [One M] [Add M] [Mul M] [LT M]
    (c d : Calculus M) (ht : ∀ t, d.term t → c.term t) (hf : ∀ p, c.form p ↔ d.form p)
    (hn : ∀ p, d.form p → c.neg p = d.neg p) (hs : ∀ p, d.form p → c.shift p = d.shift p)
    (hu : ∀ p, d.form (allQ p) →
      c.sub (fv 0) (c.shift p) = d.sub (fv 0) (d.shift p))
    (he : ∀ p t, d.form (exQ p) → d.term t → c.sub t p = d.sub t p)
    (ha : ∀ p, d.ax p → c.ax p) : consistent c → consistent d := by
  rintro ⟨K, hk, hform, hrules, hb⟩
  refine ⟨K, hk, (fun u h p hp ↦ (hf p).mp (hform u h p hp)), ?_, hb⟩
  intro s hw
  have r := hrules s (fun p hp ↦ (hf p).mpr (hw p hp))
  have rename (u : M) (h : ∀ j, bit j u → d.form j) (i : M) :
      (∃ j, bit j u ∧ i = c.shift j) ↔ ∃ j, bit j u ∧ i = d.shift j :=
    exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hs j (h j hj)]
  refine ⟨?_, r.truth, r.conj, r.disj, ?_, ?_, r.weaken, ?_, ?_, ?_⟩
  · intro p hp hnp
    exact r.initial p hp (by rwa [hn p (hw p hp)])
  · intro p hp hx
    apply r.univ p hp
    simp only [hu p (hw _ hp), rename s hw]
    exact hx
  · intro p t hp hterm hx
    apply r.ex p t hp (ht t hterm)
    rwa [he p t (hw _ hp) hterm]
  · intro u h h' hu
    exact r.rename u h (hform u h) fun i ↦ (hu i).trans (rename u h' i).symm
  · intro p hp h₁ h₂
    exact r.cut p ((hf p).mpr hp) h₁ (by rwa [hn p hp])
  · exact fun p hp hx ↦ r.theory p hp (ha p hx)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- To transport consistency it suffices to identify each operation on its intended domain.
In particular, the bodies of quantified formulas have one available bound variable. -/
theorem consistent_congr (c : Calculus M)
    (ht : ∀ t, c.term t ↔ IsTerm ℒₒᵣ t) (hf : ∀ p, c.form p ↔ IsFormula ℒₒᵣ p)
    (hn : ∀ p, IsFormula ℒₒᵣ p → c.neg p = neg ℒₒᵣ p)
    (hs : ∀ n p, IsSemiformula ℒₒᵣ n p → c.shift p = shift ℒₒᵣ p)
    (hu : ∀ t p, IsTerm ℒₒᵣ t → IsSemiformula ℒₒᵣ 1 p → c.sub t p = substs1 ℒₒᵣ t p)
    (ha : ∀ p, c.ax p ↔ (ℒₒᵣ).IsSentence p ∧ p ∈ (𝗣𝗔 : ArithmeticTheory).axiomClass) :
    consistent c ↔ consistent (calculus M) := by
  have hu' (p : M) (h : IsFormula ℒₒᵣ (allQ p)) :
      c.sub (fv 0) (c.shift p) = substs1 ℒₒᵣ (fv 0) (shift ℒₒᵣ p) := by
    have h' : IsSemiformula ℒₒᵣ 1 p := by simpa [allQ_eq] using h
    rw [hs 1 p h', hu _ _ (by simp [fv_eq]) h'.shift]
  have he (p t : M) (h : IsFormula ℒₒᵣ (exQ p)) (h' : IsTerm ℒₒᵣ t) :
      c.sub t p = substs1 ℒₒᵣ t p := hu t p h' (by simpa [exQ_eq] using h)
  constructor
  · exact consistent_of_agree c (calculus M) (fun t ↦ (ht t).mpr) hf hn (hs 0) hu' he
      (fun p ↦ (ha p).mpr)
  · exact consistent_of_agree (calculus M) c (fun t ↦ (ht t).mp) (fun p ↦ (hf p).symm)
      (fun p hp ↦ (hn p ((hf p).mp hp)).symm) (fun p hp ↦ (hs 0 p ((hf p).mp hp)).symm)
      (fun p hp ↦ (hu' p ((hf _).mp hp)).symm)
      (fun p t hp h' ↦ (he p t ((hf _).mp hp) ((ht t).mp h')).symm) (fun p ↦ (ha p).mp)

end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

section
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {n t r p x y z : M}

/-! ### Relational formulas at all depths -/

theorem relTerm_iff : RelTerm n t ↔ IsSemiterm Lr n t := by
  simp only [RelTerm, bv_eq, fv_eq]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨a, rfl⟩) <;> simp_all
  · intro h
    rcases h.case with ⟨i, hi, rfl⟩ | ⟨a, rfl⟩ | ⟨k, f, v, hf, -, -⟩
    · exact .inl ⟨i, hi, rfl⟩
    · exact .inr ⟨a, rfl⟩
    · exact absurd hf not_isFunc_Lr

private theorem relGraph_iff : Lr.IsRel (3 : M) r ↔ r = 0 ∨ r = 1 := by
  rw [isRel_Lr_iff, quote_Lr_add, quote_Lr_mul]
  simp

private theorem relEq : Lr.IsRel (2 : M) 0 := by
  rw [← quote_Lr_eq (M := M)]
  exact isRel_Lr_eq

private theorem relTwo {v : M} (h : IsSemitermVec Lr 2 n v) :
    ∃ x y, IsSemiterm Lr n x ∧ IsSemiterm Lr n y ∧ v = ?[x, y] := by
  obtain ⟨x, y, rfl⟩ := eq_doubleton_of_len_eq_two.mp h.lh
  exact ⟨x, y, (IsSemitermVec.doubleton.mp h).1, (IsSemitermVec.doubleton.mp h).2, rfl⟩

private theorem relThree {v : M} (h : IsSemitermVec Lr 3 n v) :
    ∃ x y z, IsSemiterm Lr n x ∧ IsSemiterm Lr n y ∧ IsSemiterm Lr n z ∧ v = ?[x, y, z] := by
  rcases nil_or_adjoin v with rfl | ⟨x, w, rfl⟩
  · have := h.lh
    simp at this
  · rw [← two_add_one_eq_three, IsSemitermVec.cons_iff] at h
    obtain ⟨y, z, hy, hz, rfl⟩ := relTwo h.2
    exact ⟨x, y, z, h.1, hy, hz, rfl⟩

private theorem relLiteral_of_atom {k v : M} (b : Bool) (hr : Lr.IsRel k r)
    (hv : IsSemitermVec Lr k n v) : RelLiteral n (atom b k r v) := by
  simp only [RelLiteral, relTerm_iff, tag_two, tag_three, vec2_eq, vec3_eq]
  rcases isRel_Lr_iff.mp hr with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := relTwo hv
    exact .inl ⟨b, x, y, hx, hy, by rw [quote_Lr_eq]⟩
  all_goals
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := relThree hv
    exact .inr ⟨b, r, x, y, z, relGraph_iff.mp hr, hx, hy, hz, rfl⟩

private theorem relLiteral_iff :
    RelLiteral n p ↔ (∃ k r v, Lr.IsRel k r ∧ IsSemitermVec Lr k n v ∧ p = ^rel k r v) ∨
      ∃ k r v, Lr.IsRel k r ∧ IsSemitermVec Lr k n v ∧ p = ^nrel k r v := by
  constructor
  · simp only [RelLiteral, relTerm_iff, tag_two, tag_three, vec2_eq, vec3_eq]
    rintro (⟨b, x, y, hx, hy, rfl⟩ | ⟨b, r, x, y, z, hr, hx, hy, hz, rfl⟩)
    · have hv := IsSemitermVec.doubleton.mpr ⟨hx, hy⟩
      cases b
      · exact .inr ⟨2, 0, _, relEq, hv, natom_eq ..⟩
      · exact .inl ⟨2, 0, _, relEq, hv, atom_eq ..⟩
    · have hv := IsSemitermVec.tripleton.mpr ⟨hx, hy, hz⟩
      cases b
      · exact .inr ⟨3, r, _, relGraph_iff.mpr hr, hv, natom_eq ..⟩
      · exact .inl ⟨3, r, _, relGraph_iff.mpr hr, hv, atom_eq ..⟩
  · rintro (⟨k, r, v, hr, hv, rfl⟩ | ⟨k, r, v, hr, hv, rfl⟩)
    · rw [← atom_eq]
      exact relLiteral_of_atom true hr hv
    · rw [← natom_eq]
      exact relLiteral_of_atom false hr hv

private theorem relPut_eq (a : M) (ht : RelTerm (n + 1) t) :
    relPut n a t = termSubst Lr (place n ^&a) t := by
  rcases ht with ⟨i, hi, rfl⟩ | ⟨b, rfl⟩
  · rcases lt_or_eq_of_le (le_iff_lt_succ.mpr hi) with hi | rfl
    · simp [relPut, bv_eq, nth_place_lt _ hi, hi.ne]
    · simp [relPut, bv_eq, fv_eq, nth_place_self]
  · simp [relPut, bv_eq, fv_eq]
    simp [qqBvar, qqFvar]

private theorem relTerm_occurs (a : M) (ht : IsSemiterm Lr n t) :
    a ∈ termFreeVariables Lr t ↔ t = ^&a := by
  rcases isUTerm_Lr_iff.mp ht.isUTerm with ⟨i, rfl⟩ | ⟨b, rfl⟩
  · rw [termFreeVariables_bvar]
    simp [qqBvar, qqFvar]
  · simp [eq_comm]

private theorem relPair_occurs (a : M) (hx : IsSemiterm Lr n x) (hy : IsSemiterm Lr n y) :
    a ∈ listUnion (termFreeVariablesVec Lr 2 (?[x, y] : M)) ↔ x = ^&a ∨ y = ^&a := by
  rw [mem_listUnion_termFreeVariablesVec (IsSemitermVec.doubleton.mpr ⟨hx, hy⟩).isUTerm]
  simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or,
    relTerm_occurs a hx, relTerm_occurs a hy]

private theorem relTriple_occurs (a : M) (hx : IsSemiterm Lr n x) (hy : IsSemiterm Lr n y)
    (hz : IsSemiterm Lr n z) :
    a ∈ listUnion (termFreeVariablesVec Lr 3 (?[x, y, z] : M)) ↔
      x = ^&a ∨ y = ^&a ∨ z = ^&a := by
  rw [mem_listUnion_termFreeVariablesVec (IsSemitermVec.tripleton.mpr ⟨hx, hy, hz⟩).isUTerm]
  have e (i : M) : i < 3 ↔ i = 0 ∨ i = 1 ∨ i = 2 := by
    rw [← two_add_one_eq_three, lt_succ_iff_le, le_iff_lt_or_eq, lt_two_iff_le_one,
      le_one_iff_eq_zero_or_one, or_assoc]
  simp only [e, or_and_right, exists_or, exists_eq_left]
  simp [relTerm_occurs a hx, relTerm_occurs a hy, relTerm_occurs a hz]

end

/-- The coded relational syntax of Foundation satisfies all recursion equations. -/
noncomputable def relSyntax (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : RelSyntax M where
  form := IsSemiformula Lr
  dual := neg Lr
  occurs a p := a ∈ freeVariables Lr p
  put n a p := subst Lr (place n ^&a) p
  form_def := PA.definable_iff.mpr (definable_of_hierarchy
    (show 𝚺ᴬ₁-Relation (IsSemiformula Lr : M → M → Prop) by definability))
  dual_def := PA.definable_iff.mpr (definable_of_hierarchy
    (show 𝚺ᴬ₁-Function₁ (neg Lr : M → M) by definability))
  occurs_def := PA.definable_iff.mpr (definable_of_hierarchy
    (show 𝚺ᴬ₁-Relation fun a p : M => a ∈ freeVariables Lr p by definability))
  put_def := PA.definable_iff.mpr (definable_of_hierarchy
    (show 𝚺ᴬ₁-Function₃ fun n a p : M => subst Lr (place n ^&a) p by definability))
  grammar n p := by
    rw [relLiteral_iff, or_assoc, topC_eq, botC_eq]
    simp only [land_eq, lor_eq, allQ_eq, exQ_eq]
    exact IsSemiformula.case_iff
  dual_eq n b x y hx hy := by
    have hv := (IsSemitermVec.doubleton.mpr ⟨relTerm_iff.mp hx, relTerm_iff.mp hy⟩).isUTerm
    cases b <;> simp only [atom_eq, natom_eq, Bool.not_true, Bool.not_false,
      tag_two, vec2_eq, neg_rel relEq hv, neg_nrel relEq hv]
  dual_graph n b r x y z hr hx hy hz := by
    have hv := (IsSemitermVec.tripleton.mpr
      ⟨relTerm_iff.mp hx, relTerm_iff.mp hy, relTerm_iff.mp hz⟩).isUTerm
    have h := relGraph_iff.mpr hr
    cases b <;> simp only [atom_eq, natom_eq, Bool.not_true, Bool.not_false,
      tag_three, vec3_eq, neg_rel h hv, neg_nrel h hv]
  dual_top := by simp [topC_eq, botC_eq]
  dual_bot := by simp [topC_eq, botC_eq]
  dual_and n p q hp hq := by rw [land_eq, lor_eq, neg_and hp.isUFormula hq.isUFormula]
  dual_or n p q hp hq := by rw [land_eq, lor_eq, neg_or hp.isUFormula hq.isUFormula]
  dual_all n p hp := by rw [allQ_eq, exQ_eq, neg_all hp.isUFormula]
  dual_ex n p hp := by rw [allQ_eq, exQ_eq, neg_ex hp.isUFormula]
  occurs_eq n b x y a hx hy := by
    have hx' := relTerm_iff.mp hx
    have hy' := relTerm_iff.mp hy
    have hv := (IsSemitermVec.doubleton.mpr ⟨hx', hy'⟩).isUTerm
    cases b <;> simp only [atom_eq, natom_eq, tag_two, vec2_eq, fv_eq,
      freeVariables_rel relEq hv, freeVariables_nrel relEq hv, relPair_occurs a hx' hy']
  occurs_graph n b r x y z a hr hx hy hz := by
    have hx' := relTerm_iff.mp hx
    have hy' := relTerm_iff.mp hy
    have hz' := relTerm_iff.mp hz
    have hv := (IsSemitermVec.tripleton.mpr ⟨hx', hy', hz'⟩).isUTerm
    have h := relGraph_iff.mpr hr
    cases b <;> simp only [atom_eq, natom_eq, tag_three, vec3_eq, fv_eq,
      freeVariables_rel h hv, freeVariables_nrel h hv, relTriple_occurs a hx' hy' hz']
  occurs_top a := by simp [topC_eq]
  occurs_bot a := by simp [botC_eq]
  occurs_and n p q a hp hq := by rw [land_eq, freeVariables_and hp.isUFormula hq.isUFormula,
    mem_cup_iff]
  occurs_or n p q a hp hq := by rw [lor_eq, freeVariables_or hp.isUFormula hq.isUFormula,
    mem_cup_iff]
  occurs_all n p a hp := by rw [allQ_eq, freeVariables_all hp.isUFormula]
  occurs_ex n p a hp := by rw [exQ_eq, freeVariables_exs hp.isUFormula]
  put_eq n b x y a hx hy := by
    have hx' := relTerm_iff.mp hx
    have hy' := relTerm_iff.mp hy
    have hv := (IsSemitermVec.doubleton.mpr ⟨hx', hy'⟩).isUTerm
    cases b <;> simp only [atom_eq, natom_eq, tag_two, vec2_eq, substs_rel relEq hv,
      substs_nrel relEq hv, relPut_eq a hx, relPut_eq a hy,
      termSubstVec_cons₂ hx'.isUTerm hy'.isUTerm]
  put_graph n b r x y z a hr hx hy hz := by
    have hx' := relTerm_iff.mp hx
    have hy' := relTerm_iff.mp hy
    have hz' := relTerm_iff.mp hz
    have hv := (IsSemitermVec.tripleton.mpr ⟨hx', hy', hz'⟩).isUTerm
    have h := relGraph_iff.mpr hr
    cases b <;> simp only [atom_eq, natom_eq, tag_three, vec3_eq, substs_rel h hv,
      substs_nrel h hv, relPut_eq a hx, relPut_eq a hy, relPut_eq a hz,
      termSubstVec_cons₃ hx'.isUTerm hy'.isUTerm hz'.isUTerm]
  put_top n a := by simp [topC_eq]
  put_bot n a := by simp [botC_eq]
  put_and n p q a hp hq := by rw [land_eq, land_eq, substs_and hp.isUFormula hq.isUFormula]
  put_or n p q a hp hq := by rw [lor_eq, lor_eq, substs_or hp.isUFormula hq.isUFormula]
  put_all n p a hp := by
    rw [allQ_eq, allQ_eq, substs_all hp.isUFormula, qVec_place (by simp)]
  put_ex n p a hp := by
    rw [exQ_eq, exQ_eq, substs_ex hp.isUFormula, qVec_place (by simp)]

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- Truth for the canonical syntax coincides with the full set of Tarski clauses. -/
theorem relFull_iff (T : Set M) :
    RelFull (relSyntax M) T ↔ P0026.IsFullTruthClassWithConstants T := by
  have he (a b : M) : atom true (tag 2) 0 (vec2 (fv a) (fv b)) =
      ^rel 2 ⌜Lr.eq⌝ ?[^&a, ^&b] := by rw [atom_eq, vec2_eq, fv_eq, fv_eq, tag_two, quote_Lr_eq]
  have ha (a b c : M) : atom true (tag 3) 0 (vec3 (fv a) (fv b) (fv c)) =
      ^rel 3 ⌜Lr.add⌝ ?[^&a, ^&b, ^&c] := by
    rw [atom_eq, vec3_eq, fv_eq, fv_eq, fv_eq, tag_three, quote_Lr_add]
  have hm (a b c : M) : atom true (tag 3) 1 (vec3 (fv a) (fv b) (fv c)) =
      ^rel 3 ⌜Lr.mul⌝ ?[^&a, ^&b, ^&c] := by
    rw [atom_eq, vec3_eq, fv_eq, fv_eq, fv_eq, tag_three, quote_Lr_mul]
  have hq (a p : M) : (relSyntax M).put 0 a p = substs1 Lr ^&a p := by
    change subst Lr (place 0 ^&a) p = _
    rw [place_zero]
    rfl
  constructor
  · intro h
    refine ⟨h.sent, ?_, ?_, ?_, ?_, h.neg_iff, ?_, ?_, ?_, ?_⟩
    · simpa only [he] using h.eq_iff
    · simpa only [ha] using h.add_iff
    · simpa only [hm] using h.mul_iff
    · simpa only [topC_eq] using h.top_mem
    · simpa only [land_eq] using! h.and_iff
    · simpa only [lor_eq] using! h.or_iff
    · simpa only [allQ_eq, hq] using! h.all_iff
    · simpa only [exQ_eq, hq] using! h.ex_iff
  · intro h
    refine ⟨h.isFormula, ?_, ?_, ?_, ?_, h.neg_iff, ?_, ?_, ?_, ?_⟩
    · simpa only [he] using h.eq_iff
    · simpa only [ha] using h.add_iff
    · simpa only [hm] using h.mul_iff
    · simpa only [topC_eq] using h.verum_mem
    · simpa only [land_eq] using! h.and_iff
    · simpa only [lor_eq] using! h.or_iff
    · simpa only [allQ_eq, hq] using! h.all_iff
    · simpa only [exQ_eq, hq] using! h.exs_iff

/-- The two definitions of a sentence with few names are identical. -/
theorem relFew_eq (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    RelFew (relSyntax M) = P0026.FewConstants M := rfl

namespace RelSyntax

variable (s u : RelSyntax M)

/-- Definability makes the recursive grammar unique, including at nonstandard depths. -/
theorem forms : ∀ p n : M, s.form n p ↔ u.form n p := by
  have hd : ℒₒᵣ-predicate fun p => ∀ n, s.form n p ↔ u.form n p := by
    apply Language.Definable.all
    exact (PA.definable_iff.mp s.form_def).biconditional (PA.definable_iff.mp u.form_def)
  refine isInductiveFamily_definable.strong_induction hd fun p ih n => ?_
  rw [s.grammar, u.grammar]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))))
  · refine exists_congr fun q => exists_congr fun r => ?_
    rw [← and_assoc, ← and_assoc]
    refine and_congr_left fun h => ?_
    subst p
    exact and_congr (ih _ (by simp [land_eq]) _) (ih _ (by simp [land_eq]) _)
  · refine exists_congr fun q => exists_congr fun r => ?_
    rw [← and_assoc, ← and_assoc]
    refine and_congr_left fun h => ?_
    subst p
    exact and_congr (ih _ (by simp [lor_eq]) _) (ih _ (by simp [lor_eq]) _)
  · refine exists_congr fun q => and_congr_left fun h => ?_
    subst p
    exact ih _ (by simp [allQ_eq]) _
  · refine exists_congr fun q => and_congr_left fun h => ?_
    subst p
    exact ih _ (by simp [exQ_eq]) _

private theorem hdDual : ℒₒᵣ-predicate fun p =>
    ∀ n, s.form n p → s.dual p = u.dual p ∧ ∀ a, s.occurs a p ↔ u.occurs a p := by
  have : ℒₒᵣ-relation s.form := PA.definable_iff.mp s.form_def
  have : ℒₒᵣ-function₁ s.dual := PA.definable_iff.mp s.dual_def
  have : ℒₒᵣ-function₁ u.dual := PA.definable_iff.mp u.dual_def
  have : ℒₒᵣ-relation s.occurs := PA.definable_iff.mp s.occurs_def
  have : ℒₒᵣ-relation u.occurs := PA.definable_iff.mp u.occurs_def
  definability

private theorem hdPut : ℒₒᵣ-predicate fun p =>
    ∀ n, s.form (n + 1) p → ∀ a, s.put n a p = u.put n a p := by
  have : ℒₒᵣ-relation s.form := PA.definable_iff.mp s.form_def
  have : ℒₒᵣ-function₃ s.put := PA.definable_iff.mp s.put_def
  have : ℒₒᵣ-function₃ u.put := PA.definable_iff.mp u.put_def
  definability

/-- Negation and the names occurring in a formula are independent of the presentation. -/
theorem agree : ∀ p n : M, s.form n p →
    s.dual p = u.dual p ∧ ∀ a, s.occurs a p ↔ u.occurs a p := by
  refine isInductiveFamily_definable.strong_induction (s.hdDual u) fun p ih n hf => ?_
  rcases (s.grammar n p).mp hf with
    (hl | rfl | rfl | ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ |
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · rcases hl with ⟨b, x, y, hx, hy, rfl⟩ | ⟨b, r, x, y, z, hr, hx, hy, hz, rfl⟩
    · refine ⟨(s.dual_eq n b x y hx hy).trans (u.dual_eq n b x y hx hy).symm, fun a => ?_⟩
      rw [s.occurs_eq n b x y a hx hy, u.occurs_eq n b x y a hx hy]
    · refine ⟨(s.dual_graph n b r x y z hr hx hy hz).trans
        (u.dual_graph n b r x y z hr hx hy hz).symm, fun a => ?_⟩
      rw [s.occurs_graph n b r x y z a hr hx hy hz, u.occurs_graph n b r x y z a hr hx hy hz]
  · exact ⟨s.dual_top.trans u.dual_top.symm, fun a => iff_of_false (s.occurs_top a)
      (u.occurs_top a)⟩
  · exact ⟨s.dual_bot.trans u.dual_bot.symm, fun a => iff_of_false (s.occurs_bot a)
      (u.occurs_bot a)⟩
  · have h := ih p (by simp [land_eq]) n hp
    have k := ih q (by simp [land_eq]) n hq
    have hp' := (s.forms u p n).mp hp
    have hq' := (s.forms u q n).mp hq
    constructor
    · rw [s.dual_and n p q hp hq, u.dual_and n p q hp' hq', h.1, k.1]
    · intro a
      rw [s.occurs_and n p q a hp hq, u.occurs_and n p q a hp' hq', h.2 a, k.2 a]
  · have h := ih p (by simp [lor_eq]) n hp
    have k := ih q (by simp [lor_eq]) n hq
    have hp' := (s.forms u p n).mp hp
    have hq' := (s.forms u q n).mp hq
    constructor
    · rw [s.dual_or n p q hp hq, u.dual_or n p q hp' hq', h.1, k.1]
    · intro a
      rw [s.occurs_or n p q a hp hq, u.occurs_or n p q a hp' hq', h.2 a, k.2 a]
  · have h := ih p (by simp [allQ_eq]) (n + 1) hp
    have hp' := (s.forms u p _).mp hp
    constructor
    · rw [s.dual_all n p hp, u.dual_all n p hp', h.1]
    · intro a
      rw [s.occurs_all n p a hp, u.occurs_all n p a hp', h.2 a]
  · have h := ih p (by simp [exQ_eq]) (n + 1) hp
    have hp' := (s.forms u p _).mp hp
    constructor
    · rw [s.dual_ex n p hp, u.dual_ex n p hp', h.1]
    · intro a
      rw [s.occurs_ex n p a hp, u.occurs_ex n p a hp', h.2 a]

/-- Substitution is independent of the presentation on formulas in its domain. -/
theorem puts : ∀ p n : M, s.form (n + 1) p → ∀ a, s.put n a p = u.put n a p := by
  refine isInductiveFamily_definable.strong_induction (s.hdPut u) fun p ih n hf a => ?_
  rcases (s.grammar _ _).mp hf with
    (hl | rfl | rfl | ⟨p, q, hp, hq, rfl⟩ | ⟨p, q, hp, hq, rfl⟩ |
      ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
  · rcases hl with ⟨b, x, y, hx, hy, rfl⟩ | ⟨b, r, x, y, z, hr, hx, hy, hz, rfl⟩
    · rw [s.put_eq n b x y a hx hy, u.put_eq n b x y a hx hy]
    · rw [s.put_graph n b r x y z a hr hx hy hz, u.put_graph n b r x y z a hr hx hy hz]
  · rw [s.put_top, u.put_top]
  · rw [s.put_bot, u.put_bot]
  · rw [s.put_and n p q a hp hq, u.put_and n p q a ((s.forms u p _).mp hp)
      ((s.forms u q _).mp hq), ih p (by simp [land_eq]) n hp a, ih q (by simp [land_eq]) n hq a]
  · rw [s.put_or n p q a hp hq, u.put_or n p q a ((s.forms u p _).mp hp)
      ((s.forms u q _).mp hq), ih p (by simp [lor_eq]) n hp a, ih q (by simp [lor_eq]) n hq a]
  · rw [s.put_all n p a hp, u.put_all n p a ((s.forms u p _).mp hp),
      ih p (by simp [allQ_eq]) (n + 1) hp a]
  · rw [s.put_ex n p a hp, u.put_ex n p a ((s.forms u p _).mp hp),
      ih p (by simp [exQ_eq]) (n + 1) hp a]

/-- Transfer all clauses of truth between two choices of the definable syntax. -/
theorem full {T : Set M} (h : RelFull s T) : RelFull u T where
  sent p hp := (s.forms u p 0).mp (h.sent p hp)
  eq_iff := h.eq_iff
  add_iff := h.add_iff
  mul_iff := h.mul_iff
  top_mem := h.top_mem
  neg_iff p hp := by
    rw [(u.agree s p 0 hp).1]
    exact h.neg_iff p ((u.forms s p 0).mp hp)
  and_iff p q hp hq := h.and_iff p q ((u.forms s p 0).mp hp) ((u.forms s q 0).mp hq)
  or_iff p q hp hq := h.or_iff p q ((u.forms s p 0).mp hp) ((u.forms s q 0).mp hq)
  all_iff p hp := by
    rw [h.all_iff p ((u.forms s p 1).mp hp)]
    exact forall_congr' fun a => by rw [u.puts s p 0 (by simpa using hp) a]
  ex_iff p hp := by
    rw [h.ex_iff p ((u.forms s p 1).mp hp)]
    exact exists_congr fun a => by rw [u.puts s p 0 (by simpa using hp) a]

end RelSyntax

/-- Any of the definable presentations gives the same notion of full truth. -/
theorem relFull_iff_of_syntax (s : RelSyntax M) (T : Set M) :
    RelFull s T ↔ P0026.IsFullTruthClassWithConstants T :=
  Iff.trans ⟨s.full (relSyntax M), (relSyntax M).full s⟩ (relFull_iff T)

/-- Any of the definable presentations gives the same set of sentences with few names. -/
theorem relFew_eq_of_syntax (s : RelSyntax M) : RelFew s = P0026.FewConstants M := by
  rw [← relFew_eq M]
  ext p
  change s.form 0 p ∧ _ ↔ (relSyntax M).form 0 p ∧ _
  rw [← s.forms (relSyntax M) p 0]
  refine and_congr_right fun hp => ?_
  have he : {a | s.occurs a p} = {a | (relSyntax M).occurs a p} := by
    ext a
    exact (s.agree (relSyntax M) p 0 hp).2 a
  rw [he]

end P0026.Coded

end

/-!
# Truth, disjunctive correctness and the internal consistency sentence

Here we identify the conditions of the statement for *every* system of syntax operations
satisfying the recursive specification. No choices of representatives of the operations
outside their intended domains matter.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.ArithSyntax

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : ArithSyntax M)

theorem closed_iff (t : M) : s.closed t ↔ (ℒₒᵣ).IsClosedTerm t := by
  rw [closed, s.toGrammar.term_iff, Language.IsClosedTerm, isClosedSemiterm_iff]
  refine and_congr_right fun h => ?_
  rw [s.shiftT_eq _ ((s.toGrammar.anyTerm_iff _).mpr h.isUTerm)]
  exact termShift_eq_self_iff h.isUTerm

theorem semisentence_iff (n p : M) :
    s.form false n p ∧ s.shift p = p ↔ (ℒₒᵣ).IsSemisentence n p := by
  rw [s.toGrammar.form_iff]
  constructor
  · rintro ⟨h, h'⟩
    rw [s.shift_eq _ ((s.toGrammar.anyForm_iff _).mpr h.isUFormula)] at h'
    exact .of_shift_eq h h'
  · intro h
    exact ⟨h.isSemiformula, (s.shift_eq _ ((s.toGrammar.anyForm_iff _).mpr
      h.isSemiformula.isUFormula)).trans h.shift_eq⟩

theorem sent_iff (p : M) : s.sent p ↔ (ℒₒᵣ).IsSentence p := s.semisentence_iff 0 p

theorem frugal_iff (p : M) : p ∈ s.frugal ↔ Lf.IsSentence p := s.toGrammar.frugalForm_iff 0 p

theorem frugal_eq : s.frugal = {p | Lf.IsSentence p} := Set.ext fun p => s.frugal_iff p

theorem value {t : M} (ht : (ℒₒᵣ).IsClosedTerm t) :
    s.val t = termVal 0 t := s.val_eq _ ((s.toGrammar.anyTerm_iff _).mpr ht.isSemiterm.isUTerm)

theorem dual_of_frugal {p : M} (h : Lf.IsSentence p) : s.dual p = neg ℒₒᵣ p :=
  s.dual_eq _ ((s.toGrammar.anyForm_iff _).mpr (isSentence_of_frugal h).isSemiformula.isUFormula)

theorem dual_of_sent {p : M} (h : (ℒₒᵣ).IsSentence p) : s.dual p = neg ℒₒᵣ p :=
  s.dual_eq _ ((s.toGrammar.anyForm_iff _).mpr h.isSemiformula.isUFormula)

theorem sub_num {p : M} (hp : (ℒₒᵣ).IsSemisentence 1 p) (a : M) :
    s.sub (s.num a) p = substs1 ℒₒᵣ (numeral a) p := by
  rw [s.num_eq, s.sub_eq (numeral_uterm a) hp.isSemiformula.isUFormula]

/-- All nine clauses agree, including quantification over numerals of arbitrary elements. -/
theorem full_iff (T : Set M) : Full s T ↔ P0026.IsFullTruthClass T := by
  constructor
  · intro h
    refine ⟨fun p hp => (s.sent_iff p).mp (h.sent p hp), ?_, ?_,
      by rw [← topC_eq]; exact h.top_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      simpa only [lit_eq, s.value hx, s.value hy] using
        h.eq_iff x y ((s.closed_iff x).mpr hx) ((s.closed_iff y).mpr hy)
    · intro x y hx hy
      simpa only [lit_lt, s.value hx, s.value hy] using
        h.lt_iff x y ((s.closed_iff x).mpr hx) ((s.closed_iff y).mpr hy)
    · intro p hp
      rw [← s.dual_of_sent hp, h.neg_iff p ((s.sent_iff p).mpr hp)]
    · intro p q hp hq
      rw [← land_eq, h.and_iff p q ((s.sent_iff p).mpr hp) ((s.sent_iff q).mpr hq)]
    · intro p q hp hq
      rw [← lor_eq, h.or_iff p q ((s.sent_iff p).mpr hp) ((s.sent_iff q).mpr hq)]
    · intro p hp
      obtain ⟨hf, hs⟩ := (s.semisentence_iff 1 p).mpr hp
      simpa only [allQ_eq, s.sub_num hp] using h.all_iff p hf hs
    · intro p hp
      obtain ⟨hf, hs⟩ := (s.semisentence_iff 1 p).mpr hp
      simpa only [exQ_eq, s.sub_num hp] using h.ex_iff p hf hs
  · intro h
    refine ⟨fun p hp => (s.sent_iff p).mpr (h.isSentence p hp), ?_, ?_,
      by rw [topC_eq]; exact h.verum_mem, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy
      have hx := (s.closed_iff x).mp hx
      have hy := (s.closed_iff y).mp hy
      rw [lit_eq, s.value hx, s.value hy, h.eq_iff x y hx hy]
    · intro x y hx hy
      have hx := (s.closed_iff x).mp hx
      have hy := (s.closed_iff y).mp hy
      rw [lit_lt, s.value hx, s.value hy, h.lt_iff x y hx hy]
    · intro p hp
      have hp := (s.sent_iff p).mp hp
      rw [s.dual_of_sent hp, h.neg_iff p hp]
    · intro p q hp hq
      rw [land_eq, h.and_iff p q ((s.sent_iff p).mp hp) ((s.sent_iff q).mp hq)]
    · intro p q hp hq
      rw [lor_eq, h.or_iff p q ((s.sent_iff p).mp hp) ((s.sent_iff q).mp hq)]
    · intro p hf hs
      have hp := (s.semisentence_iff 1 p).mp ⟨hf,hs⟩
      simpa only [allQ_eq, s.sub_num hp] using h.all_iff p hp
    · intro p hf hs
      have hp := (s.semisentence_iff 1 p).mp ⟨hf,hs⟩
      simpa only [exQ_eq, s.sub_num hp] using h.exs_iff p hp

end P0026.Coded.ArithSyntax

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.ArithSyntax

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : ArithSyntax M)

theorem arrow_eq {p : M} (hp : IsUFormula ℒₒᵣ p) (q : M) : s.arrow p q = imp ℒₒᵣ p q := by
  rw [arrow, lor_eq, s.dual_eq _ ((s.toGrammar.anyForm_iff _).mpr hp)]
  rfl

theorem body_eq {k : M} (hk : IsSemiformula ℒₒᵣ 1 k) : s.inductionBody k = indBodyVal k := by
  have h0 : IsSemiterm ℒₒᵣ 0 (𝟎 : M) := by simp
  have hs : IsSemiterm ℒₒᵣ 1 (^#0 ^+ (𝟏 : M)) := by simp [qqAdd]
  have h0' := (hk.substs1 h0).isUFormula
  have hs' := (hk.substs1 hs).isUFormula
  have ha := IsUFormula.all.mpr (IsUFormula.imp.mpr ⟨hk.isUFormula,hs'⟩)
  rw [inductionBody, zeroC_eq, oneC_eq, op_add, bv_eq,
    s.sub_eq h0.isUTerm hk.isUFormula, s.sub_eq hs.isUTerm hk.isUFormula,
    s.arrow_eq hk.isUFormula, allQ_eq, allQ_eq, s.arrow_eq ha, s.arrow_eq h0',
    indBodyVal, coe_substCode_zero, coe_substCode_succ]
  simp [substs1]

theorem replace_fvar {b : M} (hb : IsUFormula ℒₒᵣ b) (n : M) :
    s.replace (fvarVec n) b = subst ℒₒᵣ (fvarVec n) b :=
  s.replace_eq _ ((s.toGrammar.anyForm_iff _).mpr hb) _
    (by rw [len_fvarVec]; exact (isSemitermVec_fvarVec _ 0).isUTerm)

theorem induction_iff (p : M) : s.inductionAx p ↔ InductionR (fun _ ↦ True) p := by
  constructor
  · rintro ⟨n,b,k,w,hp,hb,hmin,hk,hl,hw,he⟩
    have hb := (s.toGrammar.form_iff n b).mp hb
    have hk := (s.toGrammar.form_iff 1 k).mp hk
    have h : n = Bootstrapping.bv ℒₒᵣ b := le_antisymm
      (le_of_not_gt (fun h => hmin _ h ((s.toGrammar.form_iff _ _).mpr
        hb.isUFormula.isSemiformula))) hb.bv_le
    have ew : w = fvarVec n := by
      apply nth_ext' n (by rwa [← s.size_eq]) (len_fvarVec n)
      intro i hi
      rw [← s.entry_eq, hw i hi, fv_eq, nth_fvarVec _ _ hi]
    subst w
    subst n
    rw [s.close_eq] at hp
    rw [s.body_eq hk, s.replace_fvar hb.isUFormula] at he
    exact ⟨b,k,hp,hb.isUFormula,hk,trivial,he⟩
  · rintro ⟨b,k,hp,hb,hk,-,he⟩
    refine ⟨Bootstrapping.bv ℒₒᵣ b,b,k, fvarVec (Bootstrapping.bv ℒₒᵣ b),
      by rw [s.close_eq]; exact hp, (s.toGrammar.form_iff _ _).mpr hb.isSemiformula, ?_,
      (s.toGrammar.form_iff _ _).mpr hk, by rw [s.size_eq,len_fvarVec], ?_, ?_⟩
    · intro j hj h
      exact (not_le_of_gt hj) ((s.toGrammar.form_iff _ _).mp h).bv_le
    · intro i hi
      rw [s.entry_eq, fv_eq, nth_fvarVec _ _ hi]
    · rw [s.body_eq hk, s.replace_fvar hb]
      exact he

theorem consistent_pa_iff : consistent s.pa ↔ (𝗣𝗔 : ArithmeticTheory).Consistent M := by
  refine (consistent_congr s.pa (s.toGrammar.term_iff 0) (s.toGrammar.form_iff 0)
    (fun p h => s.dual_eq _ ((s.toGrammar.anyForm_iff _).mpr h.isUFormula))
    (fun n p h => s.shift_eq _ ((s.toGrammar.anyForm_iff _).mpr h.isUFormula))
    (fun t p ht hp => s.sub_eq ht.isUTerm hp.isUFormula) ?_).trans (consistent_iff M)
  intro p
  change s.sent p ∧ (minusAx p ∨ s.inductionAx p) ↔ _
  rw [s.sent_iff, minusAx_iff, s.induction_iff, Peano.mem_axiomClass_iff]

end P0026.Coded.ArithSyntax

end

/-!
# Substitution instances in the language with function symbols

A single pair of closed terms suffices. In any sentence, replace the two constant symbols by
two variables, then substitute the two constants back. This also works at nonstandard depths.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.ArithSyntax

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : ArithSyntax M)

/-- Substitution of closed terms for all the remaining variables yields a sentence. -/
private theorem sent_of_instance {f : Bool} {p : M} (h : p ∈ s.instances f) : s.sent p := by
  obtain ⟨n, q, w, hq, hs, hw, ht, rfl⟩ := h
  have hq' : (ℒₒᵣ).IsSemisentence (tag n) q := by
    cases f
    · exact (s.semisentence_iff _ _).mp ⟨hq, hs⟩
    · exact isSemisentence_of_frugal ((s.toGrammar.frugalForm_iff _ _).mp hq)
  rw [s.size_eq] at hw
  simp only [s.closed_iff, s.entry_eq] at ht
  have hv : IsSemitermVec ℒₒᵣ (tag n) 0 w :=
    IsSemitermVec.iff.mpr ⟨hw, fun i hi => (ht i hi).isSemiterm⟩
  have hu : IsUTermVec ℒₒᵣ (len w) w := by rw [hw]; exact hv.isUTerm
  rw [s.sent_iff, s.replace_eq _ ((s.toGrammar.anyForm_iff _).mpr hq'.isSemiformula.isUFormula)
    _ hu]
  exact hq'.subst hv ((termShiftVec_eq_self_iff_forall hv.isUTerm).mpr
    fun i hi => (ht i hi).termShift_eq)

/-- A template without constants, with two placeholders, qualifies for either reading. -/
private theorem two_mem_instances (f : Bool) {q : M} (hq : s.form true (tag 2) q) :
    s.replace (vec2 zeroC oneC) q ∈ s.instances f := by
  have hq' := isSemisentence_of_frugal ((s.toGrammar.frugalForm_iff _ _).mp hq)
  obtain ⟨hf, hs⟩ := (s.semisentence_iff _ _).mpr hq'
  refine ⟨2, q, vec2 zeroC oneC, by cases f <;> assumption, hs, ?_, ?_, rfl⟩
  · simp [s.size_eq, vec2_eq, tag_two, one_add_one_eq_two]
  · intro i hi
    rw [tag_two] at hi
    rw [s.closed_iff, s.entry_eq, vec2_eq, zeroC_eq, oneC_eq]
    rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hi) with rfl | rfl
    · simpa using Language.IsClosedSemiterm.numeral 0 (0 : M)
    · simpa using Language.IsClosedSemiterm.numeral 0 (1 : M)

/-- Every sentence is an instance of a frugal formula with at most two variables, obtained
by substituting the constant symbols zero and one. -/
theorem two_iff (p : M) :
    s.sent p ↔ ∃ q, s.form true (tag 2) q ∧ p = s.replace (vec2 zeroC oneC) q := by
  constructor
  · intro hp
    obtain ⟨q, hq, he⟩ := exists_frugal_formula ((s.sent_iff p).mp hp)
    rw [zero_add] at hq
    rw [baseVec_zero] at he
    have hu := (isSemisentence_of_frugal hq).isSemiformula.isUFormula
    refine ⟨q, (s.toGrammar.frugalForm_iff _ _).mpr hq, ?_⟩
    have hw : IsUTermVec ℒₒᵣ (len (vec2 zeroC oneC : M)) (vec2 zeroC oneC) := by
      simpa [vec2_eq, zeroC_eq, oneC_eq, one_add_one_eq_two] using
        And.intro (numeral_uterm (0 : M)) (numeral_uterm (1 : M))
    rw [s.replace_eq _ ((s.toGrammar.anyForm_iff _).mpr hu) _ hw, vec2_eq, zeroC_eq, oneC_eq]
    exact he.symm
  · rintro ⟨q, hq, rfl⟩
    exact s.sent_of_instance (s.two_mem_instances true hq)

/-- Both families of substitution instances give exactly the sentences of the model. -/
theorem instances_eq (f : Bool) : s.instances f = {p | s.sent p} := by
  ext p
  refine ⟨s.sent_of_instance, fun hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := (s.two_iff p).mp hp
  exact s.two_mem_instances f hq

end P0026.Coded.ArithSyntax

end

/-!
# Closed terms in frugal sentences

An arithmetic term without variables must have a nullary function symbol somewhere.
For a frugal sentence the frugal term and formula codes, with any number of outer binders,
form a definable pair of sets closed under taking constituents.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.ArithSyntax

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : ArithSyntax M)

private theorem noClosed {t n : M} (ht : IsSemiterm ℒₒᵣ 0 t) :
    ¬ Lf.IsClosedSemiterm n t := by
  induction ht using IsSemiterm.induction 𝚷 with
  | definable => definability
  | bvar i hi => simp at hi
  | fvar a => exact Language.IsClosedSemiterm.not_fvar a
  | func k f v _ _ ih =>
    intro h
    obtain ⟨hf, hv⟩ := IsSemiterm.func.mp h.isSemiterm
    have hi : 0 < k := by rw [(frugalFunc_iff.mp hf).1]; simp
    exact ih 0 hi ((Language.IsClosedSemiterm.func_iff hf hv.isUTerm).mp h 0 hi)

/-- Not a single closed term occurs, even at nonstandard depth. -/
theorem not_hasClosedTerm_of_frugal {p t : M} (hp : p ∈ s.frugal) :
    ¬ s.hasClosedTerm p t := by
  rintro ⟨-, ht, h⟩
  let A : Set M := {x | ∃ n, s.term true n x}
  let B : Set M := {q | ∃ n, s.form true n q}
  have ha : (Set.univ : Set M).Definable₁ PA.lang A :=
    PA.definable₁_iff.mpr (Language.Definable.exs (PA.definable_iff.mp (s.term_def true)))
  have hb : (Set.univ : Set M).Definable₁ PA.lang B :=
    PA.definable₁_iff.mpr (Language.Definable.exs (PA.definable_iff.mp (s.form_def true)))
  suffices h₀ : t ∈ A by
    obtain ⟨n, h₁⟩ := h₀
    exact noClosed ((s.closed_iff t).mp ht).isSemiterm
      ((s.toGrammar.frugalTerm_iff n t).mp h₁)
  refine h A B ha hb ⟨0, hp⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro r x y _ ⟨n, hxy⟩
    rw [s.toGrammar.frugalTerm_iff, op_eq] at hxy
    obtain ⟨hf, hv⟩ := IsSemiterm.func.mp hxy.isSemiterm
    have hc := (Language.IsClosedSemiterm.func_iff hf hv.isUTerm).mp hxy
    exact ⟨⟨n, (s.toGrammar.frugalTerm_iff _ _).mpr (by simpa using hc 0 (by simp))⟩,
      ⟨n, (s.toGrammar.frugalTerm_iff _ _).mpr (by simpa using hc 1 (by simp))⟩⟩
  · rintro b r x y _ ⟨n, hxy⟩
    rw [s.toGrammar.frugalForm_iff, literal, vec2_eq, tag_two] at hxy
    have hc : ∀ i < 2, Lf.IsClosedSemiterm n (?[x, y] : M).[i] := by
      cases b
      · rw [natom_eq] at hxy
        exact (isSemisentence_nrel_iff.mp hxy).2.2
      · rw [atom_eq] at hxy
        exact (isSemisentence_rel_iff.mp hxy).2.2
    exact ⟨⟨n, (s.toGrammar.frugalTerm_iff _ _).mpr (by simpa using hc 0 (by simp))⟩,
      ⟨n, (s.toGrammar.frugalTerm_iff _ _).mpr (by simpa using hc 1 (by simp))⟩⟩
  · rintro q u ⟨n, hqu⟩
    rw [s.toGrammar.frugalForm_iff, land_eq, Language.IsSemisentence.and_iff] at hqu
    exact ⟨⟨n, (s.toGrammar.frugalForm_iff _ _).mpr hqu.1⟩,
      ⟨n, (s.toGrammar.frugalForm_iff _ _).mpr hqu.2⟩⟩
  · rintro q u ⟨n, hqu⟩
    rw [s.toGrammar.frugalForm_iff, lor_eq, Language.IsSemisentence.or_iff] at hqu
    exact ⟨⟨n, (s.toGrammar.frugalForm_iff _ _).mpr hqu.1⟩,
      ⟨n, (s.toGrammar.frugalForm_iff _ _).mpr hqu.2⟩⟩
  · rintro q ⟨n, hq⟩
    rw [s.toGrammar.frugalForm_iff, allQ_eq, Language.IsSemisentence.all_iff] at hq
    exact ⟨n + 1, (s.toGrammar.frugalForm_iff _ _).mpr hq⟩
  · rintro q ⟨n, hq⟩
    rw [s.toGrammar.frugalForm_iff, exQ_eq, Language.IsSemisentence.exs_iff] at hq
    exact ⟨n + 1, (s.toGrammar.frugalForm_iff _ _).mpr hq⟩

/-- Every frugal sentence belongs to reading (iii). -/
theorem frugal_subset_few : s.frugal ⊆ s.few := by
  intro p hp
  refine ⟨(s.sent_iff p).mpr (isSentence_of_frugal ((s.frugal_iff p).mp hp)), ?_⟩
  exact Set.finite_empty.subset fun _ h => (s.not_hasClosedTerm_of_frugal hp h).elim

end P0026.Coded.ArithSyntax

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem occurs_pair {L : Language} [L.Encodable] [L.LORDefinable]
    (a : M) {x y : M} (hx : IsUTerm L x) (hy : IsUTerm L y) :
    a ∈ listUnion (termFreeVariablesVec L 2 (?[x, y] : M)) ↔
      a ∈ termFreeVariables L x ∨ a ∈ termFreeVariables L y := by
  have hv : IsUTermVec L 2 (?[x, y] : M) := IsUTermVec.two_iff.mpr ⟨x, y, hx, hy, rfl⟩
  rw [mem_listUnion_iff, len_termFreeVariablesVec hv]
  refine Iff.trans (b := ∃ i < (2 : M), a ∈ termFreeVariables L (?[x, y] : M).[i]) ?_ ?_
  · exact exists_congr fun i => and_congr_right fun hi => by rw [nth_termFreeVariablesVec hv hi]
  · simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, or_and_right, exists_or]

theorem freeTermMap (s : ArithSyntax M) (w : M) :
    TermMap s.toGrammar (termFvSubst ℒₒᵣ w) bv
      (fun a => @ite M (a < s.size w) (Classical.propDecidable _) (s.entry w a) (fv a)) where
  bound i := by simp [bv_eq]
  param a := by
    rw [s.size_eq, s.entry_eq, fv_eq, termFvSubst_fvar]
    split <;> simp_all
  zero := by
    rw [zeroC_eq, ← numeral_zero]
    exact (Language.IsClosedSemiterm.numeral 0 (0 : M)).termFvSubst_eq_self
  one := by
    rw [oneC_eq, ← numeral_one]
    exact (Language.IsClosedSemiterm.numeral 0 (1 : M)).termFvSubst_eq_self
  app r x y hr hx hy := by
    have h : (ℒₒᵣ).IsFunc 2 r := arithFunc_iff.mpr (.inr ⟨rfl, hr⟩)
    have h₁ := (s.toGrammar.anyTerm_iff x).mp hx
    have h₂ := (s.toGrammar.anyTerm_iff y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x, y] : M) := IsUTermVec.two_iff.mpr ⟨x, y, h₁, h₂, rfl⟩
    simp only [op_eq, termFvSubst_func h hv, termFvSubstVec_pair h₁ h₂]

theorem freeFormMap (s : ArithSyntax M) (w : M) :
    FormMap s.toGrammar (fvSubst ℒₒᵣ w) (termFvSubst ℒₒᵣ w) (fvSubst ℒₒᵣ w) where
  atom b r x y hr hx hy := by
    have h : (ℒₒᵣ).IsRel 2 r := arithRel_iff.mpr ⟨rfl, hr⟩
    have h₁ := (s.toGrammar.anyTerm_iff x).mp hx
    have h₂ := (s.toGrammar.anyTerm_iff y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x, y] : M) := IsUTermVec.two_iff.mpr ⟨x, y, h₁, h₂, rfl⟩
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq, tag_two, h, hv,
      termFvSubstVec_pair h₁ h₂]
  top := by simp [topC_eq]
  bot := by simp [botC_eq]
  conj p q hp hq := by
    simp [land_eq, (s.toGrammar.anyForm_iff p).mp hp, (s.toGrammar.anyForm_iff q).mp hq]
  disj p q hp hq := by
    simp [lor_eq, (s.toGrammar.anyForm_iff p).mp hp, (s.toGrammar.anyForm_iff q).mp hq]
  univ p hp := by simp [allQ_eq, (s.toGrammar.anyForm_iff p).mp hp]
  ex p hp := by simp [exQ_eq, (s.toGrammar.anyForm_iff p).mp hp]

/-- The free-variable operations of Foundation and AlphaCentauri satisfy all the equations. -/
noncomputable def freeOf (s : ArithSyntax M) : Free s where
  occursT a t := a ∈ termFreeVariables ℒₒᵣ t
  occurs a p := a ∈ freeVariables ℒₒᵣ p
  assignT := termFvSubst ℒₒᵣ
  assign := fvSubst ℒₒᵣ
  occursT_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  occurs_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  assignT_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  assign_def := PA.definable_iff.mpr (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  bound a i := by simp [bv_eq]
  param a b := by simp [fv_eq]
  zero a := by
    rw [zeroC_eq, ← numeral_zero,
      (Language.IsClosedSemiterm.numeral 0 (0 : M)).termFreeVariables_eq]
    simp
  one a := by
    rw [oneC_eq, ← numeral_one,
      (Language.IsClosedSemiterm.numeral 0 (1 : M)).termFreeVariables_eq]
    simp
  app a r x y hr hx hy := by
    have h : (ℒₒᵣ).IsFunc 2 r := arithFunc_iff.mpr (.inr ⟨rfl, hr⟩)
    have h₁ := (s.toGrammar.anyTerm_iff x).mp hx
    have h₂ := (s.toGrammar.anyTerm_iff y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x, y] : M) := IsUTermVec.two_iff.mpr ⟨x, y, h₁, h₂, rfl⟩
    rw [op_eq, termFreeVariables_func h hv, occurs_pair a h₁ h₂]
  atom a b r x y hr hx hy := by
    have h : (ℒₒᵣ).IsRel 2 r := arithRel_iff.mpr ⟨rfl, hr⟩
    have h₁ := (s.toGrammar.anyTerm_iff x).mp hx
    have h₂ := (s.toGrammar.anyTerm_iff y).mp hy
    have hv : IsUTermVec ℒₒᵣ 2 (?[x, y] : M) := IsUTermVec.two_iff.mpr ⟨x, y, h₁, h₂, rfl⟩
    cases b <;> simp [literal, atom_eq, natom_eq, vec2_eq, tag_two, h, hv, occurs_pair a h₁ h₂]
  top a := by simp [topC_eq]
  bot a := by simp [botC_eq]
  conj a p q hp hq := by
    simp [land_eq, (s.toGrammar.anyForm_iff p).mp hp, (s.toGrammar.anyForm_iff q).mp hq]
  disj a p q hp hq := by
    simp [lor_eq, (s.toGrammar.anyForm_iff p).mp hp, (s.toGrammar.anyForm_iff q).mp hq]
  univ a p hp := by simp [allQ_eq, (s.toGrammar.anyForm_iff p).mp hp]
  ex a p hp := by simp [exQ_eq, (s.toGrammar.anyForm_iff p).mp hp]
  terms := freeTermMap s
  forms := freeFormMap s

namespace Free

variable {s : ArithSyntax M}

/-- The occurrences of a free index are determined on all terms of the model. -/
theorem occursT_iff (u : Free s) (a : M) :
    ∀ t, s.toGrammar.anyTerm t → (u.occursT a t ↔ a ∈ termFreeVariables ℒₒᵣ t) := by
  let v := freeOf s
  have hd : ℒₒᵣ-predicate fun t => u.occursT a t ↔ v.occursT a t := by
    have : ℒₒᵣ-relation u.occursT := PA.definable_iff.mp u.occursT_def
    have : ℒₒᵣ-relation v.occursT := PA.definable_iff.mp v.occursT_def
    definability
  change ∀ t, s.toGrammar.anyTerm t → (u.occursT a t ↔ v.occursT a t)
  refine s.toGrammar.anyTerm_induction hd (fun i => iff_of_false (u.bound a i) (v.bound a i))
    (fun b => (u.param a b).trans (v.param a b).symm) (iff_of_false (u.zero a) (v.zero a))
    (iff_of_false (u.one a) (v.one a)) ?_
  intro r x y hr hx hy ihx ihy
  rw [u.app a r x y hr hx hy, v.app a r x y hr hx hy, ihx, ihy]

/-- The occurrence test agrees with membership in the coded set of free variables. -/
theorem occurs_iff (u : Free s) (a p : M) (hp : s.toGrammar.anyForm p) :
    u.occurs a p ↔ a ∈ freeVariables ℒₒᵣ p := by
  let v := freeOf s
  have hd : ℒₒᵣ-predicate fun q => u.occurs a q ↔ v.occurs a q := by
    have : ℒₒᵣ-relation u.occurs := PA.definable_iff.mp u.occurs_def
    have : ℒₒᵣ-relation v.occurs := PA.definable_iff.mp v.occurs_def
    definability
  have ht : ∀ t, s.toGrammar.anyTerm t → (u.occursT a t ↔ v.occursT a t) := u.occursT_iff a
  change u.occurs a p ↔ v.occurs a p
  refine s.toGrammar.anyForm_induction hd ?_ (iff_of_false (u.top a) (v.top a))
    (iff_of_false (u.bot a) (v.bot a)) ?_ ?_ ?_ ?_ p hp
  · intro b r x y hr hx hy
    rw [u.atom a b r x y hr hx hy, v.atom a b r x y hr hx hy, ht x hx, ht y hy]
  · intro q r hq hr ihq ihr
    rw [u.conj a q r hq hr, v.conj a q r hq hr, ihq, ihr]
  · intro q r hq hr ihq ihr
    rw [u.disj a q r hq hr, v.disj a q r hq hr, ihq, ihr]
  · intro q hq ih
    rw [u.univ a q hq, v.univ a q hq, ih]
  · intro q hq ih
    rw [u.ex a q hq, v.ex a q hq, ih]

/-- Substitution in terms agrees with the arithmetized operation for every list code. -/
theorem assignT_eq (u : Free s) (w : M) :
    ∀ t, s.toGrammar.anyTerm t → u.assignT w t = termFvSubst ℒₒᵣ w t := by
  let v := freeOf s
  apply (u.terms w).agree (v.terms w)
  · have : ℒₒᵣ-function₂ u.assignT := PA.definable_iff.mp u.assignT_def
    definability
  · have : ℒₒᵣ-function₂ v.assignT := PA.definable_iff.mp v.assignT_def
    definability

/-- The recursion for the substitution of free variables agrees with that of AlphaCentauri. -/
theorem assign_eq (u : Free s) (w p : M) (hp : s.toGrammar.anyForm p) :
    u.assign w p = fvSubst ℒₒᵣ w p := by
  let v := freeOf s
  have hd : ℒₒᵣ-predicate fun q => u.assign w q = v.assign w q := by
    have : ℒₒᵣ-function₂ u.assign := PA.definable_iff.mp u.assign_def
    have : ℒₒᵣ-function₂ v.assign := PA.definable_iff.mp v.assign_def
    definability
  have ht : ∀ t, s.toGrammar.anyTerm t → u.assignT w t = v.assignT w t := u.assignT_eq w
  have hu := u.forms w
  have hv := v.forms w
  change u.assign w p = v.assign w p
  refine s.toGrammar.anyForm_induction hd ?_ (hu.top.trans hv.top.symm)
    (hu.bot.trans hv.bot.symm) ?_ ?_ ?_ ?_ p hp
  · intro b r x y hr hx hy
    rw [hu.atom b r x y hr hx hy, hv.atom b r x y hr hx hy, ht x hx, ht y hy]
  · intro q r hq hr ihq ihr
    rw [hu.conj q r hq hr, hv.conj q r hq hr, ihq, ihr]
  · intro q r hq hr ihq ihr
    rw [hu.disj q r hq hr, hv.disj q r hq hr, ihq, ihr]
  · intro q hq ih
    rw [hu.univ q hq, hv.univ q hq, ih]
  · intro q hq ih
    rw [hu.ex q hq, hv.ex q hq, ih]

end Free
end P0026.Coded

end

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] (s : ArithSyntax M)

theorem diagram_of {C : Set M} {c : M → M} (h : P0026.IsDiagram C c) : Diagram s C c := by
  refine ⟨PA.definable₁_iff.mpr h.definable, ?_, ?_, ?_, by rw [botC_eq]; exact h.falsum_not_mem,
    ?_, ?_, ?_⟩
  · intro p hp
    rw [s.dual_eq p ⟨0,hp⟩]
    exact h.neg_iff ((s.toGrammar.form_iff _ _).mp hp)
  · intro p q hp hq
    rw [lor_eq]
    exact h.or_iff ((s.toGrammar.form_iff _ _).mp hp) ((s.toGrammar.form_iff _ _).mp hq)
  · intro p hp
    have hp := (s.toGrammar.form_iff _ _).mp hp
    rw [exQ_eq, h.exs_iff hp]
    apply exists_congr
    intro a
    rw [fv_eq, s.sub_eq (by simp) hp.isUFormula]
  · intro a b
    rw [lit_eq, fv_eq, fv_eq]
    exact h.eq_iff a b
  · intro a b d
    simp only [lit_eq, op_add, fv_eq]
    exact h.add_iff a b d
  · intro a b d
    simp only [lit_eq, op_mul, fv_eq]
    exact h.mul_iff a b d

variable {s} (u : Free s)

theorem Free.mem_generated (C : Set M) (c : M → M) (F : Set M) (p : M) :
    p ∈ u.generated C c F ↔ ∃ q ∈ F, IsFormula ℒₒᵣ q ∧ ∃ w v : M, len v = len w ∧
      (∀ i < len w, (ℒₒᵣ).IsClosedTerm w.[i]) ∧
      (∀ x, x ∈ freeVariables ℒₒᵣ q → x < len w ∧ v.[x] = ^&(c (termVal 0 w.[x]))) ∧
      p = fvSubst ℒₒᵣ w q ∧ fvSubst ℒₒᵣ v q ∈ C := by
  unfold Free.generated
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [s.toGrammar.form_iff]
  refine and_congr_right fun hq => ?_
  have hh := (s.toGrammar.anyForm_iff q).mpr hq.isUFormula
  refine exists_congr fun w => exists_congr fun v => ?_
  simp only [s.size_eq, s.entry_eq, s.closed_iff, u.assign_eq _ _ hh, u.occurs_iff _ _ hh, fv_eq]
  refine and_congr_right fun _ => and_congr_right fun hw =>
    and_congr_left fun _ => forall_congr' fun x => imp_congr_right fun _ =>
      and_congr_right fun hx => ?_
  rw [s.value (hw x hx)]

/-- The two constructions agree for every family of formulas. Invalid codes in the
input family are ignored in the definition of `generated`. -/
theorem Free.generated_eq (C : Completion 𝗣𝗔⁻ M) (f : M → C.Model) (F : Set M) :
    u.generated {x | x ∈ C} (fun a => (f a).val) F =
    P0026.enayatClass C f {q | q ∈ F ∧ IsFormula ℒₒᵣ q} := by
  ext p
  simp only [u.mem_generated, enayatClass, Set.mem_ofPred_eq, and_assoc]

theorem Free.contains_decisions {C F : Set M} {c : M → M} (hf : s.frugal ⊆ F) :
    s.frugal ∩ C ⊆ u.generated C c F := by
  rintro p ⟨hp,hc⟩
  have hs := isSentence_of_frugal ((s.frugal_iff p).mp hp)
  rw [u.mem_generated]
  refine ⟨p, hf hp, hs.isSemiformula, 0, 0, rfl, by simp, by simp [hs.freeVariables_eq],
    hs.fvSubst_eq_self.symm, ?_⟩
  rwa [hs.fvSubst_eq_self]

theorem no_extension_core (s : ArithSyntax M) {C S : Set M}
    (hC : (Set.univ : Set M).Definable₁ PA.lang C)
    (hn : ∀ p ∈ s.frugal, p ∈ C ∨ s.dual p ∈ C) (hs : s.frugal ∩ C ⊆ S) :
    ¬∃ T, Full s T ∧ S ⊆ T := by
  rintro ⟨T,hT,hsub⟩
  refine P0026.not_exists_extension_of_definable (S := s.frugal ∩ C) ?_ ?_
    ⟨T, (s.full_iff T).mp hT, hs.trans hsub⟩
  · rw [s.frugal_eq]
    have h₁ : 𝚫ᴬ₁-Predicate (Lf.IsSentence : M → Prop) := by definability
    exact ((definable_of_hierarchy h₁).and (PA.definable₁_iff.mp hC)).of_iff
      fun v ↦ and_self_left
  · intro p hp
    have hneg : Lf.IsSentence (neg ℒₒᵣ p) := by
      rw [neg_eq_of_frugal hp]
      exact Language.IsSemisentence.neg_iff.mpr hp
    have hh := hn p ((s.frugal_iff p).mpr hp)
    rw [s.dual_of_frugal hp] at hh
    exact hh.imp (⟨(s.frugal_iff p).mpr hp, ·⟩) (⟨(s.frugal_iff _).mpr hneg, ·⟩)

end P0026.Coded

end

/-! ## From one-sided correctness for left-associated disjunctions to induction

Use a left-associated chain of negations. Its first disjunct is falsehood. At step `i`
append the negation of the disjunction of the `i`th frugal sentence and the chain so far.
The next two lemmas use induction inside the model only for syntax, never for truth. -/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.Left

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {s : ArithSyntax M} {T : Set M} {a m : M}

noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y s. !qqFalsumDef y”
  succ := .mkSigma “y ih i s. ∃ a, !nthDef a s i ∧ ∃ b, !qqOrDef b a ih ∧
    ∃ c, !(negGraph ℒₒᵣ) c b ∧ !qqOrDef y ih c”

noncomputable def construction : PR.Construction M blueprint where
  zero := fun _ ↦ ^⊥
  succ := fun s i ih ↦ ih ^⋎ neg ℒₒᵣ ((s 0).[i] ^⋎ ih)
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

noncomputable def chain (a i : M) : M := construction.result ![a] i

noncomputable def stage (a i : M) : M := a.[i] ^⋎ chain a i

@[simp] lemma chain_zero (a : M) : chain a 0 = ^⊥ := by simp [chain, construction]

lemma chain_succ (a i : M) : chain a (i + 1) = chain a i ^⋎ neg ℒₒᵣ (stage a i) := by
  simp [chain, stage, construction]

instance chain_definable (a : M) : 𝚺ᴬ₁-Function₁ (chain a) := by
  simpa using! Bounding.HierarchySymbol.DefinableFunction.retractiont (n := 1)
    construction.result_definable ![#0, &a]

instance chain_definable' (a : M) : 𝚺ᴬ_[0 + 1]-Function₁ (chain a) := chain_definable a

instance stage_definable (a : M) : 𝚺ᴬ₁-Function₁ (stage a) := by
  unfold stage
  definability

lemma chain_frugal (ha : ∀ i ≤ m, Lf.IsSentence a.[i]) : ∀ i ≤ m, Lf.IsSentence (chain a i) := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ i ih =>
    intro hi
    have hi := (succ_le_iff_lt.mp hi).le
    have hh : Lf.IsSentence (stage a i) :=
      Language.IsSemisentence.or_iff.mpr ⟨ha i hi, ih hi⟩
    rw [chain_succ, neg_eq_of_frugal hh]
    exact Language.IsSemisentence.or_iff.mpr ⟨ih hi, Language.IsSemisentence.neg_iff.mpr hh⟩

lemma stage_frugal (ha : ∀ i ≤ m, Lf.IsSentence a.[i]) (i : M) (hi : i ≤ m) :
    Lf.IsSentence (stage a i) :=
  Language.IsSemisentence.or_iff.mpr ⟨ha i hi, chain_frugal ha i hi⟩

lemma stage_mem (hT : IsFullTruthClass T) (ha : ∀ i ≤ m, Lf.IsSentence a.[i])
    (h0 : a.[0] ∈ T) (h : ∀ i < m, a.[i] ∈ T → a.[i + 1] ∈ T) :
    ∀ i ≤ m, stage a i ∈ T := by
  have hor {i : M} (hi : i ≤ m) : stage a i ∈ T ↔ a.[i] ∈ T ∨ chain a i ∈ T :=
    hT.or_iff _ _ (isSentence_of_frugal (ha i hi)) (isSentence_of_frugal (chain_frugal ha i hi))
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · exact (hor hi).mpr (.inl h0)
  · have hj := succ_le_iff_lt.mp hi
    have hψ := isSentence_of_frugal (stage_frugal ha j hj.le)
    rw [hor hi, chain_succ, hT.or_iff _ _ (isSentence_of_frugal (chain_frugal ha j hj.le))
      (Language.IsSemisentence.neg_iff.mpr hψ), hT.neg_iff _ hψ, hor hj.le]
    have := h j hj
    tauto

lemma chain_notMem (hT : IsFullTruthClass T) (hD : leftOut s T)
    (ha : ∀ i ≤ m, Lf.IsSentence a.[i]) (h : ∀ i ≤ m, stage a i ∈ T) : chain a m ∉ T := by
  obtain ⟨u, hu, eu⟩ : ∃ u, len u = m ∧ ∀ i < m, u.[i] = neg ℒₒᵣ (stage a i) :=
    sigmaOne_skolem_vec (R := fun i p => p = neg ℒₒᵣ (stage a i)) (by definability) fun i _ ↦ ⟨_,rfl⟩
  obtain ⟨v, hv, ev⟩ : ∃ v, len v = m + 1 ∧ ∀ i < m + 1, v.[i] = chain a i :=
    sigmaOne_skolem_vec (R := fun i p => p = chain a i) (by definability) fun i _ ↦ ⟨_,rfl⟩
  simp only [lt_succ_iff_le] at ev
  simp only [leftOut, s.entry_eq, s.size_eq, s.frugal_iff, lor_eq] at hD
  intro hm
  have hf (i) (hi : i < m) : Lf.IsSentence u.[i] := by
    have hk := stage_frugal ha i hi.le
    rw [eu i hi, neg_eq_of_frugal hk]
    exact Language.IsSemisentence.neg_iff.mpr hk
  have he (i) (hi : i < m) : v.[i + 1] = v.[i] ^⋎ u.[i] := by
    rw [ev _ (succ_le_iff_lt.mpr hi), ev i hi.le, eu i hi, chain_succ]
  rcases hD m u v hu hv (by rw [ev 0 (by simp)]; simp) hf he (by rwa [ev m le_rfl]) with
    h₀ | ⟨i, hi, hh⟩
  · rw [ev 0 (by simp), chain_zero] at h₀
    exact hT.falsum_notMem h₀
  · rw [eu i hi, hT.neg_iff _ (isSentence_of_frugal (stage_frugal ha i hi.le))] at hh
    exact hh (h i hi.le)

theorem seq_induction (hT : IsFullTruthClass T) (hD : leftOut s T) {φ : M → M}
    (hφ : 𝚺ᴬ₁-Function₁ φ) (hs : ∀ i, (ℒₒᵣ).IsSentence (φ i)) (h0 : φ 0 ∈ T)
    (h : ∀ i, φ i ∈ T → φ (i + 1) ∈ T) : ∀ i, φ i ∈ T := by
  intro m
  obtain ⟨a, -, hc⟩ : ∃ a, len a = m + 1 ∧ ∀ i < m + 1, Sharp (φ i) a.[i] :=
    sigmaOne_skolem_vec (by definability) fun i _ ↦ exists_sharp (hs i)
  simp only [lt_succ_iff_le] at hc
  have ha (i) (hi : i ≤ m) : Lf.IsSentence a.[i] := (hc i hi).isSentence
  have key : ∀ i ≤ m, stage a i ∈ T := by
    refine stage_mem hT ha ?_ fun i hi ↦ ?_
    · exact ((hc 0 (by simp)).mem_iff hT).mpr h0
    · rw [(hc i hi.le).mem_iff hT, (hc (i + 1) (succ_le_iff_lt.mpr hi)).mem_iff hT]
      exact h i
  have hm := (hT.or_iff _ _ (isSentence_of_frugal (ha m le_rfl))
    (isSentence_of_frugal (chain_frugal ha m le_rfl))).mp (key m le_rfl)
  exact ((hc m le_rfl).mem_iff hT).mp (hm.resolve_right (chain_notMem hT hD ha key))

end P0026.Coded.Left

end

/-! ## Consistency from left-associated disjunctions

The next two arguments adapt the corresponding proofs of `Formalized.P0026.Evaluate` and
`Formalized.P0026.Levels` to the preceding sequential induction principle. -/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic (numeral substNumerals)
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded.Left

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {s : ArithSyntax M} {T : Set M}

theorem evaluated (hT : IsFullTruthClass T) (hD : leftOut s T) :
    IsInductiveFamily (Evaluated T) where
  of_definable := by
    intro P hP
    obtain ⟨ψ, hψ, h⟩ := hT.exists_code hP
    exact ⟨ψ, by simpa using hψ, fun a ↦ by simpa [substNumerals_one] using h ![a]⟩
  not := by
    rintro P ⟨ψ, hψ, h⟩
    exact ⟨neg ℒₒᵣ ψ, Language.IsSemisentence.neg_iff.mpr hψ,
      fun a ↦ by rw [hT.substs1_neg_iff hψ, h]⟩
  and := by
    rintro P Q ⟨ψ, hψ, h⟩ ⟨χ, hχ, h'⟩
    exact ⟨ψ ^⋏ χ, Language.IsSemisentence.and_iff.mpr ⟨hψ, hχ⟩,
      fun a ↦ by rw [hT.substs1_and_iff hψ hχ, h, h']⟩
  exs := by
    rintro P A hA ⟨ψ, hψ, h⟩
    obtain ⟨α, hα, h'⟩ := hT.exists_code (k := 2) (R := fun v ↦ A (v 1) (v 0))
      (hA.retraction ![1, 0])
    have hα : (ℒₒᵣ).IsSemisentence 2 α := by simpa using hα
    refine ⟨^∃ (α ^⋏ ψ), by simp [hα, isSemisentence_two_of_one hψ, one_add_one_eq_two],
      fun a ↦ ?_⟩
    rw [hT.exs_and_mem_iff hα hψ]
    refine exists_congr fun b ↦ and_congr ?_ (h b)
    simpa [substNumerals_two] using h' ![b, a]
  induction := by
    rintro P ⟨ψ, hψ, h⟩ h0 hs x
    exact (h x).mp <| seq_induction hT hD (φ := fun i ↦ substs1 ℒₒᵣ (numeral i) ψ)
      (by definability) hψ.substs1_numeral ((h 0).mpr h0)
      (fun i hi ↦ (h (i + 1)).mpr (hs i ((h i).mp hi))) x

theorem hierarchy (hT : IsFullTruthClass T) (hD : leftOut s T) :
    ∃ X : M → M → Prop, IsTruthHierarchy T X := by
  obtain ⟨A₀, hA₀, eA₀⟩ := hT.exists_code (k := 1) (R := fun v ↦ BoundedSatisfied 0 (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  obtain ⟨A, hA, eA⟩ := hT.exists_code (k := 3) (R := fun v ↦ IsMove (v 2) (v 1) (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  obtain ⟨B, hB, eB⟩ := hT.exists_code (k := 2) (R := fun v ↦ IsPart (v 1) (v 0))
    (definable_of_hierarchy (ℌ := 𝚺ᴬ₁) (by definability))
  replace hA₀ : (ℒₒᵣ).IsSemisentence 1 A₀ := by simpa using hA₀
  replace hA : (ℒₒᵣ).IsSemisentence 3 A := by simpa using hA
  replace hB : (ℒₒᵣ).IsSemisentence 2 B := by simpa using hB
  let X (n x : M) : Prop := substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B n) ∈ T
  have hsucc (n x : M) : X (n + 1) x ↔ ∃ y, IsMove n x y ∧ ∀ z, IsPart y z → X n z := by
    refine (levelCode_succ_mem_iff hA₀ hA hB hT n x).trans
      (exists_congr fun y ↦ and_congr ?_ (forall_congr' fun z ↦ imp_congr ?_ Iff.rfl))
    · simpa [substNumerals_three] using eA ![y, x, n]
    · simpa [substNumerals_two] using eB ![z, y]
  have hsent (n x : M) : (ℒₒᵣ).IsSentence (substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B n)) :=
    (isSemisentence_levelCode hA₀ hA hB n).substs1_numeral x
  refine ⟨X, fun n ↦ ⟨_, isSemisentence_levelCode hA₀ hA hB n, fun _ ↦ Iff.rfl⟩,
    fun x ↦ by simpa [X, substNumerals_one] using eA₀ ![x], hsucc, fun {n x} h ↦ ?_⟩
  have hstep (i : M) : X (n + (i + 1)) x ↔ X (n + i) x := by
    have hi : formulaComplexity ℒₒᵣ x ≤ n + i := h.trans le_self_add
    rw [← add_assoc, hsucc]
    simp [IsMove, hi, not_lt.mpr hi]
  by_cases h0 : X n x
  · have := seq_induction hT hD
      (φ := fun i ↦ substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B (n + i)))
      (by definability) (fun i ↦ hsent _ x) (by simpa using h0) fun i hi ↦ (hstep i).mpr hi
    exact fun i ↦ iff_of_true (this i) h0
  · have := seq_induction hT hD
      (φ := fun i ↦ neg ℒₒᵣ (substs1 ℒₒᵣ (numeral x) (levelCode A₀ A B (n + i))))
      (by definability) (fun i ↦ Language.IsSemisentence.neg_iff.mpr (hsent _ x))
      ((hT.neg_iff _ (hsent _ x)).mpr (by simpa using h0))
      fun i hi ↦ (hT.neg_iff _ (hsent _ x)).mpr fun hi' ↦
        (hT.neg_iff _ (hsent _ x)).mp hi ((hstep i).mp hi')
    exact fun i ↦ iff_of_false ((hT.neg_iff _ (hsent _ x)).mp (this i)) h0

theorem consistent (hT : IsFullTruthClass T) (hD : leftOut s T) :
    (𝗣𝗔 : ArithmeticTheory).Consistent M := by
  obtain ⟨X, hX⟩ := hierarchy hT hD
  have h𝓔 := evaluated hT hD
  apply consistent_of_isTruthUpTo h𝓔
  intro c
  have hn : 𝚺ᴬ₁-Function₁ (nf : M → M) := by definability
  exact ⟨_, h𝓔.comp (definable_of_hierarchy hn) (hX.evaluated c), hX.isTruthUpTo h𝓔 c⟩

end P0026.Coded.Left

end

/-!
# The left-associated disjunction as a coded tree

The record consists of two sets of pairs. One gives each initial segment and the formula
obtained by joining its entries to the initial disjunct. The other records single leaves.
All the sets and lists in this construction are coded inside the model.
-/

section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0026.Coded

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {s : ArithSyntax M} {T Δ : Set M}

/-- A single list records the set of entries in each initial segment of the given list. -/
private lemma prefix_sets (m u : M) :
    ∃ w : M, ∀ k ≤ m, ∀ x, x ∈ w.[k] ↔ ∃ i < k, x = u.[i] := by
  have h : ∀ k < m + 1, ∃ t : M, (∀ x ∈ t, ∃ i < k, x = u.[i]) ∧
      ∀ i < k, u.[i] ∈ t := by
    intro k _
    obtain ⟨t, ht, -⟩ := sigma₁_replacement (f := fun i : M ↦ u.[i]) (by definability) (under k)
    simp only [mem_under_iff] at ht
    exact ⟨t, fun x ↦ (ht x).mp, fun i hi ↦ (ht _).mpr ⟨i, hi, rfl⟩⟩
  obtain ⟨w, -, hw⟩ := sigmaOne_skolem_vec (by definability) h
  refine ⟨w, fun k hk x ↦ ?_⟩
  obtain ⟨ha, hb⟩ := hw k (le_iff_lt_succ.mp hk)
  exact ⟨ha x, by rintro ⟨i, hi, rfl⟩; exact hb i hi⟩

/-- The record of a left-associated disjunction is a witness to `IsDisjunctionOf`. -/
private lemma left_disjunction {m u v : M} (h : ∀ i < m, v.[i + 1] = v.[i] ^⋎ u.[i]) :
    ∃ S : M, IsDisjunctionOf S v.[m] ∧ ∀ x, x ∈ S ↔ x = v.[0] ∨ ∃ i < m, x = u.[i] := by
  obtain ⟨w, hw⟩ := prefix_sets m u
  refine ⟨insert v.[0] w.[m], ?_, fun x ↦ by rw [mem_bitInsert_iff, hw m le_rfl]⟩
  obtain ⟨d₁, hd₁, -⟩ := sigma₁_replacement
    (f := fun k : M ↦ ⟪insert v.[0] w.[k], v.[k]⟫) (by definability) (under (m + 1))
  obtain ⟨d₂, hd₂, -⟩ := sigma₁_replacement
    (f := fun i : M ↦ ⟪{u.[i]}, u.[i]⟫) (by definability) (under m)
  simp only [mem_under_iff, lt_succ_iff_le] at hd₁ hd₂
  have h₁ {k} (hk : k ≤ m) : ⟪insert v.[0] w.[k], v.[k]⟫ ∈ d₁ ∪ d₂ :=
    mem_cup_iff.mpr (.inl ((hd₁ _).mpr ⟨k, hk, rfl⟩))
  have h₂ {i} (hi : i < m) : ⟪{u.[i]}, u.[i]⟫ ∈ d₁ ∪ d₂ :=
    mem_cup_iff.mpr (.inr ((hd₂ _).mpr ⟨i, hi, rfl⟩))
  refine ⟨d₁ ∪ d₂, h₁ le_rfl, fun S δ hd ↦ ?_⟩
  rcases mem_cup_iff.mp hd with hd | hd
  · obtain ⟨k, hk, e⟩ := (hd₁ _).mp hd
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp e
    rcases zero_or_succ k with rfl | ⟨i, rfl⟩
    · left
      exact mem_ext fun x ↦ by simp [hw 0 hk]
    · have hi : i < m := succ_le_iff_lt.mp hk
      refine .inr ⟨_, _, _, _, h₁ hi.le, h₂ hi, mem_ext fun x ↦ ?_, h i hi⟩
      simp only [mem_bitInsert_iff, mem_cup_iff, mem_singleton_iff, hw _ hk, hw _ hi.le,
        lt_succ_iff_le]
      constructor
      · rintro (h₀ | ⟨j, hj, rfl⟩)
        · exact .inl (.inl h₀)
        · rcases hj.eq_or_lt with rfl | hlt
          · exact .inr rfl
          · exact .inl (.inr ⟨j, hlt, rfl⟩)
      · rintro ((h₀ | ⟨j, hj, rfl⟩) | rfl)
        · exact .inl h₀
        · exact .inr ⟨j, hj.le, rfl⟩
        · exact .inr ⟨i, le_rfl, rfl⟩
  · obtain ⟨i, -, e⟩ := (hd₂ _).mp hd
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp e
    exact .inl rfl

lemma left_frugal {m u v : M} (h₀ : Lf.IsSentence v.[0])
    (hu : ∀ i < m, Lf.IsSentence u.[i]) (hv : ∀ i < m, v.[i + 1] = v.[i] ^⋎ u.[i]) :
    Lf.IsSentence v.[m] := by
  have hs : ∀ i ≤ m, Lf.IsSentence v.[i] := by
    intro i
    induction i using ISigma1.sigma1_succ_induction with
    | hP => definability
    | zero => exact fun _ ↦ h₀
    | succ i ih =>
      intro hi
      have hi : i < m := succ_le_iff_lt.mp hi
      rw [hv i hi]
      exact Language.IsSemisentence.or_iff.mpr ⟨ih hi.le, hu i hi⟩
  exact hs m le_rfl

/-- Disjunctive correctness on a set containing the frugal sentences implies its outward
direction for left-associated disjunctions of frugal sentences. -/
theorem leftOut_of_dc (hD : dc T Δ) (hΔ : s.frugal ⊆ Δ) : leftOut s T := by
  intro m u v _ _ h₀ hu hv ht
  simp only [s.entry_eq, s.frugal_iff, lor_eq] at h₀ hu hv ht ⊢
  obtain ⟨S, hS, he⟩ := left_disjunction hv
  have hδ := hΔ ((s.frugal_iff _).mpr (left_frugal h₀ hu hv))
  obtain ⟨x, hx, hxT⟩ := ((dc_iff _ _).mp hD _ hδ S hS).mp ht
  rcases (he x).mp hx with rfl | ⟨i, hi, rfl⟩
  · exact .inl hxT
  · exact .inr ⟨i, hi, hxT⟩

/-- Transfer the outward direction from a set deciding all frugal sentences to a full
truth class containing it. -/
theorem leftOut_of_extension {S : Set M} (hT : Full s T) (hsub : S ⊆ T)
    (hD : leftOut s S) (hn : ∀ p ∈ s.frugal, s.dual p ∈ S ↔ p ∉ S) : leftOut s T := by
  intro m u v hx hy h₀ hu hv ht
  have hh : s.entry v m ∈ s.frugal := by
    simp only [s.entry_eq, s.frugal_iff, lor_eq] at h₀ hu hv ⊢
    exact left_frugal h₀ hu hv
  have hm : s.entry v m ∈ S := by
    have hs := (s.sent_iff _).mpr (isSentence_of_frugal ((s.frugal_iff _).mp hh))
    exact by_contra fun h => (hT.neg_iff _ hs).mp (hsub ((hn _ hh).mpr h)) ht
  rcases hD m u v hx hy h₀ hu hv hm with h | ⟨i,hi,h⟩
  · exact .inl (hsub h)
  · exact .inr ⟨i,hi,hsub h⟩

end P0026.Coded

end

namespace P0026

open Coded

/-! ## Results -/

/-- Each kind of syntax exists in every model, even when the model is nonstandard. -/
theorem syntax_exists (M : Type) [PA.Model M] :
    Nonempty (ArithSyntax M) ∧ Nonempty (RelSyntax M) ∧
      ∀ s : ArithSyntax M, Nonempty (Free s) := by
  have := PA.models_peano M
  exact ⟨⟨syntaxOf (grammar M)⟩, ⟨relSyntax M⟩, fun s => ⟨freeOf s⟩⟩

/-- The conclusions are independent of the choices of the definable operations. -/
theorem syntax_invariant {M : Type} [PA.Model M] (s s' : ArithSyntax M)
    (u : Free s) (u' : Free s') (r r' : RelSyntax M) (T : Set M) :
    (Full s T ↔ Full s' T) ∧ (leftOut s T ↔ leftOut s' T) ∧ s.frugal = s'.frugal ∧
    s.few = s'.few ∧ (consistent s.pa ↔ consistent s'.pa) ∧
    (∀ C c F, u.generated C c F = u'.generated C c F) ∧
    (RelFull r T ↔ RelFull r' T) ∧ RelFew r = RelFew r' := by
  have := PA.models_peano M
  refine ⟨by rw [s.full_iff, s'.full_iff], ?_, by rw [s.frugal_eq, s'.frugal_eq],
    ?_, by rw [s.consistent_pa_iff, s'.consistent_pa_iff], ?_, ?_, ?_⟩
  · simp only [leftOut, s.entry_eq, s'.entry_eq, s.size_eq, s'.size_eq,
      s.frugal_iff, s'.frugal_iff]
  · simp only [ArithSyntax.few, ArithSyntax.hasClosedTerm, s.sent_iff, s'.sent_iff,
      s.closed_iff, s'.closed_iff]
  · intro C c F
    ext p
    rw [u.mem_generated, u'.mem_generated]
  · rw [relFull_iff_of_syntax, relFull_iff_of_syntax]
  · rw [relFew_eq_of_syntax, relFew_eq_of_syntax]

/-- **The first three readings.** Both kinds of instance give every sentence. In fact the
two constants suffice as terms for substitution in frugal templates. All three sets include
the frugal sentences, even the set defined by counting distinct closed terms. -/
theorem readings {M : Type} [PA.Model M] (s : ArithSyntax M) :
    (∀ f, s.instances f = {p | s.sent p}) ∧
    (∀ p, s.sent p ↔ ∃ q, s.form true (tag 2) q ∧ p = s.replace (vec2 zeroC oneC) q) ∧
    (∀ f, s.frugal ⊆ s.instances f) ∧ s.frugal ⊆ s.few := by
  have := PA.models_peano M
  refine ⟨s.instances_eq, s.two_iff, ?_, s.frugal_subset_few⟩
  intro f
  rw [s.instances_eq]
  exact fun _ hp => (s.frugal_subset_few hp).1

/-- **Consistency.** The outward direction just for left-associated disjunctions of frugal
sentences suffices to force the model to satisfy the consistency sentence for PA. -/
theorem consistency {M : Type} [PA.Model M] (s : ArithSyntax M) (T : Set M)
    (hT : Full s T) (hD : leftOut s T) : consistent s.pa := by
  have := PA.models_peano M
  exact s.consistent_pa_iff.mpr (Left.consistent ((s.full_iff T).mp hT) hD)

/-- **Disjunctive correctness.** The same conclusion holds for every set of sentences
that includes all frugal sentences. -/
theorem consistency_of_dc {M : Type} [PA.Model M] (s : ArithSyntax M) (T Δ : Set M)
    (hT : Full s T) (hD : dc T Δ) (hΔ : s.frugal ⊆ Δ) : consistent s.pa := by
  have := PA.models_peano M
  exact consistency s T hT (leftOut_of_dc hD hΔ)

/-- **Negative answer in the language with functions.** There is a countable recursively
saturated model of PA in which consistency fails. No full truth class on it can satisfy
even the outward direction, hence none works for any of the first three readings. -/
theorem counterexample :
    ∃ (M : Type) (_ : PA.Model M), Countable M ∧ PA.IsRecursivelySaturated M ∧
      ∀ s : ArithSyntax M, ¬consistent s.pa ∧
        (¬∃ T : Set M, Full s T ∧ leftOut s T) ∧
        ∀ Δ : Set M, s.frugal ⊆ Δ → ¬∃ T : Set M, Full s T ∧ dc T Δ := by
  obtain ⟨M, _, _, hc, hs, hn⟩ := exists_saturated_model_not_consistent
  let := PA.modelOfPeano M
  refine ⟨M, inferInstance, hc, (PA.isRecursivelySaturated_iff M).mpr hs, fun s => ?_⟩
  have h := mt s.consistent_pa_iff.mp hn
  exact ⟨h, fun ⟨T,hT,hD⟩ => h (consistency s T hT hD),
    fun Δ hΔ ⟨T,hT,hD⟩ => h (consistency_of_dc s T Δ hT hD hΔ)⟩

/-- **Undefinability.** In every full truth class the set of its frugal sentences is
undefinable, even with parameters from the model. -/
theorem undefinability {M : Type} [PA.Model M] (s : ArithSyntax M) (T : Set M)
    (hT : Full s T) : ¬(Set.univ : Set M).Definable₁ PA.lang (s.frugal ∩ T) := by
  have := PA.models_peano M
  rw [s.frugal_eq, PA.definable₁_iff]
  exact not_definable_frugal ((s.full_iff T).mp hT)

/-- A definable set `C` contains a decision for every frugal sentence. If `S` contains all
frugal sentences in `C`, then no full truth class can extend `S`. -/
theorem no_extension_definable {M : Type} [PA.Model M] (s : ArithSyntax M) (C S : Set M)
    (hC : (Set.univ : Set M).Definable₁ PA.lang C)
    (hn : ∀ p ∈ s.frugal, p ∈ C ∨ s.dual p ∈ C) (hs : s.frugal ∩ C ⊆ S) :
    ¬∃ T, Full s T ∧ S ⊆ T := by
  have := PA.models_peano M
  exact no_extension_core s hC hn hs

/-- The data for Enayat's construction are available on every countable recursively
saturated model of PA. -/
theorem diagram_exists {M : Type} [PA.Model M] [Countable M] (h : PA.IsRecursivelySaturated M)
    (s : ArithSyntax M) : ∃ (C : Set M) (c : M → M), Diagram s C c := by
  have := PA.models_peano M
  obtain ⟨C, ⟨f⟩⟩ := exists_completion_equiv ((PA.isRecursivelySaturated_iff M).mp h)
  exact ⟨_, _, diagram_of s (isDiagram_completion f)⟩

/-- **Negative answer for Enayat's construction.** No choice of the data yields a partial
class contained in a full truth class, for any family of formulas that includes all frugal
sentences. In particular this applies with either of the cuts of Theorems 3.3 and 3.4. -/
theorem no_extension_generated {M : Type} [PA.Model M] (s : ArithSyntax M) (u : Free s)
    (C : Set M) (c : M → M) (F : Set M) (hC : Diagram s C c) (hf : s.frugal ⊆ F) :
    ¬∃ T, Full s T ∧ u.generated C c F ⊆ T := by
  have := PA.models_peano M
  refine no_extension_definable s C _ hC.definable ?_ (u.contains_decisions hf)
  intro p hp
  exact or_iff_not_imp_left.mpr (hC.neg_iff p (s.frugal_subset_few hp).1.1).mpr

/-- **Other constructions.** In a model in which consistency fails, a set which decides
each frugal sentence exactly once and satisfies the outward direction on frugal sentences
has no extension to a full truth class. -/
theorem no_extension_inconsistent {M : Type} [PA.Model M] (s : ArithSyntax M)
    (h : ¬consistent s.pa) (S : Set M) (hD : leftOut s S)
    (hn : ∀ p ∈ s.frugal, s.dual p ∈ S ↔ p ∉ S) :
    ¬∃ T, Full s T ∧ S ⊆ T := by
  have := PA.models_peano M
  rintro ⟨T,hT,hs⟩
  exact h (consistency s T hT (leftOut_of_extension hT hs hD hn))

/-- **Positive answer in the relational language.** Every countable recursively saturated
model has a full truth class with constants, disjunctively correct on all sentences in which
only finitely many different constants occur. -/
theorem relational {M : Type} [PA.Model M] [Countable M] (h : PA.IsRecursivelySaturated M)
    (r : RelSyntax M) : ∃ T : Set M, RelFull r T ∧ dc T (RelFew r) := by
  have := PA.models_peano M
  obtain ⟨T,hf,hd⟩ := exists_truthClass_relational ((PA.isRecursivelySaturated_iff M).mp h)
  exact ⟨T, (relFull_iff_of_syntax r T).mpr hf, (dc_iff T _).mpr (by
    rw [relFew_eq_of_syntax]; exact hd)⟩

/-- On the standard natural numbers there is exactly one full truth class in the language
with functions. -/
theorem standard_truth (s : ArithSyntax ℕ) : ∃! T : Set ℕ, Full s T := by
  simp only [s.full_iff, isFullTruthClass_nat_iff]
  exact existsUnique_eq

end P0026
