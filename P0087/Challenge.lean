module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.RingTheory.HahnSeries.Summable
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Elimination down to additive formulas in Hahn fields over finite fields

Let `q` be a power of a prime number `p`. The *Hahn field* `K = 𝔽_q((t^ℚ))` consists of the formal
sums `∑ c_γ t^γ` with exponents `γ` in `ℚ` and coefficients `c_γ` in `𝔽_q` whose support
`{γ | c_γ ≠ 0}` is well-ordered. Its natural valuation `v` maps a series `s ≠ 0` to the least
element of its support. By a theorem of S. Anscombe and B. Boissonneau, *Elimination results for
tame fields with finite residue fields*, arXiv:2604.26129v1, Theorem 4.8, every formula of the
language of valued fields whose free variables stand for elements of the field is equivalent in `K`
to a formula `∃ w, f(x, w) = 0`, where `f` is a polynomial with integer coefficients. Here `x` is a
tuple of variables, and `w` is a single variable. Can one go further and use only polynomials that
are *additive* in `w`, such as `w ^ p - w`? A polynomial `P(x, w)` is additive in `w` if
`P(x, w + w') = P(x, w) + P(x, w')`.

The *additive fragment* `F₊` (Definition 5.5 there) consists of all formulas of the language of
rings that one obtains from the formulas

`∃ w, P(x, w) = y`, where `P` is a polynomial over `𝔽_p` that is additive in `w`,

by finite conjunctions and disjunctions and by substitution of variables for variables, together
with a true and a false formula. The question of Anscombe and Boissonneau (Question 5.8) is:

*Does `𝔽_q((t^ℚ))` admit elimination down to the additive `L_ring`-fragment?*

That is, is every formula of the language of valued fields as above equivalent in `K` to a formula
in `F₊`?

**Substitution of variables.** The answer is no, for every `q`.

* `P0087.not_admitsElimination_additiveFragment` is this answer.
* `P0087.zero_mem_definedSet` is the reason. In every field of characteristic `p`, a formula in `F₊`
  that has a solution is also true for the tuple `(0, …, 0)`. So `x ≠ 0` is not equivalent to a
  formula in `F₊`.

**Substitution of terms.** If one may also substitute the constant `1` for `y`, then `x ≠ 0` is
expressed by `∃ w, x * w = 1`. So we ask the question again for the larger set of formulas that is
closed under substitution of arbitrary terms. Then the answer is yes for `q = 2` and no for `q > 2`.
An *additive condition* over `𝔽_q` is a formula `∃ w, P(x, w) = g(x)`, where `P` and `g` are
polynomials over `𝔽_q`, and `P` is additive in `w`.

* `P0087.admitsElimination_terms_iff` is this answer.
* `P0087.holds_single_iff` is the reason for `q > 2`. If `a ≠ 0` is an element of `𝔽_q`, then `t`
  and `a t` satisfy the same additive conditions over `𝔽_q`.
* `P0087.powers_not_booleanCombination`: if `ℓ` is a prime divisor of `q - 1`, then `t` is an
  `ℓ`-th power in `K`, but `a t` is not for some `a ≠ 0` in `𝔽_q`. So the formula `∃ w, w ^ ℓ = x`
  is not equivalent in `K` to a Boolean combination of additive conditions over `𝔽_q`. Hence for
  `q > 2` the answer remains no if negations are allowed as well.
* `P0087.definedSet_eq_additiveConditions`: for `q = 2`, every formula of the language of valued
  fields is equivalent in `K` to a finite disjunction of finite conjunctions of additive conditions
  over `𝔽_2`.

**Negations.** Every formula of the language of valued fields is equivalent in `K` to a Boolean
combination of formulas in `F₊` if and only if `q = 2`.

* `P0087.admitsElimination_additiveFragmentBool_iff` is this statement.

**Roots.** For every `q`, such an elimination is possible if one may also substitute certain
`(q - 1)`-th roots. Let `r` be the function on `K` with `r(0) = 0` such that for every `a ≠ 0` the
element `r(a)` has the leading coefficient `1` and satisfies `a = c r(a) ^ (q - 1)`, where `c` is
the leading coefficient of `a`. For `q = 2` this is the identity. The *`r`-terms* are built from
variables and constants for the elements of `𝔽_q` by addition, multiplication and the function `r`.
An *additive `r`-condition* is a formula

`∃ w, c₀(x) w + c₁(x) w ^ p + … + c_m(x) w ^ (p ^ m) = g(x)` with `r`-terms `c_i` and `g`.

* `P0087.eq_root_iff`: the function `r` is well-defined.
* `P0087.definedSet_eq_rConditions`: every formula of the language of valued fields is equivalent in
  `K` to a finite disjunction of finite conjunctions of additive `r`-conditions.
* `P0087.hasQuantifierElimination_root`: the field `K` has quantifier elimination in the language of
  rings with constants for the elements of `𝔽_q`, a symbol for the function `r` and, for every
  `n ≥ 1`, a symbol `S_n` for the relation
  `∃ w, w ^ (p ^ n) + x_{n-1} w ^ (p ^ (n - 1)) + … + x₀ w = y`. These relations are from
  Boissonneau's thesis (Münster 2022, Section 2.5.8).
* `P0087.hasQuantifierElimination_two`: for `q = 2`, the language of rings with the symbols `S_n` is
  enough.

## Conventions

* `F` is a finite field, `Nat.card F` is the number `q` of its elements, and `CharP F p` says that
  `p` is its characteristic. `F⟦ℚ⟧` is the field `F((t^ℚ))` of Hahn series, `HahnSeries.single γ c`
  is the series `c t^γ`, and `HahnSeries.C c` is the constant series `c`. So `HahnSeries.single 1 1`
  is `t`, and `HahnSeries.single 1 a` is `a t`.
* The leading coefficient `s.leadingCoeff` of a series `s ≠ 0` is the coefficient of its term with
  the least exponent, and `HahnSeries.addVal ℚ F s` is this exponent, that is, the value `v(s)`.
  For `s = 0` the leading coefficient is `0`, and the value is `∞`.
* `R[X]` is the ring of polynomials in one variable over `R`, `ZMod p` is the field `𝔽_p`, and
  `MvPolynomial α R` is the ring of polynomials over `R` in variables `x_i`, where `i` runs through
  the set `α`. So `(MvPolynomial α R)[X]` contains the polynomials `P(x, w)` over `R`, where `x` is
  a tuple of variables.
* `Fin n` is the set `{0, …, n - 1}`. So a function on `Fin n` is a tuple of length `n`.
* `L.Formula α` is the set of formulas of the language `L` whose free variables are indexed by `α`,
  and `L.Term α` is the set of terms in such variables. So `L.Formula (Fin n)` is the set of the
  formulas `φ(x₁, …, xₙ)`. The variables of a term `t(x, w)` are indexed by `α ⊕ Fin 1`, the set `α`
  with one more element.
* `φ ⊓ ψ`, `φ ⊔ ψ`, `φ.not`, `⊤` and `⊥` are the conjunction, the disjunction, the negation, a true
  and a false formula. `Formula.relabel f φ` is `φ` with the variable `f i` in the place of the free
  variable `i`, and `BoundedFormula.subst φ s` is `φ` with the term `s i` in the place of the free
  variable `i`, for all `i`. `φ.IsQF` says that `φ` has no quantifiers.
* `L.Structure M` is the set of the structures on `M` for the language `L`. A structure is given by
  a function `M^k → M` for every function symbol and a relation on `M^k` for every relation symbol
  with `k` places. `φ.Realize x` says that the formula `φ` is true for the tuple `x`.
* `Language.ring` is the language of rings, with symbols for `+`, `*`, `-`, `0` and `1`, and
  `compatibleRingOfRing K` interprets them in the usual way. `L.sum L'` is the union of two
  languages, and `Language.sumStructure` puts a structure for `L` and one for `L'` together.
* `Finset A` is the set of the finite subsets of `A`. The set of all tuples that satisfy a finite
  disjunction of finite conjunctions of conditions has the form `{x | ∃ T ∈ S, ∀ c ∈ T, c.Holds x}`,
  where `S` is a finite set of finite sets `T` of conditions.
* `BooleanSubalgebra.closure 𝒮` is the set of all Boolean combinations of members of `𝒮`: the
  smallest set that contains `𝒮` and is closed under finite unions and intersections and under
  complements. `Set.range f` is the set of the values of `f`.
* `letI := S` says that the structure `S` is used in the next lines. `@[instance_reducible]` is a
  technical remark for Lean and does not change the meaning of the definition below it. The letter
  `u` in `Type u` is a parameter of Lean for the size of the fields. It is arbitrary.
-/

@[expose] public section

open Polynomial FirstOrder FirstOrder.Language FirstOrder.Ring
open scoped HahnSeries

universe u

namespace P0087

/-! ### The additive fragment -/

/-- The polynomial `P(w)` over the commutative ring `R` is **additive**:
`P(w + w') = P(w) + P(w')`, where `w'` is a new variable. This is an identity in the polynomial ring
`R[w'][w]`; in the line below, `X` is the variable `w`, `C X` is the variable `w'`, and `aeval Q P`
is `P(Q)`. For `R = 𝔽_p[x]` it says that the polynomial `P(x, w)` over `𝔽_p` is additive in `w`.
(Anscombe and Boissonneau, Definition 5.5.) -/
def IsAdditive {R : Type*} [CommRing R] (P : R[X]) : Prop :=
  aeval (X + C X : R[X][X]) P = aeval (X : R[X][X]) P + aeval (C X : R[X][X]) P

/-- The polynomial over `𝔽_p` that is given by a term `t(x, w)` of the language of rings. A term is
a polynomial with integer coefficients, and here the coefficients are reduced modulo `p`. In Lean
this is the value of the term in the ring `𝔽_p[x][w]`, where the variables of the term are replaced
by the variables of this ring. Every polynomial over `𝔽_p` is given by a term. -/
noncomputable def toPoly (p : ℕ) {α : Type*} (t : Language.ring.Term (α ⊕ Fin 1)) :
    (MvPolynomial α (ZMod p))[X] :=
  letI := compatibleRingOfRing (MvPolynomial α (ZMod p))[X]
  t.realize (Sum.elim (fun i => C (MvPolynomial.X i)) fun _ => X)

/-- The formula `∃ w, t(x, w) = y`, where `t` is a term, `x` is the tuple of all variables with an
index in `α`, and `y` is one of them. -/
def genFormula {α : Type*} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) :
    Language.ring.Formula α :=
  BoundedFormula.ex (Term.bdEqual t (Term.var (Sum.inl y)))

/-- The **additive fragment** `F₊`, as a property of formulas. It is the smallest set of formulas of
the language of rings that contains the formulas `∃ w, P(x, w) = y` in which the polynomial `P` over
`𝔽_p` is additive in `w`, contains `⊤` and `⊥`, and is closed under finite conjunctions, finite
disjunctions and substitution of variables for variables. Different variables may be replaced by the
same variable. (Anscombe and Boissonneau, Definition 5.5. A *fragment* is defined in Section 2
there, and with more explanation in S. Anscombe and A. Fehm, *Universal-existential theories of
fields*, arXiv:2405.12771v4, Section 2.) -/
inductive AdditiveFragment (p : ℕ) : {α : Type} → Language.ring.Formula α → Prop
  | gen {α : Type} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) (ht : IsAdditive (toPoly p t)) :
      AdditiveFragment p (genFormula t y)
  | top {α : Type} : AdditiveFragment p (⊤ : Language.ring.Formula α)
  | bot {α : Type} : AdditiveFragment p (⊥ : Language.ring.Formula α)
  | inf {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p ψ → AdditiveFragment p (φ ⊓ ψ)
  | sup {α : Type} {φ ψ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p ψ → AdditiveFragment p (φ ⊔ ψ)
  | relabel {α β : Type} (f : α → β) {φ : Language.ring.Formula α} :
      AdditiveFragment p φ → AdditiveFragment p (Formula.relabel f φ)

/-! ### Larger sets of formulas -/

/-- The set of formulas that is generated by the same formulas `∃ w, P(x, w) = y` as the additive
fragment, but is closed under **substitution of terms** for variables. A variable is a term, and a
term is a polynomial with integer coefficients. So this set contains formulas for all conditions
`∃ w, P(x, w) = g(x)`, where `P` and `g` are polynomials over `𝔽_p`, and `P` is additive in `w`. -/
inductive PositiveFragmentTerms (p : ℕ) : {α : Type} → Language.ring.Formula α → Prop
  | gen {α : Type} (t : Language.ring.Term (α ⊕ Fin 1)) (y : α) (ht : IsAdditive (toPoly p t)) :
      PositiveFragmentTerms p (genFormula t y)
  | top {α : Type} : PositiveFragmentTerms p (⊤ : Language.ring.Formula α)
  | bot {α : Type} : PositiveFragmentTerms p (⊥ : Language.ring.Formula α)
  | inf {α : Type} {φ ψ : Language.ring.Formula α} :
      PositiveFragmentTerms p φ → PositiveFragmentTerms p ψ → PositiveFragmentTerms p (φ ⊓ ψ)
  | sup {α : Type} {φ ψ : Language.ring.Formula α} :
      PositiveFragmentTerms p φ → PositiveFragmentTerms p ψ → PositiveFragmentTerms p (φ ⊔ ψ)
  | subst {α β : Type} (s : α → Language.ring.Term β) {φ : Language.ring.Formula α} :
      PositiveFragmentTerms p φ → PositiveFragmentTerms p (BoundedFormula.subst φ s)

/-- The set of all **Boolean combinations** of formulas in the additive fragment `F₊`. -/
inductive AdditiveFragmentBool (p : ℕ) {α : Type} : Language.ring.Formula α → Prop
  | of {φ : Language.ring.Formula α} : AdditiveFragment p φ → AdditiveFragmentBool p φ
  | inf {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentBool p φ → AdditiveFragmentBool p ψ → AdditiveFragmentBool p (φ ⊓ ψ)
  | sup {φ ψ : Language.ring.Formula α} :
      AdditiveFragmentBool p φ → AdditiveFragmentBool p ψ → AdditiveFragmentBool p (φ ⊔ ψ)
  | not {φ : Language.ring.Formula α} : AdditiveFragmentBool p φ → AdditiveFragmentBool p φ.not

/-! ### Fields and valued fields as structures -/

/-- The **set that the formula `φ` defines** in the structure `S` on `M`: the set of all tuples in
`M` for which `φ` is true. The entries of a tuple `x` are the elements `x i` with `i` in `α`. -/
def definedSet {L : Language} {M : Type*} (S : L.Structure M) {α : Type*} (φ : L.Formula α) :
    Set (α → M) :=
  letI := S
  {x | φ.Realize x}

/-- The field `K` as a structure for the language of rings. The symbols have their usual meaning. -/
@[instance_reducible]
def fieldStructure (K : Type*) [Field K] : Language.ring.Structure K :=
  (compatibleRingOfRing K).toStructure

/-- The relation symbol `≼`, with 2 places. -/
inductive ValRel : ℕ → Type
  | le : ValRel 2

/-- The **language of valued fields**: the union (`sum`) of the language of rings with the language
that has the relation symbol `≼` and no function symbols. -/
abbrev valuedFieldLang : Language := Language.ring.sum ⟨fun _ => Empty, ValRel⟩

/-- The valued field `F((t^ℚ))` as a structure for the language of valued fields. The symbols of the
language of rings have their usual meaning, and `x ≼ y` means that `v(x) ≤ v(y)`, where `v` is the
natural valuation. In Lean, the two arguments are the entries `x 0` and `x 1` of a pair `x`. The
valuation ring is definable, because `z` belongs to it if and only if `1 ≼ z`. -/
@[instance_reducible]
noncomputable def hahnStructure (F : Type*) [Field F] : valuedFieldLang.Structure F⟦ℚ⟧ :=
  letI := compatibleRingOfRing F⟦ℚ⟧
  letI : Language.Structure ⟨fun _ => Empty, ValRel⟩ F⟦ℚ⟧ :=
    { funMap := fun f => f.elim
      RelMap := fun | .le, x => HahnSeries.addVal ℚ F (x 0) ≤ HahnSeries.addVal ℚ F (x 1) }
  Language.sumStructure _ _ F⟦ℚ⟧

/-- The field `F((t^ℚ))` **admits elimination down to `S`**, where `S n` is a set of formulas
`ψ(x₁, …, xₙ)` of the language of rings for every `n`: every formula `φ(x₁, …, xₙ)` of the language
of valued fields is equivalent in `F((t^ℚ))` to a formula in `S n`. Two formulas are equivalent in
`F((t^ℚ))` if they define the same set. -/
def AdmitsElimination (F : Type*) [Field F] (S : ∀ n : ℕ, Set (Language.ring.Formula (Fin n))) :
    Prop :=
  ∀ (n : ℕ) (φ : valuedFieldLang.Formula (Fin n)),
    ∃ ψ ∈ S n, definedSet (hahnStructure F) φ = definedSet (fieldStructure F⟦ℚ⟧) ψ

/-! ### Substitution of variables -/

/-- **The answer to the question.** Let `F` be a finite field of characteristic `p`. Then the field
`F((t^ℚ))` does not admit elimination down to the additive fragment. -/
theorem not_admitsElimination_additiveFragment (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] : ¬ AdmitsElimination F fun _ => {ψ | AdditiveFragment p ψ} := by
  sorry

/-- **The reason.** Let `K` be any field of characteristic `p`, and let `ψ` be a formula in the
additive fragment. If `ψ` is true in `K` for some tuple, then it is true for the tuple `(0, …, 0)`.
So `ψ` is not equivalent in `K` to the formula `x ≠ 0`, where `x` is one of the variables of `ψ`;
there may be others. (The number `p` may also be `0`. Then `ZMod p` is the ring of integers.) -/
theorem zero_mem_definedSet (p : ℕ) (K : Type u) [Field K] [CharP K p] {α : Type}
    {ψ : Language.ring.Formula α} (hψ : AdditiveFragment p ψ) :
    ((definedSet (fieldStructure K) ψ).Nonempty → (fun _ => 0) ∈ definedSet (fieldStructure K) ψ) ∧
      ∀ i : α, definedSet (fieldStructure K) ψ ≠ {x | x i ≠ 0} := by
  sorry

/-! ### Substitution of terms -/

/-- **The answer if terms may be substituted.** Let `F` be a finite field with `q` elements and
characteristic `p`. We consider the set of formulas that is generated by the formulas
`∃ w, P(x, w) = y`, where `P` is a polynomial over `𝔽_p` that is additive in `w`, under conjunction,
disjunction and substitution of terms. The field `F((t^ℚ))` admits elimination down to this set if
and only if `q = 2`. -/
theorem admitsElimination_terms_iff (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    AdmitsElimination F (fun _ => {ψ | PositiveFragmentTerms p ψ}) ↔ Nat.card F = 2 := by
  sorry

/-- An **additive condition** over `F` in the variables `x i` with `i` in `α`: a formula
`∃ w, P(x, w) = g(x)`, where `P` and `g` are polynomials over `F`, and `P` is additive in `w`. Such
a formula arises from `∃ w, P(x, w) = y` if `g(x)` is substituted for `y`. The coefficients may be
arbitrary elements of `F`, and not only elements of the prime field. -/
structure AdditiveCondition (F : Type*) [Field F] (α : Type*) where
  /-- The polynomial `P(x, w)`. -/
  poly : (MvPolynomial α F)[X]
  /-- The polynomial `P(x, w)` is additive in `w`. -/
  isAdditive : IsAdditive poly
  /-- The polynomial `g(x)`. -/
  rhs : MvPolynomial α F

/-- The value `g(x)` of a polynomial `g` over `F` for a tuple `x` of elements of `F((t^ℚ))`. The
coefficient `a` of `g` is read as the constant series `a`, which is `HahnSeries.C a`. -/
noncomputable def polyEval {F : Type*} [Field F] {α : Type*} (x : α → F⟦ℚ⟧) :
    MvPolynomial α F →+* F⟦ℚ⟧ :=
  MvPolynomial.eval₂Hom HahnSeries.C x

/-- The additive condition `∃ w, P(x, w) = g(x)` is true in `F((t^ℚ))` for the tuple `x`. In Lean,
`P.eval₂ (polyEval x) w` is the value `P(x, w)`. -/
def AdditiveCondition.Holds {F : Type*} [Field F] {α : Type*} (c : AdditiveCondition F α)
    (x : α → F⟦ℚ⟧) : Prop :=
  ∃ w : F⟦ℚ⟧, c.poly.eval₂ (polyEval x) w = polyEval x c.rhs

/-- **The reason for `q > 2`.** Let `F` be a finite field, and let `a ≠ 0` be an element of `F`.
Then the elements `t` and `a t` of `F((t^ℚ))` satisfy the same additive conditions over `F` in a
single variable. -/
theorem holds_single_iff (F : Type u) [Field F] [Finite F] {a : F} (ha : a ≠ 0)
    (c : AdditiveCondition F (Fin 1)) :
    c.Holds (fun _ => HahnSeries.single 1 1) ↔ c.Holds fun _ => HahnSeries.single 1 a := by
  sorry

/-- **Powers.** Let `F` be a finite field with `q` elements, and let `ℓ` be a prime divisor of
`q - 1`.

1. For every `a` in `F`, the element `a t` is an `ℓ`-th power in `F((t^ℚ))` if and only if `a` is an
   `ℓ`-th power in `F`. In particular, `t` is an `ℓ`-th power. There is an element `a ≠ 0` of `F`
   that is not an `ℓ`-th power.
2. The formula `∃ w, w ^ ℓ = x_i` in the variables `x₁, …, xₙ` is not equivalent in `F((t^ℚ))` to a
   Boolean combination of additive conditions over `F`. This follows from the first part and from
   the previous theorem. -/
theorem powers_not_booleanCombination (F : Type u) [Field F] [Finite F] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℓ ∣ Nat.card F - 1) :
    ((∀ a : F, (∃ w : F⟦ℚ⟧, w ^ ℓ = HahnSeries.single 1 a) ↔ ∃ b : F, b ^ ℓ = a) ∧
      ∃ a : F, a ≠ 0 ∧ ∀ b : F, b ^ ℓ ≠ a) ∧
    ∀ (n : ℕ) (i : Fin n), {x : Fin n → F⟦ℚ⟧ | ∃ w, w ^ ℓ = x i} ∉
      BooleanSubalgebra.closure
        (Set.range fun c : AdditiveCondition F (Fin n) => {x | c.Holds x}) := by
  sorry

/-- **The field with two elements.** Let `F` be the field with two elements. Every formula
`φ(x₁, …, xₙ)` of the language of valued fields is equivalent in `F((t^ℚ))` to a finite disjunction
of finite conjunctions of additive conditions over `F`. -/
theorem definedSet_eq_additiveConditions (F : Type u) [Field F] (hF : Nat.card F = 2) {n : ℕ}
    (φ : valuedFieldLang.Formula (Fin n)) :
    ∃ S : Finset (Finset (AdditiveCondition F (Fin n))),
      definedSet (hahnStructure F) φ = {x | ∃ T ∈ S, ∀ c ∈ T, c.Holds x} := by
  sorry

/-! ### Negations without substitution of terms -/

/-- **Boolean combinations of formulas in the additive fragment.** Let `F` be a finite field with
`q` elements and characteristic `p`. Every formula `φ(x₁, …, xₙ)` of the language of valued fields
is equivalent in `F((t^ℚ))` to a Boolean combination of formulas in the additive fragment if and
only if `q = 2`. -/
theorem admitsElimination_additiveFragmentBool_iff (F : Type u) [Field F] [Finite F] (p : ℕ)
    [CharP F p] :
    AdmitsElimination F (fun _ => {ψ | AdditiveFragmentBool p ψ}) ↔ Nat.card F = 2 := by
  sorry

/-! ### Roots -/

section

variable {F : Type*} [Field F]

open Classical in
/-- The **function `r`** on `F((t^ℚ))`, where `F` has `q` elements: `r(0) = 0`, and if `a ≠ 0` has
the leading coefficient `c`, then `r(a)` is the element with the leading coefficient `1` that
satisfies `a = c r(a) ^ (q - 1)`. There is exactly one such element; this is the next theorem. -/
noncomputable def root (a : F⟦ℚ⟧) : F⟦ℚ⟧ :=
  if h : a ≠ 0 ∧ ∃ b : F⟦ℚ⟧, b.leadingCoeff = 1 ∧
      a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1) then h.2.choose else 0

/-- An **`r`-term** in the variables `x i` with `i` in `α`: it is built from variables and constants
for the elements of `F` by addition, multiplication and the function `r`. -/
inductive RTerm (F : Type*) (α : Type*)
  | var (i : α) : RTerm F α
  | const (c : F) : RTerm F α
  | add (s t : RTerm F α) : RTerm F α
  | mul (s t : RTerm F α) : RTerm F α
  | root (s : RTerm F α) : RTerm F α

/-- The value of an `r`-term for a tuple `x` of elements of `F((t^ℚ))`. -/
noncomputable def RTerm.eval {α : Type*} (x : α → F⟦ℚ⟧) : RTerm F α → F⟦ℚ⟧
  | var i => x i
  | const c => HahnSeries.C c
  | add s t => s.eval x + t.eval x
  | mul s t => s.eval x * t.eval x
  | root s => P0087.root (s.eval x)

/-- An **additive `r`-condition** in the variables `x i` with `i` in `α`: a formula
`∃ w, c₀(x) w + c₁(x) w ^ p + … + c_m(x) w ^ (p ^ m) = g(x)`, where the `c_i` and `g` are
`r`-terms. -/
structure RCondition (F : Type*) (α : Type*) where
  /-- The number `m`. -/
  degree : ℕ
  /-- The `r`-terms `c₀, …, c_m`. -/
  coeff : Fin (degree + 1) → RTerm F α
  /-- The `r`-term `g`. -/
  rhs : RTerm F α

/-- The additive `r`-condition `∃ w, c₀(x) w + … + c_m(x) w ^ (p ^ m) = g(x)` is true in
`F((t^ℚ))` for the tuple `x`. Here `p` is the characteristic of `F`. -/
def RCondition.Holds {α : Type*} (p : ℕ) (c : RCondition F α) (x : α → F⟦ℚ⟧) : Prop :=
  ∃ w : F⟦ℚ⟧, ∑ i, (c.coeff i).eval x * w ^ p ^ (i : ℕ) = c.rhs.eval x

end

/-- **The function `r` is well-defined.** Let `F` be a finite field with `q` elements. For every
`a ≠ 0` in `F((t^ℚ))`, the element `r(a)` is the only one with the leading coefficient `1` that
satisfies `a = c r(a) ^ (q - 1)`, where `c` is the leading coefficient of `a`. Moreover,
`r(0) = 0`. If `q = 2`, then `r(a) = a` for all `a`. -/
theorem eq_root_iff (F : Type u) [Field F] [Finite F] :
    (∀ a b : F⟦ℚ⟧, a ≠ 0 →
      (b = root a ↔
        b.leadingCoeff = 1 ∧ a = HahnSeries.C a.leadingCoeff * b ^ (Nat.card F - 1))) ∧
    root (0 : F⟦ℚ⟧) = 0 ∧ (Nat.card F = 2 → ∀ a : F⟦ℚ⟧, root a = a) := by
  sorry

/-- **Elimination for all `q`.** Let `F` be a finite field of characteristic `p`. Every formula
`φ(x₁, …, xₙ)` of the language of valued fields is equivalent in `F((t^ℚ))` to a finite disjunction
of finite conjunctions of additive `r`-conditions. -/
theorem definedSet_eq_rConditions (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] {n : ℕ}
    (φ : valuedFieldLang.Formula (Fin n)) :
    ∃ S : Finset (Finset (RCondition F (Fin n))),
      definedSet (hahnStructure F) φ = {x | ∃ T ∈ S, ∀ c ∈ T, c.Holds p x} := by
  sorry

/-! ### Quantifier elimination -/

/-- The relation symbols `S_n` for `n ≥ 1`. The symbol `S_n` has `n + 1` places, and it is
`SolvRel.solvable m` with `n = m + 1`. -/
inductive SolvRel : ℕ → Type
  | solvable (m : ℕ) : SolvRel (m + 2)

/-- The language of rings with the relation symbols `S_n` for `n ≥ 1` and further function symbols
from `G`, where `G k` is the set of the symbols with `k` places. -/
abbrev solvLang (G : ℕ → Type u) : Language := Language.ring.sum ⟨G, SolvRel⟩

/-- A field `K` as a structure for the language `solvLang G`. The symbols of the language of rings
have their usual meaning, `S_n(x₀, …, x_{n-1}, y)` is the relation
`∃ w, w ^ (p ^ n) + ∑ i < n, x_i w ^ (p ^ i) = y`, and the symbols in `G` are interpreted by the
functions `I`. In Lean, the arguments of `S_n` are the entries `x 0, …, x n` of a tuple `x`. So
`x i.castSucc` is the entry `x_i` with `i < n`, and `x (Fin.last n)` is the last entry, `y`. -/
@[instance_reducible]
def solvStructure (p : ℕ) (K : Type*) [Field K] {G : ℕ → Type u}
    (I : ∀ k, G k → (Fin k → K) → K) : (solvLang G).Structure K :=
  letI := compatibleRingOfRing K
  letI : Language.Structure ⟨G, SolvRel⟩ K :=
    { funMap := fun {k} => I k
      RelMap := fun
        | .solvable m, x => ∃ w : K, w ^ p ^ (m + 1) +
            ∑ i : Fin (m + 1), x i.castSucc * w ^ p ^ (i : ℕ) = x (Fin.last (m + 1)) }
  Language.sumStructure _ _ K

/-- The further function symbols for `F((t^ℚ))`: constants for the elements of `F`, and a symbol for
the function `r`. -/
inductive RootFunc (F : Type u) : ℕ → Type u
  | const (c : F) : RootFunc F 0
  | root : RootFunc F 1

/-- The meaning of these symbols in `F((t^ℚ))`. -/
noncomputable def rootFuncMap (F : Type u) [Field F] :
    ∀ k, RootFunc F k → (Fin k → F⟦ℚ⟧) → F⟦ℚ⟧
  | _, .const c, _ => HahnSeries.C c
  | _, .root, x => root (x 0)

/-- No further function symbols. -/
def noFuncMap (K : Type*) : ∀ k, (fun _ : ℕ => Empty) k → (Fin k → K) → K := fun _ e => e.elim

/-- The structure `S` on `M` has **quantifier elimination**: every formula `φ(x₁, …, xₙ)` of its
language is equivalent in `M` to a formula without quantifiers. -/
def HasQuantifierElimination {L : Language} {M : Type*} (S : L.Structure M) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n)),
    ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ definedSet S φ = definedSet S ψ

/-- **Quantifier elimination.** Let `F` be a finite field of characteristic `p`. The field
`F((t^ℚ))` has quantifier elimination in the language of rings with constants for the elements of
`F`, a symbol for the function `r` and the relation symbols `S_n` for `n ≥ 1`. -/
theorem hasQuantifierElimination_root (F : Type u) [Field F] [Finite F] (p : ℕ) [CharP F p] :
    HasQuantifierElimination (solvStructure p F⟦ℚ⟧ (rootFuncMap F)) := by
  sorry

/-- **Quantifier elimination for `q = 2`.** Let `F` be the field with two elements. The field
`F((t^ℚ))` has quantifier elimination in the language of rings with the relation symbols `S_n` for
`n ≥ 1`. -/
theorem hasQuantifierElimination_two (F : Type u) [Field F] (hF : Nat.card F = 2) :
    HasQuantifierElimination (solvStructure 2 F⟦ℚ⟧ (noFuncMap F⟦ℚ⟧)) := by
  sorry

end P0087
