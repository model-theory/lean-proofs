module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Complexity
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Two quantifiers, but not one, define henselian valuation rings with PAC residue field

By a theorem of A. Fehm, the valuation ring of a henselian valued field is defined by an existential
formula of the language of rings without parameters if the residue field `k` is pseudo-algebraically
closed (PAC) and does not contain the algebraic closure of its prime field (*Existential
∅-definability of henselian valuation rings*, J. Symb. Log. 80 (2015), 301–307, Theorem 3.5). One
formula works for all henselian valued fields whose residue field is elementarily equivalent to `k`;
the theorem is stated in this form by S. Anscombe and B. Boissonneau, *Elimination results for tame
fields with finite residue fields*, arXiv:2604.26129v1, Theorem 3.1. They ask how simple such a
formula can be (Question 3.11):

*For `k` PAC and not containing the algebraic closure of its prime field, and `(K, v) ⊨ H(Th(k))`,
we know by [Feh15] that `O_v` is definable by an `∃`-formula. By examining the proof of [Feh15,
Theorem 3.5], it may be seen immediately to be `∃₂∃₄`-definable. Is `O_v` definable by a formula
that is `∃₂`, or `∃₁`, or even separated?*

Here [Feh15] is the article of Fehm. `(K, v) ⊨ H(Th(k))` says that `(K, v)` is a henselian valued
field whose residue field is elementarily equivalent to `k`, and `O_v` is its valuation ring. An
`∃ₙ`-formula consists of `n` existential quantifiers in front of a quantifier-free formula. So it
says that one of finitely many systems of polynomial equations and inequations in `n` unknowns has a
solution, and the question asks how many unknowns are needed. The formula of Fehm is `∃₂∃₄`: it has
two quantifiers in front of two formulas with four quantifiers. Finite conjunctions and disjunctions
of `∃ₙ`-formulas are allowed as well (Section 2 of the article of Anscombe and Boissonneau; S.
Anscombe and A. Fehm, *Universal-existential theories of fields*, arXiv:2405.12771v4, Definition
2.3). A *separated* formula has the form `∃ y, g(x) = h(y)`, where `g` is a polynomial and `h` is a
rational function. No formula has parameters. For finite residue fields one quantifier is enough,
and there is a separated formula (Theorem 3.3 and Remark 3.4 in the article of Anscombe and
Boissonneau).

The answer is yes for two quantifiers, and no for one quantifier. Both answers hold for every field
`k` as in the question.

* `P0089.exists_two_quantifier_formula`: for every field `k` as in the question there is a formula
  with two quantifiers.
* `P0089.eq_valuationRing`: the formula is explicit. There is a monic polynomial `f` with integer
  coefficients such that in all these fields the valuation ring is the image of the rational
  function `z / (f(y) f(z))` of the two variables `y` and `z`.
* `P0089.powerSeries_not_definable`: for no pseudo-algebraically closed field `k` does a formula
  with one quantifier, or a finite combination of such formulas by conjunctions and disjunctions,
  define `k[[t]]` in the single field `k((t))`. The formulas may contain a symbol for the inverse,
  and so the separated formulas are among them.
* `P0089.no_one_quantifier_formula`: so for no pseudo-algebraically closed field `k` does such a
  formula define the valuation ring in all henselian valued fields whose residue field is
  elementarily equivalent to `k`. This is stated for formulas of the language of rings and for
  separated formulas.

So for every field `k` as in the question, exactly two quantifiers are needed. In the last two
theorems, `k` may contain the algebraic closure of its prime field. For such a field `k` it is known
that no existential formula of the language of rings defines `k[[t]]` in `k((t))`, whatever the
number of its quantifiers is (S. Anscombe and A. Fehm, *Characterizing diophantine henselian
valuation rings and valuation ideals*, arXiv:1602.01233v1, Corollary 6.6).

## Conventions

* A valued field is a field `K` together with its valuation ring `O`, an element of
  `ValuationSubring K`: a subring of `K` that contains `x` or `x⁻¹` for every `x` in `K`. The
  characteristic of `K` and the value group are arbitrary, and the trivial valuation, with `O = K`,
  is allowed. `ResidueField O` is the residue field.
* The valued field is henselian if `O` satisfies Hensel's lemma, `HenselianLocalRing O`: if a monic
  polynomial over `O` has a simple zero in the residue field, then this zero is the residue class of
  a zero in `O`.
* `Language.ring` is the language of rings, with symbols for `+`, `*`, `-`, `0` and `1`, and
  `compatibleRingOfRing K` makes `K` a structure for this language.
* `θ : Language.ring.BoundedFormula (Fin 1) n` is a formula `θ(x, y₁, …, yₙ)` with one free variable
  `x` and `n` further variables, over which one can quantify. `θ.IsQF` says that it is
  quantifier-free. So `θ.ex` is the formula `∃ y, θ(x, y)` for `n = 1`, and `θ.ex.ex` is the formula
  `∃ y z, θ(x, y, z)` for `n = 2`. The formulas `Φ(x)` without further variables are the elements of
  `Language.ring.Formula (Fin 1)`; `Φ ⊓ Ψ` is the conjunction and `Φ ⊔ Ψ` is the disjunction. The
  same notation is used for other languages.
* `fieldLanguage` is the *language of fields*: the language of rings together with a symbol for the
  inverse, where the inverse of `0` is `0`. It occurs only in the third theorem. Every formula of
  the language of rings can be read as a formula of this language.
* `ℤ[X]` is the ring of polynomials in one variable over the integers, and `aeval y f` is the value
  `f(y)`. `f.map (Int.castRingHom k)` is the image of `f` in `k[X]`.
* The rational function of a separated formula is given as a quotient `h₁ / h₂` of polynomials. In
  Mathlib `a / 0 = 0`; Anscombe and Boissonneau use the same convention (Remark 3.4). The
  coefficients of `g`, `h₁` and `h₂` are integers, because the same formula has to make sense in
  fields of different characteristic. In characteristic `0`, rational coefficients would not give
  more, because one can multiply the equation by a common denominator.
* `LaurentSeries k` is the field `k((t))`, and `PowerSeries k` is the ring `k[[t]]`. The image of
  this ring in `k((t))` is a henselian valuation ring with the residue field `k`.
* The letters `u` and `v` in `Type u` and `Type v` are parameters of Lean for the size of the
  fields. They are arbitrary. In the last theorem the valued fields are taken from the same `Type u`
  as `k`. For every formula, one of these valued fields is a counterexample, namely `k((t))`.
-/

@[expose] public section

open FirstOrder FirstOrder.Ring IsLocalRing Polynomial

universe u v

namespace P0089

/-- The field `k` is **pseudo-algebraically closed** (PAC): every geometrically integral variety
over `k` has a `k`-rational point. (M. D. Fried and M. Jarden, *Field arithmetic*, Chapter 11.)

Every such variety contains a nonempty affine open subvariety, which is again geometrically
integral. So it is enough to consider affine varieties. In terms of ideals this says: if an ideal
`I` of a polynomial ring `k[X₁, …, Xₙ]` generates a prime ideal over the algebraic closure of `k`,
then `I` has a zero in `kⁿ`. -/
def IsPAC (k : Type*) [Field k] : Prop :=
  ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
    (I.map (MvPolynomial.map (algebraMap k (AlgebraicClosure k)))).IsPrime →
      ∃ x : Fin n → k, ∀ h ∈ I, MvPolynomial.eval x h = 0

/-- The field `k` **contains the algebraic closure of its prime field**: the elements of `k` that
are algebraic over the prime field form an algebraically closed field. The prime field is the
smallest subfield `⊥` of `k`. -/
def ContainsAlgClosurePrimeField (k : Type*) [Field k] : Prop :=
  IsAlgClosed (algebraicClosure (⊥ : Subfield k) k)

/-- The fields `k` and `k'` are **elementarily equivalent**: the same sentences of the language of
rings are true in `k` and in `k'`. -/
def ElemEquiv (k : Type u) (k' : Type v) [Field k] [Field k'] : Prop :=
  letI := compatibleRingOfRing k
  letI := compatibleRingOfRing k'
  k ≅[Language.ring] k'

/-- The **set that the formula `φ(x)` defines** in the field `K`: the set of all `x` in `K` for
which `φ(x)` is true. -/
def definedSet (K : Type*) [Field K] (φ : Language.ring.Formula (Fin 1)) : Set K :=
  letI := compatibleRingOfRing K
  {x | φ.Realize fun _ => x}

/-- The set that the **separated formula** `∃ y, g(x) = h₁(y) / h₂(y)` defines in the field `K`.
(Anscombe and Boissonneau, Remark 3.4.) -/
def separatedSet (K : Type*) [Field K] (g h₁ h₂ : ℤ[X]) : Set K :=
  {x | ∃ y : K, aeval x g = aeval y h₁ / aeval y h₂}

/-- The formula `φ(x)` **defines the valuation rings over `k`**: in every henselian valued field
whose residue field is elementarily equivalent to `k`, it defines the valuation ring. -/
def DefinesValuationRings (k : Type u) [Field k] (φ : Language.ring.Formula (Fin 1)) : Prop :=
  ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
    ElemEquiv (ResidueField O) k → definedSet K φ = O

/-- The function symbols of the **language of fields**: the symbols for `+`, `*`, `-`, `0` and `1`
of the language of rings, and a symbol for the inverse. -/
inductive FieldFunc : ℕ → Type
  | add : FieldFunc 2
  | mul : FieldFunc 2
  | neg : FieldFunc 1
  | inv : FieldFunc 1
  | zero : FieldFunc 0
  | one : FieldFunc 0

/-- The **language of fields**: the language of rings together with a symbol for the inverse. -/
def fieldLanguage : Language := ⟨FieldFunc, fun _ => Empty⟩

/-- Every field is a structure for the language of fields. The inverse of `0` is `0`. -/
instance fieldStructure (K : Type*) [Field K] : fieldLanguage.Structure K where
  funMap {n} f := match n, f with
    | _, .add => fun x => x 0 + x 1
    | _, .mul => fun x => x 0 * x 1
    | _, .neg => fun x => -x 0
    | _, .inv => fun x => (x 0)⁻¹
    | _, .zero => fun _ => 0
    | _, .one => fun _ => 1
  RelMap r := r.elim

/-- The formulas `Φ(x)` of a language `L` that are obtained by finitely many conjunctions and
disjunctions from **formulas with one quantifier**, that is, from formulas `∃ y, θ(x, y)` with a
quantifier-free formula `θ`. -/
inductive IsCombination {L : Language} : L.Formula (Fin 1) → Prop
  | ex {θ : L.BoundedFormula (Fin 1) 1} (hθ : θ.IsQF) : IsCombination θ.ex
  | inf {Φ Ψ : L.Formula (Fin 1)} (hΦ : IsCombination Φ) (hΨ : IsCombination Ψ) :
      IsCombination (Φ ⊓ Ψ)
  | sup {Φ Ψ : L.Formula (Fin 1)} (hΦ : IsCombination Φ) (hΨ : IsCombination Ψ) :
      IsCombination (Φ ⊔ Ψ)

/-! ### Two quantifiers -/

/-- **Two quantifiers suffice.** Let `k` be a pseudo-algebraically closed field that does not
contain the algebraic closure of its prime field. Then there is a formula `∃ y z, θ(x, y, z)` with a
quantifier-free formula `θ` that defines the valuation ring in all henselian valued fields whose
residue field is elementarily equivalent to `k`. -/
theorem exists_two_quantifier_formula (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    ∃ θ : Language.ring.BoundedFormula (Fin 1) 2, θ.IsQF ∧
      DefinesValuationRings.{u, v} k θ.ex.ex := by
  sorry

/-- **The valuation ring is the image of a rational function of two variables.** Let `k` be as in
the first theorem. Then there is a nonconstant monic polynomial `f` with integer coefficients whose
image in `k[X]` is separable and has no zero in `k`. For every such `f` and for every henselian
valued field `K` whose residue field is elementarily equivalent to `k`, the polynomial `f` has no
zero in `K`, and the valuation ring consists of all elements `z / (f(y) f(z))` with `y` and `z` in
`K`. So the formula `∃ y z, x f(y) f(z) = z` defines the valuation ring in all these fields. -/
theorem eq_valuationRing (k : Type u) [Field k] (hk : IsPAC k)
    (hk' : ¬ ContainsAlgClosurePrimeField k) :
    (∃ f : ℤ[X], f.Monic ∧ 0 < f.natDegree ∧ (f.map (Int.castRingHom k)).Separable ∧
      ∀ x : k, aeval x f ≠ 0) ∧
    ∀ f : ℤ[X], f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom k)).Separable →
      (∀ x : k, aeval x f ≠ 0) →
        ∀ (K : Type v) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
          ElemEquiv (ResidueField O) k → (∀ y : K, aeval y f ≠ 0) ∧
            {x : K | ∃ y z : K, x = z / (aeval y f * aeval z f)} = O := by
  sorry

/-! ### One quantifier -/

/-- **One quantifier does not suffice, not even for the single field `k((t))`.** Let `k` be a
pseudo-algebraically closed field. Let `Φ(x)` be a formula that is obtained by finitely many
conjunctions and disjunctions from formulas `∃ y, θ(x, y)`, where each `θ` is a quantifier-free
formula of the language of fields. Then `Φ` does not define the subset `k[[t]]` of the field
`k((t))`.

The formulas have no parameters. The separated formulas `∃ y, g(x) = h(y)` are formulas
`∃ y, θ(x, y)` of this kind, where the coefficients of the polynomial `g` and of the rational
function `h` lie in the prime field. -/
theorem powerSeries_not_definable (k : Type u) [Field k] (hk : IsPAC k)
    (Φ : fieldLanguage.Formula (Fin 1)) (hΦ : IsCombination Φ) :
    {x : LaurentSeries k | Φ.Realize fun _ => x} ≠
      Set.range fun f : PowerSeries k => (f : LaurentSeries k) := by
  sorry

/-- **No formula with one quantifier works for all henselian valued fields whose residue field is
elementarily equivalent to `k`.** Let `k` be a pseudo-algebraically closed field.

* No formula of the language of rings that is obtained by finitely many conjunctions and
  disjunctions from formulas `∃ y, θ(x, y)` with a quantifier-free formula `θ` defines the valuation
  ring in all these valued fields.
* No separated formula `∃ y, g(x) = h₁(y) / h₂(y)` does. -/
theorem no_one_quantifier_formula (k : Type u) [Field k] (hk : IsPAC k) :
    (∀ Φ : Language.ring.Formula (Fin 1), IsCombination Φ →
      ¬ DefinesValuationRings.{u, u} k Φ) ∧
    ∀ g h₁ h₂ : ℤ[X], ¬ ∀ (K : Type u) [Field K] (O : ValuationSubring K) [HenselianLocalRing O],
      ElemEquiv (ResidueField O) k → separatedSet K g h₁ h₂ = O := by
  sorry

end P0089
