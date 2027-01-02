module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Stability of existentially closed globally valued fields

A *globally valued field* is a field with a height on its finite tuples that satisfies a product
formula. Examples are the field of algebraic numbers with the Weil height, and the algebraic closure
of a field of rational functions. I. Ben Yaacov and E. Hrushovski proposed to study all these fields
together, in a continuous logic whose formulas have real numbers as values. See I. Ben Yaacov, P.
Destic, E. Hrushovski and M. Szachniewicz, *Globally valued fields: foundations*,
arXiv:2409.04570v2, cited here as [BDHS].

A formula `φ(x, y)` is *stable* if it cannot order long sequences. No large tables
`φ(xᵢ, yⱼ)` have entries above the diagonal at most `γ` and entries below the diagonal
at least `γ + δ`, for a fixed gap `δ > 0` and elements of bounded height. In classical logic
this is the property on which the theory of independence of S. Shelah rests.

This file states Theorem 1.1 and Corollary 1.2 of *Stability of existentially closed globally
valued fields*, hexagon:2701.00452v1, <https://hexagonmath.org/2701.00452>, cited here as [S].

* `P0160.gvf_existentiallyClosed_stable`. Every formula, including those with quantifiers, is
  stable in the class of existentially closed models of `GVF_e`, for `e ≥ 0`. The bound on the
  size of ordered tables is uniform over these fields and over all thresholds `γ`.
* `P0160.gvf_quantifierFree_stable`. Every formula without quantifiers is stable in the class of
  all models of `GVF_e`. Examples are the height of a tuple of polynomials with integer
  coefficients and continuous functions of such heights.

I. Ben Yaacov and E. Hrushovski announced the quantifier-free result in 2013, with an outline of
a proof in 2017, and again in 2022 and 2024 together with K. Adiprasito.

## Conventions

* The numbers in the explanations below are those of [BDHS], if no other source is named.
* A model of the theory `GVF_e` is a globally valued field with Archimedean error at most `e`. In
  [BDHS, Section 11] the structures for the language of globally valued fields are more general, and
  `GVF_e` is a set of sentences (Definition 11.8) whose models are these fields.
* The height of the tuple `0` is `-1` and not `-∞`, because the values in continuous logic are real
  numbers. This is the convention of Example 11.4. The empty tuple is allowed, and its height is
  `-1`, too.
* The terms of the language are the polynomials with coefficients in `ℕ`, because the language has
  the symbols `+`, `·`, `0` and `1`. A polynomial with integer coefficients is such a term with one
  more variable, which has the value `-1`, an element of height `0`. So the theorem applies to the
  heights of these polynomials, too.

## How to read the signs of Lean

* `K : Type u` with `[Field K]` is a field. The letter `u`, which also stands in `.{u}`, is a
  parameter of Lean for the size of the fields, and both results hold for every `u`.
* `ι : Type` is a set, and `[Finite ι]` says that it is finite. A tuple of elements of `K` is a map
  `x : ι → K`. Its indices are the elements of `ι`, for example of `Fin n = {0, …, n - 1}`. The
  tuple `![a, b]` is `(a, b)`. `α ⊕ β` is the disjoint union of two sets, and `Sum.elim x y` is the
  concatenation of the tuples `x` and `y`. `ι × κ` is the set of all pairs, and `κ ≃ ι` is the set
  of all bijections.
* `MvPolynomial α ℕ` is the set of all polynomials with coefficients in `ℕ` and with the variables
  `α`, and `aeval x p` is the value of `p` at the tuple `x : α → K`.
* `C(ι → ℝ, ℝ)` is the set of all continuous functions of a tuple of real numbers, and `C_c(ℝ, ℝ)`
  is the set of all continuous functions with compact support. `⨆` is the supremum, and `⨅` is the
  infimum.
* A definition that ends with `Prop` is a condition.
-/

@[expose] public section

open MvPolynomial
open scoped CompactlySupported

universe u

namespace GVF

variable {K L : Type u} [Field K] [Field L]

/-! ### Globally valued fields -/

/-- A real-valued function `h` on the set of all finite tuples of elements of `K`, like the
functions in Definition 1.1. (There this set is called `𝔸(K)`.) The value of `h` at the tuple `x` is
written `h x`. -/
structure TupleFun (K : Type u) where
  /-- The value at a tuple. -/
  toFun : ∀ {ι : Type} [Finite ι], (ι → K) → ℝ

/-- This only allows to write `h x` for the value `h.toFun x` of the function `h` at the tuple `x`.
-/
instance {K : Type u} : CoeFun (TupleFun K) fun _ => ∀ {ι : Type} [Finite ι], (ι → K) → ℝ :=
  ⟨TupleFun.toFun⟩

/-- The function `h` is a **global height** on the field `K`, with Archimedean error at most `e`
(Definition 1.1). In other words, `K` with `h` is a **globally valued field** and a model of the
theory `GVF_e` (Definition 11.8). It follows from the axioms that all tuples except `0` have a
height `≥ 0`, and that `ht(2) ≤ e`. -/
structure IsGlobalHeight (e : ℝ) (h : TupleFun K) : Prop where
  /-- *Height of zero*: a tuple has the height `-1` if and only if all its entries are `0`. -/
  eq_neg_one_iff {ι : Type} [Finite ι] (x : ι → K) : h x = -1 ↔ x = 0
  /-- *Height of one*: the tuple `(1, 1)` has the height `0`. -/
  one_one : h ![1, 1] = 0
  /-- *Invariance*: the height does not depend on the order of the entries, nor on the names of the
  indices. -/
  comp_equiv {ι κ : Type} [Finite ι] [Finite κ] (σ : κ ≃ ι) (x : ι → K) : h (x ∘ σ) = h x
  /-- *Additivity*: for `x ≠ 0` and `y ≠ 0` the tuple of all products `x i * y j` has the height
  `h(x) + h(y)`. -/
  tensor {ι κ : Type} [Finite ι] [Finite κ] (x : ι → K) (y : κ → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    h (fun p : ι × κ => x p.1 * y p.2) = h x + h y
  /-- *Monotonicity*: `h(x) ≤ h(x, y)`, where `(x, y)` is the concatenation of `x` and `y`. -/
  le_append {ι κ : Type} [Finite ι] [Finite κ] (x : ι → K) (y : κ → K) : h x ≤ h (Sum.elim x y)
  /-- *Triangle inequality*: `h(x + y) ≤ h(x, y) + e` for two tuples of the same length. -/
  add_le {ι : Type} [Finite ι] (x y : ι → K) : h (x + y) ≤ h (Sum.elim x y) + e
  /-- The height is *global*: `h(c) = 0` for every `c ≠ 0` in `K`. This is the product formula. -/
  single (c : K) (hc : c ≠ 0) : h ![c] = 0

/-- The height `ht(c) = h(1, c)` of an element `c` (Definition 1.1 and Example 11.4). -/
def ht (h : TupleFun K) (c : K) : ℝ := h ![1, c]

/-- The homomorphism `f : K → L` of fields is an **embedding** of globally valued fields: it
preserves the heights. These are the embeddings of structures in Section 12, for example in
Definition 12.5. In other words, `L` is an extension of `K`. -/
def IsEmbedding (h : TupleFun K) (h' : TupleFun L) (f : K →+* L) : Prop :=
  ∀ {ι : Type} [Finite ι] (x : ι → K), h' (f ∘ x) = h x

/-! ### Unbounded continuous logic -/

/-- The **formulas** with free variables in `α` (Definition 11.5). The atomic formulas are the
heights `h(p₁(x), …, pₙ(x))` and the equations `p(x) = q(x)` for terms `pᵢ`, `p`, `q`. Formulas are
combined by continuous functions `w : ℝⁿ → ℝ`, and by the quantifiers `sup_y f(ht y) φ(x, y)` and
`inf_y f(ht y) φ(x, y)` over finite tuples `y`, where `f` is a continuous function with compact
support. (Only the values of `f` on `[0, ∞)` matter. In [BDHS] the height `ht(p)` of a term is an
atomic formula, too. Here it is `h(1, p)`.) -/
inductive Formula : Type → Type 1
  | height {α ι : Type} [Finite ι] (p : ι → MvPolynomial α ℕ) : Formula α
  | eq {α : Type} (p q : MvPolynomial α ℕ) : Formula α
  | conn {α ι : Type} [Finite ι] (w : C(ι → ℝ, ℝ)) (φ : ι → Formula α) : Formula α
  | sup {α : Type} (β : Type) [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula (α ⊕ β)) : Formula α
  | inf {α : Type} (β : Type) [Finite β] (f : C_c(ℝ, ℝ)) (φ : Formula (α ⊕ β)) : Formula α

open Classical in
/-- The **value** of a formula at a tuple `x` (Definition 11.5). An equation has the value `0` if it
holds, and `1` if not. The height `ht y` of a tuple is the maximum of the heights `ht(y j)`
(Definition 11.3). A negative supremum and a positive infimum are replaced by `0`. If `h` is a
global height, then the supremum and the infimum are taken over bounded sets, because `f` has
compact support. -/
noncomputable def Formula.value (h : TupleFun K) : {α : Type} → Formula α → (α → K) → ℝ
  | _, height p, x => h fun i => aeval x (p i)
  | _, eq p q, x => if aeval x p = aeval x q then 0 else 1
  | _, conn w φ, x => w fun i => (φ i).value h x
  | _, sup β f φ, x => max 0 (⨆ y : β → K, f (⨆ j, ht h (y j)) * φ.value h (Sum.elim x y))
  | _, inf β f φ, x => min 0 (⨅ y : β → K, f (⨆ j, ht h (y j)) * φ.value h (Sum.elim x y))

/-- The formula has no quantifiers (Definition 11.5). -/
def Formula.IsQuantifierFree : {α : Type} → Formula α → Prop
  | _, height _ => True
  | _, eq _ _ => True
  | _, conn _ φ => ∀ i, (φ i).IsQuantifierFree
  | _, sup _ _ _ => False
  | _, inf _ _ _ => False

/-- The model `K` of `GVF_e` is **existentially closed** (Definitions 12.1 and 12.3): Let `L` be an
extension of `K` that is a model of `GVF_e`, let `φ(x, y)` be a formula without quantifiers, let `b`
be a tuple in `K`, and let `r` and `ε` be positive numbers. If there is a tuple `a` in `L` with
`ht(a) ≤ r` and `φ(b, a) = 0`, then there is a tuple `a'` in `K` with `ht(a') ≤ r + ε` and
`|φ(b, a')| ≤ ε`. Here `ht(a)` is the maximum of the heights `ht(a j)`. -/
def IsExistentiallyClosed (e : ℝ) (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h' → IsEmbedding h h' f →
      ∀ (α β : Type) [Finite α] [Finite β] (φ : Formula (α ⊕ β)), φ.IsQuantifierFree →
        ∀ (b : α → K) (r ε : ℝ), 0 < r → 0 < ε →
          (∃ a : β → L, (∀ j, ht h' (a j) ≤ r) ∧ φ.value h' (Sum.elim (f ∘ b) a) = 0) →
            ∃ a' : β → K, (∀ j, ht h (a' j) ≤ r + ε) ∧ |φ.value h (Sum.elim b a')| ≤ ε

/-! ### Stable formulas -/

/-- The globally valued field `K` contains an **ordered table** of size `n` with the gap `δ` for the
formula `φ(x, y)`, with elements of height at most `R`: there are tuples `x₁, …, xₙ` and
`y₁, …, yₙ` and a real number `γ` such that the entries `φ(xᵢ, yⱼ)` above the diagonal (`i < j`) are
at most `γ` and those below the diagonal (`i > j`) are at least `γ + δ`. (In Lean the indices are
`0, …, n - 1`.) -/
def HasOrderedTable (h : TupleFun K) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) (R δ : ℝ) (n : ℕ) :
    Prop :=
  ∃ (x : Fin n → Fin k → K) (y : Fin n → Fin l → K) (γ : ℝ),
    (∀ i s, ht h (x i s) ≤ R) ∧ (∀ j t, ht h (y j t) ≤ R) ∧
      ∀ i j, (i < j → φ.value h (Sum.elim (x i) (y j)) ≤ γ) ∧
        (j < i → γ + δ ≤ φ.value h (Sum.elim (x i) (y j)))

/-- The formula `φ(x, y)` is **stable** in the theory `GVF_e` of the globally valued fields with
Archimedean error at most `e` [S, Definition 2.2]: for all `R` and `δ > 0` there is a number `n`
such that no model of `GVF_e` contains an ordered table of size `n` with the gap `δ` and elements of
height at most `R`. -/
def IsStable (e : ℝ) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) : Prop :=
  ∀ R δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    ¬ HasOrderedTable h φ R δ n

/-- Stability in the class of **existentially closed** models of `GVF_e` [S, Definition 2.2].
The bound `n` may depend on `e`, `φ`, `R` and `δ`. It works in every such model for every `γ`. -/
def IsStableInEC (e : ℝ) {k l : ℕ} (φ : Formula (Fin k ⊕ Fin l)) : Prop :=
  ∀ R δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    IsExistentiallyClosed e h → ¬ HasOrderedTable h φ R δ n

end GVF

namespace P0160

/-- **All formulas are stable in existentially closed globally valued fields** [S, Theorem 1.1].
Here `e` is a nonnegative bound for the Archimedean error. The formula `φ(x, y)` may have
quantifiers, and the tuples of variables `x` and `y` may have arbitrary finite lengths. -/
theorem gvf_existentiallyClosed_stable (e : ℝ) (he : 0 ≤ e) {k l : ℕ}
    (φ : GVF.Formula (Fin k ⊕ Fin l)) : GVF.IsStableInEC.{u} e φ := by
  sorry

/-- **All formulas without quantifiers are stable in the theory of globally valued fields** [S,
Corollary 1.2]. Here `φ(x, y)` is a formula in the language of globally valued fields, `x` and `y`
are tuples of variables, and `e` is an arbitrary bound for the Archimedean error. -/
theorem gvf_quantifierFree_stable (e : ℝ) {k l : ℕ} (φ : GVF.Formula (Fin k ⊕ Fin l))
    (hφ : φ.IsQuantifierFree) : GVF.IsStable.{u} e φ := by
  sorry

end P0160
