module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.Perm.Sign

/-!
# The model companion of globally valued fields

**The question.** A *globally valued field* is a field with a height on its finite tuples that
satisfies a product formula. Examples are the field of algebraic numbers with the Weil height, and
the algebraic closure of a field of rational functions. For every real number `e ≥ 0` the globally
valued fields with Archimedean error at most `e` are the models of a theory `GVF_e` in unbounded
continuous logic. I. Ben Yaacov, P. Destic, E. Hrushovski and M. Szachniewicz, *Globally valued
fields: foundations*, arXiv:2409.04570v2, cited here as [BDHS], state the following conjecture
(Conjecture 1.4, and again Conjecture 12.7):

*The theory `GVF_e` has a model companion, for every Archimedean error `e ≥ 0`.*

It asks whether the existentially closed globally valued fields can be described by axioms.
Intuitively, these are the globally valued fields in which all polynomial equations together with
inequalities for heights have a solution if they have one in an extension. The authors call this "a
very important question for the development of globally valued fields" and write that an affirmative
answer "would pave the way for the use of model theoretic methods in studying heights" (p. 48). The
following examples were known to be existentially closed: the algebraic closure of `k(t)` for a
field `k`, with the height `0` on `k` and any positive height of `t` (I. Ben Yaacov and E.
Hrushovski, arXiv:2212.07269v1, Theorem 2.1), and the field of algebraic numbers with the Weil
height (M. Szachniewicz, arXiv:2306.06275v1, Theorem 3.2.15).

**The answer is yes.** This is the first theorem of this file. The next two describe the models of
the model companion. The others are the rest of Theorem 1.7, as far as it is proved here, and two
theorems on the growth of the defects.

* `P0102.gvf_has_model_companion`: the conjecture. To understand it, read the file up to this
  theorem.
* `P0102.gvf_models_companion_iff`: the models of the model companion are the existentially closed
  models of `GVF_e`. This is a general fact on model companions (compare Lemma 12.6).
* `P0102.gvf_existentially_closed_tfae`: a globally valued field is existentially closed if and only
  if it is algebraically closed, contains an element of positive height, and has small bases: every
  subspace of dimension `r` of a space `K ^ m` has a basis whose heights have a sum that exceeds the
  height of the subspace by not much more than `ρ r log r`, where `ρ = ht(2) / log 2`. A condition
  on systems of linear equations is equivalent to this, too.
* `P0102.gvf_models_axioms_iff`, `P0102.gvf_axioms_isModelCompanion` and
  `P0102.gvf_existentially_closed_iff_satisfiesB`: the model companion is given by an explicit list
  `Σ` of sentences, which say that the field is algebraically closed, contains an element of
  positive height, and satisfies the bound `ρ r log r` for the ranks `r = 2 ^ k`.
* `P0102.gvf_standardTheory_isModelCompanion_iff` and
  `P0102.gvf_standardTheory_zero_isModelCompanion`: the common theory `T*_e` of the standard fields.
  For `e = 0` it is a model companion of `GVF_0`. For `e > 0` it is one if and only if the field of
  algebraic numbers has small bases with the bound `ρ r log r`; this bound is a theorem of the
  arithmetic of number fields, which is not formalized here.
* `P0102.gvf_standard_height_unique`: the heights of the standard fields are unique.
* `P0102.gvf_propertyU_of_slowGrowth`: property (U), for fields whose defects have slow growth.
* `P0102.gvf_existentially_closed_tfae_growth`: existential closedness can be read off from the
  growth of the defects.

The theorems are in the paper *Linear criteria for existential closedness and the model companion of
globally valued fields*, hexagon:2612.11326v1, cited here as [P]. The third one is Theorem 1.5, and
the first two are a part of Theorem 1.7. The next six are Theorem 1.7 with Proposition 6.4, Appendix
B and the heights of Example 1.2, and the last two are Theorem 5.14 and Corollary 6.6. Theorem
1.7(a) says that `T*_e` is the model companion for every `e ≥ 0`. In this file this is proved for
`e = 0`. For `e > 0` it is reduced to the bound for the bases over the field of algebraic numbers
[P, Proposition 2.8], and this reduction is an equivalence.

## Conventions

* The numbers in the explanations below are those of [BDHS], if no other source is named.
* All structures are globally valued fields. In [BDHS, Section 11] the structures for the language
  of globally valued fields are more general, and `GVF_e` is a set of sentences (Definition 11.8).
  Its models are the globally valued fields with Archimedean error at most `e`. By Lemma 12.6 all
  models of a model companion of `GVF_e` are models of `GVF_e`. So a model companion is given by
  `GVF_e` and a set `T` of further sentences, and its models are the globally valued fields with
  Archimedean error at most `e` in which all sentences of `T` have the value `0`. `Solution.lean`
  contains a proof that the first theorem is equivalent to the statement for the general structures.
* The height of the tuple `0` is `-1` and not `-∞`, because the values in continuous logic are real
  numbers. This is the convention of Example 11.4. The empty tuple is allowed, and its height is
  `-1`, too.
* The terms of the language are the polynomials with coefficients in `ℕ`, because the language has
  the symbols `+`, `·`, `0` and `1`.

## How to read the signs of Lean

* `K : Type u` with `[Field K]` is a field. The letter `u`, which also stands in `.{u}`, is a
  parameter of Lean for the size of the fields, and the theorems hold for every `u`. The definitions
  speak of extensions `L` of `K` with the same `u`. By the theorem of Löwenheim and Skolem this is
  no restriction.
* `ι : Type` is a set, and `[Finite ι]` says that it is finite. A tuple of elements of `K` is a map
  `x : ι → K`. Its indices are the elements of `ι`, for example of `Fin n = {0, …, n - 1}`. The
  tuple `![a, b]` is `(a, b)`. `α ⊕ β` is the disjoint union of two sets, and `Sum.elim x y` is the
  concatenation of the tuples `x` and `y`. `ι × κ` is the set of all pairs, and `κ ≃ ι` is the set
  of all bijections.
* `f : K →+* L` is a homomorphism of fields, and `f ∘ x` is the tuple of the images `f (x i)`.
* `MvPolynomial α ℕ` is the set of all polynomials with coefficients in `ℕ` and with the variables
  `α`, and `aeval x p` is the value of `p` at the tuple `x : α → K`.
* `C(ι → ℝ, ℝ)` is the set of all continuous functions of a tuple of real numbers, and `C_c(ℝ, ℝ)`
  is the set of all continuous functions with compact support. `⨆` is the supremum, and `⨅` is the
  infimum.
* `D : Matrix (Fin m) (Fin n) K` is a matrix with `m` rows and `n` columns, `D.map f` is the matrix
  of the images, and `D.mulVec x` is the product `D x`. `(Matrix.of fun i j => a i j).det` is the
  determinant of the matrix with the entries `a i j`.
* `Empty` is the empty set, so `T : Set (Formula Empty)` is a set of formulas without free
  variables. A definition that ends with `Prop` is a condition.
* `Submodule K (Fin m → K)` is the set of all subspaces of `K ^ m`, and
  `u : Module.Basis (Fin r) K W` is a basis of `W` with the `r` elements `u j`.
* `IsAlgClosed K` says that `K` is algebraically closed, `Real.log` is the natural logarithm, and
  `List.TFAE [A, B, C, D]` says that the conditions `A`, `B`, `C` and `D` are equivalent.
* `Option α` is the set `α` with one more element `none`; the other elements are written `some a`.
  `.inl` and `.inr` are the inclusions of two sets in their disjoint union, and `Fin.addCases`
  distinguishes the first `r` from the last `n` indices.
* `Equiv.Perm (Fin r)` is the set of all permutations of `r` elements, `Equiv.Perm.sign` is the
  sign, and `s.orderEmbOfFin _ i` is the `i`-th element of the finite set `s` in increasing order.
* `X a` is the variable `a` as a polynomial. `eval x p` is the value of a polynomial `p` over `K` at
  a tuple `x` in `K`, and `eval₂ f z p` is its value at a tuple `z` in `L`, where `f : K →+* L` is
  applied to the coefficients.
* `ZMod p` is the field `𝔽_p`, `RatFunc k` is the field `k(t)`, `RatFunc.X` is `t`,
  `AlgebraicClosure k` is an algebraic closure of `k`, and `algebraMap` is the inclusion of a field
  in an extension.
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
Definition 12.5. In other words, `L` is an extension of `K` [P, Section 1.2]. -/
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

/-- A **sentence** is a formula without free variables (Definition 11.5). `K` is a **model** of a
set `T` of sentences if all of them have the value `0` in `K` (Definition 11.6). -/
def Models (h : TupleFun K) (T : Set (Formula Empty)) : Prop := ∀ σ ∈ T, σ.value h Empty.elim = 0

/-! ### The model companion -/

/-- The theory `GVF_e ∪ T` is a **model companion** of `GVF_e` (Definitions 12.3 and 12.5). This
means: its models are models of `GVF_e`; every model of `GVF_e` embeds into one of its models; and
every embedding `f : K → L` between two of its models is *elementary*, that is, it preserves the
values of all formulas. -/
def IsModelCompanion (e : ℝ) (T : Set (Formula Empty)) : Prop :=
  (∀ (K : Type u) [Field K] (h : TupleFun K), IsGlobalHeight e h →
    ∃ (L : Type u) (_ : Field L) (h' : TupleFun L) (f : K →+* L),
      IsGlobalHeight e h' ∧ Models h' T ∧ IsEmbedding h h' f) ∧
  ∀ (K L : Type u) [Field K] [Field L] (h : TupleFun K) (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h → IsGlobalHeight e h' → Models h T → Models h' T → IsEmbedding h h' f →
      ∀ (α : Type) [Finite α] (φ : Formula α) (x : α → K), φ.value h' (f ∘ x) = φ.value h x

end GVF

namespace P0102

/-- **The conjecture of Ben Yaacov, Destic, Hrushovski and Szachniewicz** (Conjectures 1.4 and
12.7). The theory `GVF_e` has a model companion, for every real number `e ≥ 0`. -/
theorem gvf_has_model_companion (e : ℝ) (he : 0 ≤ e) :
    ∃ T : Set (GVF.Formula Empty), GVF.IsModelCompanion.{u} e T := by
  sorry

end P0102

/-! ### The models of the model companion -/

namespace GVF

variable {K : Type u} [Field K]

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

/-- The model `K` of `GVF_e` is *existentially closed for systems of linear equations*: Let `L` be
an extension of `K` that is a model of `GVF_e`, and let `D x = b` be a system of linear equations
over `K` with `b ≠ 0`. For every solution `x` in `L` and every `ε > 0` there is a solution `y` in
`K` with `h(y) < h(x) + ε`. This is condition (2) of [P, Theorem 1.5]. There it is an equation
between the infima of the heights of the solutions in `K` and in `L`. -/
def IsExistentiallyClosedForLinearSystems (e : ℝ) (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (f : K →+* L),
    IsGlobalHeight e h' → IsEmbedding h h' f →
      ∀ (m n : ℕ) (D : Matrix (Fin m) (Fin n) K) (b : Fin m → K), b ≠ 0 →
        ∀ x : Fin n → L, (D.map f).mulVec x = f ∘ b → ∀ ε : ℝ, 0 < ε →
          ∃ y : Fin n → K, D.mulVec y = b ∧ h y < h' x + ε

/-- The *Plücker height* `h(W)` of the subspace `W` of `K ^ m` with the basis `v₁, …, vᵣ` [P,
Definition 1.4(a)]: the height of the tuple of all minors of size `r` of the matrix with the columns
`vⱼ`. It does not depend on the basis. The minors are indexed here by all maps `s` from the columns
to the rows. So some of them are repeated and some are `0`, and this does not change the height. -/
noncomputable def pluckerHeight (h : TupleFun K) {m r : ℕ} (v : Fin r → Fin m → K) : ℝ :=
  h fun s : Fin r → Fin m => (Matrix.of fun i j => v j (s i)).det

/-- Every subspace `W` of dimension `r` of a space `K ^ m` has, for every `ε > 0`, a basis whose
heights add up to at most `h(W) + c + ε`. (If `c ≥ 0`, then this says that the *defect* of `K` in
rank `r` is at most `c` [P, Definition 1.4(b)].) -/
def HasSmallBases (h : TupleFun K) (r : ℕ) (c : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Submodule K (Fin m → K)) (v : Module.Basis (Fin r) K W) (ε : ℝ), 0 < ε →
    ∃ u : Module.Basis (Fin r) K W,
      ∑ j, h (u j : Fin m → K) ≤ pluckerHeight h (fun j => (v j : Fin m → K)) + c + ε

end GVF

namespace P0102

variable {K : Type u} [Field K]

/-- **The models of the model companion** (compare Lemma 12.6 and [P, Theorem 1.7(b)]). Let
`GVF_e ∪ T` be a model companion of `GVF_e`. Its models are the existentially closed models of
`GVF_e`. -/
theorem gvf_models_companion_iff (e : ℝ) (T : Set (GVF.Formula Empty))
    (hT : GVF.IsModelCompanion.{u} e T) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    GVF.Models h T ↔ GVF.IsExistentiallyClosed e h := by
  sorry

/-- **The linear criterion** [P, Theorem 1.5]. Let `K` be a model of `GVF_e`. The following four
conditions are equivalent. The conditions 2, 3 and 4 contain the condition that `K` is algebraically
closed and that it contains an element of positive height. In [P, Theorem 1.5] this is a hypothesis
on `K`; by [P, Lemma 2.3] all existentially closed models of `GVF_e` satisfy it.

1. `K` is existentially closed.
2. `K` is existentially closed for systems of linear equations.
3. There is a number `C` such that for all `r ≥ 1` every subspace `W` of dimension `r` has, for
   every `ε > 0`, a basis whose heights add up to at most `h(W) + C r log (r + 1) + ε`.
4. For all `r ≥ 1` every subspace `W` of dimension `r` has, for every `ε > 0`, a basis whose heights
   add up to at most `h(W) + ρ r log r + ε`, where `ρ = ht(2) / log 2`. -/
theorem gvf_existentially_closed_tfae (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    List.TFAE [
      GVF.IsExistentiallyClosed e h,
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ GVF.IsExistentiallyClosedForLinearSystems e h,
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
        ∃ C : ℝ, ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (C * r * Real.log (r + 1)),
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧
        ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] := by
  sorry

end P0102

/-! ### The axioms of the model companion -/

namespace GVF

variable {K : Type u} [Field K]

/-- The matrix `X` of [P, Definition 1.6]: the identity matrix of size `r` above the matrix `B`. It
has `r + n` rows, where `n` is the number of rows of `B`. -/
def stack {R : Type*} [Zero R] [One R] {r n : ℕ} (B : Matrix (Fin n) (Fin r) R) :
    Matrix (Fin (r + n)) (Fin r) R :=
  Matrix.of fun i j => Fin.addCases (fun i' => if i' = j then 1 else 0) (fun i' => B i' j) i

/-- The condition `(B_{k,m})` of [P, Definition 1.6] for `r = 2 ^ k` and `m = r + n`: for every
matrix `B` over `K` with `n` rows and `r` columns, and for the matrix `X` with the identity matrix
above `B`, the infimum of the numbers `∑ⱼ h((X C)ⱼ)` over all invertible matrices `C` is at most
`h(∧ʳ X) + k r ht(2)`. Here `(X C)ⱼ` is the `j`-th column of `X C`, and `h(∧ʳ X)` is the height of
the tuple of all minors of size `r` of `X`. The columns of the matrices `X C` are the bases of the
column space of `X`. -/
def SatisfiesB (h : TupleFun K) (k n : ℕ) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin (2 ^ k)) K) (ε : ℝ), 0 < ε →
    ∃ C : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) K, C.det ≠ 0 ∧
      ∑ j, h (fun i => (stack B * C) i j) ≤
        pluckerHeight h (fun j i => stack B i j) + k * 2 ^ k * ht h 2 + ε

/-- The function `φ_R` of [P, Appendix B]: it is `1` on `[0, R]`, linear on `[R, R + 1]` and `0` on
`[R + 1, ∞)`. (Only its values on `[0, ∞)` matter.) -/
noncomputable def cut (R : ℕ) : C_c(ℝ, ℝ) where
  toFun t := max 0 (min 1 (R + 1 - |t|))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -((R : ℝ) + 1)) (b := R + 1)) fun t ht => ?_
    have h : (R : ℝ) + 1 < |t| := by
      rw [Set.mem_Icc, ← abs_le, not_le] at ht
      exact ht
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The term `x ^ n + a_{n-1} x ^ (n-1) + ⋯ + a_0` in the variables `a` and `x`. -/
noncomputable def monic (n : ℕ) : MvPolynomial ((Empty ⊕ Fin n) ⊕ Fin 1) ℕ :=
  X (.inr 0) ^ n + ∑ i : Fin n, X (.inl (.inr i)) * X (.inr 0) ^ (i : ℕ)

/-- The sentence `α_{n,L}` of [P, Appendix B]:
`sup_a φ_L(ht a) φ_L(ht 2) (1 - sup_x φ_{2n(L+1)}(ht x) [p_a(x) = 0])`. The formula `[p = q]` is
`1 - [p ≠ q]`, and `[p ≠ q]` is the atomic formula for the equation, which has the value `0` if the
equation holds. -/
noncomputable def alpha (n L : ℕ) : Formula Empty :=
  .sup (Fin n) (cut L) <| .conn (ι := Fin 2) ⟨fun v => cut L (v 0) * (1 - v 1), by fun_prop⟩
    ![.height ![1, 1 + 1],
      .sup (Fin 1) (cut (2 * n * (L + 1))) <|
        .conn (ι := Fin 1) ⟨fun v => 1 - v 0, by fun_prop⟩ ![.eq (monic n) 0]]

/-- The sentence `ι` of [P, Appendix B]: `1 - sup_x φ_2(ht x) (1 - min {1, |ht x - 1|})`. -/
noncomputable def iota : Formula Empty :=
  .conn (ι := Fin 1) ⟨fun v => 1 - v 0, by fun_prop⟩
    ![.sup (Fin 1) (cut 2) <| .conn (ι := Fin 1) ⟨fun v => 1 - min 1 |v 0 - 1|, by fun_prop⟩
      ![.height ![1, X (.inr 0)]]]

/-- The term `det_z` of [P, Appendix B] for a square matrix of terms: the Leibniz formula for the
determinant, in which every sign `-1` is replaced by the factor `z`. -/
noncomputable def detZ {σ : Type} {r : ℕ} (z : MvPolynomial σ ℕ)
    (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℕ)) : MvPolynomial σ ℕ :=
  ∑ τ : Equiv.Perm (Fin r), (if Equiv.Perm.sign τ = 1 then 1 else z) * ∏ i, M (τ i) i

/-- The variables of the sentences `β`: the entries of `B`, and `none` for the variable `z`. -/
abbrev BVar (r n : ℕ) : Type := Option (Fin n × Fin r)

/-- The variables of the formulas `E`: those of `BVar`, and the entries of `C`. -/
abbrev BCVar (r n : ℕ) : Type := (Empty ⊕ BVar r n) ⊕ (Fin r × Fin r)

/-- The formula `E(B, C, z) = max {0, ∑ⱼ h((X C)ⱼ) - h(∧ʳ_z X) - k r ht(2)}` of [P, Appendix B],
where `r = 2 ^ k`, `X` is the matrix with the identity matrix above the matrix `B` of variables, and
`∧ʳ_z X` is the tuple of the terms `det_z` of all submatrices of `X` with `r` rows. These
submatrices are given by the sets `s` of `r` rows. -/
noncomputable def betaE (k n : ℕ) : Formula (BCVar (2 ^ k) n) :=
  let B : Matrix (Fin n) (Fin (2 ^ k)) (MvPolynomial (BCVar (2 ^ k) n) ℕ) :=
    Matrix.of fun i j => X (.inl (.inr (some (i, j))))
  let C : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) (MvPolynomial (BCVar (2 ^ k) n) ℕ) :=
    Matrix.of fun l j => X (.inr (l, j))
  .conn (ι := Option (Option (Fin (2 ^ k))))
    ⟨fun v => max 0 (∑ j, v (some (some j)) - v (some none) - k * 2 ^ k * v none), by fun_prop⟩
    fun
    | some (some j) => .height fun i => (stack B * C) i j
    | some none => .height fun s : {s : Finset (Fin (2 ^ k + n)) // s.card = 2 ^ k} =>
        detZ (X (.inl (.inr none))) (Matrix.of fun i l => stack B (s.1.orderEmbOfFin s.2 i) l)
    | none => .height ![1, 1 + 1]

/-- The formula `P_L(B, z) = sup_C φ_J(ht C) [det_z C ≠ 0] (1 - min {1, E(B, C, z)})` of
[P, Appendix B], with `J = (m r + r² + k r)(L + 1) + 1` for `r = 2 ^ k` and `m = r + n`. -/
noncomputable def betaP (k n L : ℕ) : Formula (Empty ⊕ BVar (2 ^ k) n) :=
  .sup (Fin (2 ^ k) × Fin (2 ^ k))
    (cut (((2 ^ k + n) * 2 ^ k + (2 ^ k) ^ 2 + k * 2 ^ k) * (L + 1) + 1)) <|
    .conn (ι := Fin 2) ⟨fun v => v 0 * (1 - min 1 (v 1)), by fun_prop⟩
      ![.eq (detZ (X (.inl (.inr none))) (Matrix.of fun l j => X (.inr (l, j)))) 0, betaE k n]

/-- The sentence `β_{k,m,L}` of [P, Appendix B] for `m = 2 ^ k + n`:
`sup_{B,z} φ_L(ht (B, z)) φ_L(ht 2) [z + 1 = 0] (1 - P_L(B, z))`. -/
noncomputable def beta (k n L : ℕ) : Formula Empty :=
  .sup (BVar (2 ^ k) n) (cut L) <|
    .conn (ι := Fin 3) ⟨fun v => cut L (v 0) * (1 - v 1) * (1 - v 2), by fun_prop⟩
      ![.height ![1, 1 + 1], .eq (X (.inr none) + 1) 0, betaP k n L]

/-- The set `Σ` of sentences of [P, Proposition 6.4 and Appendix B]: the sentences `α_{n,L}`, `ι`
and `β_{k,m,L}` for all integers `n, L ≥ 1`, `k ≥ 0` and `m ≥ 2 ^ k`. -/
def axioms : Set (Formula Empty) :=
  {σ | (∃ n L : ℕ, 1 ≤ n ∧ 1 ≤ L ∧ σ = alpha n L) ∨ σ = iota ∨
    ∃ k n L : ℕ, 1 ≤ L ∧ σ = beta k n L}

/-! ### The standard fields -/

/-- The theory `T*_e` of [P, Theorem 1.7]: the set of all sentences that have the value `0` in
every standard field [P, Example 1.2]. The standard fields are

* for every prime number `p` the algebraic closure of `𝔽_p(t)` with the global height for which `t`
  has the height `1`;
* the field of algebraic numbers with the global heights for which `0 < ht(2) ≤ e`. These are the
  multiples `a` times the Weil height with `a > 0` and `a log 2 ≤ e`.

A global height on these fields is determined by the height of `t` and by the height of `2`. So
for every `p` the first condition is about one height, and the second one is about one height for
every possible value of `ht(2)`. -/
def standardTheory (e : ℝ) : Set (Formula Empty) :=
  {σ | (∀ (p : ℕ) [Fact p.Prime] (h : TupleFun (AlgebraicClosure (RatFunc (ZMod p)))),
      IsGlobalHeight e h → ht h (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) = 1 →
        σ.value h Empty.elim = 0) ∧
    ∀ h : TupleFun (AlgebraicClosure ℚ), IsGlobalHeight e h → 0 < ht h 2 →
      σ.value h Empty.elim = 0}

/-! ### Property (U) and the growth of the defects -/

/-- The defects of `K` have *slow growth* [P, Definition 1.4(c)]: for every `κ > 0` there are
infinitely many ranks `r` in which the defect of `K` is at most `r ^ (1 + κ)`. -/
def HasSlowGrowth (h : TupleFun K) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ r₀ : ℕ, ∃ r : ℕ, r₀ ≤ r ∧ HasSmallBases h r ((r : ℝ) ^ (1 + κ))

/-- *Property (U)* [P, Definition 3.6]: the height of a tuple of functions on a variety over `K`,
for a given extension of the height of `K` to the function field, is approximated from above by the
heights of its values at the points over `K`.

Here the variety `X` is given by a point `z` of an extension `L` of `K`: `X` is the locus of `z`
over `K`, its function field is `K(z)`, and the height of `L` gives the height `ℓ` on `K(z)`. The
tuple `B` consists of polynomials over `K`, which are functions on `X`, and the open subset `V` is
the set of the points at which `g` does not vanish. For every `ε > 0` there is a point `x` of `X`
over `K` with `g(x) ≠ 0`, `B(x) ≠ 0` and `h(B(x)) < ℓ(B) + ε`. (A tuple of elements of `K(X)` and a
tuple of polynomials differ by a common denominator, which changes neither `ℓ(B)` nor `h(B(x))`.)
-/
def HasPropertyU (h : TupleFun K) : Prop :=
  ∀ (L : Type u) [Field L] (h' : TupleFun L) (e' : ℝ) (f : K →+* L),
    IsGlobalHeight e' h' → IsEmbedding h h' f →
      ∀ (q n : ℕ) (z : Fin q → L) (B : Fin n → MvPolynomial (Fin q) K)
        (g : MvPolynomial (Fin q) K) (ε : ℝ), 0 < ε → eval₂ f z g ≠ 0 →
        (∃ i, eval₂ f z (B i) ≠ 0) →
          ∃ x : Fin q → K, (∀ p : MvPolynomial (Fin q) K, eval₂ f z p = 0 → eval x p = 0) ∧
            eval x g ≠ 0 ∧ (∃ i, eval x (B i) ≠ 0) ∧
              h (fun i => eval x (B i)) < h' (fun i => eval₂ f z (B i)) + ε

end GVF

namespace P0102

variable {K : Type u} [Field K]

/-- **The axioms as sentences** [P, Proposition 6.4]. A model `K` of `GVF_e` gives all sentences of
`Σ` the value `0` if and only if it is algebraically closed, contains an element of positive height
and satisfies the conditions `(B_{k,m})` for all `k ≥ 0` and `m ≥ 2 ^ k`. -/
theorem gvf_models_axioms_iff (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h) :
    GVF.Models h GVF.axioms ↔
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ ∀ k n : ℕ, GVF.SatisfiesB h k n := by
  sorry

/-- **The explicit axioms of the model companion** [P, Theorem 1.7(c)]. For every real number
`e ≥ 0` the theory `GVF_e ∪ Σ` is a model companion of `GVF_e`. -/
theorem gvf_axioms_isModelCompanion (e : ℝ) (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e GVF.axioms := by
  sorry

/-- **The existentially closed models** [P, Theorem 1.7(b)]. A model `K` of `GVF_e` is existentially
closed if and only if it is algebraically closed, contains an element of positive height and
satisfies the conditions `(B_{k,m})` for all `k ≥ 0` and `m ≥ 2 ^ k`. -/
theorem gvf_existentially_closed_iff_satisfiesB (e : ℝ) (h : GVF.TupleFun K)
    (hK : GVF.IsGlobalHeight e h) :
    GVF.IsExistentiallyClosed e h ↔
      IsAlgClosed K ∧ (∃ c, 0 < GVF.ht h c) ∧ ∀ k n : ℕ, GVF.SatisfiesB h k n := by
  sorry

/-- **The common theory of the standard fields** [P, Theorem 1.7(a)], as far as it does not depend
on the arithmetic of number fields. Let `e ≥ 0`. The theory `T*_e` is a model companion of `GVF_e`
if and only if the field of algebraic numbers has small bases for every multiple of the Weil height
with `ht(2) ≤ e`: every subspace of dimension `r` has, for every `ε > 0`, a basis whose heights add
up to at most `h(W) + ρ r log r + ε`, where `ρ = ht(2) / log 2`. This bound for the algebraic
numbers is [P, Proposition 2.8]; its proof in [P, Appendix A] rests on a theorem of S. Zhang on
successive minima, and it is not formalized here. -/
theorem gvf_standardTheory_isModelCompanion_iff (e : ℝ) (he : 0 ≤ e) :
    GVF.IsModelCompanion.{u} e (GVF.standardTheory e) ↔
      ∀ h : GVF.TupleFun (AlgebraicClosure ℚ), GVF.IsGlobalHeight e h → 0 < GVF.ht h 2 →
        ∀ r : ℕ, 1 ≤ r →
          GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r) := by
  sorry

/-- **The common theory of the standard fields for `e = 0`** [P, Theorem 1.7(a)]. The common theory
`T*_0` of the algebraic closures of the fields `𝔽_p(t)` is a model companion of `GVF_0`. -/
theorem gvf_standardTheory_zero_isModelCompanion :
    GVF.IsModelCompanion.{u} 0 (GVF.standardTheory 0) := by
  sorry

/-- **The heights of the standard fields are unique.** A global height on the algebraic closure of
`𝔽_p(t)` is determined by the height of `t`, and a global height on the field of algebraic numbers
is determined by the height of `2` (compare Lemmas 10.1 and 10.2). -/
theorem gvf_standard_height_unique :
    (∀ (p : ℕ) [Fact p.Prime] (e e' : ℝ)
      (h h' : GVF.TupleFun (AlgebraicClosure (RatFunc (ZMod p)))),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' →
      GVF.ht h (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) =
        GVF.ht h' (algebraMap (RatFunc (ZMod p)) _ RatFunc.X) → h = h') ∧
    ∀ (e e' : ℝ) (h h' : GVF.TupleFun (AlgebraicClosure ℚ)),
      GVF.IsGlobalHeight e h → GVF.IsGlobalHeight e' h' → GVF.ht h 2 = GVF.ht h' 2 → h = h' := by
  sorry

/-- **Property (U)** [P, Theorem 5.14]. An algebraically closed globally valued field with an
element of positive height whose defects have slow growth satisfies property (U). In [P] the field
is countable; this is not needed. -/
theorem gvf_propertyU_of_slowGrowth (e : ℝ) (h : GVF.TupleFun K) (hK : GVF.IsGlobalHeight e h)
    [IsAlgClosed K] (hpos : ∃ c, 0 < GVF.ht h c) (hslow : GVF.HasSlowGrowth h) :
    GVF.HasPropertyU h := by
  sorry

/-- **The growth of the defects** [P, Corollary 6.6]. Let `K` be an algebraically closed model of
`GVF_e` that contains an element of positive height. The following are equivalent.

1. `K` is existentially closed.
2. For every `κ > 0` there are infinitely many ranks `r` in which the defect of `K` is at most
   `r ^ (1 + κ)`.
3. For all `r ≥ 1` the defect of `K` in the rank `r` is at most `ρ r log r`, where
   `ρ = ht(2) / log 2`. -/
theorem gvf_existentially_closed_tfae_growth (e : ℝ) (h : GVF.TupleFun K)
    (hK : GVF.IsGlobalHeight e h) [IsAlgClosed K] (hpos : ∃ c, 0 < GVF.ht h c) :
    List.TFAE [
      GVF.IsExistentiallyClosed e h,
      GVF.HasSlowGrowth h,
      ∀ r : ℕ, 1 ≤ r → GVF.HasSmallBases h r (GVF.ht h 2 / Real.log 2 * r * Real.log r)] := by
  sorry

end P0102
