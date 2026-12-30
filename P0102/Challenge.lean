module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Finite.Sum
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.ContinuousMap.CompactlySupported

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

**The answer is yes.** This is the first theorem of this file. The other two describe the models of
the model companion.

* `P0102.gvf_has_model_companion`: the conjecture. To understand it, read the file up to this
  theorem.
* `P0102.gvf_models_companion_iff`: the models of the model companion are the existentially closed
  models of `GVF_e`. This is a general fact on model companions (compare Lemma 12.6).
* `P0102.gvf_existentially_closed_tfae`: a globally valued field is existentially closed if and only
  if it is algebraically closed, contains an element of positive height, and has small bases: every
  subspace of dimension `r` of a space `K ^ m` has a basis whose heights have a sum that exceeds the
  height of the subspace by not much more than `ρ r log r`, where `ρ = ht(2) / log 2`. A condition
  on systems of linear equations is equivalent to this, too.

The theorems are in the paper *Linear criteria for existential closedness and the model companion of
globally valued fields*, hexagon:2612.11326v1, cited here as [P]: the third one is Theorem 1.5, and
the other two are a part of Theorem 1.7. Theorem 1.7 also describes the model companion as the
common theory of certain fields and by an explicit list of sentences. This is not a part of this
file.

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
