module

public import Formalized.Common.GaugedLogic.Bound
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The language of globally valued fields

A globally valued field is a field `K` with functions `hₙ : Kⁿ → ℝ` for `n ≥ 1`, the heights, that
satisfy certain axioms. We follow Section 11 of I. Ben Yaacov, P. Destic, E. Hrushovski and
M. Szachniewicz, *Globally valued fields: foundations*, arXiv 2409.04570 (cited as [BDHS]), and
regard globally valued fields as structures of unbounded continuous logic; see
`Formalized.Common.GaugedLogic.Basic` for the logic.

## Main definitions

* `P0102.gvf`: the language of globally valued fields. It has the constants `0` and `1`, the binary
  function symbols `+` and `·`, and the predicate symbols `hₙ` of arity `n` for `n ≥ 1`. The gauge
  is denoted by `ht`.
* `P0102.moduli e`: the gauge moduli of these symbols for the Archimedean error `e`
  [BDHS, Example 11.4]: `0` for the constants, `2 r + e` for `+` and `·`, and `1 + n r` for `hₙ`.
* `P0102.IsGVF e M`: the axioms of globally valued fields with Archimedean error `e`
  [BDHS, Definition 11.8].

In this formalism the height of the tuple `0` is `-1`, because `-∞` is not a possible value. The
gauge of an element `x ≠ 0` is `h₂(x, 1)`, and the gauge of `0` is `0`; the latter follows from the
gauge modulus of the constant `0`.
-/

@[expose] public section

open FirstOrder GaugedLogic

universe w

namespace P0102

/-- The function symbols of the language of globally valued fields. -/
inductive Func : ℕ → Type
  | zero : Func 0
  | one : Func 0
  | add : Func 2
  | mul : Func 2

/-- The predicate symbols of the language of globally valued fields: a symbol `hₙ` of arity `n` for
every `n ≥ 1`. -/
inductive Pred : ℕ → Type
  | height (n : ℕ) [NeZero n] : Pred n

/-- The language of globally valued fields. -/
def gvf : Language.{0, 0} := ⟨Func, Pred⟩

/-- The gauge moduli of the language of globally valued fields for the Archimedean error `e`
[BDHS, Example 11.4]. -/
def moduli (e : ℝ) : Moduli gvf where
  func
    | .zero, _ => 0
    | .one, _ => 0
    | .add, r => 2 * r + e
    | .mul, r => 2 * r + e
  rel {n} _ r := 1 + n * r

instance : Nonempty (gvf.Functions 0) := ⟨Func.zero⟩

section Notation

variable {M : Type w} [Structure gvf M]

/-- The element `0` of a structure for the language of globally valued fields. -/
scoped instance (priority := low) instZero : Zero M := ⟨funMap (L := gvf) Func.zero ![]⟩

/-- The element `1` of a structure for the language of globally valued fields. -/
scoped instance (priority := low) instOne : One M := ⟨funMap (L := gvf) Func.one ![]⟩

/-- The addition of a structure for the language of globally valued fields. -/
scoped instance (priority := low) instAdd : Add M := ⟨fun x y => funMap (L := gvf) Func.add ![x, y]⟩

/-- The multiplication of a structure for the language of globally valued fields. -/
scoped instance (priority := low) instMul : Mul M := ⟨fun x y => funMap (L := gvf) Func.mul ![x, y]⟩

/-- The height `hₙ` of a structure for the language of globally valued fields, for `n ≥ 1`. -/
def height {n : ℕ} [NeZero n] (x : Fin n → M) : ℝ := relMap (L := gvf) (Pred.height n) x

/-- The gauge of a structure for the language of globally valued fields. -/
def ht (x : M) : ℝ := gauge gvf x

/-- The tensor product (Segre product) of two tuples: the tuple of all products `x i * y j`, in
lexicographic order. -/
def segre {R : Type*} [Mul R] {n m : ℕ} (x : Fin n → R) (y : Fin m → R) : Fin (n * m) → R :=
  fun k => x (finProdFinEquiv.symm k).1 * y (finProdFinEquiv.symm k).2

end Notation

/-- The axioms of globally valued fields with Archimedean error `e` [BDHS, Definition 11.8] for a
structure in the language of globally valued fields, in the naive sense. In the list in [BDHS] the
quantifier `∀*` means that the tuple is not `0`. -/
structure IsGVF (e : ℝ) (M : Type w) [Structure gvf M] : Prop where
  add_assoc : ∀ x y z : M, x + y + z = x + (y + z)
  add_comm : ∀ x y : M, x + y = y + x
  zero_add : ∀ x : M, 0 + x = x
  exists_neg : ∀ x : M, ∃ y, x + y = 0
  mul_assoc : ∀ x y z : M, x * y * z = x * (y * z)
  mul_comm : ∀ x y : M, x * y = y * x
  one_mul : ∀ x : M, 1 * x = x
  exists_inv : ∀ x : M, x ≠ 0 → ∃ y, x * y = 1
  left_distrib : ∀ x y z : M, x * (y + z) = x * y + x * z
  zero_ne_one : (0 : M) ≠ 1
  /-- The height is `-1` for the tuple `0` and only for this tuple. -/
  height_eq_neg_one_iff : ∀ {n : ℕ} [NeZero n] (x : Fin n → M), height x = -1 ↔ x = 0
  height_one_one : height ![(1 : M), 1] = 0
  /-- The Archimedean error is a bound for the height of `2`. -/
  height_two_one_le : height ![(1 + 1 : M), 1] ≤ e
  /-- The height does not depend on the order of the entries. -/
  height_comp_perm : ∀ {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (x : Fin n → M),
    height (x ∘ σ) = height x
  /-- The height is additive for tensor products. -/
  height_segre : ∀ {n m : ℕ} [NeZero n] [NeZero m] (x : Fin n → M) (y : Fin m → M),
    x ≠ 0 → y ≠ 0 → height (segre x y) = height x + height y
  /-- The height does not decrease if an entry is added. -/
  height_le_snoc : ∀ {n : ℕ} [NeZero n] (x : Fin n → M) (y : M),
    height x ≤ height (Fin.snoc x y : Fin (n + 1) → M)
  /-- The triangle inequality. -/
  height_add_le : ∀ {n : ℕ} [NeZero n] (x y : Fin n → M), x ≠ 0 → y ≠ 0 →
    height (x + y) ≤ height (Fin.append x y) + e
  height_single : ∀ x : M, x ≠ 0 → height ![x] = 0
  ht_eq : ∀ x : M, x ≠ 0 → ht x = height ![x, 1]

end P0102
