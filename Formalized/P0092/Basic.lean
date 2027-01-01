module

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Types.Defs

/-!
# P0092: the notions of the question, and logarithms

This file contains the definitions that are needed to state Friedman's question on the order types
of the nonstandard models of Peano arithmetic, and two notions that connect the parts of the proof.

* `P0092.Lₐ` is the language `{0, 1, +, ·, ≤}` of arithmetic. Peano arithmetic is PaperLib's
  `FirstOrder.Arithmetic.peanoTheory`: the axioms of discretely ordered commutative semirings in
  which `x ≤ y` means `∃ z, x + z = y`, and the induction axiom for every formula of this language,
  with parameters.
* `P0092.Nonstandard M`: the structure `M` is not isomorphic to `ℕ`. For models of Peano arithmetic
  this means that some element of `M` is larger than all numerals (`P0092.nonstandard_iff`).
* `P0092.orderTypes T` is the class `𝒪_T` of the order types of all nonstandard models of `T`. The
  order types are those of Mathlib (`OrderType`), that is, linear orders up to isomorphism.
* `P0092.IntervalEmb U V`: the interval `[0, U)` embeds in the interval `[0, V)` as an order.
* `P0092.IsLog B y r`: the real number `r` is the standard part of `log y / log B`.

The structure of an ordered semiring on a model of Peano arithmetic is taken from PaperLib. It is an
instance in the namespace `P0092`. Its priority is low, so that `ℕ`, which is also a model of Peano
arithmetic, keeps its usual instances.
-/

@[expose] public section

open FirstOrder FirstOrder.Language FirstOrder.Arithmetic

universe u v

namespace P0092

/-- The language `{0, 1, +, ·, ≤}` of arithmetic. -/
abbrev Lₐ : Language := Language.arithmetic

/-! ### The question -/

/-- A structure `M` in the language of arithmetic is *nonstandard* if it is not isomorphic to the
structure `ℕ` of the natural numbers. -/
def Nonstandard (M : Type u) [Lₐ.Structure M] : Prop := IsEmpty (ℕ ≃[Lₐ] M)

/-- The order of the structure `M`, that is, the interpretation of the symbol `≤` in `M`, is
isomorphic to the linear order `α`. -/
def HasOrder (M : Type u) [Lₐ.Structure M] (α : Type v) [LinearOrder α] : Prop :=
  ∃ f : M ≃ α, ∀ x y : M, Structure.RelMap (leSymb : Lₐ.Relations 2) ![x, y] ↔ f x ≤ f y

/-- The class `𝒪_T` of the order types of the nonstandard models of `T`. -/
def orderTypes (T : Lₐ.Theory) : Set OrderType.{u} :=
  {o | ∃ (M : Type u) (_ : Lₐ.Structure M), M ⊨ T ∧ Nonstandard M ∧ HasOrder M o.ToType}

/-! ### The ordered semiring of a model of Peano arithmetic -/

attribute [scoped instance low] commSemiringOfPaMinus linearOrderOfPaMinus
  compatibleArithmeticOfPaMinus isStrictOrderedRingOfPaMinus canonicallyOrderedAddOfPaMinus
  succAddOrderOfPaMinus

section Models

variable {M : Type u} [Lₐ.Structure M] [M ⊨ paMinusTheory]

/-- The order of a model `M` of Peano arithmetic is isomorphic to `α` if and only if there is an
isomorphism of linear orders between `M` and `α`. -/
theorem hasOrder_iff {α : Type v} [LinearOrder α] : HasOrder M α ↔ Nonempty (M ≃o α) :=
  ⟨fun ⟨f, hf⟩ => ⟨⟨f, fun {x y} => (hf x y).symm⟩⟩,
    fun ⟨f⟩ => ⟨f.toEquiv, fun _ _ => f.map_rel_iff.symm⟩⟩

/-- A model of Peano arithmetic is nonstandard if and only if it has an element that is larger than
all numerals. -/
theorem nonstandard_iff : Nonstandard M ↔ ∃ c : M, ∀ n : ℕ, (n : M) < c := by
  rw [Nonstandard, ← not_nonempty_iff, nonempty_equiv_nat_iff_surjective_standardEmbedding]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := not_forall.1 h
    refine ⟨c, natCast_lt_of_notMem_range fun ⟨n, hn⟩ => hc ⟨n, ?_⟩⟩
    rw [standardEmbedding_apply, hn]
  · rintro ⟨c, hc⟩ h
    obtain ⟨n, hn⟩ := h c
    rw [standardEmbedding_apply] at hn
    exact (hc n).ne hn

end Models

/-- The axioms of Peano arithmetic are true in `ℕ`. -/
theorem peanoTheory_subset_completeTheory : peanoTheory ⊆ Lₐ.completeTheory ℕ := fun _ hφ =>
  Theory.realize_sentence_of_mem peanoTheory hφ

/-! ### Embeddings of intervals, and logarithms -/

/-- The interval `[0, U)` of `M` *embeds* in the interval `[0, V)` of `N`: there is a map that is
strictly increasing on the set of all elements below `U` and takes them to elements below `V`. If
`M` and `N` are models of Peano arithmetic, the map need not be definable. -/
def IntervalEmb {M : Type u} {N : Type v} [Preorder M] [Preorder N] (U : M) (V : N) : Prop :=
  ∃ f : M → N, StrictMonoOn f (Set.Iio U) ∧ Set.MapsTo f (Set.Iio U) (Set.Iio V)

/-- The real number `r` is the *logarithm* of `y` to the base `B`, up to an infinitesimal error.
This is expressed by standard powers of `B` and `y`: if `p / q < r`, then `B ^ p ≤ y ^ q`, and if
`r < p / q`, then `y ^ q ≤ B ^ p`. Without the condition `0 ≤ r`, all negative numbers would be
logarithms of `1`. -/
def IsLog {M : Type u} [Monoid M] [LE M] (B y : M) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ p q : ℕ, 0 < q →
    ((p : ℝ) / q < r → B ^ p ≤ y ^ q) ∧ (r < (p : ℝ) / q → y ^ q ≤ B ^ p)

end P0092
