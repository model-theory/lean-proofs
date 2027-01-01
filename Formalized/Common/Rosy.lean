module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.ModelTheory.Satisfiability

/-!
# Rosy theories

A theory is rosy if its local thorn ranks are finite. This is the definition of A. Onshuus,
*Properties and consequences of thorn-independence*, J. Symb. Log. 71 (2006), 1–21. In version 2 of
the preprint arXiv:math/0205004 the rank is Definition 3.1, and rosy theories are defined at the
beginning of Section 4. See also C. Ealy and A. Onshuus, *Characterizing rosy theories*, J. Symb.
Log. 72 (2007), 919–940, where it is shown that `T` is rosy if and only if thorn-forking has local
character. In these papers formulas and parameters are taken from `T^eq`, that is, elements may be
imaginary. This file states the definition without introducing `T^eq` as a structure.

* `FirstOrder.Language.Formula.ImaginarySort`: the sort of `T^eq` that belongs to a formula
  `E(y, y')` which defines an equivalence relation. Its elements are the classes of tuples.
* `FirstOrder.Language.Formula.RealizeAt`: the formula `φ(x; y)` at a tuple `a` and an imaginary
  element `q` of this sort.
* `FirstOrder.Language.ThornRankGE`: the local thorn rank of a set of tuples is at least `n`.
* `FirstOrder.Language.Theory.IsRosy`: rosy theories.

As a test of the definition, `Formalized.Common.RosyExamples` shows that every simple theory is rosy
and that there is a complete theory that is not rosy.

## The local thorn rank

Let `Φ` be a finite set of formulas `φ(x; y)`, let `Ψ` be a finite set of formulas `ψ(z; y)`, and
let `k` be a number. For a set `X` of tuples the rank is at least `0` if `X` is not empty. It is at
least `n + 1` if there are `φ` in `Φ`, `ψ` in `Ψ` and parameters `c` such that
* the rank of `X ∩ φ(·; q)` is at least `n` for infinitely many `q` that satisfy `ψ(c; y)`;
* the formulas `φ(x; q)`, where `q` satisfies `ψ(c; y)`, are `k`-inconsistent: no `x` satisfies `k`
  of them.

Onshuus writes `Δ` and `Π` for `Φ` and `Ψ`, and `π(y; z)` for `ψ(z; y)`.

## Why this covers `T^eq`

* **The variable `y`** ranges over an arbitrary sort of `T^eq`, namely the quotient by `E`. A
  formula of `T^eq` in a tuple `x` of real variables and a variable `y` of this sort is equivalent
  to `φ.RealizeAt x y` for a formula `φ` of `L`. A finite tuple of imaginary elements is one element
  of the quotient by a product of equivalence relations.
* **One sort for all formulas.** Here all formulas in `Φ` and `Ψ` use the same sort for `y`. This
  agrees with the definition of Onshuus, where all formulas have the same tuple `y` of variables. It
  makes no difference if every formula may have a sort of its own, because a rank with several sorts
  is at most a rank of the kind used here: take the product of the finitely many sorts, and let the
  formulas `ψ(z; y)` fix, by additional parameters, the coordinates that do not occur in `φ(x; y)`.
* **The parameters `c`** may be taken to be real, because an imaginary parameter can be replaced by
  a representative. Onshuus also allows infinite tuples `z`, but only finitely many variables occur
  in the finitely many formulas `ψ(z; y)`.
* **The variable `x`** may be taken to be real. If `x` ranges over the quotient by a definable
  equivalence relation `F`, replace `X` and the sets defined by the formulas `φ(x; q)` by their
  preimages under the map `a ↦ a/F`. Then a set is empty if and only if its preimage is empty, and
  the same is true for the intersections of `k` of the sets. So the rank does not change.
* **The formula `x = x`.** Onshuus asks that the local ranks of all types are finite. The rank of a
  type is the smallest rank of its formulas, and the rank grows with the set
  (`FirstOrder.Language.ThornRankGE.mono`). So it suffices to consider the formula `x = x`.
* **Models.** Onshuus computes the rank in a monster model of a complete theory and allows ordinal
  values. If the rank is at least `n` for every number `n`, then it is not an ordinal, by
  compactness. The rank of the set of all tuples in a model is at most its rank in an elementary
  extension. Conversely, that the rank in the monster model is at least `n` is witnessed by
  countably many elements. By the Löwenheim–Skolem theorem they lie in an elementary submodel with
  at most `|L| + ℵ₀` elements, and in this submodel the rank is at least `n`, too. So the rank in
  the monster model is finite if and only if there is one bound for all models, and also if and only
  if there is one bound for the models in `Type (max u v)`, where `u` and `v` are the universes of
  the symbols of `L`.
* **Theories that are not complete.** The literature speaks about complete theories. For a theory
  `T` that is not complete, the definition asks for one bound for all models of `T`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂} {γ : Type u₃}

/-! ### Imaginary elements -/

/-- The sort of imaginary elements that belongs to a formula `E(y, y')`: the quotient of the set of
all tuples `y` in `M` by the relation that `E` defines. It is used for formulas that define an
equivalence relation. -/
abbrev Formula.ImaginarySort (E : L.Formula (β ⊕ β)) (M : Type w) [L.Structure M] :
    Type (max w u₂) :=
  Quot fun b b' : β → M => E.Realize (Sum.elim b b')

/-- The formula `φ(x; y)` at a tuple `a` and an imaginary element `q`: some representative `b` of
`q` satisfies `φ(a; b)`. -/
def Formula.RealizeAt (φ : L.Formula (α ⊕ β)) {M : Type w} [L.Structure M] {E : L.Formula (β ⊕ β)}
    (a : α → M) (q : E.ImaginarySort M) : Prop :=
  ∃ b : β → M, Quot.mk _ b = q ∧ φ.Realize (Sum.elim a b)

/-! ### Local thorn ranks and rosy theories -/

/-- **The local thorn rank** of the set `X` of tuples with respect to the finite sets `Φ` of
formulas `φ(x; y)` and `Ψ` of formulas `ψ(z; y)` and to the number `k` is at least `n`. Here `y` is
a variable for the imaginary elements that belong to `E`.

The rank is at least `0` if `X` is not empty. It is at least `n + 1` if there are `φ ∈ Φ`, `ψ ∈ Ψ`
and parameters `c` such that infinitely many `q` satisfy `ψ(c; q)` and that the rank of
`X ∩ φ(·; q)` is at least `n`, and such that no tuple satisfies `φ(x; q)` for `k` different elements
`q` that satisfy `ψ(c; q)`. -/
def ThornRankGE {M : Type w} [L.Structure M] (E : L.Formula (β ⊕ β))
    (Φ : Finset (L.Formula (α ⊕ β))) (Ψ : Finset (L.Formula (γ ⊕ β))) (k : ℕ) :
    ℕ → Set (α → M) → Prop
  | 0, X => X.Nonempty
  | n + 1, X => ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ c : γ → M,
      {q : E.ImaginarySort M | ψ.RealizeAt c q ∧
        ThornRankGE E Φ Ψ k n {a ∈ X | φ.RealizeAt a q}}.Infinite ∧
      ∀ s : Finset (E.ImaginarySort M), s.card = k → (∀ q ∈ s, ψ.RealizeAt c q) →
        ¬∃ a : α → M, ∀ q ∈ s, φ.RealizeAt a q

/-- The formula `E(y, y')` defines an equivalence relation in all models of `T`. It suffices to
require this for the models in `Type (max u v)`, by the Löwenheim–Skolem theorem. -/
def Theory.IsEquivalence (T : L.Theory) (E : L.Formula (β ⊕ β)) : Prop :=
  ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
    Equivalence fun b b' : β → M => E.Realize (Sum.elim b b')

/-- The theory `T` is **rosy**: for every sort of imaginary elements, all finite sets `Φ` of
formulas `φ(x; y)` and `Ψ` of formulas `ψ(z; y)` and every number `k`, the local thorn rank of the
set of all tuples is bounded by a number that does not depend on the model of `T`. The variables `x`
and `z` stand for finite tuples of real elements, and `y` for an element of the given sort. The
docstring of this file explains why this is the usual definition, in which all variables may be
imaginary. -/
def Theory.IsRosy (T : L.Theory) : Prop :=
  ∀ (l m n k : ℕ) (E : L.Formula (Fin n ⊕ Fin n)) (Φ : Finset (L.Formula (Fin m ⊕ Fin n)))
    (Ψ : Finset (L.Formula (Fin l ⊕ Fin n))), T.IsEquivalence E →
      ∃ r : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T],
        ¬ThornRankGE E Φ Ψ k r (Set.univ : Set (Fin m → M))

namespace ThornRankGE

variable {M : Type w} [L.Structure M] {E : L.Formula (β ⊕ β)} {Φ : Finset (L.Formula (α ⊕ β))}
  {Ψ : Finset (L.Formula (γ ⊕ β))} {k n : ℕ} {X Y : Set (α → M)}

/-- The rank grows with the set. -/
theorem mono (h : ThornRankGE E Φ Ψ k n X) (hXY : X ⊆ Y) : ThornRankGE E Φ Ψ k n Y := by
  induction n generalizing X Y with
  | zero => exact Set.Nonempty.mono hXY h
  | succ n ih =>
    obtain ⟨φ, hφ, ψ, hψ, c, hinf, hk⟩ := h
    refine ⟨φ, hφ, ψ, hψ, c, Set.Infinite.mono ?_ hinf, hk⟩
    rintro q ⟨hq, hq'⟩
    refine ⟨hq, ih hq' ?_⟩
    rintro a ⟨ha, ha'⟩
    exact ⟨hXY ha, ha'⟩

/-- A set whose rank is at least `n` is not empty. -/
theorem nonempty (h : ThornRankGE E Φ Ψ k n X) : X.Nonempty := by
  induction n generalizing X with
  | zero => exact h
  | succ n ih =>
    obtain ⟨φ, -, ψ, -, c, hinf, -⟩ := h
    obtain ⟨q, -, hq⟩ := hinf.nonempty
    obtain ⟨a, ha, -⟩ := ih hq
    exact ⟨a, ha⟩

/-- If the rank is at least `n + 1`, then it is at least `n`. -/
theorem of_succ (h : ThornRankGE E Φ Ψ k (n + 1) X) : ThornRankGE E Φ Ψ k n X := by
  induction n generalizing X with
  | zero => exact h.nonempty
  | succ n ih =>
    obtain ⟨φ, hφ, ψ, hψ, c, hinf, hk⟩ := h
    refine ⟨φ, hφ, ψ, hψ, c, Set.Infinite.mono ?_ hinf, hk⟩
    rintro q ⟨hq, hq'⟩
    exact ⟨hq, ih hq'⟩

end ThornRankGE

end FirstOrder.Language
