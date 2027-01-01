module

public import Mathlib.ModelTheory.Satisfiability

/-!
# NSOP₃ theories are NSOP₂

S. Shelah defined the strong order properties SOPₙ of first-order theories, for `n ≥ 3`, in
*Toward classifying unstable theories*, Ann. Pure Appl. Logic 80 (1996). M. Džamonja and S. Shelah,
*On ◁\*-maximality*, Ann. Pure Appl. Logic 125 (2004), arXiv:math/0009087v2, added the properties
SOP₂ and SOP₁, which are about trees of formulas. A theory is NSOPₙ if it does not have SOPₙ. By
Claim 2.3 there, SOP₃ implies SOP₂, and SOP₂ implies SOP₁. Question 2.4 there asks whether these
implications can be reversed. The first half of it is also the first question of Problem 1.5 in
S. Mutchnik, *On NSOP₂ theories*, J. Eur. Math. Soc. 28 (2026):

*Is every complete NSOP₃ theory NSOP₂? In other words, does every complete theory with SOP₂ have
SOP₃?*

The two properties may belong to different formulas.

**The answer** is yes. This is a theorem of A. Chernikov, *SOP₂ = SOP₃*, arXiv:2608.13291v1,
Theorem 1.1.

* `P0009.nsop3_implies_nsop2`: every complete NSOP₃ theory is NSOP₂.
* `P0009.nsop2_iff_nsop3`: a complete theory is NSOP₂ if and only if it is NSOP₃. This is the
  theorem together with the first part of Claim 2.3 of Džamonja and Shelah.

The other half of Question 2.4, on SOP₁ and SOP₂, was answered by Mutchnik: every NSOP₂ theory is
NSOP₁ (Theorem 1.6 of the paper that is named above). So SOP₁, SOP₂ and SOP₃ are the same property
of complete theories. The theorem of Mutchnik is not a part of this file.

## Conventions

* `φ(x; y)` is a first-order formula whose free variables are divided into two tuples `x` and `y`.
  In Lean it is a formula with the variables `α ⊕ β`, where `α` is the index set of `x` and `β` is
  that of `y`. For tuples `a : α → M` and `b : β → M` of elements of a structure `M`, the condition
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true in `M`.
* `Fin m` is the set `{0, …, m - 1}`. So a formula with the variables `Fin m ⊕ Fin n` has a tuple
  `x` of length `m` and a tuple `y` of length `n`.
* `List Bool` is the set of all finite sequences of zeros and ones, also of the empty sequence. Here
  `false` stands for zero and `true` for one. For such sequences, `t <+: s` says that `t` is an
  initial segment of `s`; every sequence is an initial segment of itself.
* The textbooks define the properties below in a monster model of a complete theory `T`. Here the
  tuples lie in some model of `T`, and the condition that infinitely many formulas are consistent is
  replaced by the condition that any finitely many of them have a common solution. By compactness,
  this gives the same properties of complete theories.
* A theory `T` has one of the properties if some formula `φ(x; y)` in finitely many variables has it
  in some model of `T`. A complete theory with a finite model has neither SOP₂ nor SOP₃.
* In the definitions, `Type (max u v u₁ u₂)` and `Type (max u v)` are bounds of Lean for the size of
  the models. By the theorem of Löwenheim and Skolem this is no restriction. `Language.{u, v}`
  stands for languages of any size.
* From Mathlib: `T.IsComplete` says that `T` has a model and that every sentence or its negation
  follows from `T`; `M ⊨ T` says that `M` is a model of `T`.
-/

@[expose] public section

universe u v w u₁ u₂

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-! ### Properties of a formula in a structure -/

namespace Formula

/-- The formula `φ(x; y)` has the property **SOP₂** in `M`: there are tuples `bₛ` for all finite
sequences `s` of zeros and ones with the following two properties. For every `s`, some tuple `a`
satisfies the formulas `φ(x; bₜ)` for all initial segments `t` of `s`. If neither of the sequences
`s` and `t` is an initial segment of the other, then no tuple `a` satisfies both `φ(x; bₛ)` and
`φ(x; bₜ)`. (M. Džamonja and S. Shelah, Definition 2.2. In A. Chernikov, Definition 2.1, the
sequences consist of arbitrary natural numbers. This gives the same theories: write `n₀, n₁, …` as
`n₀` ones and a zero, `n₁` ones and a zero, and so on.) -/
def HasSOPTwoIn (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] : Prop :=
  ∃ b : List Bool → β → M,
    (∀ s : List Bool, ∃ a : α → M, ∀ t, t <+: s → φ.Realize (Sum.elim a (b t))) ∧
    ∀ s t : List Bool, ¬ s <+: t → ¬ t <+: s →
      ¬ ∃ a : α → M, φ.Realize (Sum.elim a (b s)) ∧ φ.Realize (Sum.elim a (b t))

/-- The formula `φ(x; y)`, where `x` and `y` have the same length, has the **`n`-strong order
property** (SOPₙ) in `M`: there are tuples `b₀, b₁, b₂, …` such that `φ(bᵢ; bⱼ)` is true for all
`i < j`, but there are no tuples `a₀, …, aₙ₋₁`, equal or not, such that `φ(a₀; a₁), φ(a₁; a₂), …,
φ(aₙ₋₁; a₀)` are true. Such a closed walk is given here as a sequence `a₀, a₁, …` with `aₙ = a₀`.
(S. Shelah, Definition 2.5; for `n = 3` A. Chernikov, Definition 2.2. Only the case `n = 3` occurs
in the theorems below. For `n = 2` this is not the property SOP₂.) -/
def HasStrongOrderPropertyIn (φ : L.Formula (α ⊕ α)) (n : ℕ) (M : Type w) [L.Structure M] : Prop :=
  (∃ b : ℕ → α → M, ∀ i j, i < j → φ.Realize (Sum.elim (b i) (b j))) ∧
    ¬ ∃ a : ℕ → α → M, a n = a 0 ∧ ∀ i < n, φ.Realize (Sum.elim (a i) (a (i + 1)))

end Formula

/-! ### Properties of a theory -/

namespace Theory

variable (T : L.Theory)

/-- The formula `φ(x; y)` has the property SOP₂ in some model of `T`. -/
def HasSOPTwo (φ : L.Formula (α ⊕ β)) : Prop :=
  ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasSOPTwoIn M

/-- The theory `T` is **NSOP₂**: no formula `φ(x; y)` in finitely many variables has the property
SOP₂. -/
def IsNSOP2 : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasSOPTwo φ

/-- The theory `T` has the **`n`-strong order property** SOPₙ: some formula `φ(x; y)` in finitely
many variables, where `x` and `y` have the same length, has it in some model of `T`. The theory is
**NSOPₙ** if it does not have this property. The theorems below use it for `n = 3` only. -/
def HasStrongOrderProperty (n : ℕ) : Prop :=
  ∃ (m : ℕ) (φ : L.Formula (Fin m ⊕ Fin m)) (M : Type (max u v)) (_ : L.Structure M)
    (_ : Nonempty M) (_ : M ⊨ T), φ.HasStrongOrderPropertyIn n M

end Theory

end FirstOrder.Language

/-! ### The theorems -/

open FirstOrder

namespace P0009

/-- **NSOP₃ theories are NSOP₂** (a theorem of A. Chernikov). Let `T` be a complete theory, in a
language of any size, that is NSOP₃, that is, it does not have the property SOP₃. Then `T` is NSOP₂.
In other words, if some formula has SOP₂ in a model of `T`, then some other formula has SOP₃ in a
model of `T`. -/
theorem nsop3_implies_nsop2 {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete)
    (h : ¬ T.HasStrongOrderProperty 3) : T.IsNSOP2 := by
  sorry

/-- **SOP₂ and SOP₃ are the same property of complete theories.** A complete theory is NSOP₂ if and
only if it is NSOP₃. -/
theorem nsop2_iff_nsop3 {L : Language.{u, v}} {T : L.Theory} (_ : T.IsComplete) :
    T.IsNSOP2 ↔ ¬ T.HasStrongOrderProperty 3 := by
  sorry

end P0009
