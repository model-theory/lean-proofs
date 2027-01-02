module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# A NIP field without a nontrivial henselian valuation

A formula `φ(x; y)`, where `x` and `y` are tuples of variables, has the *independence property* in a
complete theory `T` if for every `n` some model of `T` contains tuples `b₀, …, bₙ₋₁` such that every
set of indices is of the form `{i | φ(a; bᵢ)}` for some tuple `a`. The theory is *NIP* if no formula
has this property; every stable theory is NIP. A field is called NIP if its theory in the language
of rings is.

**The question.** Let `K` be an infinite NIP field. Must `K` be separably closed, or real closed, or
have a nontrivial henselian valuation? This is Conjecture 1.1 of S. Anscombe and F. Jahnke,
*Characterizing NIP henselian fields*, J. Lond. Math. Soc. 109 (2024). They write that the
conjecture is usually attributed to S. Shelah, and they call it a generalization of the stable
fields conjecture. The valuation ring need not be definable.

**The answer** is no. The stable field of G. Conant, J. Freitag, C. Terry, C.-M. Tran, E. Walsberg
and J. Ye, *A new stable field*, arXiv:2612.31953v1 (2026), Theorem 1.1, is a counterexample: stable
theories are NIP, and by Remark 5.6 there the field is not large, while real closed fields and
fields with a nontrivial henselian valuation are large.

The proof uses the four geometric results proved in Lean in P0096. See `README.md` for the
construction of the field.

* `P0082.exists_nip_not_henselian`: the field.
* `P0082.not_forall_nip_henselian`: the answer to the question.

## Conventions

* `Language.ring` is the language of rings, `Ring.compatibleRingOfRing K` gives its symbols their
  usual meaning in the field `K`, and `Language.ring.completeTheory K` is the theory of `K`, that
  is, the set of all sentences that are true in `K`. `M ⊨ T` says that `M` is a model of `T`.
* `L.Formula (α ⊕ β)` consists of the formulas `φ(x; y)` of the language `L` whose variables are
  those of the tuple `x`, with the indices `α`, and those of the tuple `y`, with the indices `β`.
  `φ.Realize (Sum.elim a b)` says that `φ(a; b)` is true. `Fin n` is the set `{0, …, n - 1}`.
* `∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K), …` says that there is a countable
  field `K` of characteristic zero such that ….
* `IsSepClosed K` and `IsRealClosed K` say that the field `K` is separably closed and real closed.
* A valuation of `K` is given by its valuation ring `O`, an element of `ValuationSubring K`. The
  trivial valuation has the ring `O = K`, which is written `⊤`. The valuation is henselian if `O` is
  a henselian local ring, `HenselianLocalRing O`: if a monic polynomial over `O` has a simple zero
  in the residue field, then this zero is the residue class of a zero in `O`.
* All fields belong to the universe `Type` of Lean, which contains `ℂ`. The letters `u`, `v` and so
  on in the first part are parameters of Lean for the size of sets.
-/

@[expose] public section

/-! ### NIP theories -/

universe u v u₁ u₂ w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

/-- There are `n` tuples `b₀, …, bₙ₋₁` in `M` such that for every set `I` of indices some tuple `a`
satisfies `φ(a; bᵢ)` for the indices `i ∈ I` and for no others. -/
def Formula.HasIndependencePropertyAt (φ : L.Formula (α ⊕ β)) (M : Type w) [L.Structure M] (n : ℕ) :
    Prop :=
  ∃ b : Fin n → β → M, ∀ I : Set (Fin n), ∃ a : α → M, ∀ i, φ.Realize (Sum.elim a (b i)) ↔ i ∈ I

namespace Theory

/-- The formula `φ(x; y)` has the **independence property** in `T`: for every `n` there are tuples
`b₀, …, bₙ₋₁` in a model of `T` such that every set of indices is the set of all `i` for which
`φ(a; bᵢ)` is true, for a suitable tuple `a`. (E. Casanovas, *Stable and simple theories*, lecture
notes, 2007, Definition 2.15 and Remark 2.16, where `x` and `y` are exchanged.) -/
def HasIndependenceProperty (T : L.Theory) (φ : L.Formula (α ⊕ β)) : Prop :=
  ∀ n : ℕ, ∃ (M : Type (max u v u₁ u₂)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
    φ.HasIndependencePropertyAt M n

/-- The theory `T` is **NIP**: no formula `φ(x; y)` in finitely many variables has the independence
property. -/
def IsNIP (T : L.Theory) : Prop :=
  ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)), ¬ T.HasIndependenceProperty φ

end Theory

end FirstOrder.Language

/-! ### The theorems -/

namespace P0082

open FirstOrder

/-- A countable NIP field of characteristic zero that is neither separably closed nor real closed
and has no nontrivial henselian valuation. -/
theorem exists_nip_not_henselian :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP ∧ ¬ IsSepClosed K ∧ ¬ IsRealClosed K ∧
        ∀ O : ValuationSubring K, HenselianLocalRing O → O = ⊤ := by
  sorry

/-- **The answer to the question is no.** It is not true that every
infinite field whose theory in the language of rings is NIP is separably closed or real closed or
has a nontrivial henselian valuation. -/
theorem not_forall_nip_henselian :
    ¬ ∀ (K : Type) [Field K] [Infinite K],
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNIP → IsSepClosed K ∨ IsRealClosed K ∨
        ∃ O : ValuationSubring K, O ≠ ⊤ ∧ HenselianLocalRing O := by
  sorry

end P0082
