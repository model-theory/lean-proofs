module

public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# A negative answer to the Hjorth–Kechris problem

Let T be a first-order theory in a countable language. If isomorphism of its models on ℕ
is essentially countable, must it be smooth? See D. Marker, *The Borel complexity of
isomorphism for theories with many types* (2007), Introduction.

* `P0107.hjorth_kechris` negates the implication for arbitrary theories.
* `P0107.isomorphism_degree_e0` gives a complete theory witnessing this failure. Its
  isomorphism relation has the Borel degree of eventual equality E₀ on binary sequences.
  Both Borel reductions concern the same theory and all its models on ℕ.

This is the degree conclusion for E₀ of X. Peng, *The Borel spectrum of isomorphism for
complete first-order theories*, Corollary 1.1 (Hexagon 2612.02781v1). It is also the
conclusion of A. B. Palabıyık, *A complete first-order theory with isomorphism of Borel
degree E₀*, Theorem 1.1. See also J. Baldwin, G. Conant, J. Freitag, M. Harrison-Trainor
and C. Terry, *Vaught's conjecture is false*, Corollary 1.3 (Hexagon 2612.01919v2).

We use Mathlib's first-order structures and satisfaction relation. The models and their
table coordinates adapt the definitions in the VaughtTransfer copy of Matthew
Harrison-Trainor's code (copyright 2026 Matthew Harrison-Trainor, Apache License 2.0).
The measurable space is specified in each statement by `letI := modelBorel T`.
-/

@[expose] public section

open FirstOrder Filter

namespace P0107

/-- All interpretations of the language on ℕ satisfying every sentence of T. -/
abbrev Models {L : Language.{0, 0}} (T : L.Theory) :=
  { M : L.Structure ℕ // @Language.Theory.Model L ℕ M T }

/-- A coordinate specifies an arity, a symbol and its arguments. The empty tuple covers
constants and nullary relations. -/
abbrev Coordinate (S : ℕ → Type) := Σ n, S n × (Fin n → ℕ)

/-- The interpretation tables. Each function entry is a natural number and each relation
entry is its truth value. -/
noncomputable def encode {L : Language.{0, 0}} {T : L.Theory} (M : Models T) :
    (Coordinate L.Functions → ℕ) × (Coordinate L.Relations → Bool) := by
  classical
  exact (fun i => @Language.Structure.funMap L ℕ M.val i.1 i.2.1 i.2.2,
         fun i => decide (@Language.Structure.RelMap L ℕ M.val i.1 i.2.1 i.2.2))

/-- Pull back the product measurable space of the tables, with ℕ and Bool discrete.
For a countable language this is the usual Borel coding of the model space. -/
noncomputable abbrev modelBorel {L : Language.{0, 0}} (T : L.Theory) :
    MeasurableSpace (Models T) :=
  MeasurableSpace.comap encode inferInstance

/-- Some bijection of the two copies of ℕ is an isomorphism of first-order structures. -/
def Iso {L : Language.{0, 0}} (T : L.Theory) (M N : Models T) : Prop :=
  Nonempty (@Language.Equiv L ℕ ℕ M.val N.val)

/-- Eventual equality on Cantor space. The sequences differ at only finitely many places. -/
def EZero (x y : ℕ → Bool) : Prop := ∀ᶠ n in atTop, x n = y n

/-- A Borel reduction preserves and reflects the given relations. -/
def BorelReduces {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (r : X → X → Prop) (s : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, r x y ↔ s (f x) (f y)

/-- A reduction to a Borel equivalence relation with countable classes on a standard
Borel space. The space itself may be uncountable. -/
def IsEssentiallyCountable {X : Type} [MeasurableSpace X] (r : X → X → Prop) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
    ∃ s : Y → Y → Prop, Equivalence s ∧ MeasurableSet {p : Y × Y | s p.1 p.2} ∧
      (∀ y, {z | s y z}.Countable) ∧ BorelReduces r s

/-- Smoothness means that a real-valued Borel function classifies points up to r. -/
def IsSmooth {X : Type} [MeasurableSpace X] (r : X → X → Prop) : Prop :=
  BorelReduces r (Eq (α := ℝ))

/-- The answer to the question of Hjorth and Kechris is negative. Its proposed implication
quantifies over all first-order theories in countable languages. -/
theorem hjorth_kechris :
    ¬ ∀ (L : Language.{0, 0}) [Countable L.Symbols] (T : L.Theory),
      letI := modelBorel T
      IsEssentiallyCountable (Iso T) → IsSmooth (Iso T) := by
  sorry

/-- One complete theory witnesses the negative answer. Its model space is standard Borel,
isomorphism is Borel and Borel bireducible with E₀, and no Borel complete invariant exists
in any standard Borel space. -/
theorem isomorphism_degree_e0 :
    ∃ (L : Language.{0, 0}), Countable L.Symbols ∧ ∃ A : L.Structure ℕ,
      let T := @Language.completeTheory L ℕ A
      letI := modelBorel T
      T.IsComplete ∧ StandardBorelSpace (Models T) ∧
      MeasurableSet {p : Models T × Models T | Iso T p.1 p.2} ∧
      BorelReduces (Iso T) EZero ∧ BorelReduces EZero (Iso T) ∧
      IsEssentiallyCountable (Iso T) ∧ ¬ IsSmooth (Iso T) ∧
      ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y],
        ¬ BorelReduces (Iso T) (Eq (α := Y)) := by
  sorry

end P0107
