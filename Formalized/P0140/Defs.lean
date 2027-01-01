module

public import Formalized.Common.ContinuousLogic.KeislerMeasure
public import Formalized.Common.ContinuousLogic.Randomization
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Randomly generically stable measures

Let `U` be a monster model of a complete theory `T` in continuous logic, let `M` be a small subset
of `U`, and let `μ` be a global Keisler measure.

* `P0140.IsAtomless P`: the probability space has no atoms. This is the same as `NoAtoms P` in
  Mathlib (`P0140.isAtomless_iff_noAtoms`).
* `P0140.randomElements P M`: the set `M^Ω` of the random elements with values in `M`.
* `P0140.Extends j p μ`: a global type `p` of the randomization *extends* `μ`. Here `𝒞` is a monster
  model of the randomization, and `j` is an elementary embedding of the structure `U^Ω` of the
  random elements of `U` into `𝒞`. The type `p` extends `μ` if the value of `𝔼[φ(x, b)]` at `p` is
  `μ(φ(x, b))` for all formulas `φ(x, y)` and all tuples `b` from `U`, which are regarded as
  constant random elements.
* `P0140.IsRandomlyGenericallyStable μ M`: for some atomless probability space `Ω`, there is a
  global type that extends `μ` and is generically stable over `M^Ω`.

The last notion is due to K. Khanaki, *Keisler measures and generically stable random types*,
Definition 3.1. There `T` is a classical theory in a countable language, and it is assumed in
addition that `μ` is definable over `M`. We do not need these assumptions. Usually one monster model
of the randomization is fixed. Here it is arbitrary, so that the theorems about this notion hold for
every choice of the monster model.
-/

@[expose] public section

open FirstOrder Set MeasureTheory Cardinal ContinuousLogic

universe u v w w₁ w₂

namespace P0140

variable {L : Language.{u, v}} {U : Type w} [Structure L U] {x : Type}

/-- Every event of positive probability contains an event with a smaller positive probability. -/
def IsAtomless {Ω : Type w₁} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  ∀ A, MeasurableSet A → 0 < P A → ∃ B ⊆ A, MeasurableSet B ∧ 0 < P B ∧ P B < P A

/-- The definition agrees with the one in Mathlib. -/
theorem isAtomless_iff_noAtoms {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} :
    IsAtomless P ↔ NoAtoms P := noAtoms_iff_forall_exists.symm

/-- The set `M^Ω` of the random elements with values in `M`. -/
def randomElements {Ω : Type w₁} [MeasurableSpace Ω] (P : Measure Ω) (M : Set U) :
    Set (RandomElement P U) :=
  {f | ∀ ω, f ω ∈ M}

variable [Nonempty U]

/-- The type `p` over the elementary extension `𝒞` of `U^Ω` extends the measure `μ`: for all
formulas `φ(x, y)` and all tuples `b` from `U`, the value of `𝔼[φ(x, b)]` at `p` is `μ(φ(x, b))`. -/
def Extends {Ω : Type w₁} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒞 : Type w₂} [Structure (randomization L) 𝒞] [Finite x] (j : RandomElement P U → 𝒞)
    (p : GlobalType (randomization L) 𝒞 x) (μ : KeislerMeasure L U x) : Prop :=
  ∀ (m : ℕ) (φ : Formula L (x ⊕ Fin m)) (b : Fin m → U),
    p.eval φ.expect (fun i => j (.const P (b i))) = μ.eval φ b

/-- The measure `μ` is randomly generically stable over `M`: there are an atomless probability space
`Ω`, a monster model `𝒞` of the randomization, which is an elementary extension of `U^Ω`, and a
global type over `𝒞` that extends `μ` and is generically stable over the small set `M^Ω`. -/
def IsRandomlyGenericallyStable [Finite x] (μ : KeislerMeasure L U x) (M : Set U) : Prop :=
  ∃ (Ω : Type w₁) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝒞 : Type w₂) (_ : Structure (randomization L) 𝒞) (_ : Nonempty 𝒞) (κ : Cardinal.{w₂})
    (j : RandomElement P U → 𝒞) (p : GlobalType (randomization L) 𝒞 x),
    IsAtomless P ∧ ℵ₀ ≤ κ ∧ IsMonster (randomization L) κ 𝒞 ∧ IsElementary (randomization L) j ∧
      #(j '' randomElements P M) < κ ∧ Extends j p μ ∧
        p.IsGenericallyStable (j '' randomElements P M)

end P0140
