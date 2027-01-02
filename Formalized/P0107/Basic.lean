module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Eventual equality on the Cantor space. -/

@[expose] public section

set_option maxHeartbeats 2000000

namespace P0107

open Filter

/-- Cantor space with the product Borel structure. -/
abbrev Bits := ℕ → Bool

/-- Two points are E₀-equivalent when they agree at all sufficiently large indices. -/
def Agree (x y : Bits) : Prop := ∀ᶠ n in atTop, x n = y n

/-- Eventual equality is an equivalence relation. -/
theorem agree_equivalence : Equivalence Agree where
  refl _ := Eventually.of_forall fun _ => rfl
  symm h := Eventually.mono h fun _ he => he.symm
  trans h h' := Eventually.mono (Eventually.and h h') fun _ he => he.1.trans he.2

/-- The graph of eventual equality is Borel. -/
theorem agree_measurable : MeasurableSet {p : Bits × Bits | Agree p.1 p.2} := by
  simp only [Agree, eventually_atTop]
  apply Measurable.setOf
  apply Measurable.exists
  intro i
  apply Measurable.forall
  intro j
  apply Measurable.forall
  intro _
  exact ((measurable_pi_apply j).comp measurable_fst).eq
    ((measurable_pi_apply j).comp measurable_snd)

end P0107
