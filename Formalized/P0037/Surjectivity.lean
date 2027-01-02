module

public import Formalized.P0037.Extension
public import Formalized.P0037.Obstruction
public import Formalized.P0037.Recovery

/-!
# Divisibility and Artin–Schreier closure in all finite extensions

A finite-weight assumption on one additive generic already proves both surjectivity
statements over every finite extension of the field.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal

namespace P0037

/-- The two surjectivity properties used in the Galois argument. -/
structure SurjectiveMaps (F : Type w') [Field F] : Prop where
  power : ∀ p : ℕ, (p : F) ≠ 0 → Function.Surjective (fun x : F => x ^ p)
  artinSchreier : ∀ (p : ℕ) [Fact p.Prime] [CharP F p], Function.Surjective
    (fun x : F => x ^ p - x)

variable {L : Language.{u, v}} {K : Type w} [Field K] [L.Structure K] {κ : Cardinal.{w}}
  [BigMonster L κ K] [RegularUncountable κ] [FieldStructure L K] [Infinite K]
  {C : Set K} [SmallerThan κ C] {a : K}

/-- Uniformity over finite extensions. -/
theorem surjectiveMaps (ht : (L.completeTheory K).IsStable) (ha : Generic L C a)
    (hw : FiniteWeight L κ C {a}) (E : Type w') [Field E] [Algebra K E] [FiniteDimensional K E] :
    SurjectiveMaps E := by
  have : IsSimpleIn L K := ⟨ht.isSimple⟩
  obtain ⟨G⟩ := geometry ht ha hw E
  constructor
  · intro p hp
    exact G.power (Nat.pos_of_ne_zero fun h => hp (by rw [h, Nat.cast_zero]))
      (recoverable_power _ hp)
  intro p _ _
  exact G.artinSchreier p (recoverable_artinSchreier p)

end P0037
