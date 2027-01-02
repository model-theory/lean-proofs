module

public import Formalized.P0037.Criterion
import Mathlib.ModelTheory.Algebra.Field.Basic

/-!
# Monster extensions of expanded fields

Every expanded field admits an elementary monster extension in which the ring symbols
are interpreted by field operations. Thus one can compute the generic weight in such
an extension regardless of the size of the original field.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Ring Cardinal

namespace P0037

variable {L : Language.{u, v}} {k : Type w} [Field k] [CompatibleRing k] [L.Structure k]

/-- A monster extension in which the starting field is small. -/
theorem exists_field_monster (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k] :
    ∃ (K : Type (max u v w)) (_ : Field K) (_ : CompatibleRing K) (_ : L.Structure K)
      (_ : φ.IsExpansionOn K) (_ : k ↪ₑ[L] K) (κ : Cardinal.{max u v w}),
      BigMonster L κ K ∧ RegularUncountable κ ∧ SmallerThan κ k := by
  let μ : Cardinal.{max u v w} := max ℵ₀ (max (lift.{max u v} #k) (lift.{w} L.card))
  obtain ⟨K, _, ⟨e⟩, hm⟩ := exists_isMonster.{u, v, w, 0} (L := L) k (Order.succ μ)
  let := φ.reduct K
  have h : φ.IsExpansionOn K := inferInstance
  let e' : k ↪ₑ[Language.ring] K :=
    { toFun := e
      map_formula' := fun _ p x => by
        rw [← φ.realize_onFormula, ← φ.realize_onFormula (M := k)]
        exact e.map_formula _ _ }
  have : Theory.field.Model K := (e'.theory_model_iff _).1 inferInstance
  let := FirstOrder.Field.fieldOfModelField K
  let := FirstOrder.Field.compatibleRingOfModelField K
  refine ⟨K, inferInstance, inferInstance, inferInstance, h, e, Order.succ μ, ⟨hm, ?_⟩,
    ⟨isRegular_succ (le_max_left _ _), (le_max_left _ _).trans_lt (Order.lt_succ μ)⟩, ⟨?_⟩⟩
  · simp [μ]
  simp [μ, HasCardinalLT]

/-- Without any weight assumption, the expanded field admits a monster extension
and a generic over the empty set in that extension. -/
theorem exists_generic_extension [Infinite k] (φ : Language.ring →ᴸ L) [φ.IsExpansionOn k]
    (ht : (L.completeTheory k).IsStable) :
    ∃ (K : Type (max u v w)) (_ : Field K) (_ : CompatibleRing K) (_ : L.Structure K)
      (_ : φ.IsExpansionOn K) (_ : k ↪ₑ[L] K) (κ : Cardinal.{max u v w}),
      BigMonster L κ K ∧ RegularUncountable κ ∧ SmallerThan κ k ∧
        ∃ a : K, FormulaGeneric L ∅ a := by
  obtain ⟨K, _, _, _, _, e, κ, hm, hr, hs⟩ := exists_field_monster (k := k) φ
  have : Infinite K := Infinite.of_injective e e.injective
  have he : L.completeTheory k = L.completeTheory K := e.elementarilyEquivalent
  rw [he] at ht
  obtain ⟨a, ha⟩ := exists_generic (C := ∅) φ ht
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, e, κ, hm, hr, hs, a,
    ha.formulaGeneric φ ht⟩

end P0037
