/-
Authors: OpenAI
Licensed under the Apache License, Version 2.0. See Formalized/Vendor/OAI/LICENSE.

Copied from math (https://github.com/openai/math), commit d8a83e95f278,
file lean/OAI/NumberTheory/Vojta/ValuativeCriterion.lean.
Changed: added this attribution.
See Formalized/Vendor/OAI/NOTICE for details of the port.
-/
module

public import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# The valuative criterion for integrality
-/

namespace OAI.NumberTheory.Vojta

public lemma isIntegral_of_mem_valuationSubrings (R : Type*) [CommRing R]
    {F : Type*} [Field F] [Algebra R F] (x : F)
    (h : ∀ V : ValuationSubring F, (∀ r, algebraMap R F r ∈ V) → x ∈ V) :
    IsIntegral R x := by
  let S := integralClosure R F
  have : IsIntegrallyClosedIn S.toSubring F := inferInstanceAs (IsIntegrallyClosedIn S F)
  change x ∈ S.toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring), Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact h V fun r => hV (S.algebraMap_mem r)

end OAI.NumberTheory.Vojta
