module

public import Formalized.Common.PeanoDefinable
public import Formalized.P0028.Defs

/-!
# Elementary maps between models of Peano arithmetic

A map `j : M → N` is elementary (`P0028.IsElementary`) if a tuple satisfies the same formulas as its
image. Such a map commutes with all functions and preserves all relations that are defined by the
same formula in all models. We note this for the functions and relations that we need.
-/

@[expose] public section

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace P0028.IsElementary

variable {M N : Type} [ORingStructure M] [ORingStructure N] {j : M → N}

theorem comp {K : Type} [ORingStructure K] {i : N → K} (hi : IsElementary i)
    (hj : IsElementary j) : IsElementary (i ∘ j) := fun n φ v ↦ (hj n φ v).trans (hi n φ (j ∘ v))

theorem lt_iff (hj : IsElementary j) (x y : M) : j x < j y ↔ x < y := by
  simpa [Matrix.comp_vecCons'] using (hj 2 “x y. x < y” ![x, y]).symm

theorem eq_iff (hj : IsElementary j) (x y : M) : j x = j y ↔ x = y := by
  simpa [Matrix.comp_vecCons'] using (hj 2 “x y. x = y” ![x, y]).symm

theorem map_add (hj : IsElementary j) (x y : M) : j (x + y) = j x + j y := by
  simpa [Matrix.comp_vecCons'] using (hj 3 “z x y. z = x + y” ![x + y, x, y])

theorem map_mul (hj : IsElementary j) (x y : M) : j (x * y) = j x * j y := by
  simpa [Matrix.comp_vecCons'] using (hj 3 “z x y. z = x * y” ![x * y, x, y])

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] (hj : IsElementary j)

include hj

theorem le_iff (x y : M) : j x ≤ j y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, hj.lt_iff]

theorem map_natCast (n : ℕ) : j (n : M) = n := by
  have := (hj 1 (“y. y = ↑n” ⇜ ![#0]) ![(n : M)]).mp (by simp [numeral_eq_natCast])
  simpa [numeral_eq_natCast] using this

theorem map_zero : j 0 = 0 := by simpa using hj.map_natCast 0

theorem map_one : j 1 = 1 := by simpa using hj.map_natCast 1

theorem map_pair (x y : M) : j ⟪x, y⟫ = ⟪j x, j y⟫ := by
  simpa [Matrix.comp_vecCons'] using (hj 3 “z x y. !pairDef z x y” ![⟪x, y⟫, x, y])

theorem map_znth (x y : M) : j (znth x y) = znth (j x) (j y) := by
  simpa [Matrix.comp_vecCons'] using (hj 3 “z x y. !znthDef z x y” ![znth x y, x, y])

theorem isNonstandardElement_iff (x : M) :
    IsNonstandardElement (j x) ↔ IsNonstandardElement x :=
  forall_congr' fun n ↦ by rw [← hj.map_natCast, hj.lt_iff]

end P0028.IsElementary
