module

public import Formalized.P0096.Bridge
public import Formalized.P0096.Geometry
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# P0096: strictly `n`-dependent fields

The main theorem of the paper on P0096, *Strictly `n`-dependent fields*: for every `n ≥ 2` there is
a countable field of characteristic zero whose theory in the language of rings is `n`-dependent, but
not `(n - 1)`-dependent.

The four geometric inputs are proved in Lean. `Formalized.P0096.Geometry` combines the
additivity theorem, geometric Lang, a uniform bound for pluricanonical maps and the fibered
power theorem in `P0096.geometricFacts`.

## The files

* `Statement` and `FunctionField`: the definitions for the statement of the theorem.
* `Facts`: the facts on general type that the proof uses, for an abstract property of extensions of
  fields. They are divided into three structures.
* `Linear`, `Extensions`, `Homs`, `Specialize`, `Hypersurface`, `Signs`: linear disjointness,
  homomorphisms between subfields, generic points of hypersurfaces.
* `Germs`, `Admissible`, `Pairs`, `Closure`, `BaseChange`, `Free`, `GermFields`, `Independent`,
  `Copies`, `Criterion`: ultrapowers, admissible extensions, and the criterion for them.
* `Hypergraph`, `Ground`, `Ambient`, `Support`, `Tower`: the field that codes the random hypergraph.
* `Model`, `BaseHom`, `Embedding`, `Ultrapower`, `Generic`, `StarClosed`, `Transfer`, `Extend`,
  `Formulas`: the ultrapowers of this field, and the truth of formulas in them.
* `Colours`, `Arrays`, `Down`, `Iso`, `Dependent`, `Sentence`, `Theory`: the theory of the field is
  `n`-dependent.
* `Main`: the theorem from the facts on general type.
* the folder `GeneralType`: general type for subfields of a field, and proofs of the facts from the
  four theorems.
* `Bridge`: the comparison of the two function-field definitions of general type.
* `Lang`: the comparison with the canonical bundle on a smooth proper model, passage to a
  resolution, and the proof of geometric Lang for specializations of tuples.
* `Additivity`: the tensor criterion for general type and induction on the generators of
  the intermediate field.
* `Pluricanonical`: the uniform pluricanonical bound and recovery of general points of a fibered
  power from a general type image and any one coordinate.
* `Geometry`: the four geometric results together.

## Main statements

* `P0096.main`: the main theorem.
* `P0096.generalType_curve`, `P0096.not_generalType_line`: two tests of the definition of
  general type. A third one is `P0096.generalType_iff_algebraic`.
-/

@[expose] public section

namespace P0096

open FirstOrder

/-- Theorem 1.3 of the paper. For every `n ≥ 2` there is a
countable field of characteristic zero whose theory in the language of rings is `n`-dependent, but
not `(n - 1)`-dependent. -/
theorem main (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Countable K),
      letI := Ring.compatibleRingOfRing K
      (Language.ring.completeTheory K).IsNDependent n ∧
        ¬ (Language.ring.completeTheory K).IsNDependent (n - 1) :=
  main_of_deepFacts geometricFacts n hn

/-- The function field of the curve `y² = x⁵ - 1` is of general type. -/
theorem generalType_curve {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] {x y : E}
    (hxy : y ^ 2 = x ^ 5 - 1) (hE : IntermediateField.adjoin F {x, y} = ⊤) : GeneralType F E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have h1 := isGeneralType_curve₅ (algebraMap F E).fieldRange x y hxy
  rw [← adjoin_toSubfield, hE] at h1
  exact generalType_iff_top.2 h1

/-- The function field of the line is not of general type. -/
theorem not_generalType_line (F : Type) [Field F] [CharZero F] :
    ¬ GeneralType F (RatFunc F) := by
  intro h
  have : CharZero (RatFunc F) :=
    charZero_of_injective_algebraMap (algebraMap F (RatFunc F)).injective
  have h1 := generalType_iff_top.1 h
  have h2 : Transcendental (algebraMap F (RatFunc F)).fieldRange (RatFunc.X : RatFunc F) := by
    have h4 : AlgebraicIndependent F fun _ : Unit ↦ (RatFunc.X : RatFunc F) :=
      algebraicIndependent_unique_type_iff.2 RatFunc.transcendental_X
    have h5 : AlgebraicIndependent (algebraMap F (RatFunc F)).fieldRange
        fun _ : Unit ↦ (RatFunc.X : RatFunc F) := by
      rw [algebraicIndependent_iff] at h4 ⊢
      intro p hp
      obtain ⟨q, h6, h7⟩ := exists_map_fieldRange p
      exact h6.2 (h4 q ((h7 _).symm.trans hp))
    exact algebraicIndependent_unique_type_iff.1 h5
  have h3 := (admFor_line (algebraMap F (RatFunc F)).fieldRange RatFunc.X h2).2 ⊤ (by
    rw [← adjoin_toSubfield, RatFunc.adjoin_X]
    exact le_rfl) h1
  exact h2 (isAlgebraic_algebraMap (⟨_, h3 trivial⟩ : (algebraMap F (RatFunc F)).fieldRange))

end P0096
