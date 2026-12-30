module

public import Formalized.P0102.Extensions.Main
public import Formalized.P0102.PropertyU.Analysis
public import Formalized.P0102.PropertyU.Bootstrap
public import Formalized.P0102.PropertyU.Theory

/-!
# Property (U) for fields with condition (S)

Let `K` be a countable algebraically closed globally valued field with an element of positive
height and with condition (S). This file derives property (U) (Theorem 5.14 of the paper on P0102,
for fields with (S)) from four theorems of other files. There is no hypothesis besides those on
`K`.

* `P0102.exists_volumeTheory`: a volume theory exists for every function field over `K` with a
  height, every nonzero tuple and every nonzero function.
* `P0102.VolumeTheory.exists_point`: a volume theory gives a point `φ` over `K` with
  `h(B(φ)) < 3 ℓ(B) + ε`.
* `P0102.GVFHeight.PropertyUc.propertyU`: property (U) with a constant implies property (U), if
  every globally valued field embeds into an algebraically closed one with finite defects.
* `P0102.GVFHeight.exists_extension_finiteDefects`: every globally valued field embeds into such a
  field.

The results:

* `P0102.GVFHeight.geomUc`, `P0102.GVFHeight.propertyUc_of_hasS`: property (U) with the constant
  `3`, for affine varieties and for the locus of a tuple.
* `P0102.GVFHeight.propertyU`: property (U).

The paper proves the theorem for the larger class of the fields with defects of slow growth, with
the arithmetic intersection theory and the Hilbert-Samuel formula of Chen and Moriwaki. Neither is
used here. The place of the self-intersection number of an embedding is taken by the upper limit of
the Plücker heights of its spaces of sections (`P0102.vol`), and the inequalities between these
numbers are proved with heights of tuples, determinants and commutative algebra. In the step that
finds a point of small height one term of the inequality of the paper is lost. This gives the
constant `3`, and the third theorem of the first list removes it.
-/

@[expose] public section

universe w

namespace P0102

namespace GVFHeight

variable {e : ℝ} {K : Type w} [Field K] [Countable K] [IsAlgClosed K]

/-- Property (U) with the constant `3` for affine varieties over a countable algebraically closed
globally valued field with an element of positive height and with condition (S). -/
theorem geomUc (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) : H.GeomUc 3 := by
  intro R _ _ _ _ ℓ hℓ n B g ε hε hg hB
  obtain ⟨T⟩ := exists_volumeTheory H hpos hS R ℓ hℓ B g hg hB
  exact T.exists_point hB hε

/-- Property (U) with the constant `3` over a countable algebraically closed globally valued
field with an element of positive height and with condition (S). -/
theorem propertyUc_of_hasS (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) :
    H.PropertyUc 3 :=
  (H.geomUc hpos hS).propertyUc

/-- **Property (U)** (Theorem 5.14 of the paper on P0102, for fields with condition (S)): a
countable algebraically closed globally valued field with an element of positive height and with
condition (S) satisfies property (U). -/
theorem propertyU (H : GVFHeight e K) (hpos : ∃ x, 0 < H.ht x) (hS : H.HasS) : H.PropertyU :=
  (H.propertyUc_of_hasS hpos hS).propertyU hpos fun _ _ H' => H'.exists_extension_finiteDefects

end GVFHeight

end P0102
