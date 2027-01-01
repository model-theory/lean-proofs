module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# Correspondences of a commutative group

Let `V` be a commutative group, written multiplicatively. We regard a subgroup `H` of `V × V` as a
homomorphism from `V` to itself with several values: the values at `x` are the elements `y` with
`(x, y) ∈ H`. In this file we define the product `H * H'` of the values
(`P0021.Correspondence.mul`), their quotient (`P0021.Correspondence.div`), the composition
(`P0021.Correspondence.comp`), and the composition of one correspondence with the inverse of another
one (`P0021.Correspondence.quot`).

A correspondence is *finite* (`P0021.Correspondence.IsFinite`) if it has at least one value at every
element, and finitely many values at `1`. Then it has the same finite number of values at every
element. This property is preserved by the product, the quotient and the composition.
-/

@[expose] public section

open Set

universe u

namespace P0021.Correspondence

variable {V : Type u} [CommGroup V] {H H' : Subgroup (V × V)} {x y : V}

/-- The product of the values of two correspondences. -/
def mul (H H' : Subgroup (V × V)) : Subgroup (V × V) where
  carrier := {p | ∃ y y', (p.1, y) ∈ H ∧ (p.1, y') ∈ H' ∧ p.2 = y * y'}
  mul_mem' := by
    rintro _ _ ⟨y, y', h₁, h₂, h₃⟩ ⟨z, z', h₄, h₅, h₆⟩
    refine ⟨y * z, y' * z', H.mul_mem h₁ h₄, H'.mul_mem h₂ h₅, ?_⟩
    rw [Prod.snd_mul, h₃, h₆, mul_mul_mul_comm]
  one_mem' := ⟨1, 1, H.one_mem, H'.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨y, y', h₁, h₂, h₃⟩
    exact ⟨y⁻¹, y'⁻¹, H.inv_mem h₁, H'.inv_mem h₂, by rw [Prod.snd_inv, h₃, mul_inv]⟩

/-- The quotient of the values of two correspondences. -/
def div (H H' : Subgroup (V × V)) : Subgroup (V × V) where
  carrier := {p | ∃ y y', (p.1, y) ∈ H ∧ (p.1, y') ∈ H' ∧ p.2 = y * y'⁻¹}
  mul_mem' := by
    rintro _ _ ⟨y, y', h₁, h₂, h₃⟩ ⟨z, z', h₄, h₅, h₆⟩
    refine ⟨y * z, y' * z', H.mul_mem h₁ h₄, H'.mul_mem h₂ h₅, ?_⟩
    rw [Prod.snd_mul, h₃, h₆, mul_mul_mul_comm, mul_inv]
  one_mem' := ⟨1, 1, H.one_mem, H'.one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨y, y', h₁, h₂, h₃⟩
    exact ⟨y⁻¹, y'⁻¹, H.inv_mem h₁, H'.inv_mem h₂, by rw [Prod.snd_inv, h₃, mul_inv]⟩

/-- The composition of two correspondences: first `H'`, then `H`. -/
def comp (H H' : Subgroup (V × V)) : Subgroup (V × V) where
  carrier := {p | ∃ y, (p.1, y) ∈ H' ∧ (y, p.2) ∈ H}
  mul_mem' := by
    rintro _ _ ⟨y, h₁, h₂⟩ ⟨z, h₃, h₄⟩
    exact ⟨y * z, H'.mul_mem h₁ h₃, H.mul_mem h₂ h₄⟩
  one_mem' := ⟨1, H'.one_mem, H.one_mem⟩
  inv_mem' := by
    rintro _ ⟨y, h₁, h₂⟩
    exact ⟨y⁻¹, H'.inv_mem h₁, H.inv_mem h₂⟩

/-- The composition of `H` with the inverse of `H'`: the pairs `(x, z)` such that `H` and `H'` have
a common value at `x` and `z`. -/
def quot (H H' : Subgroup (V × V)) : Subgroup (V × V) where
  carrier := {p | ∃ y, (p.1, y) ∈ H ∧ (p.2, y) ∈ H'}
  mul_mem' := by
    rintro _ _ ⟨y, h₁, h₂⟩ ⟨z, h₃, h₄⟩
    exact ⟨y * z, H.mul_mem h₁ h₃, H'.mul_mem h₂ h₄⟩
  one_mem' := ⟨1, H.one_mem, H'.one_mem⟩
  inv_mem' := by
    rintro _ ⟨y, h₁, h₂⟩
    exact ⟨y⁻¹, H.inv_mem h₁, H'.inv_mem h₂⟩

theorem mem_mul {p : V × V} :
    p ∈ mul H H' ↔ ∃ y y', (p.1, y) ∈ H ∧ (p.1, y') ∈ H' ∧ p.2 = y * y' := Iff.rfl

theorem mem_div {p : V × V} :
    p ∈ div H H' ↔ ∃ y y', (p.1, y) ∈ H ∧ (p.1, y') ∈ H' ∧ p.2 = y * y'⁻¹ := Iff.rfl

theorem mem_comp {p : V × V} : p ∈ comp H H' ↔ ∃ y, (p.1, y) ∈ H' ∧ (y, p.2) ∈ H := Iff.rfl

theorem mem_quot {p : V × V} : p ∈ quot H H' ↔ ∃ y, (p.1, y) ∈ H ∧ (p.2, y) ∈ H' := Iff.rfl

/-- A correspondence is *finite* if it has finitely many values at `1`, and at least one value at
every element. -/
structure IsFinite (H : Subgroup (V × V)) : Prop where
  finite_one : {y | (1, y) ∈ H}.Finite
  total : ∀ x, ∃ y, (x, y) ∈ H

namespace IsFinite

/-- The values at an element are the products of one of these values and the values at `1`. -/
theorem _root_.P0021.Correspondence.subset_image (h : (x, y) ∈ H) :
    {z | (x, z) ∈ H} ⊆ (fun z => z * y) '' {z | (1, z) ∈ H} := fun z hz =>
  ⟨z * y⁻¹, by simpa using H.mul_mem hz (H.inv_mem h), by simp⟩

/-- A finite correspondence has finitely many values at every element. -/
theorem finite_fibre (h : IsFinite H) (x : V) : {y | (x, y) ∈ H}.Finite :=
  let ⟨_, hy⟩ := h.total x
  (h.finite_one.image _).subset (subset_image hy)

/-- There are at most as many values at `x` as at `1`. -/
theorem _root_.P0021.Correspondence.encard_fibre_le (H : Subgroup (V × V)) (x : V) :
    {y | (x, y) ∈ H}.encard ≤ {y | (1, y) ∈ H}.encard := by
  rcases {y | (x, y) ∈ H}.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  · exact (encard_le_encard (subset_image hy)).trans (encard_image_le _ _)

/-- The product of two finite correspondences is finite. -/
theorem mul (h : IsFinite H) (h' : IsFinite H') : IsFinite (mul H H') := by
  refine ⟨((h.finite_one.prod h'.finite_one).image fun p => p.1 * p.2).subset ?_, fun x => ?_⟩
  · rintro z ⟨y, y', h₁, h₂, h₃⟩
    exact ⟨(y, y'), ⟨h₁, h₂⟩, h₃.symm⟩
  · obtain ⟨y, hy⟩ := h.total x
    obtain ⟨y', hy'⟩ := h'.total x
    exact ⟨y * y', y, y', hy, hy', rfl⟩

/-- The quotient of two finite correspondences is finite. -/
theorem div (h : IsFinite H) (h' : IsFinite H') : IsFinite (div H H') := by
  refine ⟨((h.finite_one.prod h'.finite_one).image fun p => p.1 * p.2⁻¹).subset ?_, fun x => ?_⟩
  · rintro z ⟨y, y', h₁, h₂, h₃⟩
    exact ⟨(y, y'), ⟨h₁, h₂⟩, h₃.symm⟩
  · obtain ⟨y, hy⟩ := h.total x
    obtain ⟨y', hy'⟩ := h'.total x
    exact ⟨y * y'⁻¹, y, y', hy, hy', rfl⟩

/-- The composition of two finite correspondences is finite. -/
theorem comp (h : IsFinite H) (h' : IsFinite H') : IsFinite (comp H H') := by
  refine ⟨(h'.finite_one.biUnion fun y _ => h.finite_fibre y).subset ?_, fun x => ?_⟩
  · rintro z ⟨y, h₁, h₂⟩
    exact mem_biUnion (x := y) h₁ h₂
  · obtain ⟨y, hy⟩ := h'.total x
    obtain ⟨z, hz⟩ := h.total y
    exact ⟨z, y, hy, hz⟩

/-- A correspondence that is contained in a finite one and has a value at every element is finite.
-/
theorem of_le (h : IsFinite H) (hle : H' ≤ H) (h' : ∀ x, ∃ y, (x, y) ∈ H') : IsFinite H' :=
  ⟨h.finite_one.subset fun _ hy => hle hy, h'⟩

end IsFinite

end P0021.Correspondence
