module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Functions and permutations

Let `S` be a set and `H` a group. The pairs of a function `S → H` and a permutation of `S` form a
group, the unrestricted wreath product of `H` with the group of all permutations of `S`. A
homomorphism from a free group to this group describes how elements of `H` are multiplied along a
word when the factor that belongs to a letter depends on a position in `S`, and the letters change
the position. If `x` is the image of a word, then `x.left z` is the product for the position `z`.

* `P0017.Hol S H`: this group.
* `P0017.Hol.const`: the homomorphism that is given by the constant functions.
-/

@[expose] public section

namespace P0017

/-- The pairs of a function `S → H` and a permutation of `S`. The product is
`(y, π) (y', π') = (z ↦ y z * y' (π⁻¹ z), π π')`. -/
abbrev Hol (S H : Type*) [Group H] : Type _ :=
  (S → H) ⋊[(mulAutArrow : Equiv.Perm S →* MulAut (S → H))] Equiv.Perm S

namespace Hol

variable {S H : Type*} [Group H]

theorem mul_left_apply (x y : Hol S H) (z : S) :
    (x * y).left z = x.left z * y.left (x.right⁻¹ z) := rfl

theorem inv_left_apply (x : Hol S H) (z : S) : x⁻¹.left z = (x.left (x.right z))⁻¹ := by
  have h := mul_left_apply x⁻¹ x z
  rw [inv_mul_cancel, SemidirectProduct.inv_right, inv_inv] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- The constant functions. -/
def const : H × Equiv.Perm S →* Hol S H where
  toFun x := ⟨fun _ => x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem const_left (x : H × Equiv.Perm S) (z : S) : (const x).left z = x.1 := rfl
@[simp] theorem const_right (x : H × Equiv.Perm S) : (const x).right = x.2 := rfl

theorem ext' {x y : Hol S H} (h₁ : ∀ z, x.left z = y.left z) (h₂ : x.right = y.right) : x = y :=
  SemidirectProduct.ext (funext h₁) h₂

end Hol

end P0017
