module

public import Formalized.P0102.Field
public import Formalized.P0102.V4.Plucker

/-!
# The sum of two global heights

The axioms of global heights are additive. So the sum of two global heights on one field is a
global height, and its Archimedean error is the sum of the two errors.

* `P0102.GVFHeight.add`: the sum of two global heights. On the tuples different from `0` it is the
  sum of the two functions; at the tuple `0` it is `-1`, as for all heights.
* `P0102.GVFHeight.tight`: the Archimedean error of a global height can be taken to be the height
  of `2`. So a height with `ht 2 = 0` has the error `0`, and the sum of two such heights has the
  error `0` as well.
-/

@[expose] public section

universe w

namespace P0102.GVFHeight

variable {e e' : ℝ} {K : Type w} [Field K]

/-- The sum of two global heights, with the value `-1` at the tuple `0`. -/
noncomputable def add (H : GVFHeight e K) (H' : GVFHeight e' K) : GVFHeight (e + e') K :=
  ofNonzero (fun x => H.toFun x + H'.toFun x)
    (fun x hx => add_nonneg (by simpa using H.height_nonneg hx)
      (by simpa using H'.height_nonneg hx))
    (by rw [H.toFun_one_one, H'.toFun_one_one, add_zero])
    (add_le_add H.toFun_two_one_le H'.toFun_two_one_le)
    (fun σ x _ => by rw [H.toFun_comp_perm, H'.toFun_comp_perm])
    (fun x y hx hy => by
      rw [H.toFun_segre x y hx hy, H'.toFun_segre x y hx hy]
      ring)
    (fun x y _ => add_le_add (H.toFun_le_snoc x y) (H'.toFun_le_snoc x y))
    (fun x y hx hy _ => by linarith [H.toFun_add_le x y hx hy, H'.toFun_add_le x y hx hy])
    (fun x hx => by rw [H.toFun_single x hx, H'.toFun_single x hx, add_zero])

theorem add_toFun (H : GVFHeight e K) (H' : GVFHeight e' K) {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    (H.add H').toFun x = H.toFun x + H'.toFun x := ite_eq_right hx

/-- A global height is a global height with the Archimedean error `ht 2`. -/
def tight (H : GVFHeight e K) : GVFHeight (H.ht 2) K where
  toFun := H.toFun
  toFun_zero := H.toFun_zero
  toFun_one_one := H.toFun_one_one
  toFun_two_one_le := by rw [one_add_one_eq_two]; exact le_rfl
  toFun_comp_perm := H.toFun_comp_perm
  toFun_segre := H.toFun_segre
  toFun_le_snoc := H.toFun_le_snoc
  toFun_add_le x y _ _ := by
    have h1 := H.height_add_le_ht_two x y
    rw [height_fin, H.height_eq finSumFinEquiv.symm] at h1
    refine h1.trans (le_of_eq (congrArg (H.toFun · + H.ht 2) (funext fun i => ?_)))
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    · rw [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  toFun_single := H.toFun_single

@[simp]
theorem tight_toFun (H : GVFHeight e K) {n : ℕ} (x : Fin n → K) :
    H.tight.toFun x = H.toFun x := rfl

end P0102.GVFHeight
