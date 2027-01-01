module

public import Formalized.P0055.Circle
public import Mathlib.Algebra.Order.ToIntervalMod

/-!
# P0055: the half circle and the cyclic order

The paper equips the group `ℚ²` with the linear order `λ(v) < λ(w)` and with the cyclic order `C`
that is pulled back from the circle `ℝ/ℤ` along the map `v ↦ μ(v) + ℤ`. The structure `P0055.V` has
the set `A` of all `v` with `θ(v) < 1/2` instead of `C`. This file proves that each of `A` and `C`
is definable from the other one and the group, without parameters and without quantifiers.

* `P0055.Cyc`: the cyclic order `C`. It is defined with the cyclic order on `ℝ/ℤ` in Mathlib.
* `P0055.half_iff_cyc`: the set `A` is defined by the formula `x = 0 ∨ C(0, x, x + x)`.
* `P0055.definable_cyc`: the relation `C` is definable in `P0055.V`. By `P0055.th_le_iff`, the
  relation `θ(v) ≤ θ(w)` is a Boolean combination of `A(v)`, `A(w)` and `A(w - v)`, and by
  `P0055.cyc_iff`, the relation `C` is a Boolean combination of such relations.

So the structures `(ℚ², +, <, C)` and `(ℚ², +, <, A)` have the same definable sets. The same
formulas turn every model of one of the two theories into a model of the other one, with the same
definable sets. So it does not matter for the results which of the two structures is used.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set

namespace P0055

/-- The cyclic order `C` on `ℚ²`: the points `μ(u) + ℤ`, `μ(v) + ℤ` and `μ(w) + ℤ` of the circle
`ℝ/ℤ` are distinct, and on the way around the circle in the positive direction that starts at the
first point, one meets the second point before the third. -/
def Cyc (u v w : V) : Prop :=
  sbtw (mu u : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) (mu v) (mu w)

/-- The cyclic order in terms of the positions of the points on the circle. -/
theorem cyc_iff {u v w : V} : Cyc u v w ↔
    (th u < th v ∧ th v < th w) ∨ (th v < th w ∧ th w < th u) ∨ (th w < th u ∧ th u < th v) := by
  have h (v : V) : (mu v : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = th v := by
    refine QuotientAddGroup.eq.2 ⟨-⌊mu v⌋, ?_⟩
    change -⌊mu v⌋ • (1 : ℝ) = -mu v + Int.fract (mu v)
    rw [zsmul_one, Int.cast_neg, Int.fract, neg_add_eq_sub, sub_sub_cancel_left]
  have hIco (v w : V) : toIcoMod (zero_lt_one' ℝ) (th w) (th v) =
      if th w ≤ th v then th v else th v + 1 := by
    split_ifs with h
    · exact (toIcoMod_eq_self _).2 ⟨h, by linarith [th_nonneg w, th_lt_one v]⟩
    · rw [← toIcoMod_add_right]
      exact (toIcoMod_eq_self _).2 ⟨by linarith [th_nonneg v, th_lt_one w], by linarith⟩
  have hIoc (v w : V) : toIocMod (zero_lt_one' ℝ) (th w) (th v) =
      if th w < th v then th v else th v + 1 := by
    split_ifs with h
    · exact (toIocMod_eq_self _).2 ⟨h, by linarith [th_nonneg w, th_lt_one v]⟩
    · rw [← toIocMod_add_right]
      exact (toIocMod_eq_self _).2 ⟨by linarith [th_nonneg v, th_lt_one w], by linarith⟩
  rw [Cyc, h, h, h, sbtw_iff_not_btw, QuotientAddGroup.btw_coe_iff, not_le, hIco, hIoc]
  have := th_nonneg u
  have := th_nonneg v
  have := th_lt_one u
  have := th_lt_one v
  grind

/-- Only the element `0` has the position `0` on the circle. -/
theorem th_ne_zero {v : V} (hv : v ≠ 0) : th v ≠ 0 := by
  intro h
  refine hv (eq_zero_of_mu_eq_ratCast (q := ⌊mu v⌋) ?_)
  have := Int.floor_add_fract (mu v)
  rw [show Int.fract (mu v) = 0 from h, add_zero] at this
  exact_mod_cast this.symm

/-- The half circle `A` is definable from the cyclic order. -/
theorem half_iff_cyc (x : V) : th x < 1 / 2 ↔ x = 0 ∨ Cyc 0 x (x + x) := by
  have h₀ : th 0 = 0 := by simp [th]
  by_cases hx : x = 0
  · simp [hx, h₀]
  · have h₁ : 0 < th x := (th_nonneg x).lt_of_ne' (th_ne_zero hx)
    have h₂ := th_lt_one x
    have h₃ := th_nonneg (x + x)
    rw [cyc_iff, h₀, or_iff_right hx]
    rcases th_add_eq x x with h | h
    · exact ⟨fun h' => Or.inl ⟨h₁, by linarith⟩, fun _ => by linarith [th_lt_one (x + x)]⟩
    · constructor
      · intro h'
        linarith
      · rintro (h' | h' | h') <;> linarith [h'.1, h'.2]

/-- The order of the positions on the circle is definable from the half circle `A`: the relation
`θ(v) ≤ θ(w)` holds if and only if `v` belongs to `A` and `w` does not, or `v` and `w` belong to the
same half of the circle and `w - v` belongs to `A`. -/
theorem th_le_iff (v w : V) : th v ≤ th w ↔ (th v < 1 / 2 ∧ ¬ th w < 1 / 2) ∨
    ((th v < 1 / 2 ↔ th w < 1 / 2) ∧ th (w + -v) < 1 / 2) := by
  have := th_nonneg v
  have := th_nonneg w
  have := th_nonneg (w + -v)
  have := th_lt_one v
  have := th_lt_one w
  have := th_lt_one (w + -v)
  have h := th_add_eq (w + -v) v
  rw [neg_add_cancel_right] at h
  grind

/-- The cyclic order is definable in the structure `P0055.V` without parameters. -/
theorem definable_cyc : (∅ : Set V).Definable lang {z : Fin 3 → V | Cyc (z 0) (z 1) (z 2)} := by
  have key (i j : Fin 3) : (∅ : Set V).Definable lang {z : Fin 3 → V | th (z i) < th (z j)} := by
    let a : lang.Formula (Fin 3) := halfF (.var i)
    let b : lang.Formula (Fin 3) := halfF (.var j)
    let c : lang.Formula (Fin 3) := halfF (mulT (.var i) (invT (.var j)))
    refine empty_definable_iff.2 ⟨((b ⊓ a.not) ⊔ ((b.iff a) ⊓ c)).not, ?_⟩
    ext z
    rw [mem_ofPred_eq, ← not_le, th_le_iff]
    simp [a, b, c]
  simp only [cyc_iff]
  exact ((key 0 1).inter (key 1 2)).union
    (((key 1 2).inter (key 2 0)).union ((key 2 0).inter (key 0 1)))

end P0055
