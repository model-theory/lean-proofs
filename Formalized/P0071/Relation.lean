module

public import Formalized.P0071.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Formalized.Common.ValuedFieldQE

/-!
# The C-relation on the group of Simonetta

Let `V` be a valuation ring of the field `K`, let `t ∈ V`, and let `G` be the group of Simonetta on
the set `V / t²V`. We write the values multiplicatively, so that `V` is the set of all `x` with
`v x ≤ 1`.

* `P0071.SimonettaGroup.cRel_of`: the C-relation in terms of the values.
* `P0071.SimonettaGroup.isCRelation_cRel`: the axioms. For (C4) we assume that `K` is algebraically
  closed and that the valuation is not trivial, because then the value group is dense.
* `P0071.SimonettaGroup.cRel_mul_left`, `P0071.SimonettaGroup.cRel_mul_right`: the C-relation is
  invariant under multiplication from both sides. The reason is that
  `a ⋆ x - a ⋆ y = (x - y) (1 + t a^p)` and `x ⋆ a - y ⋆ a = (x - y) (1 + t (x - y)^(p - 1) a)`,
  where the second factors are units.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

universe u

namespace P0071.SimonettaGroup

variable {K : Type u} [Field K] {V : ValuationSubring K} {t : V} {p : ℕ}

/-! ### The quotient ring -/

/-- The class of an element of `V` in the group. -/
def of (t : V) (p : ℕ) (x : V) : SimonettaGroup V t p := ⟨Ideal.Quotient.mk _ x⟩

theorem of_surjective : Function.Surjective (of t p) := fun ⟨x⟩ => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨x, rfl⟩

/-- Divisibility in the valuation ring `V`. -/
theorem dvd_iff_valuation_le {a b : V} : a ∣ b ↔ V.valuation b ≤ V.valuation a := by
  rw [V.valuation_le_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, by rw [hc]; exact mul_comm _ _⟩,
    fun ⟨c, hc⟩ => ⟨c, Subtype.ext (by rw [← hc]; exact mul_comm _ _)⟩⟩

/-- The elements that are `0` in the ring `V / t²V`. -/
theorem quotient_mk_eq_zero_iff {a : V} : (Ideal.Quotient.mk (Ideal.span {t ^ 2}) a = 0) ↔
    V.valuation a ≤ V.valuation (t : K) ^ 2 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_iff_valuation_le, ← map_pow]
  rfl

/-- Divisibility in the ring `V / t²V`. -/
theorem quotient_mk_dvd_iff {a b : V} :
    Ideal.Quotient.mk (Ideal.span {t ^ 2}) a ∣ Ideal.Quotient.mk (Ideal.span {t ^ 2}) b ↔
      V.valuation b ≤ max (V.valuation a) (V.valuation (t : K) ^ 2) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, ← sub_eq_zero, ← map_sub, quotient_mk_eq_zero_iff] at hc
    have h : (b : K) = a * c + ((b - a * c : V) : K) := by push_cast; ring
    rw [h]
    refine (V.valuation.map_add _ _).trans (max_le_max ?_ hc)
    rw [map_mul]
    exact mul_le_of_le_one_right' (V.valuation_le_one c)
  · intro h
    rcases le_max_iff.1 h with h | h
    · exact map_dvd _ (dvd_iff_valuation_le.2 h)
    · rw [quotient_mk_eq_zero_iff.2 h]
      exact dvd_zero _

/-- Two elements of `V` with the same class. -/
theorem of_eq_of_iff {x y : V} : of t p x = of t p y ↔
    V.valuation ((x : K) - y) ≤ V.valuation (t : K) ^ 2 := by
  rw [SimonettaGroup.ext_iff, ← sub_eq_zero]
  exact (iff_of_eq (by rw [of, of, ← map_sub])).trans quotient_mk_eq_zero_iff

/-- **The C-relation in terms of the values.** For elements `x`, `y`, `z` of `V`, the relation
`C(x; y, z)` holds for their classes if and only if `v (x - y)` is larger than `v (y - z)` and
than `v (t²)`. -/
theorem cRel_of {x y z : V} : cRel (of t p x) (of t p y) (of t p z) ↔
    V.valuation ((y : K) - z) < V.valuation ((x : K) - y) ∧
      V.valuation (t : K) ^ 2 < V.valuation ((x : K) - y) := by
  rw [← max_lt_iff, ← not_le]
  exact not_congr ((iff_of_eq (by rw [of, of, of, ← map_sub, ← map_sub])).trans
    quotient_mk_dvd_iff)

/-! ### The axioms -/

/-- **The axioms.** If `K` is algebraically closed and the valuation is not trivial, then
`P0071.SimonettaGroup.cRel` is a C-relation. -/
theorem isCRelation_cRel [IsAlgClosed K] (hV : V ≠ ⊤) : IsCRelation (cRel (V := V) (t := t)
    (p := p)) where
  symm {x y z} h := by
    obtain ⟨x, rfl⟩ := of_surjective x
    obtain ⟨y, rfl⟩ := of_surjective y
    obtain ⟨z, rfl⟩ := of_surjective z
    rw [cRel_of] at h ⊢
    have h₁ : V.valuation ((x : K) - z) = V.valuation ((x : K) - y) := by
      rw [← V.valuation.map_add_eq_of_lt_left h.1, sub_add_sub_cancel]
    rw [h₁, V.valuation.map_sub_swap]
    exact h
  not_swap {x y z} h h' := by
    obtain ⟨x, rfl⟩ := of_surjective x
    obtain ⟨y, rfl⟩ := of_surjective y
    obtain ⟨z, rfl⟩ := of_surjective z
    rw [cRel_of] at h h'
    have h₁ : V.valuation ((x : K) - z) = V.valuation ((x : K) - y) := by
      rw [← V.valuation.map_add_eq_of_lt_left h.1, sub_add_sub_cancel]
    rw [h₁, V.valuation.map_sub_swap] at h'
    exact lt_irrefl _ h'.1
  or_of_rel {x y z} w h := by
    obtain ⟨x, rfl⟩ := of_surjective x
    obtain ⟨y, rfl⟩ := of_surjective y
    obtain ⟨z, rfl⟩ := of_surjective z
    obtain ⟨w, rfl⟩ := of_surjective w
    rw [cRel_of, ← max_lt_iff] at h
    rw [cRel_of, cRel_of, ← max_lt_iff]
    rcases lt_or_ge (max (V.valuation ((y : K) - z)) (V.valuation (t : K) ^ 2))
      (V.valuation ((w : K) - y)) with h₁ | h₁
    · exact .inl h₁
    · -- now `w` and `y` are closer to each other than to `x`
      have h₂ := h₁.trans_lt h
      have h₃ : V.valuation ((x : K) - w) = V.valuation ((x : K) - y) := by
        rw [V.valuation.map_sub_swap] at h₂
        rw [← V.valuation.map_add_eq_of_lt_left h₂, sub_add_sub_cancel]
      refine .inr ⟨?_, h₃ ▸ (max_lt_iff.1 h).2⟩
      rw [h₃, ← sub_add_sub_cancel (w : K) y z]
      exact (V.valuation.map_add _ _).trans_lt (max_lt h₂ (max_lt_iff.1 h).1)
  exists_rel {x y} h := by
    obtain ⟨x, rfl⟩ := of_surjective x
    obtain ⟨y, rfl⟩ := of_surjective y
    rw [Ne, of_eq_of_iff, not_le, ← map_pow] at h
    obtain ⟨c, hc, hc'⟩ := V.exists_valuation_between hV h
    have hcV : c ∈ V := V.mem_of_valuation_le_one c (hc'.le.trans (V.valuation_le_one (x - y)))
    rw [map_pow] at hc
    refine ⟨of t p (y - ⟨c, hcV⟩), fun h' => ?_, cRel_of.2 ⟨?_, hc.trans hc'⟩⟩
    · rw [of_eq_of_iff] at h'
      refine hc.not_ge (le_trans (le_of_eq ?_) h')
      rw [V.valuation.map_sub_swap]
      exact congrArg _ (by push_cast; ring)
    · refine lt_of_eq_of_lt (congrArg _ ?_) hc'
      push_cast
      ring

/-! ### Invariance -/

variable [Fact p.Prime] [CharP K p]

/-- The elements `1 + t a` of the ring `V / t²V` are units. -/
theorem isUnit_one_add (a : V ⧸ Ideal.span {t ^ 2}) : IsUnit (1 + tBar t * a) :=
  .of_mul_eq_one (1 - tBar t * a) (by linear_combination (-(a * a)) * tBar_mul_tBar (t := t))

omit [Fact p.Prime] [CharP K p] in
/-- **The C-relation is invariant under multiplication from the left.** -/
theorem cRel_mul_left (g x y z : SimonettaGroup V t p) :
    cRel (g * x) (g * y) (g * z) ↔ cRel x y z := by
  have h (x y : SimonettaGroup V t p) :
      (g * x).val - (g * y).val = (x.val - y.val) * (1 + tBar t * g.val ^ p) := by
    rw [val_mul, val_mul]
    ring
  rw [cRel, cRel, h, h, (isUnit_one_add _).dvd_mul_right, (isUnit_one_add _).mul_right_dvd]

/-- **The C-relation is invariant under multiplication from the right.** -/
theorem cRel_mul_right (g x y z : SimonettaGroup V t p) :
    cRel (x * g) (y * g) (z * g) ↔ cRel x y z := by
  have h (x y : SimonettaGroup V t p) : (x * g).val - (y * g).val =
      (x.val - y.val) * (1 + tBar t * ((x.val - y.val) ^ (p - 1) * g.val)) := by
    have h₁ : x.val ^ p = (x.val - y.val) * (x.val - y.val) ^ (p - 1) + y.val ^ p := by
      rw [mul_pow_sub_one (Fact.out : p.Prime).ne_zero, ← add_pow_p, sub_add_cancel]
    rw [val_mul, val_mul, h₁]
    ring
  rw [cRel, cRel, h, h, (isUnit_one_add _).dvd_mul_right, (isUnit_one_add _).mul_right_dvd]

end P0071.SimonettaGroup
