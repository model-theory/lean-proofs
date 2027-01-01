module

public import Formalized.P0086.General.ValueElementary
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# P0086: value types of products and roots

Let `a` and `b` be families of elements of a valued field `(U, W)` that have the same value type
(`P0086.SameValueType`). We show that this is inherited by families of elements whose values are
roots of products of the values of `a` and `b`. The reason is that roots are unique in an ordered
abelian group.

## Main results

* `P0086.sameType_of_pow_eq_lift`: the statement for families of elements of an ordered abelian
  group. The products are written as images of elements of a free group.
* `P0086.SameValueType.of_pow_eq_lift` and `P0086.SameValueType.of_valuation_pow_eq`: the statement
  for families of elements of a valued field.
* `P0086.SameValueType.exists_valuation_pow_eq`: if the value of `a i` has an `n`-th root in the
  value group, then so has the value of `b i`.
-/

@[expose] public section

open Cardinal FirstOrder FirstOrder.Language TauCeti

universe u v

namespace P0086

attribute [local instance] orderedGroupStructure

/-! ### Ordered abelian groups -/

section OrderedGroup

/-- Every element of a free group is given by a term of the language of ordered groups. -/
theorem exists_term_forall_realize_eq_lift {ι : Type u} (x : FreeGroup ι) :
    ∃ t : orderedGroup.Term ι, ∀ (Γ : Type v) [Group Γ] [LE Γ] (a : ι → Γ),
      t.realize a = FreeGroup.lift a x := by
  suffices h : ∃ t : Language.group.Term ι, ∀ (Γ : Type v) [Group Γ] (a : ι → Γ),
      letI := Group.structureOfGroup Γ; t.realize a = FreeGroup.lift a x by
    obtain ⟨t, ht⟩ := h
    refine ⟨LHom.sumInl.onTerm t, fun Γ _ _ a => ?_⟩
    let := Group.structureOfGroup Γ
    have := orderedGroupStructure_isExpansionOn (Γ := Γ)
    rw [LHom.realize_onTerm]
    exact ht Γ a
  induction x using FreeGroup.induction_on with
  | one =>
    refine ⟨1, fun Γ _ a => ?_⟩
    let := Group.structureOfGroup Γ
    rw [Group.realize_one, map_one]
  | of i =>
    refine ⟨.var i, fun Γ _ a => ?_⟩
    let := Group.structureOfGroup Γ
    rw [Term.realize_var, FreeGroup.lift_apply_of]
  | inv_of i h =>
    obtain ⟨t, ht⟩ := h
    refine ⟨t⁻¹, fun Γ _ a => ?_⟩
    let := Group.structureOfGroup Γ
    rw [Group.realize_inv, map_inv, ht]
  | mul x y hx hy =>
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, hs⟩ := hy
    refine ⟨t * s, fun Γ _ a => ?_⟩
    let := Group.structureOfGroup Γ
    rw [Group.realize_mul, map_mul, ht, hs]

variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] {ι J : Type*} {a b : ι → Γ}

/-- Let `a` and `b` have the same type. If a finite tuple `c` satisfies a formula and its entries
are roots of products of members of `a`, then there is a tuple `d` that satisfies the formula and
whose entries are roots of the corresponding products of members of `b`. -/
theorem exists_realize_and_pow_eq_lift (h : orderedGroup.SameType a b) {β : Type*} [Finite β]
    {φ : orderedGroup.Formula β} {c : β → Γ} (hc : φ.Realize c) {n : β → ℕ} {x : β → FreeGroup ι}
    (hx : ∀ j, c j ^ n j = FreeGroup.lift a (x j)) :
    ∃ d : β → Γ, φ.Realize d ∧ ∀ j, d j ^ n j = FreeGroup.lift b (x j) := by
  classical
  have := Fintype.ofFinite β
  choose t ht using fun j => exists_term_forall_realize_eq_lift (x j)
  choose s hs using fun j =>
    exists_term_forall_realize_eq_lift (FreeGroup.of (Sum.inr j : ι ⊕ β) ^ n j)
  let χ (j : β) : orderedGroup.Formula (ι ⊕ β) := (s j).equal ((t j).relabel Sum.inl)
  have hχ (a : ι → Γ) (c : β → Γ) (j : β) :
      (χ j).Realize (Sum.elim a c) ↔ c j ^ n j = FreeGroup.lift a (x j) := by
    rw [Formula.realize_equal, Term.realize_relabel, hs, ht, map_pow, FreeGroup.lift_apply_of,
      Sum.elim_inr, Sum.elim_comp_inl]
  obtain ⟨d, hd⟩ := h.exists_forall_realize_sumElim
    (insert (φ.relabel Sum.inr) (Finset.univ.image χ)) (x := c) fun ψ hψ => by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · rwa [Formula.realize_relabel, Sum.elim_comp_inr]
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hψ
        exact (hχ a c j).2 (hx j)
  refine ⟨d, ?_, fun j => (hχ b d j).1 (hd _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem χ (Finset.mem_univ j))))⟩
  have h1 := hd _ (Finset.mem_insert_self _ _)
  rwa [Formula.realize_relabel, Sum.elim_comp_inr] at h1

/-- **Types of roots of products.** Let `a` and `b` be families of elements of an ordered abelian
group that have the same type. If the members of the family `c` are roots of products of members of
`a`, and the members of `d` are roots of the corresponding products of members of `b`, then `c` and
`d` have the same type. -/
theorem sameType_of_pow_eq_lift [IsOrderedMonoid Γ] (h : orderedGroup.SameType a b) {c d : J → Γ}
    (H : ∀ j, ∃ n : ℕ, n ≠ 0 ∧ ∃ x : FreeGroup ι,
      c j ^ n = FreeGroup.lift a x ∧ d j ^ n = FreeGroup.lift b x) :
    orderedGroup.SameType c d := by
  choose n hn x hc hd using H
  have key {a b : ι → Γ} {c d : J → Γ} (h : orderedGroup.SameType a b)
      (hc : ∀ j, c j ^ n j = FreeGroup.lift a (x j))
      (hd : ∀ j, d j ^ n j = FreeGroup.lift b (x j)) (s : Finset J) (φ : orderedGroup.Formula s)
      (hφ : φ.Realize fun j => c j) : φ.Realize fun j => d j := by
    obtain ⟨d', hφ', hd'⟩ := exists_realize_and_pow_eq_lift h hφ fun j => hc j
    convert hφ' using 1
    funext j
    exact pow_left_injective (hn j) ((hd j).trans (hd' j).symm)
  exact .of_finset fun s φ => ⟨key h hc hd s φ, key h.symm hd hc s φ⟩

end OrderedGroup

/-! ### Valued fields -/

section ValuedField

variable {U : Type*} [Field U] {W : ValuationSubring U} {ι J : Type*} {a b : ι → U}

theorem valueUnit_mul {x y : U} (hx : x ≠ 0) (hy : y ≠ 0) :
    valueUnit W (x * y) = valueUnit W x * valueUnit W y :=
  (valueUnit_eq_mul_iff (mul_ne_zero hx hy) hx hy).2 (map_mul _ _ _)

theorem valueUnit_pow (x : U) (n : ℕ) (hn : n ≠ 0) :
    valueUnit W (x ^ n) = valueUnit W x ^ n := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow hn, valueUnit_zero, one_pow]
  · refine Units.ext ?_
    rw [coe_valueUnit W (pow_ne_zero n hx), Units.val_pow_eq_pow_val, coe_valueUnit W hx, map_pow]

theorem valueUnit_pow_eq_of_valuation_pow_eq {x y : U} {n : ℕ} (hn : n ≠ 0)
    (h : W.valuation x ^ n = W.valuation y) : valueUnit W x ^ n = valueUnit W y := by
  rw [← valueUnit_pow x n hn]
  exact valueUnit_congr (by rw [map_pow, h])

namespace SameValueType

/-- **Value types of roots of products.** If the members of the family `c` have values that are
roots of products of values of members of `a`, and the values of the members of `d` are roots of the
corresponding products for `b`, then `c` and `d` have the same value type. -/
theorem of_pow_eq_lift (h : SameValueType W a b) {c d : J → U} (h0 : ∀ j, c j = 0 ↔ d j = 0)
    (H : ∀ j, ∃ n : ℕ, n ≠ 0 ∧ ∃ x : FreeGroup ι,
      valueUnit W (c j) ^ n = FreeGroup.lift (fun i => valueUnit W (a i)) x ∧
        valueUnit W (d j) ^ n = FreeGroup.lift (fun i => valueUnit W (b i)) x) :
    SameValueType W c d :=
  ⟨h0, sameType_of_pow_eq_lift h.sameType H⟩

/-- **Value types of roots.** If the values of the members of `c` are roots of values of members of
`a`, and the values of the members of `d` are roots of the values of the corresponding members of
`b`, then `c` and `d` have the same value type. -/
theorem of_valuation_pow_eq (h : SameValueType W a b) {c d : J → U}
    (H : ∀ j, ∃ n : ℕ, n ≠ 0 ∧ ∃ i, W.valuation (c j) ^ n = W.valuation (a i) ∧
      W.valuation (d j) ^ n = W.valuation (b i)) : SameValueType W c d := by
  refine h.of_pow_eq_lift (fun j => ?_) fun j => ?_
  · obtain ⟨n, hn, i, hc, hd⟩ := H j
    rw [← W.valuation.zero_iff, ← pow_eq_zero_iff hn, hc, W.valuation.zero_iff, h.eq_zero_iff,
      ← W.valuation.zero_iff, ← hd, pow_eq_zero_iff hn, W.valuation.zero_iff]
  · obtain ⟨n, hn, i, hc, hd⟩ := H j
    refine ⟨n, hn, .of i, ?_, ?_⟩
    · rw [FreeGroup.lift_apply_of]
      exact valueUnit_pow_eq_of_valuation_pow_eq hn hc
    · rw [FreeGroup.lift_apply_of]
      exact valueUnit_pow_eq_of_valuation_pow_eq hn hd

/-- Let `a` and `b` have the same value type. If the value of `a i` is an `n`-th power in the value
group, then the value of `b i` is an `n`-th power as well. -/
theorem exists_valuation_pow_eq (h : SameValueType W a b) {i : ι} {n : ℕ} (hn : n ≠ 0) {x : U}
    (hx : W.valuation x ^ n = W.valuation (a i)) :
    ∃ y : U, W.valuation y ^ n = W.valuation (b i) := by
  by_cases h0 : b i = 0
  · exact ⟨0, by rw [h0, map_zero, zero_pow hn]⟩
  obtain ⟨d, -, hd⟩ := exists_realize_and_pow_eq_lift h.sameType (β := Unit) (φ := ⊤)
    (c := fun _ => valueUnit W x) (by simp) (n := fun _ => n) (x := fun _ => .of i) fun _ => by
      rw [FreeGroup.lift_apply_of]
      exact valueUnit_pow_eq_of_valuation_pow_eq hn hx
  obtain ⟨y, hy, hyd⟩ := exists_valueUnit_eq (d ())
  refine ⟨y, ?_⟩
  have h1 := congrArg Units.val (hd ())
  rwa [FreeGroup.lift_apply_of, ← hyd, Units.val_pow_eq_pow_val, coe_valueUnit W hy,
    coe_valueUnit W h0] at h1

end SameValueType

end ValuedField

end P0086
