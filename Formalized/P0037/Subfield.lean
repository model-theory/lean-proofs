module

public import Formalized.P0037.Operations
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# A subfield associated with a family of weight-one tuples

A nonzero element `x` need not be generic. Multiply it by a fresh generic `z` and ask whether
the given family together with `z` dominates `x*z`. This condition is closed under the field
operations. On generics it is equivalent to domination by the original family. This implements
the auxiliary-generic argument of Lemma 5 without induction on rational expressions.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037.Geometry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {F : Type w'} [Field F] (G : Geometry L κ K F)
  {X Y Z D : Set K} {x y z : F} {n : ℕ}

/-- After multiplication by a sufficiently fresh generic `z`, the value is dominated
by the parameters `X` together with `z`. -/
def Scaled (X : Set K) (x : F) : Prop :=
  ∃ D : Set K, SmallerThan κ D ∧ ∀ z, G.Gen z → L.ForkIndep G.base (G.pts z) D →
    L.Dominates G.base (X ∪ G.pts z) (G.pts (x*z))

variable {G} [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
  [SmallerThan κ X]

/-- Domination implies membership in the associated field. -/
theorem scaled_of_dom (hd : L.Dominates G.base X (G.pts x)) : G.Scaled X x := by
  refine ⟨X, inferInstance, fun z _ hz => ?_⟩
  have h : G.Fixed (G.pts x ∪ G.pts z) (x*z) :=
    (Fixed.self G x).left.mul (Fixed.self G z).right
  exact (domUnion hd (.of_subset Subset.rfl) hz.symm).trans h.dom

theorem scaled_of_fixed (hf : G.Fixed ∅ x) : G.Scaled X x :=
  scaled_of_dom ((Dominates.of_subset (empty_subset X)).trans hf.dom)

/-- Multiplication preserves the condition, using the first scaled generic as the
auxiliary generic for the second multiplication. -/
theorem Scaled.mul (he : Dim L κ G.base n X) (hx : G.Scaled X x) (hy : G.Scaled X y) :
    G.Scaled X (x*y) := by
  by_cases h : y = 0
  · rw [h, mul_zero]
    exact scaled_of_fixed .zero
  obtain ⟨A, ha, hu⟩ := hx
  obtain ⟨B, hb, hv⟩ := hy
  refine ⟨X ∪ A ∪ B ∪ G.pts y, inferInstance, fun z hz hi => ?_⟩
  have hf : G.Fixed (X ∪ A ∪ B ∪ G.pts y) y := (Fixed.self G y).right
  obtain ⟨hw, hw'⟩ := hz.mul hi hf h
  have hd := hv z hz (by indep only [hi])
  have hs := swap_scalar he hz hw (by indep only [hi]) (by indep only [hw']) hd
  rw [mul_assoc]
  exact hs.forward.trans (hu _ hw (by indep only [hw']))

theorem Scaled.inv (he : Dim L κ G.base n X) (hx : G.Scaled X x) : G.Scaled X x⁻¹ := by
  by_cases h : x = 0
  · rw [h, inv_zero]
    exact scaled_of_fixed .zero
  obtain ⟨A, ha, hu⟩ := hx
  refine ⟨X ∪ A ∪ G.pts x, inferInstance, fun z hz hi => ?_⟩
  have hf : G.Fixed (X ∪ A ∪ G.pts x) x⁻¹ := (Fixed.self G x).right.inv
  obtain ⟨hw, hw'⟩ := hz.mul hi hf (inv_ne_zero h)
  have hd := hu _ hw (by indep only [hw'])
  rw [mul_inv_cancel_left₀ h] at hd
  have hs := swap_scalar he hw hz (by indep only [hw']) (by indep only [hi]) hd
  exact hs.backward.trans (.of_subset subset_union_right)

theorem Scaled.add (he : Dim L κ G.base n X) (hx : G.Scaled X x) (hy : G.Scaled X y) :
    G.Scaled X (x+y) := by
  by_cases h : x+y = 0
  · rw [h]
    exact scaled_of_fixed .zero
  obtain ⟨A, ha, hu⟩ := hx
  obtain ⟨B, hb, hv⟩ := hy
  refine ⟨X ∪ A ∪ B ∪ G.pts (x+y), inferInstance, fun z hz hi => ?_⟩
  have hf : G.Fixed (X ∪ A ∪ B ∪ G.pts (x+y)) (x+y) := (Fixed.self G _).right
  have hw := (hz.mul hi hf h).1
  rw [add_mul] at hw ⊢
  exact dominate_sum (he.union hz.dim (by indep only [hi])) hw
    (hu _ hz (by indep only [hi])) (hv _ hz (by indep only [hi]))

/-- On generic elements the scaling condition implies domination. -/
theorem Scaled.dominated (he : Dim L κ G.base n X) (hx : G.Scaled X x) (hg : G.Gen x) :
    L.Dominates G.base X (G.pts x) := by
  obtain ⟨A, ha, hu⟩ := hx
  apply remove_fresh (G := G) (D := A ∪ X ∪ G.pts x)
  intro z hz hi
  have hd := hu z hz (by indep only [hi])
  have hf : G.Fixed (G.pts z) z := Fixed.self _ _
  have h : L.ForkIndep G.base (G.pts x) (G.pts z) := by indep only [hi]
  obtain ⟨hw, hw'⟩ := hg.mul h hf hz.ne_zero
  rw [mul_comm z x] at hw hw'
  have he' := he.union hz.dim (by indep only [hi])
  have hfix : G.Fixed (G.pts (x*z) ∪ G.pts z) x := by
    have hdiv := (Fixed.self G (x*z)).left.div (Fixed.self G z).right
    rwa [mul_div_cancel_right₀ _ hz.ne_zero] at hdiv
  exact (he'.join hw.dim hz.dim hd (.of_subset subset_union_right) hw').trans hfix.dom

/-- The subfield attached to an arbitrary set of finite dimension. -/
def fieldOf (he : Dim L κ G.base n X) : Subfield F where
  carrier := {x | G.Scaled X x}
  zero_mem' := scaled_of_fixed .zero
  one_mem' := scaled_of_fixed .one
  add_mem' := Scaled.add he
  mul_mem' := Scaled.mul he
  inv_mem' _ := Scaled.inv he
  neg_mem' {x} hx := by
    have h : G.Scaled X (-1) := scaled_of_fixed Fixed.one.neg
    simpa using h.mul he hx

theorem mem_fieldOf (he : Dim L κ G.base n X)
    (hd : L.Dominates G.base X (G.pts x)) : x ∈ G.fieldOf he :=
  scaled_of_dom hd

theorem Gen.mem_fieldOf_iff (hg : G.Gen x) (he : Dim L κ G.base n X) :
    x ∈ G.fieldOf he ↔ L.Dominates G.base X (G.pts x) :=
  ⟨fun h => Scaled.dominated he h hg, mem_fieldOf he⟩

/-- The fixed field of the base, used as constants in the field-theoretic argument. -/
def constants (G : Geometry L κ K F) : Subfield F where
  carrier := {x | G.Fixed ∅ x}
  zero_mem' := .zero
  one_mem' := .one
  add_mem' := Fixed.add
  mul_mem' := Fixed.mul
  inv_mem' _ := Fixed.inv
  neg_mem' := Fixed.neg

omit [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] in
theorem constants_infinite (G : Geometry L κ K F) : Infinite G.constants := by
  apply infinite_coe_iff.2
  apply G.many.mono
  intro x hx
  exact fixed_of_subset (G := G) (Subset.trans hx subset_union_left)

theorem constants_le (he : Dim L κ G.base n X) : G.constants ≤ G.fieldOf he :=
  fun _ h => scaled_of_fixed h

end P0037.Geometry
