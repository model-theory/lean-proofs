module

public import Formalized.P0037.Geometry

/-!
# Domination and the field operations

For independent generics the exchange argument applies directly. For a sum of two possibly
dependent generics, add a fresh generic to the first summand and subtract it from the second.
The two new summands are independent if the sum is generic. This is the additive argument
of Lemma 4 of *Generic weight and cohomological dimension of stable fields in characteristic
zero*.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037.Geometry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {F : Type w'} [Field F] {G : Geometry L κ K F} {X Y Z D : Set K} {x y z : F}

theorem Fixed.of_pts (h : G.pts x ⊆ D) : G.Fixed D x :=
  fixed_of_subset (h.trans subset_union_right)

theorem Fixed.self (G : Geometry L κ K F) (x : F) : G.Fixed (G.pts x) x :=
  .of_pts Subset.rfl

theorem Fixed.left (h : G.Fixed X x) : G.Fixed (X ∪ Y) x :=
  h.mono subset_union_left

theorem Fixed.right (h : G.Fixed Y x) : G.Fixed (X ∪ Y) x :=
  h.mono subset_union_right

theorem Fixed.zero : G.Fixed D 0 := fun _ _ τ _ => map_zero τ

theorem Fixed.one : G.Fixed D 1 := fun _ _ τ _ => map_one τ

theorem Fixed.add (h : G.Fixed D x) (h' : G.Fixed D y) : G.Fixed D (x+y) := by
  intro σ hσ τ ht
  rw [map_add, h σ hσ τ ht, h' σ hσ τ ht]

theorem Fixed.neg (h : G.Fixed D x) : G.Fixed D (-x) := by
  intro σ hσ τ ht
  rw [map_neg, h σ hσ τ ht]

theorem Fixed.sub (h : G.Fixed D x) (h' : G.Fixed D y) : G.Fixed D (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem Fixed.mul (h : G.Fixed D x) (h' : G.Fixed D y) : G.Fixed D (x*y) := by
  intro σ hσ τ ht
  rw [map_mul, h σ hσ τ ht, h' σ hσ τ ht]

theorem Fixed.inv (h : G.Fixed D x) : G.Fixed D (x⁻¹) := by
  intro σ hσ τ ht
  rw [map_inv₀, h σ hσ τ ht]

theorem Fixed.div (h : G.Fixed D x) (h' : G.Fixed D y) : G.Fixed D (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul h'.inv

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K]
  [SmallerThan κ X] {n : ℕ}

private theorem sum_step (he : Dim L κ G.base n X) (hw : G.Gen (x+y))
    (hdx : L.Dominates G.base X (G.pts x)) (hdy : L.Dominates G.base X (G.pts y))
    (hz : G.Gen z) (hi : L.ForkIndep G.base (G.pts z) (X ∪ G.pts x ∪ G.pts (x+y))) :
    L.Dominates G.base (X ∪ G.pts z) (G.pts (x+y)) := by
  have hzx : L.ForkIndep G.base X (G.pts z) := by indep only [hi]
  have hd := he.union hz.dim hzx
  have hf : G.Fixed (X ∪ G.pts x ∪ G.pts (x+y)) x := (Fixed.self G x).right.left
  obtain ⟨hu, hu'⟩ := hz.add hi hf
  have hwu : L.ForkIndep G.base (G.pts (x+y)) (G.pts (z+x)) := by indep only [hu']
  obtain ⟨hv, hv'⟩ := hw.add hwu (Fixed.self G (z+x)).neg
  have h₁ : x + y + -(z+x) = y-z := by abel
  rw [h₁] at hv hv'
  have hu₀ : G.Fixed (G.pts x ∪ G.pts z) (z+x) :=
    (Fixed.self G z).right.add (Fixed.self G x).left
  have hv₀ : G.Fixed (G.pts y ∪ G.pts z) (y-z) :=
    (Fixed.self G y).left.sub (Fixed.self G z).right
  have du := (domUnion hdx (.of_subset Subset.rfl) hzx).trans hu₀.dom
  have dv := (domUnion hdy (.of_subset Subset.rfl) hzx).trans hv₀.dom
  have h₂ : G.Fixed (G.pts (z+x) ∪ G.pts (y-z)) (x+y) := by
    have hh : (z+x)+(y-z) = x+y := by abel
    exact hh ▸ (Fixed.self G (z+x)).left.add (Fixed.self G (y-z)).right
  exact (hd.join hu.dim hv.dim du dv hv'.symm).trans h₂.dom

/-- Remove an auxiliary independent generic from a domination assertion. -/
theorem remove_fresh [SmallerThan κ Y] [SmallerThan κ D]
    (h : ∀ z, G.Gen z → L.ForkIndep G.base (G.pts z) D →
      L.Dominates G.base (X ∪ G.pts z) Y) :
    L.Dominates G.base X Y := by
  intro A ha
  refine .of_forall_finite_right fun B hs hf => ?_
  have := hf.to_subtype
  have hx : L.ForkIndep G.base X B := ha.mono_right hs
  obtain ⟨z, hz, hi⟩ := G.fresh (X ∪ B ∪ D)
  exact h z hz (hi.mono_right subset_union_right) _ (by indep only [hi, hx])

/-- A set with a decomposition which dominates both summands dominates their sum
whenever the sum is generic. The summands themselves may be dependent or nongeneric. -/
theorem dominate_sum (he : Dim L κ G.base n X) (hw : G.Gen (x+y))
    (hdx : L.Dominates G.base X (G.pts x)) (hdy : L.Dominates G.base X (G.pts y)) :
    L.Dominates G.base X (G.pts (x+y)) :=
  remove_fresh (G := G) (D := X ∪ G.pts x ∪ G.pts (x+y)) fun _ hz hi =>
    sum_step he hw hdx hdy hz hi

/-- For two generics `z` and `w` independent from `X`, domination over `X` between them
is reversible. -/
theorem swap_scalar (he : Dim L κ G.base n X) (hz : G.Gen z) (hy : G.Gen y)
    (hzi : L.ForkIndep G.base X (G.pts z)) (hyi : L.ForkIndep G.base X (G.pts y))
    (hd : L.Dominates G.base (X ∪ G.pts z) (G.pts y)) :
    Same L G.base (X ∪ G.pts z) (X ∪ G.pts y) := by
  have h₁ := he.union hz.dim hzi
  have h₂ := he.union hy.dim hyi
  have h := h₁.join he hy.dim (.of_subset subset_union_left) hd hyi
  exact ⟨h, h₁.reverse h₂ h⟩

end P0037.Geometry
