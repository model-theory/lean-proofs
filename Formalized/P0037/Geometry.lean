module

public import Formalized.P0037.Generic
public import Formalized.P0037.Dimension

/-!
# Coordinates and generic elements

A finite field extension is acted on by the automorphisms of the monster after naming
the structure constants of a basis. We record this action and a generic given in coordinates.
The base, the coordinates and the generic are constructed for every finite extension in
`Formalized.P0037.Extension`.
-/

@[expose] public section

universe u v w w'

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

/-- A coordinatized field with an additive generic of finite dimension. -/
structure Geometry (L : Language.{u, v}) (κ : Cardinal.{w}) (K : Type w) [L.Structure K]
    (F : Type w') [Field F] where
  /-- The small parameter set. -/
  base : Set K
  small : SmallerThan κ base
  /-- The number of coordinates. -/
  n : ℕ
  /-- The coordinates. -/
  coord : F ≃ (Fin n → K)
  lift : ∀ σ : K ≃[L] K, σ.Fixes base →
    ∃ τ : F ≃+* F, ∀ x, coord (τ x) = σ ∘ coord x
  many : {x | range (coord x) ⊆ base}.Infinite
  /-- A realization of the additive generic. -/
  a : F
  /-- The dimension of its coordinates. -/
  r : ℕ
  dim : Dim L κ base r (range (coord a))
  shift : ∀ x, L.ConjOver base (coord a) (coord x) →
    ∀ D : Set K, SmallerThan κ D → L.ForkIndep base (range (coord x)) D →
      ∀ b, range (coord b) ⊆ D → L.ConjOver (base ∪ D) (coord x) (coord (x+b))

namespace Geometry

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {F : Type w'} [Field F] (G : Geometry L κ K F) {X Y Z D : Set K} {x y z : F}

attribute [instance] Geometry.small

/-- The coordinates of one field element, regarded as parameters. -/
abbrev pts (x : F) : Set K := range (G.coord x)

/-- Realizations of the same type over the base. -/
def Gen (x : F) : Prop := L.ConjOver G.base (G.coord G.a) (G.coord x)

/-- The field element `x` is fixed over the base together with `D`. -/
def Fixed (D : Set K) (x : F) : Prop :=
  ∀ (σ : K ≃[L] K), σ.Fixes (G.base ∪ D) → ∀ τ : F ≃+* F,
    (∀ t, G.coord (τ t) = σ ∘ G.coord t) → τ x = x

variable {G}

theorem gen_self : G.Gen G.a := .refl _ _

theorem fixed_of_subset (h : G.pts x ⊆ G.base ∪ D) : G.Fixed D x := by
  intro σ hσ τ ht
  apply G.coord.injective
  rw [ht]
  exact hσ.comp_eq fun _ => h (mem_range_self _)

theorem Fixed.mono (h : G.Fixed X x) (hs : X ⊆ Y) : G.Fixed Y x :=
  fun σ hσ => h σ (hσ.mono (union_subset_union_right _ hs))

theorem Fixed.fixes (h : G.Fixed D x) {σ : K ≃[L] K} (hσ : σ.Fixes (G.base ∪ D)) :
    σ.Fixes (G.pts x) := by
  obtain ⟨τ, ht⟩ := G.lift σ (hσ.mono subset_union_left)
  exact Language.Equiv.fixes_range_iff.2 (by rw [← ht, h σ hσ τ ht])

theorem Gen.dim (h : G.Gen x) : Dim L κ G.base G.r (G.pts x) := by
  obtain ⟨σ, hσ, he⟩ := h
  simpa only [pts, ← he, range_comp] using G.dim.image hσ

theorem Gen.conj (h : G.Gen x) (h' : G.Gen y) : L.ConjOver G.base (G.coord x) (G.coord y) :=
  ConjOver.trans (ConjOver.symm h) h'

theorem Gen.of_conj (h : G.Gen x) (h' : L.ConjOver (G.base ∪ D) (G.coord x) (G.coord y)) :
    G.Gen y := ConjOver.trans h (h'.mono subset_union_left)

theorem indep_of_conj (hi : L.ForkIndep G.base (G.pts x) D)
    (h : L.ConjOver (G.base ∪ D) (G.coord x) (G.coord y)) :
    L.ForkIndep G.base (G.pts y) D := by
  obtain ⟨σ, hσ, he⟩ := h
  simpa only [pts, ← he, range_comp, hσ.image_eq_of_subset subset_union_right] using
    hi.image_of_fixes forkSmall_isInvariant (hσ.mono subset_union_left)

/-- Conjugate elements are carried to one another by a field automorphism over all fixed
parameters. -/
theorem lift_conj (h : L.ConjOver (G.base ∪ D) (G.coord x) (G.coord y)) :
    ∃ τ : F ≃+* F, τ x = y ∧ ∀ t, G.Fixed D t → τ t = t := by
  obtain ⟨σ, hσ, he⟩ := h
  obtain ⟨τ, ht⟩ := G.lift σ (hσ.mono subset_union_left)
  exact ⟨τ, G.coord.injective ((ht x).trans he), fun _ h' => h' _ hσ τ ht⟩

variable [BigMonster L κ K] [RegularUncountable κ] [SmallerThan κ D]

theorem Fixed.dom (h : G.Fixed D x) : L.Dominates G.base D (G.pts x) :=
  dom_of_fixed fun _ hσ => h.fixes hσ

/-- Translation by any fixed field element preserves the generic type over the parameters. -/
theorem Gen.translate (h : G.Gen x) (hi : L.ForkIndep G.base (G.pts x) D)
    (hy : G.Fixed D y) : L.ConjOver (G.base ∪ D) (G.coord x) (G.coord (x+y)) := by
  have hf : G.pts y ⊆ L.dcl K (G.base ∪ D) :=
    fun _ hs => mem_dcl_iff_forall_fixes.2 fun _ hσ => hy.fixes hσ _ hs
  have h' : L.ForkIndep G.base (G.pts x) (D ∪ G.pts y) :=
    (hi.dcl_right (forkSmall_isIdealAt G.base)).mono_right
      (union_subset ((subset_union_right.trans (subset_dcl _))) hf)
  exact (G.shift x h _ inferInstance h' y subset_union_right).mono
    (union_subset_union_right _ subset_union_left)

variable [IsSimpleIn L K]

/-- A fresh generic. -/
theorem fresh (G : Geometry L κ K F) (D : Set K) [SmallerThan κ D] :
    ∃ x : F, G.Gen x ∧ L.ForkIndep G.base (G.pts x) D := by
  obtain ⟨σ, hσ, hi⟩ := exists_fixes_forkIndep L G.base (G.pts G.a) D
  obtain ⟨τ, ht⟩ := G.lift σ hσ
  exact ⟨τ G.a, ⟨σ, hσ, (ht _).symm⟩, by rwa [pts, ht, range_comp]⟩

/-- A generic cannot vanish. -/
theorem Gen.ne_zero (h : G.Gen x) : x ≠ 0 := by
  intro e
  have hi : L.ForkIndep G.base (G.pts x) ∅ := (forkIndep_of_subset (empty_subset _) _).symm
  have hf : G.Fixed ∅ (1 : F) := fun _ _ τ _ => map_one τ
  obtain ⟨τ, he, _⟩ := lift_conj (h.translate hi hf)
  simp [e] at he

omit [IsSimpleIn L K] in
/-- An independent pair of generics have the same type over any parameters from which
the pair is independent, by comparing each of them to their sum. -/
theorem Gen.conj_of_indep (hx : G.Gen x) (hy : G.Gen y)
    (h : L.ForkIndep G.base (G.pts x) (D ∪ G.pts y))
    (h' : L.ForkIndep G.base (G.pts y) (D ∪ G.pts x)) :
    L.ConjOver (G.base ∪ D) (G.coord x) (G.coord y) := by
  have hf : G.Fixed (D ∪ G.pts y) y :=
    fixed_of_subset (subset_union_right.trans subset_union_right)
  have hf' : G.Fixed (D ∪ G.pts x) x :=
    fixed_of_subset (subset_union_right.trans subset_union_right)
  have h₁ := hx.translate h hf
  have h₂ := hy.translate h' hf'
  rw [add_comm y] at h₂
  exact (h₁.mono (union_subset_union_right _ subset_union_left)).trans
    (h₂.symm.mono (union_subset_union_right _ subset_union_left))

/-- Multiplication by a nonzero fixed element preserves the generic over the parameters. -/
theorem Gen.scale (hx : G.Gen x) (hi : L.ForkIndep G.base (G.pts x) D)
    (hc : G.Fixed D z) (hz : z ≠ 0) :
    L.ConjOver (G.base ∪ D) (G.coord x) (G.coord (z*x)) := by
  obtain ⟨y, hy, hy'⟩ := G.fresh (D ∪ G.pts x)
  have hx' : L.ForkIndep G.base (G.pts x) (D ∪ G.pts y) := by indep only [hi, hy']
  have hxy := hx.conj_of_indep hy hx' hy'
  have hf : G.Fixed (D ∪ G.pts x) (z*x) := by
    have fx : G.Fixed (D ∪ G.pts x) x :=
      fixed_of_subset (subset_union_right.trans subset_union_right)
    intro σ hσ τ ht
    rw [map_mul, (hc.mono subset_union_left) σ hσ τ ht, fx σ hσ τ ht]
  have hf' : G.Fixed (D ∪ G.pts y) (y/z) := by
    have fy : G.Fixed (D ∪ G.pts y) y :=
      fixed_of_subset (subset_union_right.trans subset_union_right)
    intro σ hσ τ ht
    rw [map_div₀, (hc.mono subset_union_left) σ hσ τ ht, fy σ hσ τ ht]
  have hy₁ := (hy.translate hy' hf).mono (union_subset_union_right _ subset_union_left)
  refine (hxy.trans hy₁).trans (ConjOver.symm ?_)
  obtain ⟨σ, hσ, he⟩ := hx.translate hx' hf'
  have hσ' := hσ.mono (union_subset_union_right _ (subset_union_left (s := D)))
  obtain ⟨τ, ht⟩ := G.lift σ (hσ.mono subset_union_left)
  have hu : τ x = x + y / z := G.coord.injective ((ht x).trans he)
  refine ⟨σ, hσ', ?_⟩
  rw [← ht, map_mul, hc σ hσ' τ ht, hu, mul_add, mul_div_cancel₀ _ hz, add_comm]

omit [IsSimpleIn L K] in
theorem Gen.add (hx : G.Gen x) (hi : L.ForkIndep G.base (G.pts x) D) (hy : G.Fixed D y) :
    G.Gen (x+y) ∧ L.ForkIndep G.base (G.pts (x+y)) D :=
  ⟨hx.of_conj (hx.translate hi hy), indep_of_conj hi (hx.translate hi hy)⟩

theorem Gen.mul (hx : G.Gen x) (hi : L.ForkIndep G.base (G.pts x) D)
    (hy : G.Fixed D y) (hne : y ≠ 0) :
    G.Gen (y*x) ∧ L.ForkIndep G.base (G.pts (y*x)) D :=
  ⟨hx.of_conj (hx.scale hi hy hne), indep_of_conj hi (hx.scale hi hy hne)⟩

/-- Use a nonforking extension of the chosen generic as the new base type. -/
def extend (G : Geometry L κ K F) (D : Set K) [SmallerThan κ D] (x : F) (h : G.Gen x)
    (hi : L.ForkIndep G.base (G.pts x) D) : Geometry L κ K F where
  base := G.base ∪ D
  small := inferInstance
  n := G.n
  coord := G.coord
  lift σ hσ := G.lift σ (hσ.mono subset_union_left)
  many := by
    apply G.many.mono
    intro x hx
    exact Subset.trans hx subset_union_left
  a := x
  r := G.r
  dim := h.dim.extend subset_union_left hi.union_base
  shift y hy E hE hye b hb := by
    have h' := h.of_conj hy
    have hy' := indep_of_conj hi hy
    have hv := G.shift y h' (D ∪ E) inferInstance (hy'.trans hye) b
      (hb.trans subset_union_right)
    rwa [union_assoc]

end Geometry

end P0037
