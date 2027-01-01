module

public import Formalized.Common.DefinableOver
public import Formalized.Common.Generic.CoordSpace
public import Formalized.Common.PregeometryRank
public import PaperLib.ModelTheory.Geometric.OMinimal.Basic
public import TauCeti.ModelTheory.Saturation.Basic
import Formalized.Common.SaturatedDefinable
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# Generic points in saturated o-minimal expansions of ordered fields

Let `K` be an ordered field with an o-minimal structure in which the field operations are definable
without parameters. Then the definable closure `L.dcl K` is a pregeometry. For a point `x` of a
space with coordinates (`CoordSpace`) and a set `D` of parameters let `dim L D x` be the rank of the
coordinates of `x` over `D`. The point `x` is *generic* over `D` (`FirstOrder.Language.IsGen`) if
its coordinates are pairwise different and independent over `D`, that is, if `dim L D x` is the
number of coordinates.

The rules for generic points are consequences of the laws of a pregeometry: a pair is generic if and
only if one component is generic, and the other one is generic over the first one
(`isGen_prod_iff`); a point is generic if it determines a generic point with the same number of
coordinates (`IsGen.of_crd_subset`, `IsGen.of_map`); the sum of a generic point and a point that is
definable over `D` is generic (`IsGen.add_right`).

The values of definable functions at `x` are definable over `x` (`DefinableOver.crd_subset`), and if
`y` is definable over `x`, then there is a definable function that maps `x` to `y`
(`exists_definableOver_eq`).

The structure `K` is supposed to be `κ`-saturated for an uncountable cardinal `κ` that is larger
than the language (`FirstOrder.Language.IsBig`). Then a definable set is finite if all its points
are definable over a set with fewer than `κ` elements (`IsBig.finite_of_crd_subset`). The file
`Formalized.Common.Generic.Nhds` shows that definable conditions that hold at a generic point hold
near this point.
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

namespace FirstOrder.Language

/-- The coordinates of a point are definable without parameters, and so is the point with given
coordinates. -/
class DefinableCoord (L : Language.{u, v}) (K X : Type w) [Field K] [TopologicalSpace K]
    [L.Structure K] [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
    [PlotSpace L K X] : Prop where
  /-- The coordinates of a point are definable. -/
  coord : L.DefinableOver (∅ : Set K) (coord K : X → Idx K X → K)
  /-- The point with given coordinates is definable. -/
  symm : L.DefinableOver (∅ : Set K) (coordEquiv K X).symm

/-! ### Elements of the definable closure -/

section Dcl

variable {L : Language.{u, v}} {M : Type*} [L.Structure M] {A : Set M}

/-- The definable closure of a set that is definable over `A` is contained in the definable closure
of `A`. -/
theorem dcl_subset_dcl {B : Set M} (h : B ⊆ L.dcl M A) : L.dcl M B ⊆ L.dcl M A :=
  (L.dcl M).le_closure_iff.1 h

/-- What is definable over `A` and elements that are definable over `A` is definable over `A`. -/
theorem dcl_union_subset {B S : Set M} (h : B ⊆ L.dcl M A) (h' : S ⊆ L.dcl M (A ∪ B)) :
    S ⊆ L.dcl M A :=
  h'.trans (dcl_subset_dcl (union_subset ((L.dcl M).le_closure A) h))

/-- What is definable over `A` and `S` is definable over `B` and `S`, if the elements of `A` are
definable over `B`. -/
theorem dcl_union_subset_left {B : Set M} (h : A ⊆ L.dcl M B) (S : Set M) :
    L.dcl M (A ∪ S) ⊆ L.dcl M (B ∪ S) :=
  dcl_subset_dcl (union_subset (h.trans ((L.dcl M).monotone subset_union_left))
    (subset_union_right.trans ((L.dcl M).le_closure _)))

/-- The natural numbers are definable without parameters. -/
theorem natCast_mem_dcl {K : Type*} [Field K] [L.Structure K] [DefinableField L K] {A : Set K}
    (n : ℕ) : (n : K) ∈ L.dcl K A := by
  induction n with
  | zero => exact DefinableOver.mem_dcl (by simpa using DefinableOver.zero)
  | succ n ih => exact DefinableOver.mem_dcl (by simpa using (DefinableOver.const ih).add .one)

/-- Suppose that for every `x` there is at most one `z` with the property `P x z`. If `P` is
definable, then so is the function that maps `x` to the element `z` with the property `P x z`, or to
`0` if there is none. -/
theorem DefinableOver.of_unique {K : Type*} [Field K] [L.Structure K] [DefinableField L K]
    {D : Set K} {Z : Type*} [PlotSpace L K Z] {P : Z → K → Prop}
    (hP : L.DefinableOver D fun p : Z × K => P p.1 p.2)
    (huniq : ∀ x z z', P x z → P x z' → z = z') {g : Z → K} (h₁ : ∀ x, (∃ z, P x z) → P x (g x))
    (h₀ : ∀ x, (¬ ∃ z, P x z) → g x = 0) : L.DefinableOver D g := by
  refine .of_graph ?_
  have h : (fun p : Z × K => g p.1 = p.2) =
      fun p => P p.1 p.2 ∨ (¬ ∃ z, P p.1 z) ∧ p.2 = 0 := by
    ext p
    by_cases h : ∃ z, P p.1 z
    · exact ⟨fun h' => .inl (h' ▸ h₁ _ h), fun h' => h'.elim (fun h' => huniq _ _ _ (h₁ _ h) h')
        fun h' => (h'.1 h).elim⟩
    · rw [h₀ _ h]
      exact ⟨fun h' => .inr ⟨h, h'.symm⟩, fun h' => h'.elim (fun h' => (h ⟨_, h'⟩).elim)
        fun h' => h'.2.symm⟩
  rw [h]
  fun_prop

end Dcl

/-! ### Definable coordinates -/

section DefinableCoord

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] {Z : Type*} [PlotSpace L K Z] {D : Set K}

instance : DefinableCoord L K K where
  coord := DefinableOver.pi fun _ => DefinableOver.id
  symm := DefinableOver.apply (X := K) ()

instance {I : Type} [Fintype I] [DecidableEq I] : DefinableCoord L K (I → K) where
  coord := DefinableOver.id
  symm := DefinableOver.id

/-- The coordinates of a point that depends definably on `z` depend definably on `z`. -/
@[fun_prop]
theorem DefinableOver.coord [DefinableCoord L K X] {f : Z → X} (hf : L.DefinableOver D f) :
    L.DefinableOver D fun z => CoordSpace.coord K (f z) :=
  (DefinableCoord.coord.mono (empty_subset D)).comp hf

/-- A map to `X` is definable if its coordinates are. -/
theorem DefinableOver.of_coord [DefinableCoord L K X] {f : Z → X}
    (hf : L.DefinableOver D fun z => CoordSpace.coord K (f z)) : L.DefinableOver D f := by
  simpa using (DefinableCoord.symm.mono (empty_subset D)).comp hf

instance [DefinableCoord L K X] [DefinableCoord L K Y] : DefinableCoord L K (X × Y) where
  coord := DefinableOver.pi <| by
    rintro (i | i)
    · exact (DefinableOver.apply i).comp DefinableOver.fst.coord
    · exact (DefinableOver.apply i).comp DefinableOver.snd.coord
  symm := by
    have h₁ : L.DefinableOver (∅ : Set K) fun v : Idx K (X × Y) → K =>
        (coordEquiv K X).symm fun i => v (Sum.inl i) :=
      DefinableCoord.symm.comp (DefinableOver.pi fun i => DefinableOver.apply _)
    have h₂ : L.DefinableOver (∅ : Set K) fun v : Idx K (X × Y) → K =>
        (coordEquiv K Y).symm fun i => v (Sum.inr i) :=
      DefinableCoord.symm.comp (DefinableOver.pi fun i => DefinableOver.apply _)
    exact h₁.prodMk h₂

/-- A fixed point is allowed as a parameter if its coordinates belong to the definable closure
of `D`. -/
theorem DefinableOver.const_point [DefinableCoord L K X] {x : X} (hx : crd x ⊆ L.dcl K D) :
    L.DefinableOver D fun _ : Z => x :=
  .of_coord (.const_tuple fun i => hx (coord_mem_crd x i))

/-- The coordinates of the value of a definable function at `x` are definable over the parameters
and the coordinates of `x`. The converse is `exists_definableOver_eq`. -/
theorem DefinableOver.crd_subset [DefinableCoord L K X] [DefinableCoord L K Y] {f : X → Y}
    (hf : L.DefinableOver D f) (x : X) : crd (f x) ⊆ L.dcl K (D ∪ crd x) := by
  rintro _ ⟨i, rfl⟩
  have h₁ : L.DefinableOver (D ∪ crd x) fun _ : K => f x :=
    (hf.mono subset_union_left).comp
      (.const_point (subset_union_right.trans ((L.dcl K).le_closure _)))
  exact definableOver_iff_definable₁.1
    (DefinableOver.id.eq ((DefinableOver.apply i).comp h₁.coord))

/-- Quantification over the points of a space with coordinates. For the spaces `K`, `I → K` and
their products this is done by `fun_prop`; the lemma is meant for an arbitrary space `X`. -/
theorem DefinableOver.exists_point [DefinableCoord L K X] {P : Z → X → Prop}
    (hP : L.DefinableOver D fun p : Z × X => P p.1 p.2) :
    L.DefinableOver D fun z => ∃ x, P z x := by
  have h : L.DefinableOver D fun z => ∃ v : Idx K X → K, P z ((coordEquiv K X).symm v) :=
    .exists_tuple (hP.comp (DefinableOver.fst.prodMk
      ((DefinableCoord.symm.mono (empty_subset D)).comp DefinableOver.snd)))
  simpa [(coordEquiv K X).symm.surjective.exists] using h

/-- Quantification over the points of a space with coordinates; see `DefinableOver.exists_point`. -/
theorem DefinableOver.forall_point [DefinableCoord L K X] {P : Z → X → Prop}
    (hP : L.DefinableOver D fun p : Z × X => P p.1 p.2) :
    L.DefinableOver D fun z => ∀ x, P z x := by
  simpa using (DefinableOver.exists_point (P := fun z x => ¬ P z x) (DefinableOver.not hP)).not

end DefinableCoord

/-! ### Dimension and generic points -/

section Defs

variable (L : Language.{u, v}) {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  {X : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]

/-- The dimension of the point `x` over `D`: the rank of its coordinates over `D` in the pregeometry
of the definable closure. -/
noncomputable def dim (D : Set K) (x : X) : ℕ := (L.dcl K).rk D (crd x)

/-- The point `x` is generic over `D`: its coordinates are pairwise different and independent
over `D`. -/
def IsGen (D : Set K) (x : X) : Prop :=
  Function.Injective (coord K x) ∧ (L.dcl K).IsIndependentOver D (crd x)

end Defs

/-- The structure `K` is `κ`-saturated, and `κ` is uncountable and larger than the language. -/
structure IsBig (L : Language.{u, v}) (K : Type w) [L.Structure K] (κ : Cardinal.{w}) : Prop where
  /-- Types over fewer than `κ` parameters are realized. -/
  isSaturated : L.IsSaturated κ K
  /-- The cardinal `κ` is uncountable. -/
  aleph0_lt : ℵ₀ < κ
  /-- The language has fewer than `κ` symbols. -/
  card_lt : lift.{w} L.card < lift.{max u v} κ

/-! ### Sizes of sets of parameters -/

section Size

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}} {D D' : Set K}

/-- The union of two sets with fewer than `κ` elements has fewer than `κ` elements. -/
theorem IsBig.mk_union_lt (hK : IsBig L K κ) (hD : #D < κ) (hD' : #D' < κ) :
    #(D ∪ D' : Set K) < κ :=
  (mk_union_le D D').trans_lt (add_lt_of_lt hK.aleph0_lt.le hD hD')

/-- A finite set has fewer than `κ` elements. -/
theorem IsBig.mk_lt_of_finite (hK : IsBig L K κ) (hD : D.Finite) : #D < κ :=
  hD.mk_lt_aleph0.trans hK.aleph0_lt

/-- A point has fewer than `κ` coordinates. -/
theorem IsBig.mk_crd_lt [Field K] [TopologicalSpace K] {X : Type w} [AddCommGroup X] [Module K X]
    [TopologicalSpace X] [CoordSpace K X] (hK : IsBig L K κ) (x : X) : #(crd x : Set K) < κ :=
  hK.mk_lt_of_finite (finite_crd x)

/-- The definable closure of a set with fewer than `κ` elements has fewer than `κ` elements. -/
theorem IsBig.mk_dcl_lt (hK : IsBig L K κ) (hD : #D < κ) : #(L.dcl K D) < κ := by
  refine lt_of_le_of_lt ?_ (mk_definable_lt hK.aleph0_lt hK.card_lt hD 1)
  refine mk_le_of_injective
    (f := fun c : L.dcl K D => ⟨{x : Fin 1 → K | x 0 ∈ ({c.1} : Set K)}, c.2⟩) fun c c' h => ?_
  have h₁ := Set.ext_iff.1 (congrArg Subtype.val h) fun _ => c.1
  exact Subtype.ext (by simpa using h₁)

end Size

/-! ### Rules for generic points -/

section Rules

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y] {D D' : Set K} {x : X} {y : Y}

/-- The coordinates of `x` are definable over `D` and `x`. -/
theorem coord_mem_dcl (x : X) (i : Idx K X) : coord K x i ∈ L.dcl K (D ∪ crd x) :=
  (L.dcl K).le_closure _ (.inr (coord_mem_crd x i))

/-- An element of `K` is generic over `D` if and only if it does not belong to the definable closure
of `D`. -/
theorem isGen_self_iff {c : K} : IsGen L D c ↔ c ∉ L.dcl K D := by
  have h : Function.Injective (coord K c) := fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  simp only [IsGen, h, true_and, crd_self, ClosureOperator.isIndependentOver_singleton_iff]

/-- A point that is generic over `D'` is generic over every set that is definable over `D'`. -/
theorem IsGen.mono (h : IsGen L D' x) (hD : D ⊆ L.dcl K D') : IsGen L D x := by
  refine ⟨h.1, fun c hc hcD => h.2 c hc ?_⟩
  have h₁ : D ∪ crd x \ {c} ⊆ L.dcl K (D' ∪ crd x \ {c}) :=
    union_subset (hD.trans ((L.dcl K).monotone subset_union_left))
      (subset_union_right.trans ((L.dcl K).le_closure _))
  exact dcl_subset_dcl h₁ hcD

/-- If the tuple `v` is generic, then every tuple of different coordinates of `v` is generic. -/
theorem IsGen.comp_injective {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {v : I → K} (h : IsGen L D v) {σ : J → I} (hσ : Function.Injective σ) :
    IsGen L D (v ∘ σ) :=
  ⟨fun _ _ hab => hσ (h.1 hab), h.2.mono (range_comp_subset_range σ v)⟩

omit [L.Structure K] in
/-- A point has at most as many different coordinates as there are indices. -/
theorem ncard_crd_le (x : X) : (crd x : Set K).ncard ≤ Fintype.card (Idx K X) := by
  rw [crd, ← image_univ, ← Nat.card_eq_fintype_card, ← ncard_univ]
  exact ncard_image_le finite_univ

omit [L.Structure K] in
/-- The coordinates of a point are pairwise different if and only if their number is the number of
the indices. -/
theorem ncard_crd_eq_iff (x : X) :
    (crd x : Set K).ncard = Fintype.card (Idx K X) ↔ Function.Injective (coord K x) := by
  rw [crd, ← image_univ, ← Nat.card_eq_fintype_card, ← ncard_univ, ncard_image_iff finite_univ,
    injOn_univ]

/-- The dimension is at most the number of coordinates. -/
theorem dim_le_card (x : X) : dim L D x ≤ Fintype.card (Idx K X) :=
  (ClosureOperator.rk_le_ncard (finite_crd x)).trans (ncard_crd_le x)

variable [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K]

/-- A point is generic if and only if its dimension is the number of its coordinates. -/
theorem isGen_iff_dim : IsGen L D x ↔ dim L D x = Fintype.card (Idx K X) := by
  have h₁ := ncard_crd_le (K := K) x
  have h₂ : dim L D x ≤ (crd x : Set K).ncard := ClosureOperator.rk_le_ncard (finite_crd x)
  rw [IsGen, ← ncard_crd_eq_iff, isPregeometry_dcl.isIndependentOver_iff_rk (finite_crd x)]
  change _ ∧ dim L D x = _ ↔ _
  omega

/-- Whether a point is generic depends only on the number and the set of its coordinates. -/
theorem isGen_congr (hc : Fintype.card (Idx K X) = Fintype.card (Idx K Y))
    (h : (crd x : Set K) = crd y) : IsGen L D x ↔ IsGen L D y := by
  rw [isGen_iff_dim, isGen_iff_dim, dim, dim, h, hc]

/-- The dimension of a pair is the dimension of the first point plus the dimension of the second
point over the first one. -/
theorem dim_prodMk (x : X) (y : Y) : dim L D (x, y) = dim L D x + dim L (D ∪ crd x) y := by
  rw [dim, crd_prodMk, isPregeometry_dcl.rk_union (finite_crd x) (finite_crd y)]
  rfl

/-- A pair is generic over `D` if and only if the first point is generic over `D` and the second one
is generic over `D` and the first one. -/
theorem isGen_prod_iff : IsGen L D (x, y) ↔ IsGen L D x ∧ IsGen L (D ∪ crd x) y := by
  have h₁ := dim_le_card (L := L) (D := D) x
  have h₂ := dim_le_card (L := L) (D := D ∪ crd x) y
  have h₃ : Fintype.card (Idx K (X × Y)) = Fintype.card (Idx K X) + Fintype.card (Idx K Y) :=
    Fintype.card_sum
  rw [isGen_iff_dim, isGen_iff_dim, isGen_iff_dim, dim_prodMk, h₃]
  omega

/-- The order of the two components of a generic pair does not matter. -/
theorem isGen_prod_comm : IsGen L D (x, y) ↔ IsGen L D (y, x) := by
  have h₃ : Fintype.card (Idx K (X × Y)) = Fintype.card (Idx K (Y × X)) := by
    have h₁ : Fintype.card (Idx K (X × Y)) = _ := Fintype.card_sum
    have h₂ : Fintype.card (Idx K (Y × X)) = _ := Fintype.card_sum
    rw [h₁, h₂, add_comm]
  rw [isGen_iff_dim, isGen_iff_dim, h₃, dim, dim, crd_prodMk, crd_prodMk, union_comm]

/-- If `x` is generic over `D` and `c` is not definable over `D` and `x`, then `x` is generic over
`D` and `c`. -/
theorem IsGen.insert (h : IsGen L D x) {c : K} (hc : c ∉ L.dcl K (D ∪ crd x)) :
    IsGen L (insert c D) x := by
  have h₁ := (isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.2 ⟨h, isGen_self_iff.2 hc⟩))).2
  rwa [crd_self, union_singleton] at h₁

/-- A point `y` that determines a generic point `x` with the same number of coordinates is
generic. -/
theorem IsGen.of_crd_subset (h : IsGen L D x)
    (hc : Fintype.card (Idx K X) = Fintype.card (Idx K Y))
    (hy : crd x ⊆ L.dcl K (D ∪ crd y)) : IsGen L D y := by
  have h₁ : dim L D x ≤ dim L D y := isPregeometry_dcl.rk_mono (finite_crd y) hy
  have h₂ := dim_le_card (L := L) (D := D) y
  rw [isGen_iff_dim] at h ⊢
  omega

/-- A tuple is generic if and only if the pair of its tail and its first element is generic. -/
theorem isGen_cons_iff {n : ℕ} {t : K} {v : Fin n → K} :
    IsGen L D (Fin.cons t v : Fin (n + 1) → K) ↔ IsGen L D (v, t) := by
  refine isGen_congr ?_ ?_
  · rw [show Fintype.card (Idx K ((Fin n → K) × K)) = _ from Fintype.card_sum]
    simp
  · rw [crd_prodMk, crd_self, crd_pi, crd_pi, Fin.range_cons, union_singleton]

end Rules

/-! ### Sums of points, and parts of tuples of points -/

section Tuples

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {D : Set K} {d : ℕ} {x y c : Fin d → K}

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The sum of two points that are definable over `D` is definable over `D`. -/
theorem crd_add_subset (hx : crd x ⊆ L.dcl K D) (hy : crd y ⊆ L.dcl K D) :
    crd (x + y) ⊆ L.dcl K D := by
  have h : L.DefinableOver D fun p : (Fin d → K) × (Fin d → K) => p.1 + p.2 := by fun_prop
  refine dcl_union_subset ?_ (h.crd_subset (x, y))
  rw [crd_prodMk]
  exact union_subset hx hy

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The difference of two points that are definable over `D` is definable over `D`. -/
theorem crd_sub_subset (hx : crd x ⊆ L.dcl K D) (hy : crd y ⊆ L.dcl K D) :
    crd (x - y) ⊆ L.dcl K D := by
  have h : L.DefinableOver D fun p : (Fin d → K) × (Fin d → K) => p.1 - p.2 := by fun_prop
  refine dcl_union_subset ?_ (h.crd_subset (x, y))
  rw [crd_prodMk]
  exact union_subset hx hy

omit [DefinableField L K] in
/-- A point is generic if a definable function with values in a space with the same number of
coordinates maps it to a generic point. -/
theorem IsGen.of_map {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [CoordSpace K X] [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
    [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
    {f : Y → X} {y : Y} (h : IsGen L D (f y)) (hf : L.DefinableOver D f)
    (hc : Fintype.card (Idx K X) = Fintype.card (Idx K Y)) : IsGen L D y :=
  h.of_crd_subset hc (hf.crd_subset y)

/-- The sum of a generic point and a point that is definable over `D` is generic. -/
theorem IsGen.add_right (h : IsGen L D x) (hc : crd c ⊆ L.dcl K D) : IsGen L D (x + c) := by
  have hc' : ∀ i, c i ∈ L.dcl K D := fun i => hc ⟨i, rfl⟩
  exact IsGen.of_map (f := fun x => x - c) (by simpa using h) (by fun_prop (disch := assumption))
    rfl

/-- The difference of a generic point and a point that is definable over `D` is generic. -/
theorem IsGen.sub_right (h : IsGen L D x) (hc : crd c ⊆ L.dcl K D) : IsGen L D (x - c) := by
  have hc' : ∀ i, c i ∈ L.dcl K D := fun i => hc ⟨i, rfl⟩
  exact IsGen.of_map (f := fun x => x + c) (by simpa using h) (by fun_prop (disch := assumption))
    rfl

omit [DefinableField L K] in
/-- Two different members of a generic tuple of points form a generic pair. -/
theorem IsGen.pair_of_tuple {n : ℕ} {x : Fin n → Fin d → K}
    (h : IsGen L D fun q : Fin n × Fin d => x q.1 q.2) {i j : Fin n} (hij : i ≠ j) :
    IsGen L D (x i, x j) := by
  have hσ : Function.Injective (Sum.elim (fun k => (i, k)) fun k => (j, k) :
      Fin d ⊕ Fin d → Fin n × Fin d) := by
    rintro (a | a) (b | b) hab <;> simp_all
  have h₁ := h.comp_injective hσ
  have h₂ : (crd ((fun q : Fin n × Fin d => x q.1 q.2) ∘ Sum.elim (fun k => (i, k))
      fun k => (j, k)) : Set K) = crd (x i, x j) :=
    congrArg range (funext (by rintro (a | a) <;> rfl))
  exact (isGen_congr rfl h₂).1 h₁

end Tuples

/-! ### Definable functions and definable sets of points -/

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}

variable {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [PlotSpace L K X] [PlotSpace L K Y] [DefinableCoord L K X] [DefinableCoord L K Y]
  {D D' : Set K} {x a : X} {y : Y}

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- A set of tuples that is definable over `D` and the coordinates of `x` is a member `E x` of a
family `E` that is definable over `D`. -/
theorem exists_definableOver_family {α : Type} [Finite α] {S : Set (α → K)}
    (hS : L.IsDefinableSetOver (D ∪ crd x) S) :
    ∃ E : X → Set (α → K), L.DefinableOver D E ∧ E x = S := by
  classical
  obtain ⟨s, c, F, hc, hF, rfl⟩ := hS.exists_family
  -- every parameter belongs to `D` or is a coordinate of `x`
  have h₁ : ∀ i, ∃ g : X → K, L.DefinableOver D g ∧ g x = c i := fun i => by
    rcases hc i with hi | ⟨j, hj⟩
    · exact ⟨fun _ => c i, .const ((L.dcl K).le_closure D hi), rfl⟩
    · exact ⟨fun x => coord K x j, (DefinableOver.apply j).comp DefinableOver.id.coord, hj⟩
  choose g hg hgx using h₁
  refine ⟨fun x' => F fun i => g i x', (hF.mono (empty_subset D)).comp (.pi hg), ?_⟩
  exact congrArg F (funext hgx)

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] in
/-- If the coordinates of `y` are definable over `D` and the coordinates of `x`, then a function
that is definable over `D` maps `x` to `y`. -/
theorem exists_definableOver_eq (h : crd y ⊆ L.dcl K (D ∪ crd x)) :
    ∃ f : X → Y, L.DefinableOver D f ∧ f x = y := by
  classical
  -- it is enough to find a function for every coordinate of `y`
  have h₁ : ∀ j, ∃ g : X → K, L.DefinableOver D g ∧ g x = coord K y j := fun j => by
    obtain ⟨E, hE, hEx⟩ := exists_definableOver_family (D := D) (x := x)
      (S := {v : Unit → K | v () = coord K y j}) <| by
        have := h (coord_mem_crd y j)
        change L.DefinableOver _ fun v : Unit → K => v () = coord K y j
        fun_prop (disch := assumption)
    -- the value at `x'` is the only element of `E x'`, if there is only one, and `0` otherwise
    let P : X → K → Prop := fun x' z => (fun _ => z) ∈ E x' ∧ ∀ z', (fun _ => z') ∈ E x' → z' = z
    let g : X → K := fun x' => if h : ∃ z, P x' z then h.choose else 0
    have hg : ∀ x', (∃ z, P x' z) → P x' (g x') := fun x' h => by
      have h₂ : g x' = h.choose := dite_eq_left h
      rw [h₂]
      exact h.choose_spec
    have hP : ∀ x' z z', P x' z → P x' z' → z = z' := fun x' z z' hz hz' => hz'.2 z hz.1
    have hy : P x (coord K y j) := by
      constructor
      · rw [hEx]
        rfl
      · intro z' hz'
        rw [hEx] at hz'
        exact hz'
    exact ⟨g, .of_unique (P := P) (by fun_prop) hP hg fun x' h => dite_eq_right h,
      hP x _ _ (hg x ⟨_, hy⟩) hy⟩
  choose g hg hgx using h₁
  refine ⟨fun x' => (coordEquiv K Y).symm fun j => g j x',
    (DefinableCoord.symm.mono (empty_subset D)).comp (.pi hg), ?_⟩
  simp [hgx]

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of the points of a finite set are definable over the parameters of the set. -/
theorem crd_subset_of_finite {S : Set X} (hS : L.IsDefinableSetOver D S) (h : S.Finite)
    (hx : x ∈ S) : crd x ⊆ L.dcl K D := by
  rintro _ ⟨i, rfl⟩
  have h₁ : L.DefinableOver D fun t : K => ∃ x : X, x ∈ S ∧ coord K x i = t :=
    .exists_point <| .and (.comp hS .snd)
      (.eq ((DefinableOver.apply i).comp DefinableOver.snd.coord) .fst)
  exact definable₁_singleton_of_finite_definable₁
    (D := {t : K | ∃ x : X, x ∈ S ∧ coord K x i = t}) (h.image fun x => coord K x i)
    (definableOver_iff_definable₁.1 h₁) ⟨x, hx, rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- A definable set is finite if the coordinates of all its points belong to the definable closure
of a set with fewer than `κ` elements. -/
theorem IsBig.finite_of_crd_subset (hK : IsBig L K κ) (hD : #D < κ) {S : Set X}
    (hS : L.IsDefinableSetOver (univ : Set K) S) (h : ∀ x ∈ S, crd x ⊆ L.dcl K D) : S.Finite := by
  -- the projection of `S` to every coordinate is finite, because it is definable and small
  have h₁ : ∀ i, {t : K | ∃ x ∈ S, coord K x i = t}.Finite := fun i => by
    have h₂ : L.DefinableOver (Set.univ : Set K) fun t : K => ∃ x : X, x ∈ S ∧ coord K x i = t :=
      .exists_point <| .and (.comp hS .snd)
        (.eq ((DefinableOver.apply i).comp DefinableOver.snd.coord) .fst)
    by_contra hinf
    have h₃ : {v : Fin 1 → K | ∃ x ∈ S, coord K x i = v 0}.Infinite := fun hfin =>
      hinf ((hfin.image fun v => v 0).subset fun t ht => ⟨fun _ => t, ht, rfl⟩)
    refine (hK.isSaturated.le_mk_of_definable hK.aleph0_lt.le
      (definableOver_iff_definable₁.1 h₂) h₃).not_gt (lt_of_le_of_lt ?_ (hK.mk_dcl_lt hD))
    refine mk_le_of_injective (f := fun v => ⟨v.1 0, ?_⟩) fun v w hvw => ?_
    · obtain ⟨x, hx, hxv⟩ := v.2
      exact hxv ▸ h x hx (coord_mem_crd x i)
    · refine Subtype.ext (funext fun j => ?_)
      rw [Subsingleton.elim j 0]
      exact congrArg Subtype.val hvw
  refine Finite.of_finite_image (f := coord K) ((Finite.pi' h₁).subset ?_) coord_injective.injOn
  rintro _ ⟨x, hx, rfl⟩ i
  exact ⟨x, hx, rfl⟩

end FirstOrder.Language
