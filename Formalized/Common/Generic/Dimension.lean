module

public import Formalized.Common.Generic.Nhds
import Mathlib.SetTheory.Cardinal.NatCard
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# The dimension of points over sets of parameters

Let `K` be an o-minimal expansion of an ordered field that is `κ`-saturated for a sufficiently large
`κ` (`FirstOrder.Language.IsBig`). For a point `x` of a space with coordinates and a set `D` of
parameters `FirstOrder.Language.dim L D x` is the number of independent coordinates of `x` over `D`.
This file collects rules for this dimension.

* `crd_subset_of_indep`: if `p` is definable over `D` and `x`, and also over `D` and `y`, and the
  dimension of `y` over `D` does not become smaller if we add `x`, then `p` is definable over `D`.
* `exists_coords`: a point has as many independent coordinates as its dimension says, and it is
  definable from them. `exists_param`: so it is the value of a definable function at a generic point
  of `K ^ r`.
* `IsBig.exists_dim_le`: a set that is definable over `D` and has a point of dimension `r` over `D`
  has such points over every small set of parameters.
-/

@[expose] public section

open Set Filter Topology Cardinal CoordSpace

universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K] [L.IsOMinimal K]
  {X Y Z : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]
  [AddCommGroup Z] [Module K Z] [TopologicalSpace Z] [CoordSpace K Z]
  {D D' : Set K} {x : X} {y : Y} {z : Z}

theorem dim_eq_zero_iff : dim L D x = 0 ↔ crd x ⊆ L.dcl K D :=
  isPregeometry_dcl.rk_eq_zero_iff (finite_crd x)

/-- A point that is definable over `D` and `y` has at most the dimension of `y`. -/
theorem dim_le_of_crd_subset (h : crd x ⊆ L.dcl K (D ∪ crd y)) : dim L D x ≤ dim L D y :=
  isPregeometry_dcl.rk_mono (finite_crd y) h

/-- The dimension does not increase if there are more parameters. -/
theorem dim_anti (h : D ⊆ L.dcl K D') : dim L D' x ≤ dim L D x :=
  isPregeometry_dcl.rk_anti (finite_crd x) h

/-- Two ways to compute the dimension of a pair. -/
theorem dim_add_dim_comm (x : X) (y : Y) :
    dim L D x + dim L (D ∪ crd x) y = dim L D y + dim L (D ∪ crd y) x :=
  isPregeometry_dcl.rk_add_rk_comm (finite_crd x) (finite_crd y)

/-- If `y` is independent from `D'` over `D`, then a point that is definable over `D'` and also over
`D` and `y` is definable over `D`. -/
theorem crd_subset_of_indep (hD : D ⊆ L.dcl K D') (h₁ : crd z ⊆ L.dcl K D')
    (h₂ : crd z ⊆ L.dcl K (D ∪ crd y)) (h : dim L D y ≤ dim L D' y) : crd z ⊆ L.dcl K D := by
  rw [← dim_eq_zero_iff]
  have h₃ : dim L D' y ≤ dim L (D ∪ crd z) y := dim_anti (union_subset hD h₁)
  have h₄ := dim_add_dim_comm (L := L) (D := D) y z
  have h₅ : dim L (D ∪ crd y) z = 0 := dim_eq_zero_iff.2 h₂
  omega

/-- A point has as many independent coordinates as its dimension says, and it is definable from
them. -/
theorem exists_coords (D : Set K) (x : X) : ∃ σ : Fin (dim L D x) → Idx K X,
    IsGen L D (fun i => coord K x (σ i)) ∧
      crd x ⊆ L.dcl K (D ∪ crd fun i => coord K x (σ i)) := by
  have hc : (L.dcl K).IsPregeometry := isPregeometry_dcl
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver D (crd x)
  have hIf : I.Finite := (finite_crd x).subset hI.subset
  have hr : dim L D x = I.ncard := hc.rk_eq_ncard hIf hI
  have : Finite I := hIf
  let e : Fin (dim L D x) ≃ I := (finCongr hr).trans (Finite.equivFin I).symm
  choose i hi using fun c : I => (hI.subset c.2 : c.1 ∈ range (coord K x))
  have h₁ : (fun k => coord K x (i (e k))) = fun k => (e k : K) := funext fun k => hi (e k)
  have h₂ : crd (fun k => coord K x (i (e k))) = I := by
    rw [h₁, crd_pi]
    ext c
    constructor
    · rintro ⟨k, rfl⟩
      exact (e k).2
    · intro hc
      exact ⟨e.symm ⟨c, hc⟩, by simp⟩
  refine ⟨fun k => i (e k), ⟨?_, ?_⟩, ?_⟩
  · intro k l hkl
    exact e.injective (Subtype.ext (((hi (e k)).symm.trans hkl).trans (hi (e l))))
  · rw [h₂]
    exact hI.isIndependentOver
  · rw [h₂]
    exact hI.subset_closure

section Definable

variable [OrderTopology K] [DefinableField L K] {κ : Cardinal.{w}}
  [PlotSpace L K X] [DefinableCoord L K X]

omit [OrderTopology K] in
/-- Every point is the value of a definable function at a generic point: the function computes the
point from its independent coordinates. -/
theorem exists_param (D : Set K) (x : X) : ∃ (σ : Fin (dim L D x) → Idx K X)
    (f : (Fin (dim L D x) → K) → X), L.DefinableOver D f ∧
      IsGen L D (fun i => coord K x (σ i)) ∧ (f fun i => coord K x (σ i)) = x := by
  obtain ⟨σ, hσ, h⟩ := exists_coords (L := L) D x
  obtain ⟨f, hf, hfx⟩ := exists_definableOver_eq h
  exact ⟨σ, f, hf, hσ, hfx⟩

omit [DefinableField L K] in
/-- Let `P` be a condition on points that is definable over `D`. If there is a point with this
property that has dimension `r` over `D`, then there is one of at least this dimension over every
small set of parameters. -/
theorem IsBig.exists_dim_le (hK : IsBig L K κ) (hD : #D < κ) (hD' : #D' < κ) {P : X → Prop}
    (hP : L.DefinableOver D P) (hx : P x) : ∃ x', P x' ∧ dim L D x ≤ dim L D' x' := by
  obtain ⟨σ, hσ, -⟩ := exists_coords (L := L) D x
  have h₁ : L.DefinableOver D fun u : Fin (dim L D x) → K =>
      ∃ x', P x' ∧ (fun i => coord K x' (σ i)) = u := by
    refine .exists_point (.and (hP.comp .snd) (.eq_tuple (.pi fun i => ?_) .fst))
    exact (DefinableOver.apply (σ i)).comp DefinableOver.snd.coord
  have h₂ := hσ.eventually hK hD h₁ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h₂
  obtain ⟨u, hu, hug⟩ := hK.exists_isGen hD' hUo ⟨_, hxU⟩
  obtain ⟨x', hx', rfl⟩ := hU u hu
  refine ⟨x', hx', ?_⟩
  have h₃ := isGen_iff_dim.1 hug
  have h₄ : dim L D' (fun i => coord K x' (σ i)) ≤ dim L D' x' := by
    refine dim_le_of_crd_subset ?_
    rintro _ ⟨i, rfl⟩
    exact coord_mem_dcl x' (σ i)
  rw [h₃] at h₄
  simpa using h₄

end Definable

end FirstOrder.Language
