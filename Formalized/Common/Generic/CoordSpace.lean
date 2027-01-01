module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Group

/-!
# Vector spaces with a fixed finite system of coordinates

Let `K` be a field with a topology. The class `CoordSpace K X` says that the points `x` of the
`K`-vector space `X` are given by finitely many coordinates `coord K x i`, where `i` belongs to the
finite type `Idx K X`, and that the topology of `X` is the product topology. The instances are

* `K` itself, with one coordinate,
* the powers `I → K` for finite types `I`,
* the product of two spaces with coordinates.

So a lemma on functions of a point of such a space can be stated once and then be applied to
functions of several points, for example to functions on `(Fin d → K) × (Fin d → K)`.

`CoordSpace.crd x` is the finite set of the coordinates of `x`.

If `K` is an ordered field with the order topology, then the boxes
`{x | ∀ i, |coord K (x - a) i| < δ}` with `0 < δ` are a basis of the neighbourhoods of the point `a`
(`CoordSpace.hasBasis_nhds`). In general `K` is not a normed field, so these boxes take the place of
the balls.
-/

@[expose] public section

open Filter Set Topology

universe w

/-- A `K`-vector space `X` with a topology, together with a finite system of linear coordinates that
identifies `X` with a power of `K`, also as a topological space. -/
class CoordSpace (K : Type w) [Field K] [TopologicalSpace K] (X : Type w) [AddCommGroup X]
    [Module K X] [TopologicalSpace X] where
  /-- The index set of the coordinates. Use `CoordSpace.Idx` instead. -/
  Index : Type
  /-- There are finitely many coordinates. -/
  [fintypeIndex : Fintype Index]
  /-- Equality of the indices is decidable. -/
  [decidableEqIndex : DecidableEq Index]
  /-- The coordinates of a point. Use `CoordSpace.coordEquiv` or `CoordSpace.coord` instead. -/
  equiv : X ≃ₗ[K] (Index → K)
  /-- The coordinates are continuous. -/
  continuous_equiv : Continuous equiv
  /-- A point depends continuously on its coordinates. -/
  continuous_equiv_symm : Continuous equiv.symm

namespace CoordSpace

attribute [reducible] CoordSpace.Index

section Defs

variable (K : Type w) [Field K] [TopologicalSpace K] (X : Type w) [AddCommGroup X] [Module K X]
  [TopologicalSpace X] [CoordSpace K X]

/-- The index set of the coordinates of the points of `X`. -/
abbrev Idx : Type := CoordSpace.Index K X

@[instance_reducible] instance : Fintype (Idx K X) := CoordSpace.fintypeIndex

@[instance_reducible] instance : DecidableEq (Idx K X) := CoordSpace.decidableEqIndex

/-- The linear isomorphism between `X` and a power of `K` that is given by the coordinates. -/
def coordEquiv : X ≃ₗ[K] (Idx K X → K) := CoordSpace.equiv

variable {X}

/-- The coordinates of the point `x`. -/
def coord (x : X) : Idx K X → K := coordEquiv K X x

end Defs

section Instances

variable {K : Type w} [Field K] [TopologicalSpace K]

/-- The field `K` with one coordinate. -/
@[reducible] instance : CoordSpace K K where
  Index := Unit
  equiv := (LinearEquiv.funUnique Unit K K).symm
  continuous_equiv := continuous_pi fun _ => continuous_id
  continuous_equiv_symm := continuous_apply ()

/-- The powers of `K` with their usual coordinates. -/
@[reducible] instance {I : Type} [Fintype I] [DecidableEq I] : CoordSpace K (I → K) where
  Index := I
  equiv := .refl K _
  continuous_equiv := continuous_id
  continuous_equiv_symm := continuous_id

/-- The coordinates of a pair are the coordinates of its two components. -/
@[reducible] instance {X Y : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X]
    [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K X] [CoordSpace K Y] :
    CoordSpace K (X × Y) where
  Index := Idx K X ⊕ Idx K Y
  equiv := (LinearEquiv.prodCongr (coordEquiv K X) (coordEquiv K Y)).trans
    (LinearEquiv.sumArrowLequivProdArrow _ _ K K).symm
  continuous_equiv := continuous_pi <| by
    rintro (i | i)
    · exact (continuous_apply i).comp (CoordSpace.continuous_equiv.comp continuous_fst)
    · exact (continuous_apply i).comp (CoordSpace.continuous_equiv.comp continuous_snd)
  continuous_equiv_symm :=
    (CoordSpace.continuous_equiv_symm.comp
      (continuous_pi fun i => continuous_apply (Sum.inl i))).prodMk
      (CoordSpace.continuous_equiv_symm.comp (continuous_pi fun i => continuous_apply (Sum.inr i)))

end Instances

variable {K : Type w} [Field K] [TopologicalSpace K] {X Y : Type w}
  [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [AddCommGroup Y] [Module K Y] [TopologicalSpace Y] [CoordSpace K Y]

/-! ### Rules for the coordinates -/

@[simp] theorem coord_zero : coord K (0 : X) = 0 := map_zero (coordEquiv K X)

@[simp] theorem coord_add (x y : X) : coord K (x + y) = coord K x + coord K y :=
  map_add (coordEquiv K X) x y

@[simp] theorem coord_sub (x y : X) : coord K (x - y) = coord K x - coord K y :=
  map_sub (coordEquiv K X) x y

@[simp] theorem coord_neg (x : X) : coord K (-x) = -coord K x := map_neg (coordEquiv K X) x

@[simp] theorem coord_smul (c : K) (x : X) : coord K (c • x) = c • coord K x :=
  map_smul (coordEquiv K X) c x

/-- A point is determined by its coordinates. -/
theorem coord_injective : Function.Injective (coord K : X → Idx K X → K) :=
  (coordEquiv K X).injective

/-- Every tuple of elements of `K` is the tuple of the coordinates of a point. -/
@[simp] theorem coord_coordEquiv_symm (v : Idx K X → K) : coord K ((coordEquiv K X).symm v) = v :=
  (coordEquiv K X).apply_symm_apply v

@[simp] theorem coordEquiv_symm_coord (x : X) : (coordEquiv K X).symm (coord K x) = x :=
  (coordEquiv K X).symm_apply_apply x

theorem continuous_coord : Continuous (coord K : X → Idx K X → K) := CoordSpace.continuous_equiv

theorem continuous_coordEquiv_symm : Continuous (coordEquiv K X).symm :=
  CoordSpace.continuous_equiv_symm

@[simp] theorem coord_self (c : K) (i : Idx K K) : coord K c i = c := rfl

@[simp] theorem coord_pi {I : Type} [Fintype I] [DecidableEq I] (v : I → K) : coord K v = v := rfl

@[simp] theorem coord_inl (z : X × Y) (i : Idx K X) : coord K z (Sum.inl i) = coord K z.1 i := rfl

@[simp] theorem coord_inr (z : X × Y) (i : Idx K Y) : coord K z (Sum.inr i) = coord K z.2 i := rfl

/-! ### The set of the coordinates of a point -/

/-- The set of the coordinates of the point `x`. -/
def crd (x : X) : Set K := range (coord K x)

theorem coord_mem_crd (x : X) (i : Idx K X) : coord K x i ∈ crd (K := K) x := mem_range_self i

theorem finite_crd (x : X) : (crd x : Set K).Finite := finite_range _

theorem crd_self (c : K) : (crd c : Set K) = {c} := by
  ext y
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩

theorem crd_pi {I : Type} [Fintype I] [DecidableEq I] (v : I → K) : (crd v : Set K) = range v := rfl

/-- The coordinates of a pair are the coordinates of its two components. -/
theorem crd_prodMk (x : X) (y : Y) : (crd (x, y) : Set K) = crd x ∪ crd y := by
  ext z
  constructor
  · rintro ⟨i | i, rfl⟩
    · exact .inl ⟨i, rfl⟩
    · exact .inr ⟨i, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩

/-! ### Boxes and neighbourhoods -/

section Order

variable [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

/-- The boxes around the point `a` are a basis of the neighbourhoods of `a`. -/
theorem hasBasis_nhds (a : X) : (𝓝 a).HasBasis (fun δ : K => 0 < δ) fun δ =>
    {x | ∀ i, |coord K (x - a) i| < δ} := by
  let e : X ≃ₜ (Idx K X → K) :=
    { toEquiv := (coordEquiv K X).toEquiv
      continuous_toFun := continuous_coord
      continuous_invFun := continuous_coordEquiv_symm }
  have h : 𝓝 a = (𝓝 (coord K a)).comap (coord K) := e.isInducing.nhds_eq_comap a
  rw [h, nhds_pi]
  refine ⟨fun N => ?_⟩
  constructor
  · rintro ⟨T, hT, hTN⟩
    obtain ⟨⟨I, δ⟩, ⟨hI, hδ⟩, hs⟩ :=
      (hasBasis_pi fun i => nhds_basis_abs_sub_lt (coord K a i)).mem_iff.1 hT
    -- take the smallest of the finitely many numbers `δ i`
    obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ i ∈ I, ε ≤ δ i := by
      clear hs
      induction I, hI using Set.Finite.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | @insert i I _ _ ih =>
        obtain ⟨ε, hε, h⟩ := ih fun j hj => hδ j (mem_insert_of_mem _ hj)
        exact ⟨min (δ i) ε, lt_min (hδ i (mem_insert _ _)) hε, by
          rintro j (rfl | hj)
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (h j hj)⟩
    refine ⟨ε, hε, fun x hx => hTN (hs fun i hi => ?_)⟩
    simpa using (hx i).trans_le (hεδ i hi)
  · rintro ⟨δ, hδ, hN⟩
    refine ⟨{y | ∀ i, |y i - coord K a i| < δ}, ?_, fun x hx => hN fun i => by simpa using hx i⟩
    exact eventually_pi fun i => (nhds_basis_abs_sub_lt _).mem_of_mem hδ

/-- A set is a neighbourhood of `a` if and only if it contains a box around `a`. -/
theorem mem_nhds_iff_exists_box {a : X} {N : Set X} :
    N ∈ 𝓝 a ↔ ∃ δ : K, 0 < δ ∧ ∀ x, (∀ i, |coord K (x - a) i| < δ) → x ∈ N :=
  (hasBasis_nhds a).mem_iff

/-- A condition holds near `a` if and only if it holds on a box around `a`. -/
theorem eventually_nhds_iff_exists_box {a : X} {P : X → Prop} :
    (∀ᶠ x in 𝓝 a, P x) ↔ ∃ δ : K, 0 < δ ∧ ∀ x, (∀ i, |coord K (x - a) i| < δ) → P x :=
  mem_nhds_iff_exists_box

/-- Continuity at a point in terms of boxes. -/
theorem continuousAt_iff_box {a : X} {f : X → Y} : ContinuousAt f a ↔
    ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
      ∀ x, (∀ i, |coord K (x - a) i| < δ) → ∀ j, |coord K (f x - f a) j| < ε :=
  (hasBasis_nhds a).tendsto_iff (hasBasis_nhds (f a))

/-- Open boxes are open. -/
theorem isOpen_box (a : X) (δ : K) : IsOpen {x : X | ∀ i, |coord K (x - a) i| < δ} := by
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  have h : Continuous fun x : X => |coord K x i - coord K a i| :=
    (((continuous_apply i).comp continuous_coord).sub continuous_const).abs
  simpa using isOpen_lt h continuous_const

end Order

end CoordSpace
