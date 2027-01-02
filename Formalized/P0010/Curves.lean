module

public import Formalized.Common.Generic.StrictDeriv
public import Formalized.Common.Trichotomy.Excellent
public import Formalized.P0010.BigPair
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Formalized.Common.Generic.GenericDeriv
import Formalized.Common.Generic.Nhds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The curves of an excellent family near a generic point

We are in the situation of `P0010.BigPair`: a strongly minimal structure `M` whose elements are
points of `K^d`, where `K` is a saturated o-minimal field. Let `I` be an excellent family of plane
curves in `M`. There is a point `(p, q)` on a curve with a parameter `b = (b₁, b₂)` such that
`(p, q, b₁)` is generic in `K^{3d}`. The element `q` is algebraic over `p` and `b` in `M`. So there
is a function `F` that is definable in `K` without parameters such that `q = F(p, b)`.

A structure `P0010.BigPair.Curves` consists of such a point, the function `F`, its derivative `DF`,
and an open set `O` that contains `(p, b)`, on which `F` describes the curves of the family: if
`(x, s) ∈ O`, then `x`, `s₁`, `s₂` and `F(x, s)` are elements of `M`, the point `(x, F(x, s))` lies
on the curve with the parameter `s`, the function `F` is strictly differentiable at `(x, s)`, and
its partial derivatives with respect to `x`, `s₁` and `s₂` are invertible. The existence of these
data (`P0010.BigPair.exists_curves`) follows from the theorems on definable functions at generic
points.

For `(x, s) ∈ O` the matrix `C.slope (x, s)` is the derivative of `F(·, s)` at `x`, that is, the
slope of the curve with the parameter `s` at the point `(x, F(x, s))`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

section Aux

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [DefinableField L K] {D : Set K}
  {X : Type w} [AddCommGroup X] [Module K X] [TopologicalSpace X] [CoordSpace K X]
  [PlotSpace L K X] [DefinableCoord L K X] {Z : Type*} [PlotSpace L K Z]

/-- The interior of a definable set is definable over the same parameters. -/
private theorem isDefinableSetOver_interior {S : Set X} (hS : L.IsDefinableSetOver D S) :
    L.IsDefinableSetOver D (interior S) := by
  have h : ∀ x, x ∈ interior S ↔
      ∃ δ : K, 0 < δ ∧ ∀ y, (∀ i, |coord K y i - coord K x i| < δ) → y ∈ S := fun x => by
    rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_box (K := K)]
    simp
  change L.DefinableOver D fun x => x ∈ interior S
  simp only [h]
  refine DefinableOver.exists_elem (DefinableOver.and (by fun_prop) (DefinableOver.forall_point ?_))
  have h₂ : L.DefinableOver D fun x : (X × K) × X => coord K x.1.1 :=
    DefinableOver.coord (by fun_prop)
  have h₃ : L.DefinableOver D fun x : (X × K) × X => coord K x.2 :=
    DefinableOver.coord (by fun_prop)
  fun_prop (disch := assumption)

omit [LinearOrder K] [IsStrictOrderedRing K] [TopologicalSpace K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] in
/-- The condition that a matrix that depends definably on `z` is invertible is a definable condition
on `z`. -/
private theorem definableOver_isUnit_det {I : Type} [Fintype I] [DecidableEq I]
    {A : Z → I → I → K} (hA : L.DefinableOver D A) :
    L.DefinableOver D fun z => IsUnit (Matrix.of (A z)).det := by
  have h : ∀ z, IsUnit (Matrix.of (A z)).det ↔
      ¬ ∃ v : I → K, (¬ ∀ i, v i = 0) ∧ ∀ i, (Matrix.of (A z)).mulVec v i = 0 := fun z => by
    rw [isUnit_iff_ne_zero, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    simp [funext_iff]
  simp only [h]
  fun_prop

end Aux

namespace BigPair

section Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

/-- A generic point `(p, q)` on a curve with the parameter `b` of an excellent family, and a
function `F` that describes the curves of the family near this point as graphs. -/
structure Curves (BP : BigPair L K κ L' M d) (E : ExcellentFamily L' M) where
  /-- The first coordinate of the point. -/
  p : M
  /-- The second coordinate of the point. -/
  q : M
  /-- The parameter of the curve. -/
  b : M × M
  /-- The point lies on the curve. -/
  mem : ((p, q), b) ∈ E.I
  /-- The point and the first component of the parameter are generic and independent. -/
  gen : IsGen L (∅ : Set K) (BP.emb p, BP.emb q, BP.emb b.1)
  /-- The function that describes the curves: `F (x, s)` is the second coordinate of a point on the
  curve with the parameter `s` whose first coordinate is `x`. -/
  F : (Fin d → K) × ((Fin d → K) × (Fin d → K)) → Fin d → K
  definable_F : L.DefinableOver (∅ : Set K) F
  /-- The entries of the derivative of `F`. -/
  DF : (Fin d → K) × ((Fin d → K) × (Fin d → K)) → Fin d → (Fin d ⊕ (Fin d ⊕ Fin d)) → K
  definable_DF : L.DefinableOver (∅ : Set K) DF
  /-- An open set on which `F` has good properties. -/
  O : Set ((Fin d → K) × ((Fin d → K) × (Fin d → K)))
  isOpen_O : IsOpen O
  definable_O : L.IsDefinableSetOver (∅ : Set K) O
  mem_O : (BP.emb p, (BP.emb b.1, BP.emb b.2)) ∈ O
  F_apply : F (BP.emb p, (BP.emb b.1, BP.emb b.2)) = BP.emb q
  /-- On `O` the arguments and the value of `F` are elements of `M`, and `F` describes the curves of
  the family. -/
  curve : ∀ z ∈ O, ∃ (x y : M) (s : M × M),
    z = (BP.emb x, (BP.emb s.1, BP.emb s.2)) ∧ F z = BP.emb y ∧ ((x, y), s) ∈ E.I
  /-- On `O` the function `F` is strictly differentiable with the derivative `DF`. -/
  hasSD : ∀ z ∈ O, HasSD (K := K) F (Matrix.of (DF z)) z
  /-- The partial derivative with respect to `x` is invertible. -/
  isUnit_x : ∀ z ∈ O, IsUnit (Matrix.of fun i j => DF z i (.inl j)).det
  /-- The partial derivative with respect to the first component of `s` is invertible. -/
  isUnit_fst : ∀ z ∈ O, IsUnit (Matrix.of fun i j => DF z i (.inr (.inl j))).det
  /-- The partial derivative with respect to the second component of `s` is invertible. -/
  isUnit_snd : ∀ z ∈ O, IsUnit (Matrix.of fun i j => DF z i (.inr (.inr j))).det

namespace Curves

variable {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M} (C : BP.Curves E)

/-- The slope of the curve with the parameter `s` at the point with the first coordinate `x`, for
`z = (x, s)`: the derivative of `F(·, s)` at `x`. -/
def slope (z : (Fin d → K) × ((Fin d → K) × (Fin d → K))) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j => C.DF z i (.inl j)

/-- The set of the coordinates of the point `(p, q)`. -/
def crdP : Set K := crd (BP.emb C.p, BP.emb C.q)

/-- There are fewer than `κ` coordinates of `(p, q)`. -/
theorem mk_crdP_lt : #C.crdP < κ := BP.big.mk_crd_lt _

/-- If `(x, s) ∈ O` for elements `x`, `s₁`, `s₂` of `M`, and if the value of `F` is the element `y`
of `M`, then `(x, y)` lies on the curve with the parameter `s`. -/
theorem mem_of_eq {x y s₁ s₂ : M} (hO : (BP.emb x, (BP.emb s₁, BP.emb s₂)) ∈ C.O)
    (hF : C.F (BP.emb x, (BP.emb s₁, BP.emb s₂)) = BP.emb y) : ((x, y), (s₁, s₂)) ∈ E.I := by
  obtain ⟨x', y', s', h, h', hI⟩ := C.curve _ hO
  obtain ⟨h₁, h₂, h₃⟩ : BP.emb x = BP.emb x' ∧ BP.emb s₁ = BP.emb s'.1 ∧
      BP.emb s₂ = BP.emb s'.2 := by
    simpa [Prod.ext_iff] using h
  rw [BP.injective h₁, BP.injective h₂, BP.injective h₃, BP.injective (hF.symm.trans h')]
  exact hI

/-- The slope is a definable function without parameters. -/
theorem definableOver_slope : L.DefinableOver (∅ : Set K) fun z i j => C.slope z i j :=
  DefinableOver.pi fun i => DefinableOver.pi fun j =>
    (DefinableOver.apply (Sum.inl j)).comp ((DefinableOver.apply i).comp C.definable_DF)

end Curves

end Defs

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}

omit [OrderTopology K] [DefinableField L K] in
/-- Let `(x, y)` lie on the curve with the parameter `(s₁, s₂)`. If `(x, y, s₁)` is generic, then
so is `(x, s₁, s₂)`. -/
private theorem isGen_of_mem {BP : BigPair L K κ L' M d} {E : ExcellentFamily L' M}
    {x y s₁ s₂ : M} (h : ((x, y), (s₁, s₂)) ∈ E.I)
    (hgen : IsGen L (∅ : Set K) (BP.emb x, BP.emb y, BP.emb s₁)) :
    IsGen L (∅ : Set K) (BP.emb x, (BP.emb s₁, BP.emb s₂)) := by
  refine hgen.of_crd_subset rfl ?_
  have h₁ : BP.crds {x, s₁, s₂} = crd (BP.emb x, (BP.emb s₁, BP.emb s₂)) := by
    simp only [crds_insert, crds_singleton, crd_prodMk]
  have h₂ : crd (BP.emb y) ⊆ L.dcl K (crd (BP.emb x, (BP.emb s₁, BP.emb s₂))) :=
    crd_subset_of_mem_acl (h₁ ▸ (L.dcl K).le_closure _) (E.y_mem_acl h)
  rw [empty_union, crd_prodMk, crd_prodMk]
  refine union_subset ?_ (union_subset h₂ ?_)
  · refine Subset.trans ?_ ((L.dcl K).le_closure _)
    rw [crd_prodMk]
    exact subset_union_left
  · refine Subset.trans ?_ ((L.dcl K).le_closure _)
    rw [crd_prodMk, crd_prodMk]
    exact subset_union_left.trans subset_union_right

/-- For every excellent family there are a generic point on one of its curves and a function that
describes the curves near this point. -/
theorem exists_curves (BP : BigPair L K κ L' M d) (E : ExcellentFamily L' M) :
    Nonempty (BP.Curves E) := by
  have h₀ : #(∅ : Set K) < κ := BP.big.mk_lt_of_finite finite_empty
  have hne : (Set.univ ∩ interior (range BP.emb)).Nonempty := by
    simpa using BP.interior_nonempty
  -- three generic and independent elements of `M`
  obtain ⟨p, -, hp⟩ := BP.exists_isGen h₀ isOpen_univ hne
  have hp₀ : #(∅ ∪ crd (BP.emb p) : Set K) < κ := BP.big.mk_union_lt h₀ (BP.big.mk_crd_lt _)
  obtain ⟨q, -, hq⟩ := BP.exists_isGen hp₀ isOpen_univ hne
  obtain ⟨b₁, -, hb₁⟩ := BP.exists_isGen (BP.big.mk_union_lt hp₀ (BP.big.mk_crd_lt (BP.emb q)))
    isOpen_univ hne
  have hgen : IsGen L (∅ : Set K) (BP.emb p, BP.emb q, BP.emb b₁) :=
    isGen_prod_iff.2 ⟨hp, isGen_prod_iff.2 ⟨hq, hb₁⟩⟩
  -- so there is a curve through `(p, q)` whose parameter has the first component `b₁`
  have hrk : (L'.acl M).rk ∅ {p, q, b₁} = 3 := by
    have h₁ : range ![p, q, b₁] = {p, q, b₁} := by ext u; simp [eq_comm]; tauto
    rw [← h₁]
    refine BP.rk_eq_of_isGen (D := ∅) (by simp [crds]) ?_
    refine (isGen_congr ?_ ?_).1 hgen
    · change Fintype.card (Fin d ⊕ (Fin d ⊕ Fin d)) = Fintype.card (Fin 3 × Fin d)
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    · ext c
      simp [crd_prodMk, crd_pi, Fin.exists_fin_succ]
  obtain ⟨b₂, hI⟩ := E.exists_mem BP.sm hrk
  have hgb := isGen_of_mem hI hgen
  -- the function `F` and its derivative
  have hcrds : ∀ x y z : M, BP.crds {x, y, z} = crd (BP.emb x) ∪ (crd (BP.emb y) ∪
      crd (BP.emb z)) := fun x y z => by
    simp only [crds_insert, crds_singleton]
  obtain ⟨F, hF, hFb⟩ : ∃ F : (Fin d → K) × ((Fin d → K) × (Fin d → K)) → Fin d → K,
      L.DefinableOver (∅ : Set K) F ∧ F (BP.emb p, (BP.emb b₁, BP.emb b₂)) = BP.emb q := by
    refine exists_definableOver_eq (crd_subset_of_mem_acl ?_ (E.y_mem_acl hI))
    rw [hcrds, empty_union, crd_prodMk, crd_prodMk]
    exact (L.dcl K).le_closure _
  obtain ⟨DF, hDF, hev⟩ := hgb.exists_hasSD BP.big h₀ hF
  have hSD := hev.self_of_nhds.1
  -- the set of the points where all conditions hold
  let G : Set ((Fin d → K) × ((Fin d → K) × (Fin d → K))) :=
    {z | (∃ (x y : M) (s : M × M), z = (BP.emb x, (BP.emb s.1, BP.emb s.2)) ∧ F z = BP.emb y ∧
        ((x, y), s) ∈ E.I) ∧
      HasSD (K := K) F (Matrix.of (DF z)) z ∧
      IsUnit (Matrix.of fun i j => DF z i (.inl j)).det ∧
      IsUnit (Matrix.of fun i j => DF z i (.inr (.inl j))).det ∧
      IsUnit (Matrix.of fun i j => DF z i (.inr (.inr j))).det}
  have hG : L.IsDefinableSetOver (∅ : Set K) G := by
    refine DefinableOver.and ?_ (DefinableOver.and (DefinableOver.hasSD (F := fun _ => F)
      (hF.comp .snd) (fun j i => (DefinableOver.apply i).comp ((DefinableOver.apply j).comp hDF))
      .id) (DefinableOver.and (definableOver_isUnit_det ?_)
        (DefinableOver.and (definableOver_isUnit_det ?_) (definableOver_isUnit_det ?_))))
    · have h₁ := (BP.definableOver_image (A := ∅) (D := ∅) (by simp [crds])
        (P := fun w : Fin 4 → M => ((w 0, w 1), (w 2, w 3)) ∈ E.I) (by
          have hE := E.definable
          fun_prop (disch := assumption))).comp
        (g := fun z : (Fin d → K) × ((Fin d → K) × (Fin d → K)) =>
          ![z.1, F z, z.2.1, z.2.2]) (by fun_prop)
      refine (congrArg (L.DefinableOver (∅ : Set K)) (funext fun z => propext ?_)).mp h₁
      constructor
      · rintro ⟨w, hw, hwI⟩
        exact ⟨w 0, w 1, (w 2, w 3), Prod.ext (hw 0).symm (Prod.ext (hw 2).symm (hw 3).symm),
          (hw 1).symm, hwI⟩
      · rintro ⟨x, y, s, rfl, h₂, h₃⟩
        exact ⟨![x, y, s.1, s.2], by simp [Fin.forall_fin_succ, h₂], h₃⟩
    · fun_prop
    · fun_prop
    · fun_prop
  have hbG : (BP.emb p, (BP.emb b₁, BP.emb b₂)) ∈ G := by
    refine ⟨⟨p, q, (b₁, b₂), rfl, hFb, hI⟩, hSD, ?_, ?_, ?_⟩
    · -- `p` is generic over `b`, and it is definable over `b` and `F (p, b)`
      have hD : #(∅ ∪ crd (BP.emb b₁, BP.emb b₂) : Set K) < κ :=
        BP.big.mk_union_lt h₀ (BP.big.mk_crd_lt _)
      refine (isGen_prod_iff.1 (isGen_prod_comm.1 hgb)).2.isUnit_det BP.big hD
        (f := fun x => F (x, (BP.emb b₁, BP.emb b₂))) ?_ ?_ hSD.partial_fst
      · exact (hF.mono (empty_subset _)).comp (DefinableOver.id.prodMk
          (.const_point (subset_union_right.trans ((L.dcl K).le_closure _))))
      · rw [hFb]
        refine crd_subset_of_mem_acl ?_ (E.x_mem_acl hI)
        rw [hcrds, crd_prodMk, empty_union, union_comm (crd (BP.emb q))]
        exact (L.dcl K).le_closure _
    · -- `b₁` is generic over `p` and `b₂`, and it is definable over `p`, `b₂` and `F (p, b)`
      have hD : #(∅ ∪ crd (BP.emb p) ∪ crd (BP.emb b₂) : Set K) < κ :=
        BP.big.mk_union_lt hp₀ (BP.big.mk_crd_lt _)
      refine (isGen_prod_iff.1 (isGen_prod_comm.1 (isGen_prod_iff.1 hgb).2)).2.isUnit_det BP.big hD
        (f := fun t => F (BP.emb p, (t, BP.emb b₂))) ?_ ?_ hSD.partial_snd.partial_fst
      · exact (hF.mono (empty_subset _)).comp ((DefinableOver.const_point
          ((subset_union_right.trans subset_union_left).trans ((L.dcl K).le_closure _))).prodMk
          (DefinableOver.id.prodMk
            (.const_point (subset_union_right.trans ((L.dcl K).le_closure _)))))
      · rw [hFb]
        refine crd_subset_of_mem_acl ?_ (E.fst_mem_acl hI)
        rw [hcrds, empty_union, union_assoc, union_comm (crd (BP.emb q))]
        exact (L.dcl K).le_closure _
    · -- `b₂` is generic over `p` and `b₁`, and it is definable over `p`, `b₁` and `F (p, b)`
      have hD : #(∅ ∪ crd (BP.emb p) ∪ crd (BP.emb b₁) : Set K) < κ :=
        BP.big.mk_union_lt hp₀ (BP.big.mk_crd_lt _)
      refine (isGen_prod_iff.1 (isGen_prod_iff.1 hgb).2).2.isUnit_det BP.big hD
        (f := fun t => F (BP.emb p, (BP.emb b₁, t))) ?_ ?_ hSD.partial_snd.partial_snd
      · exact (hF.mono (empty_subset _)).comp ((DefinableOver.const_point
          ((subset_union_right.trans subset_union_left).trans ((L.dcl K).le_closure _))).prodMk
          ((DefinableOver.const_point
            (subset_union_right.trans ((L.dcl K).le_closure _))).prodMk DefinableOver.id))
      · rw [hFb]
        refine crd_subset_of_mem_acl ?_ (E.snd_mem_acl hI)
        rw [hcrds, empty_union, union_assoc, union_comm (crd (BP.emb q))]
        exact (L.dcl K).le_closure _
  have hnhds : G ∈ 𝓝 (BP.emb p, (BP.emb b₁, BP.emb b₂)) := hgb.eventually BP.big h₀ hG hbG
  exact ⟨{
    p := p
    q := q
    b := (b₁, b₂)
    mem := hI
    gen := hgen
    F := F
    definable_F := hF
    DF := DF
    definable_DF := hDF
    O := interior G
    isOpen_O := isOpen_interior
    definable_O := isDefinableSetOver_interior hG
    mem_O := mem_interior_iff_mem_nhds.2 hnhds
    F_apply := hFb
    curve := fun z hz => (interior_subset hz).1
    hasSD := fun z hz => (interior_subset hz).2.1
    isUnit_x := fun z hz => (interior_subset hz).2.2.1
    isUnit_fst := fun z hz => (interior_subset hz).2.2.2.1
    isUnit_snd := fun z hz => (interior_subset hz).2.2.2.2 }⟩

end BigPair

end P0010
