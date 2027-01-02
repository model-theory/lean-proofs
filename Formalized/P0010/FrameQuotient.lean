module

public import Formalized.Common.Trichotomy.FrameSort
public import Formalized.P0010.Frame
import Formalized.Common.EncardUnion

/-!
# A strongly minimal sort with an invariant of pairs and many isometries

Let `M` be a strongly minimal structure whose elements are points of `K^d`, where `K` is a saturated
o-minimal field, with labels for the elements of an infinitesimal neighbourhood of `0` in `K^d`
(`P0010.BigPair.LabelGroup`). This file constructs from the labels a strongly minimal sort `Y` of
`M` with a definable invariant of pairs (`FirstOrder.Language.FiniteInvariant`) that has infinitely
many generic isometries: the translations by infinitesimal elements `a` of `K^d`
(`P0010.BigPair.Frame`, `P0010.BigPair.LabelGroup.exists_frame`). Together with the theorem on the
group of the generic isometries this gives a group that is interpretable in `M`.

## The proof

Let `X` and `δ` be as in `P0010.BigPair.LabelGroup.PreFrame`. An element `x` is represented by the
pair `x̃ = (lab (x + f₁), lab (x + f₂))` in `X`. Two elements `u` and `v` of `X` are equivalent if
`δ(w, u) = δ(w, v)` and `δ(u, w) = δ(v, w)` for all but finitely many `w ∈ X`. The classes are
finite, since `δ(w, u)` is not empty for generic `w`, and since the elements `u` with `z ∈ δ(w, u)`
are finitely many for given `z` and `w`. The sort `Y` consists of the classes and one more element
for the complement of `X`. The invariant of a pair of classes is the pair of the unions of the sets
`δ(u, v)` and `δ(v, u)` for the elements `u` and `v` of the two classes. By construction almost all
elements are determined by their invariants with almost all other elements. This part of the proof,
which takes place in the structure `M` alone, is in `Formalized.Common.Trichotomy.FrameSort`.

For an infinitesimal element `a` the translation of `Y` by `a` is defined by its values at two
points: the image of `y` is the only `y'` such that the pairs (class of `x₁ + a`, `y'`) and (class
of `x₂ + a`, `y'`) have the same invariants as the pairs (class of `x₁`, `y`) and (class of `x₂`,
`y`), where `x₁` and `x₂` are two fixed generic elements. So this map is definable in `M`. It maps
the class of `x` to the class of `x + a`, since the finite sets `δ` depend only on differences.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace Trichotomy

universe u v u' v' w

namespace P0010

namespace BigPair

/-- A strongly minimal sort `Y` of `M` with a finite invariant of pairs, together with a definable
family of functions `Y → Y` that contains a generic isometry for every generic infinitesimal element
`a` of `K^d`. The sort is a quotient of an infinite definable set `X` of pairs of elements of `M`,
up to one element, and an infinitesimal element `x` near `x₃` is represented by the class of the
pair of the labels of `x + f₁` and `x + f₂`. -/
structure Frame {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
    [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M]
    {d : ℕ} {BP : BigPair L K κ L' M d} (G : BP.LabelGroup) where
  /-- The set of parameters in `K`. -/
  D₂ : Set K
  small : #D₂ < κ
  D₀_subset : G.D₀ ⊆ D₂
  /-- The two fixed elements `f₁` and `f₂`. -/
  f : Fin 2 → Fin d → K
  f_mem : ∀ k, f k ∈ mon L G.D₀ (0 : Fin d → K)
  f_crd : ∀ k, crd (f k) ⊆ L.dcl K D₂
  /-- The set of parameters in `M`. -/
  A : Set M
  crds_A : BP.crds A ⊆ L.dcl K D₂
  B_subset : G.B ⊆ A
  /-- A definable set of pairs. -/
  X : Set (Fin 2 → M)
  definable_X : L'.IsDefinableSetOver A X
  infinite_X : X.Infinite
  /-- A bound for the number of the pairs in `X` with a given first component. -/
  m : ℕ
  fibre : ∀ y, {u ∈ X | u 0 = y}.encard ≤ m
  /-- The strongly minimal sort. -/
  Y : Type w
  /-- The sort `Y` is a quotient of `M²` over `A`. -/
  sort : SortOver L' A Y
  sort_n : sort.n = 2
  /-- The class of a pair. -/
  cls : (Fin 2 → M) → Y
  cls_eq : ∀ u, cls u = sort.proj (u ∘ Fin.cast sort_n)
  /-- A bound for the number of the elements of a class in `X`. -/
  r : ℕ
  cls_le : ∀ u ∈ X, {v | cls v = cls u}.encard ≤ r
  stronglyMinimal : sort.IsStronglyMinimal
  /-- The type of the values of the invariant. -/
  Δ : Type w
  /-- The invariant of pairs. -/
  inv : FiniteInvariant sort Δ
  /-- The point near which the classes represent infinitesimal elements. -/
  x₃ : Fin d → K
  x₃_mem : x₃ ∈ mon L G.D₀ (0 : Fin d → K)
  x₃_crd : crd x₃ ⊆ L.dcl K D₂
  mem_X : ∀ x ∈ mon L D₂ x₃, G.pair f x ∈ X
  /-- The translation of the sort by `a`. -/
  trans : (Fin d → K) → Y → Y
  /-- The parameters in `M` of the translation by `a`. -/
  code : (Fin d → K) → Fin 8 → M
  definable_code : L.DefinableOver D₂ fun a i => BP.emb (code a i)
  /-- The translations are members of a family that is definable over `A` in `M`. -/
  definable_trans : letI := sort.plotSpace
    ∃ T : (Fin 8 → M) → Y → Y, (L'.DefinableOver A fun z : (Fin 8 → M) × Y => T z.1 z.2) ∧
      ∀ a, trans a = T (code a)
  /-- For generic infinitesimal `a` the translation by `a` is a generic isometry. -/
  isIso : ∀ a ∈ mon L D₂ (0 : Fin d → K), IsGen L D₂ a → inv.IsIso (trans a)
  /-- For generic infinitesimal `a` the translation by `a` maps the class of a generic `x` near `x₃`
  to the class of `x + a`. -/
  trans_apply : ∀ a ∈ mon L D₂ (0 : Fin d → K), IsGen L D₂ a → ∀ x ∈ mon L D₂ x₃,
    IsGen L (D₂ ∪ crd a) x → trans a (cls (G.pair f x)) = cls (G.pair f (x + a))

namespace Frame

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [TopologicalSpace K]
  [L.Structure K] {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  {BP : BigPair L K κ L' M d} {G : BP.LabelGroup} (F : Frame G)

/-- The class of a pair is a definable function of the pair. -/
theorem definableOver_cls : letI := F.sort.plotSpace; L'.DefinableOver F.A F.cls := by
  let _ := F.sort.plotSpace
  rw [show F.cls = fun u => F.sort.proj (u ∘ Fin.cast F.sort_n) from funext F.cls_eq]
  exact (F.sort.definableOver_proj subset_rfl).comp (by fun_prop)

/-- If a property holds for at most `k` elements of `Y`, then it holds for the classes of at most
`k * r` elements of `X`. -/
theorem encard_cls_le {P : F.Y → Prop} {k : ℕ} (h : {y | P y}.encard ≤ k) :
    {u | u ∈ F.X ∧ P (F.cls u)}.encard ≤ (k * F.r : ℕ) := by
  have h₁ : {u | u ∈ F.X ∧ P (F.cls u)} ⊆ ⋃ y ∈ {y | P y}, {u | u ∈ F.X ∧ F.cls u = y} :=
    fun u hu => mem_biUnion hu.2 ⟨hu.1, rfl⟩
  rw [Nat.cast_mul]
  refine (encard_le_encard h₁).trans (encard_biUnion_le_mul h fun y _ => ?_)
  rcases {u | u ∈ F.X ∧ F.cls u = y}.eq_empty_or_nonempty with hy | ⟨u, hu, rfl⟩
  · simp [hy]
  · have h₂ : {v | v ∈ F.X ∧ F.cls v = F.cls u} ⊆ {v | F.cls v = F.cls u} := fun v hv => hv.2
    exact (encard_le_encard h₂).trans (F.cls_le u hu)

/-- If a property holds for almost all elements of `Y`, then it holds for the classes of almost all
elements of `X`. -/
theorem finite_cls {P : F.Y → Prop} (h : ∀ᶠ y in cofinite, P y) :
    {u | u ∈ F.X ∧ ¬ P (F.cls u)}.Finite := by
  have h' : {y | ¬ P y}.Finite := h
  exact finite_of_encard_le_coe (F.encard_cls_le h'.encard_eq_coe_toFinset_card.le)

/-- Almost all elements of `Y` are classes of elements of `X`. -/
theorem eventually_mem_image : ∀ᶠ y in cofinite, y ∈ F.cls '' F.X := by
  let _ := F.sort.plotSpace
  have h : L'.DefinableOver (Set.univ : Set M) fun y => ∃ u, u ∈ F.X ∧ F.cls u = y :=
    (DefinableOver.exists_tuple ((DefinableOver.comp F.definable_X DefinableOver.snd).and
      (F.sort.definableOver_eq (F.definableOver_cls.comp DefinableOver.snd)
        DefinableOver.fst))).mono (subset_univ _)
  refine (F.stronglyMinimal.eventually_or h).resolve_right fun h' => ?_
  exact F.infinite_X ((F.finite_cls h').subset fun u hu => ⟨hu, not_not.2 ⟨u, hu, rfl⟩⟩)

/-- The points near `x₃` are infinitesimal. -/
theorem mem_mon_zero [IsStrictOrderedRing K] [DefinableField L K] {x : Fin d → K}
    (hx : x ∈ mon L F.D₂ F.x₃) : x ∈ mon L G.D₀ (0 : Fin d → K) :=
  mem_mon_zero_of_mem_mon (F.D₀_subset.trans ((L.dcl K).le_closure _)) F.x₃_mem hx

end Frame

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}

namespace LabelGroup

omit [OrderTopology K] in
/-- Let `x₀` and `x₁` be generic and independent over `D`, let `a` be generic over `D`, `x₀`, `x₁`,
and let `x` be generic over all these elements. Then `x₁ + a` is generic over `D`, `x₀ + a` and
`x + a`. -/
theorem isGen_add_of_isGen {D D' : Set K} {x₀ x₁ x a : Fin d → K} (hD : D ⊆ L.dcl K D')
    (h : IsGen L D (x₀, x₁)) (hx₀ : crd x₀ ⊆ L.dcl K D') (hx₁ : crd x₁ ⊆ L.dcl K D')
    (ha : IsGen L D' a) (hx : IsGen L (D' ∪ crd a) x) :
    IsGen L (D ∪ crd (x₀ + a, x + a)) (x₁ + a) := by
  have hle := (L.dcl K).le_closure
  have h₀₁ : D ∪ crd (x₀, x₁) ⊆ L.dcl K D' := by
    rw [crd_prodMk]
    exact union_subset hD (union_subset hx₀ hx₁)
  have h₁ : IsGen L D ((x₀, x₁), (a, x)) := by
    refine isGen_prod_iff.2 ⟨h, isGen_prod_iff.2 ⟨ha.mono h₀₁, hx.mono ?_⟩⟩
    exact union_subset (h₀₁.trans ((L.dcl K).monotone subset_union_left))
      (subset_union_right.trans (hle _))
  -- the elements are obtained from `x₀ + a`, `x + a`, `x₁ + a` and `a` by subtraction
  have h₂ : IsGen L D (((x₀ + a, x + a), x₁ + a), a) := by
    refine IsGen.of_map (f := fun q : (((Fin d → K) × (Fin d → K)) × (Fin d → K)) × (Fin d → K) =>
      ((q.1.1.1 - q.2, q.1.2 - q.2), (q.2, q.1.1.2 - q.2))) ?_ (by fun_prop) ?_
    · simpa using h₁
    · simp only [Idx, Fintype.card_sum]
      omega
  exact (isGen_prod_iff.1 (isGen_prod_iff.1 h₂).1).2

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] in
/-- Different infinitesimal elements are represented by different pairs. -/
theorem injOn_pair (G : BP.LabelGroup) {f : Fin 2 → Fin d → K}
    (hf : f 0 ∈ mon L G.D₀ (0 : Fin d → K)) :
    InjOn (G.pair f) (mon L G.D₀ (0 : Fin d → K)) := fun x hx y hy h =>
  add_right_cancel (G.injOn_lab (by simpa using add_mem_mon hx hf)
    (by simpa using add_mem_mon hy hf) (congrFun h 0))

omit [OrderTopology K] in
/-- Let `x` be infinitesimal and generic over a set `D` that contains the fixed elements up to
definability. Then the pair of the labels of `x + f 0` and `x + f 1` is not algebraic over any set
`E` of elements of `M` whose coordinates are definable over `D`. -/
theorem not_range_pair_subset_acl (G : BP.LabelGroup) {f : Fin 2 → Fin d → K} {D : Set K}
    {E : Set M} {x : Fin d → K} (hD : G.D₀ ⊆ L.dcl K D) (hE : BP.crds E ⊆ L.dcl K D)
    (hf : f 0 ∈ mon L G.D₀ (0 : Fin d → K)) (hfD : crd (f 0) ⊆ L.dcl K D)
    (hx : x ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L D x) :
    ¬ range (G.pair f x) ⊆ L'.acl M E := fun h' =>
  G.lab_notMem_acl hD hE (by simpa using add_mem_mon hx hf) (h.add_right hfD) (h' ⟨0, rfl⟩)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The coordinates of the pair that represents `x` are definable over the coordinates of `x`. -/
theorem crds_range_pair_subset (G : BP.LabelGroup) {f : Fin 2 → Fin d → K} {D : Set K}
    {x : Fin d → K} (hD : G.D₀ ⊆ L.dcl K D) (hf : ∀ k, crd (f k) ⊆ L.dcl K D)
    (hx : crd x ⊆ L.dcl K D) : BP.crds (range (G.pair f x)) ⊆ L.dcl K D := by
  refine iUnion₂_subset ?_
  rintro _ ⟨k, rfl⟩
  exact (G.crd_lab_subset _).trans (dcl_subset_dcl (union_subset hD (crd_add_subset hx (hf k))))

namespace PreFrame

variable {G : BP.LabelGroup} (P : G.PreFrame) {x y a : Fin d → K} {i j : Fin 4}

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The set `D₀` is definable over `D` if `D₁` is. -/
theorem D₀_subset_dcl {D : Set K} (hD : P.D₁ ⊆ L.dcl K D) : G.D₀ ⊆ L.dcl K D :=
  P.D₀_subset.trans hD

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] in
/-- The two fixed elements are definable over `D` if `D₁` is. -/
theorem f_crd_dcl {D : Set K} (hD : P.D₁ ⊆ L.dcl K D) (k : Fin 2) : crd (P.f k) ⊆ L.dcl K D :=
  (P.f_crd k).trans (dcl_subset_dcl hD)

omit [OrderTopology K] in
/-- Let `x` be infinitesimal and generic over `D ⊇ D₁`. Then the pair that represents `x` is not
algebraic over `A` and elements of `M` whose coordinates are definable over `D`. -/
theorem not_range_subset_acl {D : Set K} {S : Set M} (hD : P.D₁ ⊆ L.dcl K D)
    (hS : BP.crds S ⊆ L.dcl K D) (hx : x ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L D x) :
    ¬ range (G.pair P.f x) ⊆ L'.acl M (P.A ∪ S) := by
  refine G.not_range_pair_subset_acl (P.D₀_subset_dcl hD) ?_ (P.f_mem 0) (P.f_crd_dcl hD 0) hx h
  rw [crds_union]
  exact union_subset (P.crds_A.trans (dcl_subset_dcl hD)) hS

omit [OrderTopology K] in
/-- The pairs that represent two independent generic infinitesimal elements are independent. -/
theorem not_range_subset_acl_of_isGen (hx : x ∈ mon L G.D₀ (0 : Fin d → K))
    (hy : y ∈ mon L G.D₀ (0 : Fin d → K)) (h : IsGen L P.D₁ (x, y)) :
    ¬ range (G.pair P.f x) ⊆ L'.acl M (P.A ∪ range (G.pair P.f y)) ∧
    ¬ range (G.pair P.f y) ⊆ L'.acl M (P.A ∪ range (G.pair P.f x)) := by
  have key : ∀ {x y}, y ∈ mon L G.D₀ (0 : Fin d → K) → IsGen L P.D₁ (x, y) →
      ¬ range (G.pair P.f y) ⊆ L'.acl M (P.A ∪ range (G.pair P.f x)) := by
    intro x y hy h
    have hD : P.D₁ ⊆ L.dcl K (P.D₁ ∪ crd x) := subset_union_left.trans ((L.dcl K).le_closure _)
    refine P.not_range_subset_acl hD ?_ hy (isGen_prod_iff.1 h).2
    exact G.crds_range_pair_subset (P.D₀_subset_dcl hD) (P.f_crd_dcl hD)
      (subset_union_right.trans ((L.dcl K).le_closure _))
  exact ⟨key hx (isGen_prod_comm.1 h), key hy h⟩

omit [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K] [L.IsOMinimal K] in
/-- The elements near `x i` are infinitesimal. -/
theorem mem_mon_zero (hx : x ∈ mon L P.D₂ (P.x i)) : x ∈ mon L G.D₀ (0 : Fin d → K) :=
  mem_mon_zero_of_mem_mon ((P.D₀_subset.trans P.D₁_subset).trans ((L.dcl K).le_closure _))
    (P.x_mem i) hx

/-- The minimal set and the finite sets of a pre-frame as a structure for `M` alone. -/
def differenceSet : DifferenceSet L' P.A 2 where
  X := P.X
  definable_X := P.definable_X
  infinite_X := P.infinite_X
  minimal := P.minimal
  δ := P.δ
  definable_δ := P.definable_δ
  finite_δ u v := finite_of_encard_le_coe (P.δ_le u v)
  N := P.N
  fibre := P.fibre_δ
  exists_pair := by
    have h := P.not_range_subset_acl_of_isGen (P.x_mem 0) (P.x_mem 1)
      (P.gen_x.pair_of_tuple (by decide))
    exact ⟨_, P.mem_X 0 _ (mem_mon_self _), _, P.mem_X 1 _ (mem_mon_self _), h.1, h.2,
      P.δ_nonempty 0 1 (by decide) _ (mem_mon_self _) _ (mem_mon_self _),
      P.δ_nonempty 1 0 (by decide) _ (mem_mon_self _) _ (mem_mon_self _)⟩

/-- The class of the pair that represents `x`. -/
def pt (x : Fin d → K) : P.differenceSet.Y := P.differenceSet.cls (G.pair P.f x)

omit [OrderTopology K] in
/-- The invariant of the classes of `x` and `y` does not change if one adds an infinitesimal element
`a` to `x` and `y`. -/
theorem inv_add (hij : i ≠ j) (hx : x ∈ mon L P.D₂ (P.x i)) (hy : y ∈ mon L P.D₂ (P.x j))
    (ha : a ∈ mon L P.D₂ (0 : Fin d → K)) (h : IsGen L P.D₁ (x, y))
    (h' : IsGen L P.D₁ (x + a, y + a)) :
    (P.differenceSet.inv BP.sm).δ (P.pt (x + a)) (P.pt (y + a)) =
      (P.differenceSet.inv BP.sm).δ (P.pt x) (P.pt y) := by
  have hxa : x + a ∈ mon L P.D₂ (P.x i) := by simpa using add_mem_mon hx ha
  have hya : y + a ∈ mon L P.D₂ (P.x j) := by simpa using add_mem_mon hy ha
  obtain ⟨h₁, h₂⟩ := P.not_range_subset_acl_of_isGen (P.mem_mon_zero hx) (P.mem_mon_zero hy) h
  obtain ⟨h₁', h₂'⟩ :=
    P.not_range_subset_acl_of_isGen (P.mem_mon_zero hxa) (P.mem_mon_zero hya) h'
  refine Prod.ext ?_ ?_
  · exact (P.differenceSet.dist_cls BP.sm (P.mem_X i _ hxa) (P.mem_X j _ hya) h₁' h₂').trans
      ((P.δ_add i j hij x hx y hy a ha).trans
      (P.differenceSet.dist_cls BP.sm (P.mem_X i _ hx) (P.mem_X j _ hy) h₁ h₂).symm)
  · exact (P.differenceSet.dist_cls BP.sm (P.mem_X j _ hya) (P.mem_X i _ hxa) h₂' h₁').trans
      ((P.δ_add j i hij.symm y hy x hx a ha).trans
      (P.differenceSet.dist_cls BP.sm (P.mem_X j _ hy) (P.mem_X i _ hx) h₂ h₁).symm)

/-- The translation by `a`. Its value at `y` is the only `y'` whose invariants with the classes of
`x 0 + a` and `x 1 + a` are the invariants of `y` with the classes of `x 0` and `x 1`, or `y` if
there is not exactly one such element. -/
noncomputable def trans (a : Fin d → K) : P.differenceSet.Y → P.differenceSet.Y :=
  (P.differenceSet.inv BP.sm).ofCode
    ![P.pt (P.x 0), P.pt (P.x 0 + a), P.pt (P.x 1), P.pt (P.x 1 + a)]

omit [OrderTopology K] in
/-- The translation by `a` maps the class of `x` to the class of `x + a`. -/
theorem trans_pt (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) (ha : a ∈ mon L P.D₂ (0 : Fin d → K))
    (hag : IsGen L P.D₂ a) (hx : x ∈ mon L P.D₂ (P.x i)) (hxg : IsGen L (P.D₂ ∪ crd a) x) :
    P.trans a (P.pt x) = P.pt (x + a) := by
  have hle := (L.dcl K).le_closure
  have hD₁ : P.D₁ ⊆ L.dcl K P.D₂ := P.D₁_subset.trans (hle _)
  have hxa : x + a ∈ mon L P.D₂ (P.x i) := by simpa using add_mem_mon hx ha
  have hja : ∀ j, P.x j + a ∈ mon L P.D₂ (P.x j) := fun j => by
    simpa using add_mem_mon (mem_mon_self (P.x j)) ha
  have hsub : ∀ {j} {D : Set K}, P.D₂ ⊆ L.dcl K D → P.D₁ ∪ crd (P.x j) ⊆ L.dcl K D := fun hD =>
    union_subset (hD₁.trans (dcl_subset_dcl hD)) ((P.x_crd _).trans (dcl_subset_dcl hD))
  have h₂ : P.D₂ ⊆ L.dcl K (P.D₂ ∪ crd a) := subset_union_left.trans (hle _)
  have hxj : ∀ j, IsGen L P.D₁ (P.x j) := fun j => by
    obtain ⟨k, hk⟩ : ∃ k : Fin 4, j ≠ k := by
      by_contra h
      push Not at h
      exact absurd ((h 0).symm.trans (h 1)) (by decide)
    exact (isGen_prod_iff.1 (P.gen_x.pair_of_tuple hk)).1
  -- the pairs `(x j, x)` and `(x j + a, x + a)` are generic
  have hg : ∀ j, IsGen L P.D₁ (P.x j, x) := fun j =>
    isGen_prod_iff.2 ⟨hxj j, hxg.mono (hsub h₂)⟩
  have hga : ∀ j, IsGen L P.D₁ (P.x j + a, x + a) := fun j => by
    refine isGen_prod_iff.2 ⟨?_, ?_⟩
    · rw [add_comm]
      exact (hag.add_right (P.x_crd j)).mono hD₁
    · refine (hxg.add_right (subset_union_right.trans (hle _))).mono
        (union_subset (hD₁.trans (dcl_subset_dcl h₂)) ?_)
      exact crd_add_subset ((P.x_crd j).trans (dcl_subset_dcl h₂))
        (subset_union_right.trans (hle _))
  have h₀ := P.inv_add hi₀.symm (mem_mon_self _) hx ha (hg 0) (hga 0)
  have h₁ := P.inv_add hi₁.symm (mem_mon_self _) hx ha (hg 1) (hga 1)
  refine SortOver.uniqueOr_eq ⟨h₀, h₁⟩ fun y hy => ?_
  have hy₀ := hy.1.trans h₀.symm
  have hy₁ := hy.2.trans h₁.symm
  obtain ⟨h₃, h₃'⟩ :=
    P.not_range_subset_acl_of_isGen (P.mem_mon_zero (hja 0)) (P.mem_mon_zero hxa) (hga 0)
  refine P.differenceSet.eq_cls_of_inv_eq BP.sm (P.mem_X 0 _ (hja 0)) (P.mem_X 1 _ (hja 1))
    (P.mem_X i _ hxa) h₃ h₃' (P.δ_nonempty 0 i hi₀.symm _ (hja 0) _ hxa) ?_ hy₀ hy₁
  -- the pair of `x 1 + a` is not algebraic over the pairs of `x 0 + a` and `x + a`
  have h₄ : IsGen L (P.D₁ ∪ crd (P.x 0 + a, x + a)) (P.x 1 + a) :=
    isGen_add_of_isGen hD₁ (P.gen_x.pair_of_tuple (by decide)) (P.x_crd 0) (P.x_crd 1) hag hxg
  have hD : P.D₁ ⊆ L.dcl K (P.D₁ ∪ crd (P.x 0 + a, x + a)) := subset_union_left.trans (hle _)
  rw [union_assoc]
  refine P.not_range_subset_acl hD ?_ (P.mem_mon_zero (hja 1)) h₄
  rw [crds_union]
  refine union_subset ?_ ?_
  · refine G.crds_range_pair_subset (P.D₀_subset_dcl hD) (P.f_crd_dcl hD) ?_
    rw [crd_prodMk]
    exact fun z hz => hle _ (.inr (.inl hz))
  · refine G.crds_range_pair_subset (P.D₀_subset_dcl hD) (P.f_crd_dcl hD) ?_
    rw [crd_prodMk]
    exact fun z hz => hle _ (.inr (.inr hz))

/-- The parameters in `M` of the translation by `a`. -/
def code (a : Fin d → K) : Fin 8 → M :=
  ![G.pair P.f (P.x 0) 0, G.pair P.f (P.x 0) 1, G.pair P.f (P.x 0 + a) 0, G.pair P.f (P.x 0 + a) 1,
    G.pair P.f (P.x 1) 0, G.pair P.f (P.x 1) 1, G.pair P.f (P.x 1 + a) 0, G.pair P.f (P.x 1 + a) 1]

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The parameters of the translation by `a` depend definably on `a`. -/
theorem definableOver_code : L.DefinableOver P.D₂ fun a i => BP.emb (P.code a i) := by
  have hD₁ : P.D₁ ⊆ L.dcl K P.D₂ := P.D₁_subset.trans ((L.dcl K).le_closure _)
  have hp := G.definableOver_pair (P.D₀_subset_dcl hD₁) (P.f_crd_dcl hD₁)
  have h₁ : ∀ j k, L.DefinableOver P.D₂ fun a : Fin d → K => BP.emb (G.pair P.f (P.x j + a) k) :=
    fun j k => (DefinableOver.apply k).comp
      (hp.comp ((DefinableOver.const_point (P.x_crd j)).add_tuple DefinableOver.id))
  have h₂ : ∀ j k, L.DefinableOver P.D₂ fun _ : Fin d → K => BP.emb (G.pair P.f (P.x j) k) :=
    fun j k => (DefinableOver.apply k).comp (hp.comp (DefinableOver.const_point (P.x_crd j)))
  refine DefinableOver.pi fun i => ?_
  fin_cases i
  exacts [h₂ 0 0, h₂ 0 1, h₁ 0 0, h₁ 0 1, h₂ 1 0, h₂ 1 1, h₁ 1 0, h₁ 1 1]

/-- The function with the parameters `c`. -/
noncomputable def family (c : Fin 8 → M) : P.differenceSet.Y → P.differenceSet.Y :=
  (P.differenceSet.inv BP.sm).ofCode ![P.differenceSet.cls ![c 0, c 1],
    P.differenceSet.cls ![c 2, c 3], P.differenceSet.cls ![c 4, c 5],
    P.differenceSet.cls ![c 6, c 7] ]

omit [OrderTopology K] in
/-- The translation by `a` belongs to the family, with the parameters `code a`. -/
theorem trans_eq (a : Fin d → K) : P.trans a = P.family (P.code a) := by
  have h : ∀ y, P.pt y = P.differenceSet.cls ![G.pair P.f y 0, G.pair P.f y 1] := fun y =>
    congrArg P.differenceSet.cls (by ext i; fin_cases i <;> rfl)
  rw [trans, h, h, h, h]
  rfl

omit [OrderTopology K] in
/-- The family of functions is definable over `A` in `M`. -/
theorem definableOver_family : letI := (P.differenceSet.sort BP.sm).plotSpace
    L'.DefinableOver P.A fun z : (Fin 8 → M) × P.differenceSet.Y => P.family z.1 z.2 := by
  let _ := (P.differenceSet.sort BP.sm).plotSpace
  have hcls : L'.DefinableOver P.A P.differenceSet.cls :=
    (P.differenceSet.sort BP.sm).definableOver_proj subset_rfl
  have h : ∀ i j : Fin 8, L'.DefinableOver P.A fun z : (Fin 8 → M) × P.differenceSet.Y =>
      P.differenceSet.cls ![z.1 i, z.1 j] := fun i j => hcls.comp (by fun_prop)
  exact (P.differenceSet.inv BP.sm).definableOver_ofCode.comp
    (((h 0 1).vecCons ((h 2 3).vecCons ((h 4 5).vecCons ((h 6 7).vecCons
      DefinableOver.vecEmpty)))).prodMk DefinableOver.snd)

/-- For generic infinitesimal `a` the translation by `a` is a generic isometry. -/
theorem isIso_trans (ha : a ∈ mon L P.D₂ (0 : Fin d → K)) (hag : IsGen L P.D₂ a) :
    (P.differenceSet.inv BP.sm).IsIso (P.trans a) := by
  have hle := (L.dcl K).le_closure
  let Q := P.differenceSet
  let _ := (Q.sort BP.sm).plotSpace
  rw [trans_eq]
  let E : Set M := P.A ∪ range (P.code a)
  have hτ : L'.DefinableOver E (P.family (P.code a)) := by
    have hc : ∀ i, P.code a i ∈ L'.dcl M E := fun i =>
      (L'.dcl M).le_closure _ (.inr (mem_range_self i))
    exact (P.definableOver_family.mono subset_union_left).comp
      ((DefinableOver.const_tuple hc).prodMk DefinableOver.id)
  refine ⟨hτ.mono (subset_univ E), ?_⟩
  -- two independent generic points near `x 2` and `x 3`
  have hK := BP.big
  let D : Set K := P.D₂ ∪ crd a
  have hD : #D < κ := hK.mk_union_lt P.small (hK.mk_crd_lt a)
  obtain ⟨x, hx, hxg⟩ := hK.exists_mem_mon_isGen P.small hD (P.x 2)
  have hD' : #(D ∪ crd x : Set K) < κ := hK.mk_union_lt hD (hK.mk_crd_lt x)
  obtain ⟨y, hy, hyg⟩ := hK.exists_mem_mon_isGen P.small hD' (P.x 3)
  have hD₂ : P.D₂ ⊆ L.dcl K D := subset_union_left.trans (hle _)
  have hDx : D ⊆ L.dcl K (D ∪ crd x) := subset_union_left.trans (hle _)
  have hD₁ : P.D₁ ⊆ L.dcl K D := P.D₁_subset.trans hD₂
  have haD : crd a ⊆ L.dcl K D := subset_union_right.trans (hle _)
  have hxD : crd x ⊆ L.dcl K (D ∪ crd x) := subset_union_right.trans (hle _)
  have hxy : IsGen L P.D₁ (x, y) := isGen_prod_iff.2 ⟨hxg.mono hD₁,
    hyg.mono (union_subset (hD₁.trans (dcl_subset_dcl hDx)) hxD)⟩
  have hxya : IsGen L P.D₁ (x + a, y + a) := by
    refine isGen_prod_iff.2 ⟨(hxg.add_right haD).mono hD₁,
      (hyg.add_right (haD.trans (dcl_subset_dcl hDx))).mono ?_⟩
    exact union_subset (hD₁.trans (dcl_subset_dcl hDx))
      (crd_add_subset hxD (haD.trans (dcl_subset_dcl hDx)))
  -- the parameters are definable over the coordinates of `a`
  have hcode : BP.crds (range (P.code a)) ⊆ L.dcl K D := by
    refine iUnion₂_subset ?_
    rintro _ ⟨i, rfl⟩
    exact ((DefinableOver.apply i).comp P.definableOver_code).crd_subset a
  -- the translation preserves the invariant of this pair, hence of almost all pairs
  have hR : (Q.inv BP.sm).δ (P.family (P.code a) (Q.cls (G.pair P.f x)))
      (P.family (P.code a) (Q.cls (G.pair P.f y))) =
      (Q.inv BP.sm).δ (Q.cls (G.pair P.f x)) (Q.cls (G.pair P.f y)) := by
    have h₁ : P.family (P.code a) (P.pt x) = P.pt (x + a) := by
      rw [← trans_eq]
      exact P.trans_pt (by decide) (by decide) ha hag hx hxg
    have h₂ : P.family (P.code a) (P.pt y) = P.pt (y + a) := by
      rw [← trans_eq]
      exact P.trans_pt (by decide) (by decide) ha hag hy (hyg.mono hDx)
    exact (congrArg₂ _ h₁ h₂).trans (P.inv_add (by decide) hx hy ha hxy hxya)
  have hcls : L'.DefinableOver E Q.cls := (Q.sort BP.sm).definableOver_proj subset_union_left
  have h₃ := (Q.iff_ae_ae BP.sm (E := E) subset_union_left (P := fun u v =>
    (Q.inv BP.sm).δ (P.family (P.code a) (Q.cls u)) (P.family (P.code a) (Q.cls v)) =
      (Q.inv BP.sm).δ (Q.cls u) (Q.cls v)) ?_ (P.mem_X 2 _ hx) (P.mem_X 3 _ hy)
    (P.not_range_subset_acl hD₁ hcode (P.mem_mon_zero hx) hxg) ?_).1 hR
  · exact (Q.eventually_cofinite_iff BP.sm).2 (h₃.mono fun u hu =>
      (Q.eventually_cofinite_iff BP.sm).2 hu)
  · exact ((Q.inv BP.sm).definable.mono subset_union_left).comp
      (((hτ.comp (hcls.comp DefinableOver.fst)).prodMk
        (hτ.comp (hcls.comp DefinableOver.snd))).prodMk
      ((hcls.comp DefinableOver.fst).prodMk (hcls.comp DefinableOver.snd)))
  · rw [union_assoc]
    refine P.not_range_subset_acl (hD₁.trans (dcl_subset_dcl hDx)) ?_ (P.mem_mon_zero hy) hyg
    rw [crds_union]
    exact union_subset (hcode.trans (dcl_subset_dcl hDx)) (G.crds_range_pair_subset
      (P.D₀_subset_dcl (hD₁.trans (dcl_subset_dcl hDx)))
      (P.f_crd_dcl (hD₁.trans (dcl_subset_dcl hDx))) hxD)

/-- From the finite sets that represent differences of infinitesimal elements one obtains a strongly
minimal sort with a finite invariant and generic isometries. -/
theorem exists_frame (P : G.PreFrame) : Nonempty (Frame G) := by
  have hle := (L.dcl K).le_closure
  obtain ⟨r, hr⟩ := P.differenceSet.exists_cls_le BP.sm
  exact ⟨{
    D₂ := P.D₂
    small := P.small
    D₀_subset := P.D₀_subset.trans P.D₁_subset
    f := P.f
    f_mem := P.f_mem
    f_crd := P.f_crd_dcl (P.D₁_subset.trans (hle _))
    A := P.A
    crds_A := P.crds_A.trans (dcl_subset_dcl (P.D₁_subset.trans (hle _)))
    B_subset := P.B_subset
    X := P.X
    definable_X := P.definable_X
    infinite_X := P.infinite_X
    m := P.m
    fibre := P.fibre
    Y := P.differenceSet.Y
    sort := P.differenceSet.sort BP.sm
    sort_n := rfl
    cls := P.differenceSet.cls
    cls_eq := fun _ => rfl
    r := r
    cls_le := hr
    stronglyMinimal := P.differenceSet.isStronglyMinimal_sort BP.sm
    Δ := Set M × Set M
    inv := P.differenceSet.inv BP.sm
    x₃ := P.x 2
    x₃_mem := P.x_mem 2
    x₃_crd := P.x_crd 2
    mem_X := P.mem_X 2
    trans := P.trans
    code := P.code
    definable_code := P.definableOver_code
    definable_trans := ⟨P.family, P.definableOver_family, P.trans_eq⟩
    isIso := fun a ha hag => P.isIso_trans ha hag
    trans_apply := fun a ha hag x hx hxg =>
      P.trans_pt (by decide) (by decide) ha hag hx hxg }⟩

end PreFrame

end LabelGroup

/-- A strongly minimal structure with labels for the elements of an infinitesimal neighbourhood of
`0` in `K^d` has a strongly minimal sort with a finite invariant and with a definable family of
functions that contains a generic isometry for every generic infinitesimal element of `K^d`. -/
theorem LabelGroup.exists_frame (G : BP.LabelGroup) : Nonempty (Frame G) :=
  G.exists_preFrame.elim fun P => P.exists_frame

end BigPair

end P0010
