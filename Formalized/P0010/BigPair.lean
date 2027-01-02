module

public import Formalized.Common.Generic.Points
import Formalized.Common.Generic.Nhds
import Formalized.Common.SortOver
import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry

/-!
# A strongly minimal structure on a set of points of a saturated o-minimal field

The main part of the proof takes place in the following situation (`P0010.BigPair`). `K` is a
`κ`-saturated o-minimal expansion of an ordered field, and `M` is a strongly minimal structure in
another language, whose elements are points of `K^d`, `d ≥ 1`, by an injective map
`emb : M → K^d`. The image of `M` has interior points, every relation that is definable without
parameters in `M` is definable without parameters in `K`, and the algebraic closure of the empty set
in `M` is infinite. *Small* means: fewer than `κ` elements.

For a set `A` of elements of `M` let `crds A` be the set of the coordinates of the elements of `A`.
If `D` is a set of parameters in `K` over which `crds A` is definable, then

* what is definable over `A` in `M` is definable over `D` in `K` (`definableOver_image`,
  `definableOver_of_definableOver`, `definableOver_comp`), and quantification over the elements of
  `M` is allowed in `K` (`definableOver_exists`, `definableOver_exists_tuple`);
* elements of `M` that are algebraic over `A` in `M` have coordinates in the definable closure
  of `D` (`crd_subset_of_mem_acl`);
* the dimension over `D` of a tuple of elements of `M` is at most `d` times its rank over `A`
  (`dim_le`). So a tuple of elements of `M` that is generic over `D` in `K` is independent over `A`
  in `M` (`rk_eq_of_isGen`, `notMem_acl`).

Since `M` has interior points, there are many elements of `M` that are generic in `K`
(`exists_isGen`). This is how the two dimension theories are compared.

`BigPair.plotSpace` makes `M` a space with plots over `K`: a map to `M` is definable over `D` if its
coordinates are. After `let _ := BP.plotSpace` conditions on elements of `M` can be treated by the
calculus of `Formalized.Common.DefinableOver` for the structure `K`.
-/

@[expose] public section

open Set Filter Topology Cardinal FirstOrder FirstOrder.Language CoordSpace

universe u v u' v' w

namespace P0010

variable (L : Language.{u, v}) (K : Type w) [TopologicalSpace K] [L.Structure K] (κ : Cardinal.{w})
  (L' : Language.{u', v'}) (M : Type w) [L'.Structure M]

/-- A strongly minimal structure `M` whose elements are points of `K^d`, where `K` is a
`κ`-saturated o-minimal expansion of an ordered field. -/
structure BigPair (d : ℕ) where
  /-- The structure `K` is `κ`-saturated, and `κ` is uncountable and larger than the language. -/
  big : IsBig L K κ
  /-- The structure `M` is strongly minimal. -/
  sm : L'.IsStronglyMinimal M
  /-- The dimension of the space is positive. -/
  d_pos : 0 < d
  /-- The point of `K^d` that is given by an element of `M`. -/
  emb : M → Fin d → K
  /-- Different elements of `M` are different points. -/
  injective : Function.Injective emb
  /-- The relations that are definable without parameters in `M` are definable without parameters
  in `K`. -/
  definable : ∀ (k : ℕ) (S : Set (Fin k → M)), L'.IsDefinableSetOver (∅ : Set M) S →
    L.IsDefinableSetOver (∅ : Set K)
      {z : Fin k × Fin d → K | ∃ x ∈ S, ∀ i j, z (i, j) = emb (x i) j}
  /-- The set of the points that are given by the elements of `M` has an interior point. -/
  interior_nonempty : (interior (range emb)).Nonempty
  /-- There are infinitely many elements of `M` that are algebraic over the empty set. -/
  infinite_acl : (L'.acl M ∅).Infinite

namespace BigPair

/-! ### The coordinates of the elements of a set -/

section Coordinates

variable {L : Language.{u, v}} {K : Type w} [Field K] [TopologicalSpace K] [L.Structure K]
  {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  (BP : BigPair L K κ L' M d)

/-- The set of the coordinates of the elements of `A`. -/
def crds (A : Set M) : Set K := ⋃ x ∈ A, crd (BP.emb x)

variable {BP} {A A' : Set M} {m : M}

/-- The coordinates of an element of `A` belong to `crds A`. -/
theorem crd_subset_crds (hm : m ∈ A) : crd (BP.emb m) ⊆ BP.crds A :=
  subset_biUnion_of_mem (u := fun x => crd (BP.emb x)) hm

/-- A larger set of elements has a larger set of coordinates. -/
theorem crds_mono (h : A ⊆ A') : BP.crds A ⊆ BP.crds A' := biUnion_subset_biUnion_left h

/-- The coordinates of the elements of a union. -/
theorem crds_union : BP.crds (A ∪ A') = BP.crds A ∪ BP.crds A' := biUnion_union _ _ _

/-- The coordinates of a single element. -/
theorem crds_singleton : BP.crds {m} = crd (BP.emb m) := biUnion_singleton _ _

/-- The coordinates of the elements of `insert m A`. -/
theorem crds_insert : BP.crds (insert m A) = crd (BP.emb m) ∪ BP.crds A := biUnion_insert _ _ _

/-- The coordinates of the elements of a finite set are a finite set. -/
theorem finite_crds (hA : A.Finite) : (BP.crds A).Finite := hA.biUnion fun _ _ => finite_crd _

variable (BP) in
/-- Fewer than `κ` elements of `M` have fewer than `κ` coordinates. -/
theorem mk_crds_lt (hA : #A < κ) : #(BP.crds A) < κ := by
  have h : #(BP.crds A) ≤ #A * ⨆ x : A, #(crd (BP.emb x.1) : Set K) := mk_biUnion_le _ _
  refine h.trans_lt (mul_lt_of_lt BP.big.aleph0_lt.le hA (lt_of_le_of_lt ?_ BP.big.aleph0_lt))
  exact ciSup_le' fun x => (finite_crd (BP.emb x.1)).mk_lt_aleph0.le

end Coordinates

/-! ### Elements of `M` in the calculus for `K` -/

section PlotSpace

variable {L : Language.{u, v}} {K : Type w} [TopologicalSpace K] [L.Structure K]
  {κ : Cardinal.{w}} {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ}
  (BP : BigPair L K κ L' M d) {D : Set K} {X : Type*} [PlotSpace L K X]

/-- The elements of `M` as points of `K^d`: a map to `M` is a plot over `K` if the coordinates of
its values are given by a plot. -/
@[reducible] def plotSpace : PlotSpace L K M where
  IsPlot A _ _ p := PlotSpace.IsPlot (L := L) (M := K) A fun v => BP.emb (p v)
  mono_dcl h hp := PlotSpace.mono_dcl (L := L) (M := K) h hp
  isPlot_comp hp hg := PlotSpace.isPlot_comp (L := L) (M := K) hp hg

variable {BP}

/-- A map to `M` is definable in `K` if and only if its coordinates are. -/
theorem definableOver_iff_emb {g : X → M} :
    (letI := BP.plotSpace; L.DefinableOver D g) ↔ L.DefinableOver D fun x => BP.emb (g x) :=
  Iff.rfl

/-- The coordinates of an element of `M` are definable in `K`. -/
theorem definableOver_emb : letI := BP.plotSpace; L.DefinableOver D BP.emb :=
  fun _ _ _ _ _ hp => hp

end PlotSpace

/-! ### Definability in `M` and in `K` -/

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] [DefinableField L K] {κ : Cardinal.{w}}
  {L' : Language.{u', v'}} {M : Type w} [L'.Structure M] {d : ℕ} {BP : BigPair L K κ L' M d}
  {X : Type*} [PlotSpace L K X] {A A' : Set M} {D : Set K} {m : M}

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The set of the points that are given by the elements of `M` is definable without parameters. -/
theorem isDefinableSetOver_range_emb : L.IsDefinableSetOver (∅ : Set K) (range BP.emb) := by
  have h := BP.definable 1 Set.univ (DefinableOver.const_prop True)
  have h₁ : L.DefinableOver (∅ : Set K) fun u : Fin d → K => (fun q : Fin 1 × Fin d => u q.2) ∈
      {z : Fin 1 × Fin d → K | ∃ x ∈ (Set.univ : Set (Fin 1 → M)), ∀ i j,
        z (i, j) = BP.emb (x i) j} :=
    DefinableOver.comp h (g := fun (u : Fin d → K) (q : Fin 1 × Fin d) => u q.2) (by fun_prop)
  refine (congrArg (L.DefinableOver (∅ : Set K)) (funext fun u : Fin d → K => propext ?_)).mp h₁
  constructor
  · rintro ⟨x, -, hx⟩
    exact ⟨x 0, funext fun j => (hx 0 j).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨fun _ => m, mem_univ _, fun _ _ => rfl⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- The theorem `definableOver_image` for relations between the members of a tuple. -/
private theorem definableOver_image_fin {k : ℕ} {P : (Fin k → M) → Prop}
    (hA : BP.crds A ⊆ L.dcl K D) (hP : L'.DefinableOver A P) :
    L.DefinableOver D fun z : Fin k → Fin d → K => ∃ x, (∀ i, BP.emb (x i) = z i) ∧ P x := by
  -- write `P` as a member of a family that is definable without parameters
  obtain ⟨s, c, F, hc, hF, hFc⟩ := IsDefinableSetOver.exists_family (S := {x | P x}) hP
  have hS : L'.IsDefinableSetOver (∅ : Set M) {w : Fin (s + k) → M |
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)} := by
    change L'.DefinableOver _ fun w : Fin (s + k) → M =>
      (fun i => w (Fin.natAdd s i)) ∈ F fun i => w (Fin.castAdd k i)
    fun_prop
  -- substitute the coordinates of the parameters
  have h := (BP.definable (s + k) _ hS).mono (empty_subset D)
  have hc' : ∀ i j, BP.emb (c i) j ∈ L.dcl K D := fun i j =>
    hA (crd_subset_crds (hc i) (mem_range_self j))
  have hg : L.DefinableOver D fun (z : Fin k → Fin d → K) (q : Fin (s + k) × Fin d) =>
      Fin.addCases (motive := fun _ => K) (fun i => BP.emb (c i) q.2) (fun i => z i q.2) q.1 := by
    refine DefinableOver.pi ?_
    rintro ⟨i, j⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using DefinableOver.const (hc' i j)
    · simp only [Fin.addCases_right]
      fun_prop
  refine (congrArg (L.DefinableOver D) (funext fun z => propext ?_)).mp (DefinableOver.comp h hg)
  constructor
  · rintro ⟨x, hx, hxz⟩
    refine ⟨fun i => x (Fin.natAdd s i), fun i => funext fun j => ?_, ?_⟩
    · simpa using (hxz (Fin.natAdd s i) j).symm
    · have h₁ : (fun i => x (Fin.castAdd k i)) = c := funext fun i =>
        BP.injective (funext fun j => by simpa using (hxz (Fin.castAdd k i) j).symm)
      have h₂ : (fun i => x (Fin.natAdd s i)) ∈ F fun i => x (Fin.castAdd k i) := hx
      rwa [h₁, hFc] at h₂
  · rintro ⟨x, hx, hPx⟩
    refine ⟨Fin.append c x, ?_, fun i j => ?_⟩
    · change (fun i => Fin.append c x (Fin.natAdd s i)) ∈
        F fun i => Fin.append c x (Fin.castAdd k i)
      simp only [Fin.append_left, Fin.append_right, hFc]
      exact hPx
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp
      · simp [← hx i]

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- What is definable over `A` in `M` is definable over the coordinates of the elements of `A` in
`K`. Here a relation `P` between the members of a finite family of elements of `M` is regarded as a
relation between the points of `K^d` that are given by these elements. -/
theorem definableOver_image {α : Type} [Finite α] {P : (α → M) → Prop}
    (hA : BP.crds A ⊆ L.dcl K D) (hP : L'.DefinableOver A P) :
    L.DefinableOver D fun z : α → Fin d → K => ∃ x, (∀ i, BP.emb (x i) = z i) ∧ P x := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have h₁ : L'.DefinableOver A fun y : Fin k → M => P (y ∘ e) := hP.comp (by fun_prop)
  have h₂ := (BP.definableOver_image_fin hA h₁).comp (g := fun z : α → Fin d → K => z ∘ e.symm)
    (by fun_prop)
  refine (congrArg (L.DefinableOver D) (funext fun z => propext ?_)).mp h₂
  constructor
  · rintro ⟨y, hy, hPy⟩
    exact ⟨y ∘ e, fun i => by simpa using hy (e i), hPy⟩
  · rintro ⟨x, hx, hPx⟩
    exact ⟨x ∘ e.symm, fun i => hx _, by simpa [Function.comp_assoc] using hPx⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- A fixed element of `M` is allowed as a parameter if its coordinates belong to the definable
closure of `D`. -/
theorem definableOver_const (hm : crd (BP.emb m) ⊆ L.dcl K D) :
    letI := BP.plotSpace; L.DefinableOver D fun _ : X => m :=
  definableOver_iff_emb.2 (DefinableOver.const_point hm)

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- What is definable over `A` in `M` is definable over the coordinates of the elements of `A` in
`K`. -/
theorem definableOver_of_definableOver {α : Type} [Finite α] {P : (α → M) → Prop}
    (hA : BP.crds A ⊆ L.dcl K D) (hP : L'.DefinableOver A P) :
    letI := BP.plotSpace; L.DefinableOver D P := by
  let _ := BP.plotSpace
  have h : L.DefinableOver D fun (x : α → M) (i : α) => BP.emb (x i) :=
    DefinableOver.pi fun i => definableOver_emb.comp (DefinableOver.apply i)
  refine (congrArg (L.DefinableOver D) (funext fun x => propext ?_)).mp
    ((BP.definableOver_image hA hP).comp h)
  constructor
  · rintro ⟨x', hx', hP'⟩
    rwa [← show x' = x from funext fun i => BP.injective (hx' i)]
  · exact fun hPx => ⟨x, fun _ => rfl, hPx⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [L.IsOrdered]
  [L.OrderedStructure K] [L.IsOMinimal K] [DefinableField L K] in
/-- If the elements `g x i` of `M` depend definably on `x` in the structure `K`, and if `P` is a
condition that is definable over `A` in `M`, then `P (g x)` is a definable condition on `x` in
`K`. -/
theorem definableOver_comp {α : Type} [Finite α] {P : (α → M) → Prop} {g : X → α → M}
    (hA : BP.crds A ⊆ L.dcl K D) (hP : L'.DefinableOver A P)
    (hg : L.DefinableOver D fun x i => BP.emb (g x i)) : L.DefinableOver D fun x => P (g x) := by
  let _ := BP.plotSpace
  exact (BP.definableOver_of_definableOver hA hP).comp (g := g)
    (DefinableOver.pi fun i => (DefinableOver.apply i).comp hg)

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- The coordinates of an element of `M` that is algebraic over `A` in `M` are definable over the
coordinates of the elements of `A`. -/
theorem crd_subset_of_mem_acl (hA : BP.crds A ⊆ L.dcl K D) (hm : m ∈ L'.acl M A) :
    crd (BP.emb m) ⊆ L.dcl K D := by
  obtain ⟨S, hS, hfin, hmS⟩ := mem_acl_iff.1 hm
  have hS := isDefinableSetOver_iff_definable₁.2 hS
  have h : L.DefinableOver D fun u : Fin d → K =>
      ∃ x : Fin 1 → M, (∀ i, BP.emb (x i) = u) ∧ x 0 ∈ S :=
    (BP.definableOver_image hA (P := fun x : Fin 1 → M => x 0 ∈ S)
      (by fun_prop (disch := assumption))).comp (g := fun u _ => u) (by fun_prop)
  refine crd_subset_of_finite (S := BP.emb '' S) ?_ (hfin.image _) ⟨m, hmS, rfl⟩
  refine (congrArg (L.DefinableOver D) (funext fun u : Fin d → K => propext ?_)).mp h
  constructor
  · rintro ⟨x, hx, hxS⟩
    exact ⟨x 0, hxS, hx 0⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fun _ => m, fun _ => rfl, hm⟩

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- Quantification over the elements of `M` is definable in `K`. -/
theorem definableOver_exists {P : X → M → Prop}
    (hP : letI := BP.plotSpace; L.DefinableOver D fun z : X × M => P z.1 z.2) :
    L.DefinableOver D fun x => ∃ m, P x m := by
  classical
  let _ := BP.plotSpace
  -- the map `r` sends a point to the element of `M` with these coordinates; the points that do not
  -- belong to `M` are sent to an element that is definable without parameters
  obtain ⟨m₀, hm₀⟩ := BP.infinite_acl.nonempty
  have hm₀ : ∀ j, BP.emb m₀ j ∈ L.dcl K D := fun j =>
    crd_subset_of_mem_acl (by simp [crds]) hm₀ (mem_range_self j)
  let r : (Fin d → K) → M := fun u => if h : ∃ m, BP.emb m = u then h.choose else m₀
  have hr : ∀ m, r (BP.emb m) = m := fun m => by
    have h : ∃ m', BP.emb m' = BP.emb m := ⟨m, rfl⟩
    simp only [r, h, dite_true]
    exact BP.injective h.choose_spec
  have hr' : L.DefinableOver D r := by
    have h₁ : (fun u => BP.emb (r u)) =
        fun u j => if u ∈ range BP.emb then u j else BP.emb m₀ j := by
      ext u j
      by_cases h : u ∈ range BP.emb
      · obtain ⟨m, rfl⟩ := h
        simp [hr]
      · have h' : ¬ ∃ m, BP.emb m = u := h
        simp [r, h, h']
    have hE := BP.isDefinableSetOver_range_emb.mono (empty_subset D)
    change L.DefinableOver D fun u => BP.emb (r u)
    rw [h₁]
    fun_prop (disch := first | assumption | exact hm₀ _)
  have h : L.DefinableOver D fun x => ∃ u : Fin d → K, P x (r u) :=
    DefinableOver.exists_tuple (hP.comp (DefinableOver.fst.prodMk (hr'.comp DefinableOver.snd)))
  refine (congrArg (L.DefinableOver D) (funext fun x => propext ?_)).mp h
  exact ⟨fun ⟨u, hu⟩ => ⟨r u, hu⟩, fun ⟨m, hm⟩ => ⟨BP.emb m, by rwa [hr]⟩⟩

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- Quantification over the elements of `M` is definable in `K`. -/
theorem definableOver_forall {P : X → M → Prop}
    (hP : letI := BP.plotSpace; L.DefinableOver D fun z : X × M => P z.1 z.2) :
    L.DefinableOver D fun x => ∀ m, P x m := by
  let _ := BP.plotSpace
  simpa using (BP.definableOver_exists (P := fun x m => ¬ P x m) (DefinableOver.not hP)).not

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- Quantification over the tuples of elements of `M` is definable in `K`. -/
theorem definableOver_exists_tuple {k : ℕ} {P : X → (Fin k → M) → Prop}
    (hP : letI := BP.plotSpace; L.DefinableOver D fun z : X × (Fin k → M) => P z.1 z.2) :
    L.DefinableOver D fun x => ∃ c, P x c := by
  let _ := BP.plotSpace
  induction k with
  | zero =>
    refine (congrArg (L.DefinableOver D) ?_).mp
      (hP.comp (DefinableOver.id.prodMk DefinableOver.vecEmpty))
    ext x
    exact ⟨fun h => ⟨_, h⟩, fun ⟨c, h⟩ => by rwa [Subsingleton.elim ![] c]⟩
  | succ k ih =>
    refine (congrArg (L.DefinableOver D) ?_).mp (ih (P := fun x c => ∃ m, P x (Fin.cons m c))
      (BP.definableOver_exists (P := fun (z : X × (Fin k → M)) m => P z.1 (Fin.cons m z.2))
        (hP.comp ((DefinableOver.fst.comp DefinableOver.fst).prodMk
          (DefinableOver.snd.finCons (DefinableOver.snd.comp DefinableOver.fst))))))
    ext x
    exact ⟨fun ⟨c, m, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨Fin.tail c, c 0, by rwa [Fin.cons_self_tail]⟩⟩

/-! ### Rank in `M` and dimension in `K` -/

omit [OrderTopology K] [DefinableField L K] in
/-- The dimension over `D` of the coordinates of a tuple of elements of `M` is at most `d` times the
rank of the tuple over `A`. -/
theorem dim_le {n : ℕ} (hA : BP.crds A ⊆ L.dcl K D) (t : Fin n → M) :
    (L.dcl K).rk D (BP.crds (range t)) ≤ d * (L'.acl M).rk A (range t) := by
  have hc := BP.sm.isPregeometry_acl
  have hK : (L.dcl K).IsPregeometry := isPregeometry_dcl
  have hT := finite_range t
  -- the elements of the tuple are algebraic over a basis `I`
  obtain ⟨I, hI⟩ := hc.exists_isBasisOver A (range t)
  have hIf := hT.subset hI.subset
  have h₁ : (L'.acl M).rk A (range t) = I.ncard := by
    rw [← (hc.isIndependentOver_iff_rk hIf).1 hI.isIndependentOver]
    exact le_antisymm (hc.rk_mono hIf hI.subset_closure)
      (hc.rk_mono hT ((hI.subset.trans subset_union_right).trans ((L'.acl M).le_closure _)))
  have h₂ : BP.crds (range t) ⊆ L.dcl K (D ∪ BP.crds I) := by
    refine iUnion₂_subset fun m hm => crd_subset_of_mem_acl (A := A ∪ I) ?_ (hI.subset_closure hm)
    rw [crds_union]
    exact union_subset (hA.trans ((L.dcl K).monotone subset_union_left))
      (subset_union_right.trans ((L.dcl K).le_closure _))
  -- the elements of the basis have at most `d * I.ncard` coordinates
  have h₃ : BP.crds I = (fun z : M × Fin d => BP.emb z.1 z.2) '' (I ×ˢ Set.univ) := by
    ext c
    simp [crds, crd_pi]
  rw [h₁]
  calc (L.dcl K).rk D (BP.crds (range t)) ≤ (L.dcl K).rk D (BP.crds I) :=
        hK.rk_mono (finite_crds hIf) h₂
    _ ≤ (BP.crds I).ncard := ClosureOperator.rk_le_ncard (finite_crds hIf)
    _ ≤ (I ×ˢ (Set.univ : Set (Fin d))).ncard := by
        rw [h₃]; exact ncard_image_le (hIf.prod (toFinite _))
    _ = d * I.ncard := by rw [ncard_prod, ncard_univ, Nat.card_fin, mul_comm]

omit [OrderTopology K] [DefinableField L K] in
/-- If the coordinates of a tuple of `n` elements of `M` are generic over `D` in `K`, then the tuple
has rank `n` over `A` in `M`. -/
theorem rk_eq_of_isGen {n : ℕ} (hA : BP.crds A ⊆ L.dcl K D) {t : Fin n → M}
    (ht : IsGen L D fun q : Fin n × Fin d => BP.emb (t q.1) q.2) :
    (L'.acl M).rk A (range t) = n := by
  have h₁ : (crd fun q : Fin n × Fin d => BP.emb (t q.1) q.2 : Set K) = BP.crds (range t) := by
    ext c
    simp [crds, crd_pi]
  have h₂ := isGen_iff_dim.1 ht
  rw [dim, h₁] at h₂
  have h₃ : Fintype.card (Idx K (Fin n × Fin d → K)) = n * d := by
    change Fintype.card (Fin n × Fin d) = n * d
    simp
  have h₄ := BP.dim_le hA t
  rw [h₂, h₃, mul_comm] at h₄
  refine le_antisymm ?_ (Nat.le_of_mul_le_mul_left h₄ BP.d_pos)
  refine (ClosureOperator.rk_le_ncard (finite_range t)).trans ?_
  rw [← image_univ]
  exact (ncard_image_le (toFinite _)).trans (by simp [ncard_univ])

omit [IsStrictOrderedRing K] [OrderTopology K] [L.IsOMinimal K] [DefinableField L K] in
/-- An element of `M` that is generic over `D` in `K` is not algebraic over `A` in `M`. -/
theorem notMem_acl (hA : BP.crds A ⊆ L.dcl K D) (hm : IsGen L D (BP.emb m)) : m ∉ L'.acl M A :=
  fun h => disjoint_left.1 hm.2.disjoint_closure_base (mem_range_self (⟨0, BP.d_pos⟩ : Fin d))
    (crd_subset_of_mem_acl hA h (mem_range_self _))

omit [DefinableField L K] in
/-- The algebraic closure in `M` of a set with fewer than `κ` elements is different from `M`. -/
theorem acl_ne_univ (BP : BigPair L K κ L' M d) (hA : #A < κ) : L'.acl M A ≠ Set.univ := by
  intro h
  obtain ⟨x, hx, hgen⟩ := BP.big.exists_isGen (BP.mk_crds_lt hA) isOpen_interior
    BP.interior_nonempty
  obtain ⟨m, rfl⟩ := interior_subset hx
  exact notMem_acl ((L.dcl K).le_closure _) hgen (h ▸ mem_univ m)

omit [DefinableField L K] in
/-- In every open set that contains an interior point of the image of `M` there is a point that is
given by an element of `M` and is generic over `D` in `K`. -/
theorem exists_isGen (hD : #D < κ) {U : Set (Fin d → K)} (hU : IsOpen U)
    (hne : (U ∩ interior (range BP.emb)).Nonempty) :
    ∃ m, BP.emb m ∈ U ∧ IsGen L D (BP.emb m) := by
  obtain ⟨x, hx, hgen⟩ := BP.big.exists_isGen hD (hU.inter isOpen_interior) hne
  obtain ⟨m, rfl⟩ := interior_subset hx.2
  exact ⟨m, hx.1, hgen⟩

end BigPair

end P0010
