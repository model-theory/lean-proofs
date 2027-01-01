module

public import Formalized.Common.DefinableChoice
public import Formalized.Common.Generic.Dimension

/-!
# Groups of points

Let `K` be a saturated o-minimal expansion of an ordered field. We consider groups `S` whose
elements are points of `K ^ n` such that the set of all elements and the multiplication are
definable without parameters (`P0109.General.PointGroup`). The point that belongs to `s ∈ S` is
`pt L K s`. This file extends the calculus of definable maps to such groups: products, inverses, and
quantification over the elements of the group are definable without parameters.

* `crd_pt_subset_iff`: the coordinates of `s` belong to the definable closure of `D` if and only if
  the constant map with the value `s` is definable over `D`. So the tactic `fun_prop` proves that
  products of elements that are definable over `D` are definable over `D`.
* `exists_isGen_pt`, `isGen_mul_right`, `isGen_mul_left`: generic elements and their translates.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology Cardinal CoordSpace

universe u v w

namespace P0109.General

/-- A group `S` whose elements are points of `K ^ n`, such that the set of all elements and the
multiplication are definable without parameters. -/
class PointGroup (L : Language.{u, v}) (K : Type w) [L.Structure K] (S : Type w) [Group S]
    (n : outParam ℕ) where
  /-- The point that belongs to an element. Use `P0109.General.pt` instead. -/
  toPoint : S → Fin n → K
  injective : Function.Injective toPoint
  definable_range : L.IsDefinableSetOver (∅ : Set K) (range toPoint)
  definable_mul : L.DefinableOver (∅ : Set K)
    fun p : ((Fin n → K) × (Fin n → K)) × (Fin n → K) =>
      ∃ a b : S, toPoint a = p.1.1 ∧ toPoint b = p.1.2 ∧ toPoint (a * b) = p.2

section Calculus

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {S : Type w} [Group S] {n : ℕ}
  [PointGroup L K S n]

variable (L K) in
/-- The point that belongs to an element of the group. -/
def pt (s : S) : Fin n → K := PointGroup.toPoint L s

theorem pt_injective : Function.Injective (pt L K : S → Fin n → K) := PointGroup.injective

/-- A map to the group is definable if the map to the points is. -/
instance : PlotSpace L K S where
  IsPlot A _ _ p := PlotSpace.IsPlot (L := L) A fun v => pt L K (p v)
  mono_dcl h hp := PlotSpace.mono_dcl h hp
  isPlot_comp hp hg := PlotSpace.isPlot_comp hp hg

variable {X : Type*} [PlotSpace L K X] {D : Set K}

theorem definableOver_iff_pt {f : X → S} :
    L.DefinableOver D f ↔ L.DefinableOver D fun x => pt L K (f x) := Iff.rfl

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.point {f : X → S} (hf : L.DefinableOver D f) :
    L.DefinableOver D fun x => pt L K (f x) := hf

theorem _root_.FirstOrder.Language.DefinableOver.eq_pointGroup {f g : X → S}
    (hf : L.DefinableOver D f) (hg : L.DefinableOver D g) :
    L.DefinableOver D fun x => f x = g x := by
  refine (congrArg _ (funext fun x => propext pt_injective.eq_iff)).mp
    (?_ : L.DefinableOver D fun x => pt L K (f x) = pt L K (g x))
  fun_prop

theorem definableOver_mem_range_pt :
    L.DefinableOver D fun x : Fin n → K => x ∈ range (pt L K : S → Fin n → K) :=
  (PointGroup.definable_range (L := L) (K := K) (S := S)).mono (empty_subset D)

theorem _root_.FirstOrder.Language.DefinableOver.mul_graph {f g h : X → Fin n → K}
    (hf : L.DefinableOver D f) (hg : L.DefinableOver D g) (hh : L.DefinableOver D h) :
    L.DefinableOver D fun x => ∃ a b : S, pt L K a = f x ∧ pt L K b = g x ∧ pt L K (a * b) = h x :=
  ((PointGroup.definable_mul (L := L) (K := K) (S := S)).mono (empty_subset D)).comp
    (g := fun x => ((f x, g x), h x)) (by fun_prop)

theorem mul_graph_iff {a b : S} {y : Fin n → K} :
    (∃ a' b' : S, pt L K a' = pt L K a ∧ pt L K b' = pt L K b ∧ pt L K (a' * b') = y) ↔
      pt L K (a * b) = y := by
  constructor
  · rintro ⟨a', b', ha, hb, h⟩
    rwa [pt_injective ha, pt_injective hb] at h
  · exact fun h => ⟨a, b, rfl, rfl, h⟩

/-- A map to the group is definable if its graph is definable in terms of the points. -/
theorem definableOver_of_pt_graph {f : X → S}
    (hf : L.DefinableOver D fun p : X × (Fin n → K) => pt L K (f p.1) = p.2) :
    L.DefinableOver D f := by
  refine definableOver_iff_pt.2 (.pi fun i => .of_graph ?_)
  refine (congrArg _ (funext fun p => propext ?_)).mp (.exists_tuple (α := Fin n)
    (P := fun (p : X × K) y => pt L K (f p.1) = y ∧ y i = p.2)
    (.and (hf.comp (g := fun x : (X × K) × (Fin n → K) => (x.1.1, x.2)) (by fun_prop))
      (by fun_prop)))
  exact ⟨fun ⟨y, hy, hi⟩ => (congrFun hy i).trans hi, fun h => ⟨_, rfl, h⟩⟩

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.mul_pointGroup {f g : X → S}
    (hf : L.DefinableOver D f) (hg : L.DefinableOver D g) :
    L.DefinableOver D fun x => f x * g x := by
  refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext mul_graph_iff)).mp
    (DefinableOver.mul_graph (S := S) (f := fun p : X × (Fin n → K) => pt L K (f p.1))
      (g := fun p => pt L K (g p.1)) (h := fun p => p.2) ?_ ?_ ?_))
  · exact hf.comp .fst
  · exact hg.comp .fst
  · exact .snd

theorem isDefinableSetOver_range_pt :
    L.IsDefinableSetOver D (range (pt L K : S → Fin n → K)) := definableOver_mem_range_pt

/-- The unit element is definable: it is the only element `a` with `a * a = a`. -/
theorem definableOver_pt_eq_one :
    L.DefinableOver D fun y : Fin n → K => y = pt L K (1 : S) := by
  refine (congrArg _ (funext fun y => propext ?_)).mp
    (DefinableOver.mul_graph (S := S) (D := D) .id .id .id)
  constructor
  · rintro ⟨a, b, h₁, h₂, h₃⟩
    rw [pt_injective (h₁.trans h₂.symm), ← h₂] at h₃
    rw [← h₂, mul_eq_left.1 (pt_injective h₃)]
  · rintro rfl
    exact ⟨1, 1, rfl, rfl, by rw [mul_one]⟩

theorem definableOver_one : L.DefinableOver D fun _ : X => (1 : S) := by
  refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext eq_comm)).mp
    ((definableOver_pt_eq_one (S := S)).comp .snd))

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.inv_pointGroup {f : X → S}
    (hf : L.DefinableOver D f) :
    L.DefinableOver D fun x => (f x)⁻¹ := by
  refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext ?_)).mp
    (DefinableOver.mul_graph (S := S) (f := fun p : X × (Fin n → K) => pt L K (f p.1))
      (g := fun p => p.2) (h := fun p => pt L K (1 : S)) ?_ ?_ ?_))
  · constructor
    · rintro ⟨a, b, h₁, h₂, h₃⟩
      rw [← h₂, pt_injective h₁.symm, inv_eq_of_mul_eq_one_right (pt_injective h₃)]
    · intro h
      exact ⟨f p.1, (f p.1)⁻¹, rfl, h, by rw [mul_inv_cancel]⟩
  · exact hf.comp .fst
  · exact .snd
  · exact definableOver_one

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.div_pointGroup {f g : X → S}
    (hf : L.DefinableOver D f) (hg : L.DefinableOver D g) :
    L.DefinableOver D fun x => f x / g x := by
  simpa only [div_eq_mul_inv] using hf.mul_pointGroup hg.inv_pointGroup

/-- Constants of the group whose coordinates are definable over `D`. -/
theorem definableOver_const_iff {s : S} :
    L.DefinableOver D (fun _ : X => s) ↔ L.DefinableOver D fun _ : X => pt L K s := Iff.rfl

open scoped Classical in
variable (L S) in
/-- The element that belongs to a point, and `1` for the other points. -/
noncomputable def ofPt (y : Fin n → K) : S := if h : ∃ s : S, pt L K s = y then h.choose else 1

@[simp] theorem ofPt_pt (s : S) : ofPt L S (pt L K s) = s := by
  have h : ∃ s' : S, pt L K s' = pt L K s := ⟨s, rfl⟩
  rw [ofPt, dite_eq_left h]
  exact pt_injective h.choose_spec

theorem definableOver_ofPt : L.DefinableOver D (ofPt L S : (Fin n → K) → S) := by
  refine definableOver_of_pt_graph ((congrArg _ (funext fun p => propext ?_)).mp
    (?_ : L.DefinableOver D fun p : (Fin n → K) × (Fin n → K) =>
      (p.1 ∈ range (pt L K : S → Fin n → K) ∧ p.1 = p.2) ∨
        (¬ p.1 ∈ range (pt L K : S → Fin n → K) ∧ p.2 = pt L K (1 : S))))
  · constructor
    · rintro (⟨⟨s, hs⟩, h⟩ | ⟨h, h'⟩)
      · rw [← h, ← hs, ofPt_pt]
      · rw [ofPt, dite_eq_right (show ¬ ∃ s : S, pt L K s = p.1 from h), h']
    · intro h
      by_cases h' : ∃ s : S, pt L K s = p.1
      · obtain ⟨s, hs⟩ := h'
        refine .inl ⟨⟨s, hs⟩, ?_⟩
        rw [← h, ← hs, ofPt_pt]
      · rw [ofPt, dite_eq_right h'] at h
        exact .inr ⟨h', h.symm⟩
  · exact .or (.and (definableOver_mem_range_pt.comp .fst) (by fun_prop))
      (.and (definableOver_mem_range_pt.comp .fst).not (definableOver_pt_eq_one.comp .snd))

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.ofPoint {f : X → Fin n → K}
    (hf : L.DefinableOver D f) :
    L.DefinableOver D fun x => ofPt L S (f x) := definableOver_ofPt.comp hf

/-- Quantification over the elements of the group. -/
@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.exists_pointGroup {P : X → S → Prop}
    (hP : L.DefinableOver D fun p : X × S => P p.1 p.2) :
    L.DefinableOver D fun x => ∃ s, P x s := by
  refine (congrArg _ (funext fun x => propext ?_)).mp (.exists_tuple (α := Fin n)
    (P := fun x y => P x (ofPt L S y))
    (hP.comp (g := fun p : X × (Fin n → K) => (p.1, ofPt L S p.2)) (by fun_prop)))
  exact ⟨fun ⟨y, hy⟩ => ⟨_, hy⟩, fun ⟨s, hs⟩ => ⟨pt L K s, by rwa [ofPt_pt]⟩⟩

@[fun_prop]
theorem _root_.FirstOrder.Language.DefinableOver.forall_pointGroup {P : X → S → Prop}
    (hP : L.DefinableOver D fun p : X × S => P p.1 p.2) :
    L.DefinableOver D fun x => ∀ s, P x s := by
  simpa using (DefinableOver.exists_pointGroup (P := fun x s => ¬ P x s) hP.not).not

end Calculus

/-! ### Generic elements -/

section Generic

variable {L : Language.{u, v}} {K : Type w} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [L.IsOrdered] [L.Structure K] [L.OrderedStructure K]
  [L.IsOMinimal K] {S : Type w} [Group S] {n : ℕ} [PointGroup L K S n]
  {D : Set K} {a b s : S}

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- The coordinates of an element belong to the definable closure of `D` if and only if the constant
map with this value is definable over `D`. -/
theorem crd_pt_subset_iff :
    crd (pt L K s) ⊆ L.dcl K D ↔ L.DefinableOver D fun _ : K => s := by
  constructor
  · intro h
    have h' : ∀ i, pt L K s i ∈ L.dcl K D := fun i => h ⟨i, rfl⟩
    exact .const_tuple h'
  · rintro h _ ⟨i, rfl⟩
    exact ((DefinableOver.apply i).comp h.point).mem_dcl

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- An element that is definable over `D` can be used as a constant in definitions over `D`. -/
theorem definableOver_const_of_const {X : Type*} [PlotSpace L K X]
    (h : L.DefinableOver D fun _ : K => s) : L.DefinableOver D fun _ : X => s := by
  have h' : ∀ i, pt L K s i ∈ L.dcl K D := fun i => crd_pt_subset_iff.2 h ⟨i, rfl⟩
  exact .const_tuple h'

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
/-- Elements whose coordinates belong to `D` are definable over `D`. -/
theorem definableOver_const_of_crd_subset (h : crd (pt L K s) ⊆ D) :
    L.DefinableOver D fun _ : K => s :=
  crd_pt_subset_iff.1 (h.trans ((L.dcl K).le_closure D))

/-- An element that determines a generic element is generic. -/
theorem isGen_pt_of_crd_subset (h : IsGen L D (pt L K a))
    (hab : crd (pt L K a) ⊆ L.dcl K (D ∪ crd (pt L K b))) : IsGen L D (pt L K b) :=
  h.of_crd_subset rfl hab

theorem isGen_mul_right (h : IsGen L D (pt L K a)) (hb : L.DefinableOver D fun _ : K => b) :
    IsGen L D (pt L K (a * b)) := by
  refine isGen_pt_of_crd_subset h (crd_pt_subset_iff.2 ?_)
  have h₁ : L.DefinableOver (D ∪ crd (pt L K (a * b))) fun _ : K => a * b :=
    definableOver_const_of_crd_subset subset_union_right
  have h₂ := hb.mono (subset_union_left (t := crd (pt L K (a * b))))
  simpa using h₁.mul_pointGroup h₂.inv_pointGroup

theorem isGen_mul_left (h : IsGen L D (pt L K a)) (hb : L.DefinableOver D fun _ : K => b) :
    IsGen L D (pt L K (b * a)) := by
  refine isGen_pt_of_crd_subset h (crd_pt_subset_iff.2 ?_)
  have h₁ : L.DefinableOver (D ∪ crd (pt L K (b * a))) fun _ : K => b * a :=
    definableOver_const_of_crd_subset subset_union_right
  have h₂ := hb.mono (subset_union_left (t := crd (pt L K (b * a))))
  simpa using h₂.inv_pointGroup.mul_pointGroup h₁

theorem isGen_inv (h : IsGen L D (pt L K a)) : IsGen L D (pt L K a⁻¹) := by
  refine isGen_pt_of_crd_subset h (crd_pt_subset_iff.2 ?_)
  have h₁ : L.DefinableOver (D ∪ crd (pt L K a⁻¹)) fun _ : K => a⁻¹ :=
    definableOver_const_of_crd_subset subset_union_right
  simpa using h₁.inv_pointGroup

/-- The dimension of an element does not change if it is multiplied by an element that is definable
over the parameters. -/
theorem dim_mul_right (hb : L.DefinableOver D fun _ : K => b) :
    dim L D (pt L K (a * b)) = dim L D (pt L K a) := by
  have h₂ : ∀ c : S, L.DefinableOver (D ∪ crd (pt L K c)) fun _ : K => b := fun c =>
    hb.mono subset_union_left
  have h₁ : ∀ c : S, L.DefinableOver (D ∪ crd (pt L K c)) fun _ : K => c := fun c =>
    definableOver_const_of_crd_subset subset_union_right
  refine le_antisymm (dim_le_of_crd_subset (crd_pt_subset_iff.2 ?_))
    (dim_le_of_crd_subset (crd_pt_subset_iff.2 ?_))
  · exact (h₁ a).mul_pointGroup (h₂ a)
  · simpa using (h₁ (a * b)).mul_pointGroup (h₂ (a * b)).inv_pointGroup

theorem dim_mul_left (hb : L.DefinableOver D fun _ : K => b) :
    dim L D (pt L K (b * a)) = dim L D (pt L K a) := by
  have h₂ : ∀ c : S, L.DefinableOver (D ∪ crd (pt L K c)) fun _ : K => b := fun c =>
    hb.mono subset_union_left
  have h₁ : ∀ c : S, L.DefinableOver (D ∪ crd (pt L K c)) fun _ : K => c := fun c =>
    definableOver_const_of_crd_subset subset_union_right
  refine le_antisymm (dim_le_of_crd_subset (crd_pt_subset_iff.2 ?_))
    (dim_le_of_crd_subset (crd_pt_subset_iff.2 ?_))
  · exact (h₂ a).mul_pointGroup (h₁ a)
  · simpa using (h₂ (b * a)).inv_pointGroup.mul_pointGroup (h₁ (b * a))

section Big

variable {κ : Cardinal.{w}} (hK : IsBig L K κ) {D' : Set K}

omit [LinearOrder K] [IsStrictOrderedRing K] [L.IsOrdered] [L.OrderedStructure K]
  [L.IsOMinimal K] in
include hK in
/-- A definable set of elements is finite if all its elements are definable over a small set. -/
theorem finite_of_crd_pt_subset (hD : #D < κ) {P : S → Prop} (hP : L.DefinableOver D P)
    (h : ∀ s, P s → L.DefinableOver D fun _ : K => s) : {s | P s}.Finite := by
  have h₁ : L.DefinableOver D fun x : Fin n → K => ∃ s, pt L K s = x ∧ P s :=
    .exists_pointGroup (.and (by fun_prop) (hP.comp .snd))
  have h₂ : {x : Fin n → K | ∃ s, pt L K s = x ∧ P s}.Finite := by
    refine hK.finite_of_crd_subset hD (h₁.mono (subset_univ D)) ?_
    rintro _ ⟨s, rfl, hs⟩
    exact crd_pt_subset_iff.2 (h s hs)
  exact (h₂.preimage pt_injective.injOn).subset fun s hs => ⟨s, rfl, hs⟩

variable [OrderTopology K]

include hK in
/-- If a set that is definable over `D` has an element of dimension `r` over `D`, then it has
elements of at least this dimension over every small set of parameters. -/
theorem exists_dim_pt_le (hD : #D < κ) (hD' : #D' < κ) {P : S → Prop} (hP : L.DefinableOver D P)
    (ha : P a) : ∃ b, P b ∧ dim L D (pt L K a) ≤ dim L D' (pt L K b) := by
  have h₁ : L.DefinableOver D fun x : Fin n → K => ∃ s, pt L K s = x ∧ P s :=
    .exists_pointGroup (.and (by fun_prop) (hP.comp .snd))
  obtain ⟨_, ⟨b, rfl, hb⟩, h⟩ := hK.exists_dim_le hD hD' h₁ ⟨a, rfl, ha⟩
  exact ⟨b, hb, h⟩

include hK in
/-- If the group has an element that is generic over the empty set, then it has generic elements
over every small set of parameters. -/
theorem exists_isGen_pt (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s)) (hD : #D < κ) :
    ∃ s : S, IsGen L D (pt L K s) := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, -, h⟩ := exists_dim_pt_le hK (hK.mk_lt_of_finite finite_empty) hD
    (P := fun _ : S => True) (.const_prop True) (a := a) trivial
  refine ⟨b, isGen_iff_dim.2 (le_antisymm (dim_le_card _) ?_)⟩
  rwa [isGen_iff_dim.1 ha] at h

include hK in
/-- Every element is a product of two elements that are generic over a given small set. -/
theorem exists_mul_isGen (hS : ∃ s : S, IsGen L (∅ : Set K) (pt L K s)) (hD : #D < κ) (s : S) :
    ∃ a b : S, s = a * b ∧ IsGen L D (pt L K a) ∧ IsGen L D (pt L K b) := by
  obtain ⟨a, ha⟩ := exists_isGen_pt hK hS (hK.mk_union_lt hD (hK.mk_crd_lt (pt L K s)))
  have hs : L.DefinableOver (D ∪ crd (pt L K s)) fun _ : K => s :=
    definableOver_const_of_crd_subset subset_union_right
  have hD : D ⊆ L.dcl K (D ∪ crd (pt L K s)) := subset_union_left.trans ((L.dcl K).le_closure _)
  exact ⟨a, a⁻¹ * s, by simp, ha.mono hD, (isGen_mul_right (isGen_inv ha) hs).mono hD⟩

include hK in
/-- Near a generic element all points belong to the group. -/
theorem eventually_mem_range_pt (hD : #D < κ) (ha : IsGen L D (pt L K a)) :
    ∀ᶠ x in 𝓝 (pt L K a), x ∈ range (pt L K : S → Fin n → K) :=
  ha.eventually hK hD definableOver_mem_range_pt ⟨a, rfl⟩

end Big

end Generic

end P0109.General
