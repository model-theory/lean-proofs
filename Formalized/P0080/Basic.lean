module

public import Formalized.Common.DefinableMap
public import Formalized.P0080.Defs
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.IsLUB

/-!
# Small sets and boxes

Let `M` be a structure with a dense linear order without endpoints. This file has the notions in
which the proof is written, and their elementary properties.

* `relDerivedSet S` (from Mathlib) is the set of all points of `S` that are not isolated in `S`.
* `P0080.Tame`: the properties of a d-minimal structure that the proof uses. A structure is tame if
  it is definably complete and if, for every definable family of subsets of `M` that is indexed by
  the elements of `M`, there is a number `N` such that the members of the family with empty interior
  become empty when we remove their isolated points `N` times.
* `P0080.HasBox`: a set of `n`-tuples contains an open box. This holds if and only if the set has
  nonempty interior (`P0080.interior_nonempty_iff_hasBox`).
* `P0080.Tame.isNowhereDense`: in a tame structure, a definable set in one variable with empty
  interior is nowhere dense. So the union of two such sets has empty interior
  (`P0080.Tame.interior_union_eq_empty`).
* `P0080.Tame.exists_isLeast`: in a tame structure, a nonempty definable set without accumulation
  points that is bounded below has a least element.
-/

@[expose] public section

open Set Topology

namespace P0080

open FirstOrder FirstOrder.Language

section Order

variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M] [NoMinOrder M]
  [NoMaxOrder M] {S : Set M} {x : M}

theorem mem_interior_iff_exists_lt : x ∈ interior S ↔
    ∃ a b, a < x ∧ x < b ∧ ∀ y, a < y → y < b → y ∈ S := by
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset]
  exact ⟨fun ⟨a, b, h, hS⟩ => ⟨a, b, h.1, h.2, fun y h₁ h₂ => hS ⟨h₁, h₂⟩⟩,
    fun ⟨a, b, h₁, h₂, hS⟩ => ⟨a, b, ⟨h₁, h₂⟩, fun y hy => hS y hy.1 hy.2⟩⟩

theorem mem_closure_iff_forall_lt : x ∈ closure S ↔
    ∀ a b, a < x → x < b → ∃ y ∈ S, a < y ∧ y < b := by
  rw [← not_iff_not, ← mem_compl_iff, ← interior_compl, mem_interior_iff_exists_lt]
  push Not
  exact ⟨fun ⟨a, b, h₁, h₂, h⟩ => ⟨a, b, h₁, h₂, fun y hy h₃ => le_of_not_gt fun h₄ =>
      h y h₃ h₄ hy⟩,
    fun ⟨a, b, h₁, h₂, h⟩ => ⟨a, b, h₁, h₂, fun y h₃ h₄ hy => (h y hy h₃).not_gt h₄⟩⟩

theorem mem_relDerivedSet_iff : x ∈ relDerivedSet S ↔
    x ∈ S ∧ ∀ a b, a < x → x < b → ∃ y ∈ S, y ≠ x ∧ a < y ∧ y < b := by
  rw [relDerivedSet_apply, mem_inter_iff, mem_derivedSet, accPt_principal_iff_clusterPt,
    ← mem_closure_iff_clusterPt, mem_closure_iff_forall_lt, and_comm]
  simp only [mem_sdiff, mem_singleton_iff, and_assoc]

theorem interior_nonempty_iff [DenselyOrdered M] : (interior S).Nonempty ↔
    ∃ a b, a < b ∧ ∀ x, a < x → x < b → x ∈ S := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨a, b, hab, h⟩ => ?_⟩
  · obtain ⟨a, b, h₁, h₂, h⟩ := mem_interior_iff_exists_lt.1 hx
    exact ⟨a, b, h₁.trans h₂, h⟩
  · obtain ⟨x, h₁, h₂⟩ := exists_between hab
    exact ⟨x, mem_interior_iff_exists_lt.2 ⟨a, b, h₁, h₂, h⟩⟩

/-- The isolated points of a set form a nowhere dense set. -/
theorem isNowhereDense_sdiff_relDerivedSet [DenselyOrdered M] (S : Set M) :
    IsNowhereDense (S \ relDerivedSet S) := by
  by_contra h
  obtain ⟨a, b, hab, h⟩ := interior_nonempty_iff.1 (ne_empty_iff_nonempty.1 h)
  simp only [mem_closure_iff_forall_lt] at h
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  obtain ⟨d, ⟨hdS, hd⟩, had, hdb⟩ := h x hax hxb a b hax hxb
  rw [mem_relDerivedSet_iff] at hd
  push Not at hd
  obtain ⟨a', b', ha', hb', hd⟩ := hd hdS
  obtain ⟨x, hdx, hx⟩ := exists_between (lt_min hdb hb')
  obtain ⟨y, hy, hdy, hyb⟩ :=
    h x (had.trans hdx) (hx.trans_le (min_le_left _ _)) d (min b b') hdx hx
  exact (hd y hy.1 hdy.ne' (ha'.trans hdy)).not_gt (hyb.trans_le (min_le_right _ _))

/-- If a set becomes empty when we remove its isolated points finitely many times, then it is
nowhere dense. -/
theorem isNowhereDense_of_iterate_eq_empty [DenselyOrdered M] {N : ℕ} :
    ∀ {S : Set M}, relDerivedSet^[N] S = ∅ → IsNowhereDense S := by
  induction N with
  | zero =>
    rintro S (rfl : S = ∅)
    exact isNowhereDense_empty
  | succ N ih =>
    intro S h
    have := (isNowhereDense_sdiff_relDerivedSet S).union (ih h)
    rwa [sdiff_union_of_subset relDerivedSet_subset] at this

end Order

/-! ### Boxes -/

/-- A set of `n`-tuples contains an open box, that is, a product of `n` nonempty open intervals. -/
def HasBox {M : Type*} [LT M] {n : ℕ} (X : Set (Fin n → M)) : Prop :=
  ∃ a b : Fin n → M, (∀ i, a i < b i) ∧ ∀ x, (∀ i, a i < x i ∧ x i < b i) → x ∈ X

theorem HasBox.mono {M : Type*} [LT M] {n : ℕ} {X Y : Set (Fin n → M)} (h : X ⊆ Y)
    (hX : HasBox X) : HasBox Y := by
  obtain ⟨a, b, hab, hX⟩ := hX
  exact ⟨a, b, hab, fun x hx => h (hX x hx)⟩

theorem interior_nonempty_iff_hasBox {M : Type*} [LinearOrder M] [TopologicalSpace M]
    [OrderTopology M] [NoMinOrder M] [NoMaxOrder M] [DenselyOrdered M] {n : ℕ}
    {X : Set (Fin n → M)} : (interior X).Nonempty ↔ HasBox X := by
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨a, b, hab, h⟩ => ?_⟩
  · obtain ⟨u, hu, hX⟩ := isOpen_pi_iff'.1 isOpen_interior x hx
    choose a b h hab using fun i => mem_nhds_iff_exists_Ioo_subset.1 ((hu i).1.mem_nhds (hu i).2)
    exact ⟨a, b, fun i => (h i).1.trans (h i).2, fun y hy =>
      interior_subset (hX fun i _ => hab i ⟨(hy i).1, (hy i).2⟩)⟩
  · choose x hx using fun i => exists_between (hab i)
    exact ⟨x, mem_interior.2 ⟨univ.pi fun i => Ioo (a i) (b i),
      fun y hy => h y fun i => hy i trivial, isOpen_set_pi finite_univ fun i _ => isOpen_Ioo,
      fun i _ => hx i⟩⟩

/-! ### Tame structures -/

variable (L : Language) (M : Type*) [LinearOrder M] [TopologicalSpace M] [OrderTopology M]
  [L.Structure M]

/-- The properties of a d-minimal structure `M` that the proof uses. -/
structure Tame : Prop where
  exists_isLUB {S : Set M} (hS : L.IsDefinableSet M S) (hne : S.Nonempty) (hb : BddAbove S) :
    ∃ c, IsLUB S c
  exists_isGLB {S : Set M} (hS : L.IsDefinableSet M S) (hne : S.Nonempty) (hb : BddBelow S) :
    ∃ c, IsGLB S c
  exists_iterate_eq_empty {E : M → Set M} (hE : L.DefinableMap M E) :
    ∃ N : ℕ, ∀ t, interior (E t) = ∅ → relDerivedSet^[N] (E t) = ∅

variable {L M} [L.IsOrdered] [L.OrderedStructure M] [NoMinOrder M] [NoMaxOrder M]

section Definability

variable {X : Type*} [DefinableSpace L M X] {E : X → Set M}

/-- The closures of the members of a definable family form a definable family. -/
@[fun_prop]
theorem definableMap_closure (hE : L.DefinableMap M E) :
    L.DefinableMap M fun x => closure (E x) := by
  have : (fun x => closure (E x)) =
      fun x => {y | ∀ a b, a < y → y < b → ∃ z ∈ E x, a < z ∧ z < b} := by
    ext x y
    exact mem_closure_iff_forall_lt
  rw [this]
  fun_prop

/-- The sets of the points that are not isolated in the members of a definable family form a
definable family. -/
@[fun_prop]
theorem definableMap_relDerivedSet (hE : L.DefinableMap M E) :
    L.DefinableMap M fun x => relDerivedSet (E x) := by
  have : (fun x => relDerivedSet (E x)) =
      fun x => {y | y ∈ E x ∧ ∀ a b, a < y → y < b → ∃ z ∈ E x, z ≠ y ∧ a < z ∧ z < b} := by
    ext x y
    exact mem_relDerivedSet_iff
  rw [this]
  fun_prop

theorem definableMap_iterate_relDerivedSet (hE : L.DefinableMap M E) (N : ℕ) :
    L.DefinableMap M fun x => relDerivedSet^[N] (E x) := by
  induction N with
  | zero => exact hE
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    fun_prop

variable [DenselyOrdered M]

/-- It is a definable condition on the members of a definable family that they have an interior
point. -/
@[fun_prop]
theorem definableMap_interior_nonempty (hE : L.DefinableMap M E) :
    L.DefinableMap M fun x => (interior (E x)).Nonempty := by
  simp only [interior_nonempty_iff]
  fun_prop

@[fun_prop]
theorem definableMap_interior_eq_empty (hE : L.DefinableMap M E) :
    L.DefinableMap M fun x => interior (E x) = ∅ := by
  simp only [← not_nonempty_iff_eq_empty]
  fun_prop

omit [TopologicalSpace M] [OrderTopology M] [NoMinOrder M] [NoMaxOrder M] [DenselyOrdered M] in
@[fun_prop]
theorem definableMap_hasBox {n : ℕ} {E : X → Set (Fin n → M)} (hE : L.DefinableMap M E) :
    L.DefinableMap M fun x => HasBox (E x) := by
  unfold HasBox
  fun_prop

end Definability

namespace Tame

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- In a tame structure, a definable subset of `M` with empty interior is nowhere dense. -/
theorem isNowhereDense [DenselyOrdered M] (h : Tame L M) {S : Set M} (hS : L.IsDefinableSet M S)
    (hS' : interior S = ∅) : IsNowhereDense S := by
  obtain ⟨N, hN⟩ := h.exists_iterate_eq_empty (E := fun _ => S) (.const_set hS)
  obtain hM | ⟨⟨x⟩⟩ := isEmpty_or_nonempty M
  · rw [S.eq_empty_of_isEmpty]
    exact isNowhereDense_empty
  · exact isNowhereDense_of_iterate_eq_empty (hN x hS')

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- In a tame structure, the union of two definable subsets of `M` with empty interior has empty
interior. -/
theorem interior_union_eq_empty [DenselyOrdered M] (h : Tame L M) {A B : Set M}
    (hA : L.IsDefinableSet M A) (hB : L.IsDefinableSet M B) (hA' : interior A = ∅)
    (hB' : interior B = ∅) : interior (A ∪ B) = ∅ :=
  eq_empty_of_subset (interior_mono subset_closure)
    ((h.isNowhereDense hA hA').union (h.isNowhereDense hB hB'))

omit [NoMinOrder M] [NoMaxOrder M] [L.IsOrdered] [L.OrderedStructure M] in
/-- A nonempty definable set without accumulation points that is bounded below has a least
element. -/
theorem exists_isLeast (h : Tame L M) {S : Set M} (hS : L.IsDefinableSet M S) (hne : S.Nonempty)
    (hb : BddBelow S) (hd : derivedSet S = ∅) : ∃ m, IsLeast S m := by
  obtain ⟨c, hc⟩ := h.exists_isGLB hS hne hb
  have := IsGLB.mem_closure hc hne
  rw [closure_eq_self_union_derivedSet, hd, union_empty] at this
  exact ⟨c, this, hc.1⟩

end Tame

end P0080
