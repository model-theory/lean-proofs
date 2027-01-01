module

public import Formalized.Common.OMinimalTopologySort
public import Formalized.P0109.General.Basic

/-!
# Shrinking boxes

Let `M` be an o-minimal expansion of a dense linear order without endpoints. In many arguments about
definable functions one passes to a generic point in a larger structure. We stay in `M` and use
instead that open boxes in `M ^ n` can be made smaller. All files of this folder are written in this
way.

* `eventually_nhdsGT_or`, `eventually_lt_or_eq_or_gt`: close to a point on the right, a definable
  property is always true or always false, and of two definable functions always the same one is
  larger, or they are equal.
* `exists_box_of_infinite`: if for every point `x` of a box there are infinitely many `t` such that
  the definable property `Q x t` holds, then for some `t` it holds for all points `x` of a smaller
  box.
* `exists_box_forall_or`: a definable property is true everywhere or false everywhere on a smaller
  box.
* `exists_box_forall_right`: if `P x t` holds for all `t > x i` that are close to `x i`, for every
  point `x` of a box, then on a smaller box `P x t` holds for all `t > x i` up to the end of the
  `i`-th side.
* `exists_box_of_fibers`: if every fibre of a definable set over a box contains an open interval,
  then the set contains an open box.
* `exists_box_monotone`: on a smaller box, a definable function is continuous, and in each variable
  it is constant, strictly increasing, or strictly decreasing.
* `exists_box_of_total`: a definable family of total relations on a side of the box is constant,
  strictly increasing, or strictly decreasing on a smaller box.

The statement `exists_box_of_infinite` is an exchange of quantifiers,
`TauCeti.OMinimalStructure.Definable.isNowhereDense_setOf_infinite`, and `exists_box_forall_or` uses
that the frontier of a definable set is nowhere dense. The other statements on boxes follow from
these two.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set Filter Topology

universe u v w

namespace P0109.General

/-! ### Boxes and their sides -/

section Order

variable {M : Type w} [LinearOrder M] {n : ℕ}

/-- An open interval with end points. -/
def IsInterval {α : Type*} [Preorder α] (X : Set α) : Prop := ∃ p q, p < q ∧ X = Ioo p q

theorem IsInterval.nonempty {α : Type*} [Preorder α] [DenselyOrdered α] {X : Set α}
    (hX : IsInterval X) : X.Nonempty := by
  obtain ⟨p, q, hpq, rfl⟩ := hX
  exact nonempty_Ioo.2 hpq

/-- An open interval is a neighbourhood of each of its points. -/
theorem IsInterval.mem_nhds {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {I : Set α} (hI : IsInterval I) {x : α} (hx : x ∈ I) : I ∈ 𝓝 x := by
  obtain ⟨p, q, -, rfl⟩ := hI
  exact Ioo_mem_nhds hx.1 hx.2

/-- Every neighbourhood of a point contains an open interval that contains the point. -/
theorem exists_isInterval_subset {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
    [NoMinOrder α] [NoMaxOrder α] {x : α} {U : Set α} (hU : U ∈ 𝓝 x) :
    ∃ I, IsInterval I ∧ x ∈ I ∧ I ⊆ U := by
  obtain ⟨p, q, hx, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  exact ⟨Ioo p q, ⟨p, q, hx.1.trans hx.2, rfl⟩, hx, h⟩

/-- `(a', b')` are the corners of a nonempty open box that is contained in the box with the corners
`a` and `b`. -/
structure IsSubbox (a b a' b' : Fin n → M) : Prop where
  lt : ∀ i, a' i < b' i
  left : ∀ i, a i ≤ a' i
  right : ∀ i, b' i ≤ b i

theorem IsSubbox.refl {a b : Fin n → M} (h : ∀ i, a i < b i) : IsSubbox a b a b :=
  ⟨h, fun _ => le_rfl, fun _ => le_rfl⟩

theorem IsSubbox.trans {a b a' b' a'' b'' : Fin n → M} (h : IsSubbox a b a' b')
    (h' : IsSubbox a' b' a'' b'') : IsSubbox a b a'' b'' :=
  ⟨h'.lt, fun i => (h.left i).trans (h'.left i), fun i => (h'.right i).trans (h.right i)⟩

theorem IsSubbox.subset {a b a' b' : Fin n → M} (h : IsSubbox a b a' b') : box a' b' ⊆ box a b :=
  fun _ hx i => ⟨(h.left i).trans_lt (hx i).1, (hx i).2.trans_le (h.right i)⟩

/-- A side of a smaller box is contained in the side of the box. -/
theorem IsSubbox.Ioo_subset {a b a' b' : Fin n → M} (h : IsSubbox a b a' b') (i : Fin n) :
    Ioo (a' i) (b' i) ⊆ Ioo (a i) (b i) :=
  Ioo_subset_Ioo (h.left i) (h.right i)

theorem nonempty_box [DenselyOrdered M] {a b : Fin n → M} (h : ∀ i, a i < b i) :
    (box a b).Nonempty := by
  choose x hx using fun i => exists_between (h i)
  exact ⟨x, hx⟩

/-- A point of a box in `M ^ 3`. -/
theorem vec_mem_box {a b : Fin 3 → M} {x y z : M} (hx : x ∈ Ioo (a 0) (b 0))
    (hy : y ∈ Ioo (a 1) (b 1)) (hz : z ∈ Ioo (a 2) (b 2)) : ![x, y, z] ∈ box a b := fun i => by
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem update_mem_box_iff {a b x : Fin n → M} (hx : x ∈ box a b) {i : Fin n} {t : M} :
    Function.update x i t ∈ box a b ↔ t ∈ Ioo (a i) (b i) := by
  refine ⟨fun h => by simpa using h i, fun h j => ?_⟩
  obtain rfl | hj := eq_or_ne j i
  · simpa using h
  · simpa [hj] using hx j

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [TopologicalSpace M] [OrderTopology M]

theorem isOpen_box (a b : Fin n → M) : IsOpen (box a b) :=
  isOpen_iff_mem_nhds.2 fun _ hx => box_mem_nhds hx

/-- Every neighbourhood of a point of a box contains a smaller box around this point. -/
theorem exists_isSubbox_of_mem_nhds {a b x : Fin n → M} (hx : x ∈ box a b) {W : Set (Fin n → M)}
    (hW : W ∈ 𝓝 x) : ∃ a' b', IsSubbox a b a' b' ∧ x ∈ box a' b' ∧ box a' b' ⊆ W := by
  obtain ⟨c, d, hcd, h⟩ := exists_box_subset_of_mem_nhds hW
  have hx' : x ∈ box (fun i => max (a i) (c i)) fun i => min (b i) (d i) := fun i =>
    ⟨max_lt (hx i).1 (hcd i).1, lt_min (hx i).2 (hcd i).2⟩
  exact ⟨_, _, ⟨fun i => (hx' i).1.trans (hx' i).2, fun i => le_max_left _ _,
    fun i => min_le_left _ _⟩, hx', fun z hz => h z fun i =>
      ⟨(le_max_right _ _).trans_lt (hz i).1, (hz i).2.trans_le (min_le_right _ _)⟩⟩

/-- A nowhere dense set is disjoint from a smaller box. -/
theorem exists_isSubbox_of_isNowhereDense {N : Set (Fin n → M)} (hN : IsNowhereDense N)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) :
    ∃ a' b', IsSubbox a b a' b' ∧ ∀ x ∈ box a' b', x ∉ N := by
  obtain ⟨x, hx, hxN⟩ : ∃ x ∈ box a b, x ∉ closure N := by
    by_contra! h
    obtain ⟨x, hx⟩ := nonempty_box hab
    have h₁ : x ∈ interior (closure N) := interior_maximal h (isOpen_box a b) hx
    rw [hN] at h₁
    exact h₁
  obtain ⟨a', b', h, -, h'⟩ := exists_isSubbox_of_mem_nhds hx
    (isClosed_closure.isOpen_compl.mem_nhds hxN)
  exact ⟨a', b', h, fun z hz hzN => h' hz (subset_closure hzN)⟩

end Order

variable {L : Language.{u, v}} {M : Type w} [LinearOrder M] [L.IsOrdered] [L.Structure M]
  [L.OrderedStructure M] {n : ℕ} {X : Type*} [PlotSpace L M X]

/-! ### Rules for definable properties -/

omit [LinearOrder M] [L.IsOrdered] [L.OrderedStructure M] in
/-- The replacement of a coordinate of a tuple is definable. -/
@[fun_prop]
theorem definableOver_update {f : X → Fin n → M} {g : X → M}
    (hf : L.DefinableOver (univ : Set M) f) (hg : L.DefinableOver (univ : Set M) g) (i : Fin n) :
    L.DefinableOver (univ : Set M) fun x => Function.update (f x) i (g x) := by
  refine .pi fun j => ?_
  obtain rfl | h := eq_or_ne j i
  · simpa using hg
  · simpa [h] using (DefinableOver.apply j).comp hf

/-- It is a definable condition that an element lies in an interval. -/
theorem definableOver_mem_Ioo {f : X → M} (hf : L.DefinableOver (univ : Set M) f) (a b : M) :
    L.DefinableOver (univ : Set M) fun x => f x ∈ Ioo a b :=
  .and (.lt (.const_sort a) hf) (.lt hf (.const_sort b))

theorem isDefinableSetOver_Ioo (a b : M) : L.IsDefinableSetOver (univ : Set M) (Ioo a b) :=
  definableOver_mem_Ioo .id a b

theorem IsInterval.isDefinableSetOver {I : Set M} (hI : IsInterval I) :
    L.IsDefinableSetOver (univ : Set M) I := by
  obtain ⟨p, q, -, rfl⟩ := hI
  exact isDefinableSetOver_Ioo p q

/-- It is a definable condition that a point lies in a box. -/
theorem definableOver_mem_box {f a b : X → Fin n → M} (hf : L.DefinableOver (univ : Set M) f)
    (ha : L.DefinableOver (univ : Set M) a) (hb : L.DefinableOver (univ : Set M) b) :
    L.DefinableOver (univ : Set M) fun x => f x ∈ box (a x) (b x) :=
  .forall_finite fun i => by fun_prop

/-- It is a definable condition that a property holds between two points. -/
theorem definableOver_forall_Ioo {c d : X → M} (hc : L.DefinableOver (univ : Set M) c)
    (hd : L.DefinableOver (univ : Set M) d) {P : X → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : X × M => P p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ t ∈ Ioo (c x) (d x), P x t :=
  .forall_elem (P := fun x t => t ∈ Ioo (c x) (d x) → P x t)
    (.imp (.and (.lt (hc.comp .fst) .snd) (.lt .snd (hd.comp .fst))) hP)

variable [TopologicalSpace M] [OrderTopology M]

/-- It is a definable condition that a property holds close to a point on the right. -/
theorem definableOver_eventually_nhdsGT [NoMaxOrder M] {c : X → M}
    (hc : L.DefinableOver (univ : Set M) c) {P : X → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : X × M => P p.1 p.2) :
    L.DefinableOver (univ : Set M) fun x => ∀ᶠ t in 𝓝[>] (c x), P x t := by
  have h₁ : L.DefinableOver (univ : Set M) fun x : X => ∃ u, c x < u ∧ ∀ t ∈ Ioo (c x) u, P x t :=
    .exists_elem (P := fun x u => c x < u ∧ ∀ t ∈ Ioo (c x) u, P x t)
      (.and (.lt (hc.comp .fst) .snd) (definableOver_forall_Ioo (hc.comp .fst) .snd
        (P := fun (z : X × M) t => P z.1 t) (hP.comp (.prodMk (.comp .fst .fst) .snd))))
  refine (congrArg _ (funext fun x => propext ?_)).mp h₁
  exact (mem_nhdsGT_iff_exists_Ioo_subset (a := c x) (s := {t | P x t})).symm

/-! ### Close to a point on the right -/

section Right

variable [L.IsOMinimal M]

/-- Close to a point on the right, a definable property is always true or always false. -/
theorem eventually_nhdsGT_or {P : M → Prop} (hP : L.DefinableOver (univ : Set M) P) (x : M) :
    (∀ᶠ t in 𝓝[>] x, P t) ∨ ∀ᶠ t in 𝓝[>] x, ¬ P t :=
  (hP.comp (.apply (0 : Fin 1))).definable_oMinimalStructure.eventually_nhdsGT_or (A := {t | P t}) x

/-- Two definable functions can be compared to the right of a point. -/
theorem eventually_le_or_lt {f g : M → M} (hf : L.DefinableOver (univ : Set M) f)
    (hg : L.DefinableOver (univ : Set M) g) (x : M) :
    (∀ᶠ t in 𝓝[>] x, f t ≤ g t) ∨ ∀ᶠ t in 𝓝[>] x, g t < f t :=
  (eventually_nhdsGT_or (hf.le hg) x).imp_right fun h => h.mono fun _ h => not_le.1 h

/-- To the right of a point, a definable function is smaller than another one, or equal to it, or
greater. -/
theorem eventually_lt_or_eq_or_gt {f g : M → M} (hf : L.DefinableOver (univ : Set M) f)
    (hg : L.DefinableOver (univ : Set M) g) (x : M) :
    (∀ᶠ t in 𝓝[>] x, f t < g t) ∨ (∀ᶠ t in 𝓝[>] x, f t = g t) ∨ ∀ᶠ t in 𝓝[>] x, f t > g t := by
  obtain h | h := eventually_le_or_lt hg hf x
  · refine .inr ((eventually_le_or_lt hf hg x).imp_left fun h' => ?_)
    filter_upwards [h, h'] with t h₁ h₂ using h₂.antisymm h₁
  · exact .inl h

end Right

/-! ### Definable properties on smaller boxes -/

variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [L.IsOMinimal M]

/-- Let `Q x t` be a definable property. If for every point `x` of a box there are infinitely many
`t` with `Q x t`, then there is one `t` such that `Q x t` holds for all points `x` of a smaller
box. -/
theorem exists_box_of_infinite {Q : (Fin n → M) → M → Prop}
    (hQ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => Q p.1 p.2)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) (h : ∀ x ∈ box a b, {t | Q x t}.Infinite) :
    ∃ a' b' t, IsSubbox a b a' b' ∧ ∀ x ∈ box a' b', Q x t := by
  by_contra! hne
  have hW : L.DefinableOver (univ : Set M) fun z : Fin (n + 1) → M =>
      Fin.tail z ∈ box a b ∧ Q (Fin.tail z) (z 0) := by
    have h₁ : L.DefinableOver (univ : Set M) fun z : Fin (n + 1) → M => Fin.tail z :=
      .pi fun i => .apply i.succ
    exact .and (definableOver_mem_box h₁ (.const_sort a) (.const_sort b))
      (hQ.comp (h₁.prodMk (.apply 0)))
  -- For fixed `t`, the points `x` with `Q x t` do not contain a box, so they are nowhere dense.
  have h₁ := hW.definable_oMinimalStructure.isNowhereDense_setOf_infinite fun t => by
    have h₁ := hW.comp (g := fun x : Fin n → M => (Fin.cons t x : Fin (n + 1) → M))
      (.finCons (.const_sort t) .id)
    refine h₁.definable_oMinimalStructure.isNowhereDense_iff.2
      (eq_empty_of_forall_notMem fun x hx => ?_)
    have hx' : x ∈ box a b ∧ Q x t := by simpa using interior_subset hx
    obtain ⟨a', b', hsub, -, h₂⟩ :=
      exists_isSubbox_of_mem_nhds hx'.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨z, hz, hzt⟩ := hne a' b' t hsub
    exact hzt (by simpa using (h₂ hz).2)
  -- So the fibre over some point of the box is finite.
  obtain ⟨a', b', hsub, h₂⟩ := exists_isSubbox_of_isNowhereDense h₁ hab
  obtain ⟨x, hx⟩ := nonempty_box hsub.lt
  refine h₂ x hx ((h x (hsub.subset hx)).mono fun t ht => ?_)
  simpa using ⟨hsub.subset hx, ht⟩

/-- A definable property is true everywhere or false everywhere on a smaller box. -/
theorem exists_box_forall_or {P : (Fin n → M) → Prop} (hP : L.DefinableOver (univ : Set M) P)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) :
    ∃ a' b', IsSubbox a b a' b' ∧ ((∀ x ∈ box a' b', P x) ∨ ∀ x ∈ box a' b', ¬ P x) := by
  obtain ⟨a₁, b₁, h₁, hx₁⟩ :=
    exists_isSubbox_of_isNowhereDense hP.definable_oMinimalStructure.isNowhereDense_frontier hab
  obtain ⟨x, hx⟩ := nonempty_box h₁.lt
  have hx' := hx₁ x hx
  rw [frontier_eq_inter_compl_interior, mem_inter_iff, mem_compl_iff, mem_compl_iff,
    ← not_or, not_not] at hx'
  obtain h | h := hx'
  · obtain ⟨a', b', h₂, -, h₃⟩ := exists_isSubbox_of_mem_nhds hx (mem_interior_iff_mem_nhds.1 h)
    exact ⟨a', b', h₁.trans h₂, .inl fun z hz => h₃ hz⟩
  · obtain ⟨a', b', h₂, -, h₃⟩ := exists_isSubbox_of_mem_nhds hx (mem_interior_iff_mem_nhds.1 h)
    exact ⟨a', b', h₁.trans h₂, .inr fun z hz => h₃ hz⟩

/-- A property that holds to the right of the point `x i`, for every point `x` of a box, holds up to
the end of the `i`-th side of a smaller box. -/
theorem exists_box_forall_right {P : (Fin n → M) → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => P p.1 p.2) (i : Fin n)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) (h : ∀ x ∈ box a b, ∀ᶠ t in 𝓝[>] (x i), P x t) :
    ∃ a' b', IsSubbox a b a' b' ∧ ∀ x ∈ box a' b', ∀ t ∈ Ioo (x i) (b' i), P x t := by
  have hQ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M =>
      p.1 i < p.2 ∧ ∀ t ∈ Ioo (p.1 i) p.2, P p.1 t :=
    .and (by fun_prop) (definableOver_forall_Ioo (by fun_prop) .snd
      (hP.comp (.prodMk (.comp .fst .fst) .snd)))
  obtain ⟨a', b', s, h₁, h₂⟩ := exists_box_of_infinite
    (Q := fun x s => x i < s ∧ ∀ t ∈ Ioo (x i) s, P x t) hQ hab fun x hx => by
      obtain ⟨s, hs, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h x hx)
      exact (Ioo_infinite hs).mono fun t (ht : t ∈ Ioo (x i) s) =>
        ⟨ht.1, fun u hu => h₁ ⟨hu.1, hu.2.trans ht.2⟩⟩
  -- The point `s` does not lie below the upper end of the `i`-th side.
  have hs : b' i ≤ s := by
    by_contra! hs
    obtain ⟨x, hx⟩ := nonempty_box h₁.lt
    obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (h₁.lt i) hs)
    have h₃ := (h₂ _ ((update_mem_box_iff hx).2 ⟨(le_max_left _ _).trans_lt ht, ht'⟩)).1
    rw [Function.update_self] at h₃
    exact h₃.not_ge ((le_max_right _ _).trans ht.le)
  exact ⟨a', b', h₁, fun x hx t ht => (h₂ x hx).2 t ⟨ht.1, ht.2.trans_le hs⟩⟩

/-- The same as `exists_box_forall_right` with a fixed point `c`. -/
theorem exists_box_forall_right_const {P : (Fin n → M) → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => P p.1 p.2) (c : M)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) (h : ∀ x ∈ box a b, ∀ᶠ t in 𝓝[>] c, P x t) :
    ∃ a' b' d, IsSubbox a b a' b' ∧ c < d ∧ ∀ x ∈ box a' b', ∀ t ∈ Ioo c d, P x t := by
  have hQ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M =>
      c < p.2 ∧ ∀ t ∈ Ioo c p.2, P p.1 t :=
    .and (.lt (.const_sort c) .snd) (definableOver_forall_Ioo (.const_sort c) .snd
      (hP.comp (.prodMk (.comp .fst .fst) .snd)))
  obtain ⟨a', b', d, h₁, h₂⟩ := exists_box_of_infinite
    (Q := fun x s => c < s ∧ ∀ t ∈ Ioo c s, P x t) hQ hab fun x hx => by
      obtain ⟨s, hs, h₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h x hx)
      exact (Ioo_infinite hs).mono fun t (ht : t ∈ Ioo c s) =>
        ⟨ht.1, fun u hu => h₁ ⟨hu.1, hu.2.trans ht.2⟩⟩
  obtain ⟨x, hx⟩ := nonempty_box h₁.lt
  exact ⟨a', b', d, h₁, (h₂ x hx).1, fun x hx => (h₂ x hx).2⟩

/-- If every fibre of a definable set over a box contains an open interval, then the set contains an
open box. -/
theorem exists_box_of_fibers {P : (Fin n → M) → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => P p.1 p.2)
    {a b : Fin n → M} (hab : ∀ i, a i < b i)
    (h : ∀ x ∈ box a b, ∃ c d, c < d ∧ ∀ t ∈ Ioo c d, P x t) :
    ∃ a' b' c d, IsSubbox a b a' b' ∧ c < d ∧ ∀ x ∈ box a' b', ∀ t ∈ Ioo c d, P x t := by
  -- First we find a lower end `c` of the interval that is the same for all points of a smaller box.
  have hQ : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M =>
      ∀ᶠ t in 𝓝[>] p.2, P p.1 t :=
    definableOver_eventually_nhdsGT .snd (hP.comp (.prodMk (.comp .fst .fst) .snd))
  obtain ⟨a₁, b₁, c, h₁, hc⟩ := exists_box_of_infinite
    (Q := fun x s => ∀ᶠ t in 𝓝[>] s, P x t) hQ hab fun x hx => by
      obtain ⟨c, d, hcd, h₁⟩ := h x hx
      exact (Ioo_infinite hcd).mono fun s (hs : s ∈ Ioo c d) =>
        mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨d, hs.2, fun t ht => h₁ t ⟨hs.1.trans ht.1, ht.2⟩⟩
  obtain ⟨a₂, b₂, d, h₂, hd⟩ := exists_box_forall_right_const hP c h₁.lt hc
  exact ⟨a₂, b₂, c, d, h₁.trans h₂, hd⟩

/-- On a smaller box, a definable property `P x t` holds for all `t > x i` up to the end of the
`i`-th side, or it fails for all these `t`. -/
theorem exists_box_forall_right_or {P : (Fin n → M) → M → Prop}
    (hP : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M => P p.1 p.2) (i : Fin n)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) :
    ∃ a' b', IsSubbox a b a' b' ∧ ((∀ x ∈ box a' b', ∀ t ∈ Ioo (x i) (b' i), P x t) ∨
      ∀ x ∈ box a' b', ∀ t ∈ Ioo (x i) (b' i), ¬ P x t) := by
  obtain ⟨a₁, b₁, h₁, h | h⟩ := exists_box_forall_or
    (definableOver_eventually_nhdsGT (.apply i) hP) hab
  · obtain ⟨a₂, b₂, h₂, h'⟩ := exists_box_forall_right hP i h₁.lt h
    exact ⟨a₂, b₂, h₁.trans h₂, .inl h'⟩
  · obtain ⟨a₂, b₂, h₂, h'⟩ := exists_box_forall_right hP.not i h₁.lt fun x hx =>
      (eventually_nhdsGT_or (hP.comp (.prodMk (.const_sort x) .id)) (x i)).resolve_left (h x hx)
    exact ⟨a₂, b₂, h₁.trans h₂, .inr h'⟩

/-! ### Definable functions and preorders on smaller boxes -/

/-- The three possible types of a function in one of its variables. -/
def IsMonotoneIn (f : (Fin n → M) → M) (B : Set (Fin n → M)) (i : Fin n) : Prop :=
  (∀ x ∈ B, ∀ t, Function.update x i t ∈ B → x i < t → f (Function.update x i t) = f x) ∨
    (∀ x ∈ B, ∀ t, Function.update x i t ∈ B → x i < t → f x < f (Function.update x i t)) ∨
    ∀ x ∈ B, ∀ t, Function.update x i t ∈ B → x i < t → f (Function.update x i t) < f x

omit [TopologicalSpace M] [OrderTopology M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] in
theorem IsMonotoneIn.mono {f : (Fin n → M) → M} {B B' : Set (Fin n → M)} {i : Fin n}
    (h : IsMonotoneIn f B i) (hB : B' ⊆ B) : IsMonotoneIn f B' i :=
  h.imp (fun h x hx t ht => h x (hB hx) t (hB ht)) (Or.imp
    (fun h x hx t ht => h x (hB hx) t (hB ht)) fun h x hx t ht => h x (hB hx) t (hB ht))

/-- On a smaller box, a definable function is constant, strictly increasing, or strictly decreasing
in a given variable. -/
theorem exists_box_isMonotoneIn {f : (Fin n → M) → M} (hf : L.DefinableOver (univ : Set M) f)
    (i : Fin n) {a b : Fin n → M} (hab : ∀ i, a i < b i) :
    ∃ a' b', IsSubbox a b a' b' ∧ IsMonotoneIn f (box a' b') i := by
  have hf' := hf.comp (definableOver_update .fst .snd i)
  obtain ⟨a₁, b₁, h₁, h | h⟩ := exists_box_forall_right_or
    (P := fun x t => f (Function.update x i t) = f x) (.eq hf' (hf.comp .fst)) i hab
  · exact ⟨a₁, b₁, h₁, .inl fun x hx t ht hxt => h x hx t
      ⟨hxt, ((update_mem_box_iff hx).1 ht).2⟩⟩
  · obtain ⟨a₂, b₂, h₂, h' | h'⟩ := exists_box_forall_right_or
      (P := fun x t => f x < f (Function.update x i t)) (.lt (hf.comp .fst) hf') i h₁.lt
    · exact ⟨a₂, b₂, h₁.trans h₂, .inr (.inl fun x hx t ht hxt => h' x hx t
        ⟨hxt, ((update_mem_box_iff hx).1 ht).2⟩)⟩
    · refine ⟨a₂, b₂, h₁.trans h₂, .inr (.inr fun x hx t ht hxt => ?_)⟩
      have h₃ := (update_mem_box_iff hx).1 ht
      exact (not_lt.1 (h' x hx t ⟨hxt, h₃.2⟩)).lt_of_ne
        (h x (h₂.subset hx) t ⟨hxt, h₃.2.trans_le (h₂.right i)⟩)

/-- **Generic behaviour of definable functions.** On a smaller box a definable function is
continuous, and in each variable it is constant, strictly increasing, or strictly decreasing. -/
theorem exists_box_monotone {f : (Fin n → M) → M} (hf : L.DefinableOver (univ : Set M) f)
    {a b : Fin n → M} (hab : ∀ i, a i < b i) :
    ∃ a' b', IsSubbox a b a' b' ∧ ContinuousOn f (box a' b') ∧
      ∀ i, IsMonotoneIn f (box a' b') i := by
  have hf' := ((DefinableOver.pi (f := fun x (_ : Fin 1) => f x) fun _ =>
    hf).definableMapOn_oMinimalStructure (s := univ) (.const_prop True)).definableFunOn_apply 0
  obtain ⟨a₁, b₁, h₁, hc⟩ :=
    exists_isSubbox_of_isNowhereDense hf'.isNowhereDense_setOf_not_continuousAt hab
  -- Now we make the box smaller for one variable after the other.
  have h (s : Finset (Fin n)) :
      ∃ a' b', IsSubbox a₁ b₁ a' b' ∧ ∀ i ∈ s, IsMonotoneIn f (box a' b') i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a₁, b₁, .refl h₁.lt, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a₂, b₂, h₂, hs⟩ := ih
      obtain ⟨a₃, b₃, h₃, hi⟩ := exists_box_isMonotoneIn hf i h₂.lt
      refine ⟨a₃, b₃, h₂.trans h₃, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact hi
      · exact (hs j hj).mono h₃.subset
  obtain ⟨a', b', h₂, hm⟩ := h Finset.univ
  refine ⟨a', b', h₁.trans h₂, fun x hx => ?_, fun i => hm i (Finset.mem_univ i)⟩
  have h₃ : ContinuousAt f x := by simpa using hc x (h₂.subset hx)
  exact h₃.continuousWithinAt

/-- Let `R x` be a definable family of relations on `M`, such that `R x s t` or `R x t s` holds for
all `s` and `t` in the `i`-th side of a box. On a smaller box, either `R x s t` holds for all `s`
and `t` in the `i`-th side, or for `s < t` only `R x s t` holds, or for `s < t` only `R x t s`
holds. Here `R x` may depend on all coordinates of `x` except the `i`-th. -/
theorem exists_box_of_total {R : (Fin n → M) → M → M → Prop}
    (hR : L.DefinableOver (univ : Set M) fun p : (Fin n → M) × M × M => R p.1 p.2.1 p.2.2)
    (i : Fin n) {a b : Fin n → M} (hab : ∀ i, a i < b i)
    (hupd : ∀ x s t t', R (Function.update x i t) s t' ↔ R x s t')
    (htotal : ∀ x ∈ box a b, ∀ s ∈ Ioo (a i) (b i), ∀ t ∈ Ioo (a i) (b i), R x s t ∨ R x t s) :
    ∃ a' b', IsSubbox a b a' b' ∧
      ((∀ x ∈ box a' b', ∀ s ∈ Ioo (a' i) (b' i), ∀ t ∈ Ioo (a' i) (b' i), R x s t) ∨
        (∀ x ∈ box a' b', ∀ s ∈ Ioo (a' i) (b' i), ∀ t ∈ Ioo (a' i) (b' i), s < t →
          R x s t ∧ ¬ R x t s) ∨
        ∀ x ∈ box a' b', ∀ s ∈ Ioo (a' i) (b' i), ∀ t ∈ Ioo (a' i) (b' i), s < t →
          R x t s ∧ ¬ R x s t) := by
  -- We compare `x i` with the points on its right, on a smaller box.
  obtain ⟨a₁, b₁, h₁, h⟩ := exists_box_forall_right_or (P := fun x t => R x (x i) t)
    (hR.comp (g := fun p : (Fin n → M) × M => (p.1, p.1 i, p.2)) (by fun_prop)) i hab
  obtain ⟨a₂, b₂, h₂, h'⟩ := exists_box_forall_right_or (P := fun x t => R x t (x i))
    (hR.comp (g := fun p : (Fin n → M) × M => (p.1, p.2, p.1 i)) (by fun_prop)) i h₁.lt
  have hsub := h₁.trans h₂
  have hside {x : Fin n → M} {t : M} (ht : t ∈ Ioo (x i) (b₂ i)) : t ∈ Ioo (x i) (b₁ i) :=
    ⟨ht.1, ht.2.trans_le (h₂.right i)⟩
  -- As `R x` does not depend on `x i`, this compares any two points of the side.
  have hcomp {S : (Fin n → M) → M → M → Prop}
      (hS : ∀ x s t t', S (Function.update x i t) s t' → S x s t')
      (h : ∀ x ∈ box a₂ b₂, ∀ t ∈ Ioo (x i) (b₂ i), S x (x i) t) : ∀ x ∈ box a₂ b₂,
        ∀ s ∈ Ioo (a₂ i) (b₂ i), ∀ t ∈ Ioo (a₂ i) (b₂ i), s < t → S x s t :=
    fun x hx s hs t ht hst => hS x s s t (by
      simpa using h _ ((update_mem_box_iff hx).2 hs) t (by simpa using ⟨hst, ht.2⟩))
  refine ⟨a₂, b₂, hsub, ?_⟩
  obtain h | h := h <;> obtain h' | h' := h'
  · have h₃ := hcomp (S := R) (fun x s t t' => (hupd x s t t').1)
      fun x hx t ht => h x (h₂.subset hx) t (hside ht)
    have h₄ := hcomp (S := fun x s t => R x t s) (fun x s t t' => (hupd x t' t s).1) h'
    refine .inl fun x hx s hs t ht => ?_
    obtain hst | rfl | hst := lt_trichotomy s t
    · exact h₃ x hx s hs t ht hst
    · have hs' := hsub.Ioo_subset i hs
      exact (htotal x (hsub.subset hx) s hs' s hs').elim id id
    · exact h₄ x hx t ht s hs hst
  · have h₃ := hcomp (S := R) (fun x s t t' => (hupd x s t t').1)
      fun x hx t ht => h x (h₂.subset hx) t (hside ht)
    have h₄ := hcomp (S := fun x s t => ¬ R x t s) (fun x s t t' => mt (hupd x t' t s).2) h'
    exact .inr (.inl fun x hx s hs t ht hst => ⟨h₃ x hx s hs t ht hst, h₄ x hx s hs t ht hst⟩)
  · have h₃ := hcomp (S := fun x s t => ¬ R x s t) (fun x s t t' => mt (hupd x s t t').2)
      fun x hx t ht => h x (h₂.subset hx) t (hside ht)
    have h₄ := hcomp (S := fun x s t => R x t s) (fun x s t t' => (hupd x t' t s).1) h'
    exact .inr (.inr fun x hx s hs t ht hst => ⟨h₄ x hx s hs t ht hst, h₃ x hx s hs t ht hst⟩)
  · obtain ⟨x, hx⟩ := nonempty_box h₂.lt
    obtain ⟨t, ht⟩ := exists_between (hx i).2
    exact absurd (htotal x (hsub.subset hx) (x i) (hsub.Ioo_subset i (hx i)) t
      (hsub.Ioo_subset i ⟨(hx i).1.trans ht.1, ht.2⟩))
        (not_or.2 ⟨h x (h₂.subset hx) t (hside ht), h' x hx t ht⟩)

end P0109.General
