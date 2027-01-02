module

public import Formalized.P0010.General.Discrete.Parts

/-!
# A dense order without end points inside an o-minimal structure

Let `U` be an o-minimal structure with an arbitrary linear order. The dense part of `U`
(`P0010.densePart`) is, up to finitely many elements, a finite union of intervals without end
points. In general its definable subsets are not finite unions of points and intervals with end
points in the dense part, because there can be two adjacent intervals without a separating point. We
add the least upper bounds of these intervals.

So let `denseCore U` be the set of all elements `x` such that every interval `(u, x)` with `u < x`
contains an element of the dense part, and such that `x` is not the last element with this property.
Then:

* The dense part is contained in `denseCore U`, up to finitely many elements
  (`P0010.finite_densePart_diff`).
* The order of `denseCore U` is dense and has no end points, if the dense part is infinite
  (`P0010.denselyOrdered_denseCore` and the following theorems).
* Every subset of `denseCore U` that is definable in `U` is a finite union of points and open
  intervals of `denseCore U` (`P0010.isFiniteUnion_of_denseCore`).
* There is a finite set `separatingPoints U` such that every interval of `denseCore U` that does not
  contain an element of this set is an interval of `U` (`P0010.ordConnected_of_disjoint`).
-/

@[expose] public section

open Set Filter FirstOrder FirstOrder.Language

universe u v w w'

namespace P0010

/-- The set of all elements that are limits from the left of elements of the dense part. -/
def leftLimits (U : Type w) [LinearOrder U] : Set U :=
  {x | (∃ u, u < x) ∧ ∀ u, u < x → ∃ z, z ∈ densePart U ∧ u < z ∧ z < x}

/-- The set of all elements that are limits from the left of elements of the dense part, without the
last one. -/
def denseCore (U : Type w) [LinearOrder U] : Set U :=
  {x | x ∈ leftLimits U ∧ ∃ x', x' ∈ leftLimits U ∧ x < x'}

/-- The elements `d` of `denseCore U` such that no interval `[d, y]` with `d < y` is contained in
`denseCore U`. -/
def separatingPoints (U : Type w) [LinearOrder U] : Set U :=
  {d | d ∈ denseCore U ∧ ¬ ∃ y, d < y ∧ ∀ w, d ≤ w → w ≤ y → w ∈ denseCore U}

/-- An element of a convex subset of the dense part is a limit from the left, if it is not the least
element. -/
theorem mem_leftLimits_of_lt {U : Type w} [LinearOrder U] {I : Set U} (hI : I.OrdConnected)
    (hId : I ⊆ densePart U) {s x : U} (hs : s ∈ I) (hx : x ∈ I) (hsx : s < x) :
    x ∈ leftLimits U := by
  refine ⟨⟨s, hsx⟩, fun u hu => ?_⟩
  obtain ⟨z, hz, hzx⟩ : ∃ z, max u s < z ∧ z < x := by
    by_contra! hcon
    exact (hId hx).2 (max u s) ⟨max_lt hu hsx, fun c hc hc' => absurd hc' (not_lt.2 (hcon c hc))⟩
  have hsz : s < z := (le_max_right _ _).trans_lt hz
  exact ⟨z, hId (hI.out hs hx ⟨hsz.le, hzx.le⟩), (le_max_left _ _).trans_lt hz, hzx⟩

variable {L : Language.{u, v}} {U : Type w} [L.Structure U] [LinearOrder U] [L.IsOrdered]
  [L.OrderedStructure U]

theorem definable_leftLimits : L.IsDefinableSetOver (univ : Set U) (leftLimits U) := by
  have hd : L.IsDefinableSetOver (univ : Set U) (densePart U) := definable_densePart
  exact .and (.exists_elem (P := fun x u => u < x) (.lt .snd .fst)) (.forall_elem
    (P := fun x u => u < x → ∃ z, z ∈ densePart U ∧ u < z ∧ z < x) (.imp (.lt .snd .fst)
      (.exists_elem (P := fun (p : U × U) z => z ∈ densePart U ∧ p.2 < z ∧ z < p.1)
        (.and (hd.comp .snd) (.and (.lt (.comp .snd .fst) .snd) (.lt .snd (.comp .fst .fst)))))))

theorem definable_denseCore : L.IsDefinableSetOver (univ : Set U) (denseCore U) := by
  have hd : L.IsDefinableSetOver (univ : Set U) (leftLimits U) := definable_leftLimits
  exact .and hd (.exists_elem (P := fun x x' => x' ∈ leftLimits U ∧ x < x')
    (.and (hd.comp .snd) (.lt .fst .snd)))

theorem definable_separatingPoints :
    L.IsDefinableSetOver (univ : Set U) (separatingPoints U) := by
  have hd : L.IsDefinableSetOver (univ : Set U) (denseCore U) := definable_denseCore
  exact .and hd (.not (.exists_elem (P := fun d y => d < y ∧ ∀ w, d ≤ w → w ≤ y → w ∈ denseCore U)
    (.and (.lt .fst .snd) (.forall_elem
      (P := fun (p : U × U) w => p.1 ≤ w → w ≤ p.2 → w ∈ denseCore U)
        (.imp (.le (.comp .fst .fst) .snd) (.imp (.le .snd (.comp .snd .fst)) (hd.comp .snd)))))))

variable [L.IsOMinimal U]

include L in
/-- Between an element `u` and a limit from the left `x > u` there is an element of
`denseCore U`. -/
theorem exists_mem_denseCore {u x : U} (hx : x ∈ leftLimits U) (hux : u < x) :
    ∃ w ∈ denseCore U, u < w ∧ w < x := by
  have hA : L.IsDefinableSetOver (univ : Set U) {z | z ∈ densePart U ∧ u < z ∧ z < x} :=
    .and definable_densePart (.and (.lt (.const_sort u) .id) (.lt .id (.const_sort x)))
  have hinf : {z | z ∈ densePart U ∧ u < z ∧ z < x}.Infinite := by
    intro hfin
    obtain ⟨z₀, hz₀, hmax⟩ := Set.exists_max_image _ id hfin (hx.2 u hux)
    obtain ⟨z, hz, h₁, h₂⟩ := hx.2 z₀ hz₀.2.2
    exact absurd (hmax z ⟨hz, hz₀.2.1.trans h₁, h₂⟩) (not_le.2 h₁)
  obtain ⟨I, hIA, hI, hIinf, -⟩ := exists_infinite_convex hA hinf
  obtain ⟨s, hs, w, hw, hsw⟩ := hIinf.nontrivial.exists_lt
  exact ⟨w, ⟨mem_leftLimits_of_lt hI (fun z hz => (hIA hz).1) hs hw hsw, x, hx, (hIA hw).2.2⟩,
    (hIA hw).2.1, (hIA hw).2.2⟩

include L in
/-- An infinite convex subset of the dense part contains an element of `denseCore U`. -/
theorem exists_mem_denseCore_of_infinite {I : Set U} (hI : I.OrdConnected) (hIinf : I.Infinite)
    (hId : I ⊆ densePart U) : ∃ w ∈ I, w ∈ denseCore U := by
  obtain ⟨s, hs, t, ht, hst⟩ := hIinf.nontrivial.exists_lt
  have ht' : t ∈ leftLimits U := mem_leftLimits_of_lt hI hId hs ht hst
  obtain ⟨w, hw, hsw, hwt⟩ := exists_mem_denseCore (L := L) ht' hst
  exact ⟨w, hI.out hs ht ⟨hsw.le, hwt.le⟩, hw⟩

include L in
/-- Almost all elements of the dense part belong to `denseCore U`. -/
theorem finite_densePart_diff : (densePart U \ denseCore U).Finite := by
  by_contra hinf
  have hA : L.IsDefinableSetOver (univ : Set U) (densePart U \ denseCore U) :=
    .and definable_densePart (.not definable_denseCore)
  obtain ⟨I, hIA, hI, hIinf, -⟩ := exists_infinite_convex hA hinf
  obtain ⟨w, hw, hw'⟩ := exists_mem_denseCore_of_infinite (L := L) hI hIinf fun z hz => (hIA hz).1
  exact (hIA hw).2 hw'

include L in
/-- There are only finitely many separating points. -/
theorem finite_separatingPoints : (separatingPoints U).Finite := by
  by_contra hinf
  obtain ⟨I, hIA, hI, hIinf, -⟩ := exists_infinite_convex (L := L) definable_separatingPoints hinf
  obtain ⟨s, hs, t, ht, hst⟩ := hIinf.nontrivial.exists_lt
  exact (hIA hs).2 ⟨t, hst, fun w hw hw' => (hIA (hI.out hs ht ⟨hw, hw'⟩)).1⟩

include L in
theorem denselyOrdered_denseCore : DenselyOrdered (denseCore U) where
  dense := fun x y hxy => by
    obtain ⟨w, hw, h₁, h₂⟩ := exists_mem_denseCore (L := L) y.2.1 hxy
    exact ⟨⟨w, hw⟩, h₁, h₂⟩

include L in
theorem noMinOrder_denseCore : NoMinOrder (denseCore U) where
  exists_lt := fun x => by
    obtain ⟨u, hu⟩ := x.2.1.1
    obtain ⟨w, hw, -, h₂⟩ := exists_mem_denseCore (L := L) x.2.1 hu
    exact ⟨⟨w, hw⟩, h₂⟩

include L in
theorem noMaxOrder_denseCore : NoMaxOrder (denseCore U) where
  exists_gt := fun x => by
    obtain ⟨x', hx', hxx'⟩ := x.2.2
    obtain ⟨w, hw, h₁, -⟩ := exists_mem_denseCore (L := L) hx' hxx'
    exact ⟨⟨w, hw⟩, h₁⟩

include L in
theorem nonempty_denseCore (h : (densePart U).Infinite) : (denseCore U).Nonempty := by
  obtain ⟨I, hIA, hI, hIinf, -⟩ := exists_infinite_convex (L := L) definable_densePart h
  obtain ⟨w, -, hw⟩ := exists_mem_denseCore_of_infinite (L := L) hI hIinf hIA
  exact ⟨w, hw⟩

include L in
/-- If there are elements of `denseCore U` on both sides of `a`, then there is a greatest element of
`denseCore U` that is not greater than `a`. -/
theorem exists_isGreatest_denseCore {a x x₁ : U} (hx : x ∈ denseCore U) (hxa : x ≤ a)
    (hx₁ : x₁ ∈ denseCore U) (hax₁ : a < x₁) : ∃ c, IsGreatest {d | d ∈ denseCore U ∧ d ≤ a} c := by
  have hT : L.IsDefinableSetOver (univ : Set U) {d | d ∈ denseCore U ∧ d ≤ a} :=
    .and definable_denseCore (.le .id (.const_sort a))
  obtain ⟨c, hc⟩ := exists_isLUB hT ⟨x, hx, hxa⟩ ⟨a, fun d hd => hd.2⟩
  have hca : c ≤ a := hc.2 fun d hd => hd.2
  refine ⟨c, ?_, hc.1⟩
  by_contra hcT
  -- then `c` is a limit from the left of elements of `denseCore U`
  have hlt {d : U} (hd : d ∈ denseCore U ∧ d ≤ a) : d < c :=
    lt_of_le_of_ne (hc.1 hd) fun h => hcT (h ▸ hd)
  refine hcT ⟨⟨⟨⟨x, hlt ⟨hx, hxa⟩⟩, fun u hu => ?_⟩, x₁, hx₁.1, hca.trans_lt hax₁⟩, hca⟩
  obtain ⟨d, hd, hud⟩ := (lt_isLUB_iff hc).1 hu
  obtain ⟨z, hz, h₁, h₂⟩ := hd.1.1.2 u hud
  exact ⟨z, hz, h₁, h₂.trans (hlt hd)⟩

/-- Every subset of `denseCore U` that is definable in `U` is a finite union of points and open
intervals of `denseCore U`. -/
theorem isFiniteUnion_of_denseCore {s : Set (denseCore U)}
    (hs : L.IsDefinableSetOver (univ : Set U) (Subtype.val '' s)) :
    s.IsFiniteUnionOfPointsAndIntervals := by
  have hup (a : U) : ({x : denseCore U | a < x}).IsFiniteUnionOfPointsAndIntervals := by
    by_cases h₁ : ∃ x ∈ denseCore U, x ≤ a
    · by_cases h₂ : ∃ x ∈ denseCore U, a < x
      · obtain ⟨x, hx, hxa⟩ := h₁
        obtain ⟨x₁, hx₁, hax₁⟩ := h₂
        obtain ⟨c, hc, hc'⟩ := exists_isGreatest_denseCore (L := L) hx hxa hx₁ hax₁
        have h₃ : {x : denseCore U | a < x} = Ioi ⟨c, hc.1⟩ := by
          ext y
          refine ⟨fun hy => hc.2.trans_lt hy, fun hy => ?_⟩
          by_contra hya
          exact absurd (hc' ⟨y.2, not_lt.1 hya⟩) (not_le.2 hy)
        rw [h₃]
        exact .Ioi _
      · have h₃ : {x : denseCore U | a < x} = ∅ :=
          eq_empty_of_forall_notMem fun x hx => h₂ ⟨x, x.2, hx⟩
        rw [h₃]
        exact .empty
    · have h₃ : {x : denseCore U | a < x} = univ :=
        eq_univ_of_forall fun x => not_le.1 fun hx => h₁ ⟨x, x.2, hx⟩
      rw [h₃]
      exact .univ
  have hpt (a : U) : ({x : denseCore U | (x : U) = a}).IsFiniteUnionOfPointsAndIntervals :=
    .of_finite (Set.Subsingleton.finite fun x hx y hy => Subtype.ext (hx.trans hy.symm))
  have hlow (b : U) : ({x : denseCore U | (x : U) < b}).IsFiniteUnionOfPointsAndIntervals := by
    have h₁ : {x : denseCore U | (x : U) < b} =
        ({x : denseCore U | b < x} ∪ {x : denseCore U | (x : U) = b})ᶜ := by
      ext x
      constructor
      · rintro hx (h | h)
        · exact lt_asymm hx h
        · exact (ne_of_lt hx) h
      · intro hx
        rcases lt_trichotomy (x : U) b with h | h | h
        · exact h
        · exact (hx (.inr h)).elim
        · exact (hx (.inl h)).elim
    rw [h₁]
    exact ((hup b).union (hpt b)).compl
  obtain ⟨P, ℐ, hP, hℐ, hI, h⟩ :=
    (isDefinableSetOver_iff_definable₁.1 hs).isFiniteUnionOfPointsAndIntervals
  have hs' : s = (Subtype.val ⁻¹' P) ∪ ⋃ I ∈ hℐ.toFinset, Subtype.val ⁻¹' I := by
    rw [← preimage_image_eq s Subtype.val_injective, h]
    ext x
    simp
  rw [hs']
  refine .union (.of_finite (hP.preimage Subtype.val_injective.injOn))
    (.biUnion_finset _ fun I hI' => ?_)
  rcases hI I (hℐ.mem_toFinset.1 hI') with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · exact .empty
  · exact .univ
  · exact hlow b
  · exact hup a
  · exact (hup a).inter (hlow b)

include L in
/-- An interval of `denseCore U` that contains no separating point is an interval of `U`. -/
theorem ordConnected_of_disjoint {J : Set (denseCore U)} (hJ : J.OrdConnected)
    (hdisj : ∀ x ∈ J, (x : U) ∉ separatingPoints U) : (Subtype.val '' J).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ u ⟨hxu, huy⟩
  by_cases hu : u ∈ denseCore U
  · exact ⟨⟨u, hu⟩, hJ.out hx hy ⟨hxu, huy⟩, rfl⟩
  exfalso
  have huy' : u < y := lt_of_le_of_ne huy fun h => hu (h ▸ y.2)
  obtain ⟨c, hc, hc'⟩ := exists_isGreatest_denseCore (L := L) x.2 hxu y.2 huy'
  have hcJ : (⟨c, hc.1⟩ : denseCore U) ∈ J :=
    hJ.out hx hy ⟨hc' ⟨x.2, hxu⟩, (hc.2.trans_lt huy').le⟩
  refine hdisj _ hcJ ⟨hc.1, ?_⟩
  rintro ⟨y', hcy', h⟩
  rcases le_or_gt u y' with h₁ | h₁
  · exact hu (h u hc.2 h₁)
  · exact absurd (hc' ⟨h y' hcy'.le le_rfl, h₁.le⟩) (not_le.2 hcy')

end P0010
