module

public import Formalized.P0045.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# P0045: partial isomorphisms between coloured ultrametric spaces

This file contains the geometry of the coloured ultrametric spaces that are defined in
`Formalized.P0045.Defs`.

* A finite set can be made closed under separating heights by adding a few heights
  (`P0045.Space.IsSpace.exists_closed`).
* The distances of a new point `b` to the points of a finite set `F` are determined by a point `a`
  of `F` that is nearest to `b`, and by the height at which `b` and `a` separate
  (`P0045.Space.IsSpace.exists_nearest`, `P0045.Space.IsSep.E_iff_of_near`).
* Partial isomorphisms can be inverted, restricted and composed, and one can add a pair of heights
  or a pair of points (`P0045.Space.PIso.insert_height`, `P0045.Space.PIso.insert_point`).
* **Back and forth** (`P0045.Space.PIso.forth`): every finite partial isomorphism from a space to a
  generic space can be extended to any further element. If it preserves colours, then so does the
  extension. The first space need not be generic, and the partial isomorphism need not preserve
  colours.
* Three consequences for a point `z` of a generic space: in every ball around `z` there are twins of
  `z` over any finite set that does not contain `z` (`P0045.Space.IsSpace.exists_twin`), and above
  any finite set of heights there are heights at which the ball around `z` has a prescribed colour
  (`P0045.Space.IsSpace.exists_cofinal_height`), and heights `e` with another point in the ball of
  height `e` around `z` (`P0045.Space.IsSpace.exists_cofinal_pair`).
-/

@[expose] public section

namespace P0045

namespace Space

variable {X Y Z : Type*} {A : Space X} {B : Space Y} {C : Space Z}

/-! ### Basic facts -/

section Basic

variable {s t d d' u v w a b : X}

theorem IsSep.symm (hA : A.IsSpace) (h : A.IsSep d u v) : A.IsSep d v u :=
  ⟨h.1, fun t ht => ⟨fun hE => (h.2 t ht).1 (hA.E_symm hE), fun hd => hA.E_symm ((h.2 t ht).2 hd)⟩⟩

theorem IsSpace.E_point' (hA : A.IsSpace) (h : A.E t u v) : ¬ A.le v v := hA.E_point (hA.E_symm h)

/-- Two points in the same ball of height `t` lie in the same ball of every smaller height. -/
theorem IsSpace.E_mono (hA : A.IsSpace) (hst : A.le s t) (h : A.E t u v) : A.E s u v := by
  by_cases huv : u = v
  · subst huv
    exact hA.E_refl (hA.left hst) (hA.E_point h)
  · obtain ⟨d, hd, hsep⟩ := hA.sep (hA.E_point h) (hA.E_point' h) huv
    exact (hsep s (hA.left hst)).2 fun hds => (hsep t (hA.right hst)).1 h (hA.trans hds hst)

/-- The separating height is unique. -/
theorem IsSep.unique (hA : A.IsSpace) (h : A.IsSep d u v) (h' : A.IsSep d' u v) : d = d' :=
  hA.antisymm (by_contra fun hn => (h'.2 d' h'.1).1 ((h.2 d' h'.1).2 hn) h'.1)
    (by_contra fun hn => (h.2 d h.1).1 ((h'.2 d h.1).2 hn) h.1)

theorem IsSep.E_iff (hA : A.IsSpace) (h : A.IsSep d u v) :
    A.E t u v ↔ A.le t t ∧ ¬ A.le d t :=
  ⟨fun hE => ⟨hA.E_height hE, (h.2 t (hA.E_height hE)).1 hE⟩, fun ht => (h.2 t ht.1).2 ht.2⟩

/-- If `w` and `a` lie in the same ball of every height below `s`, but not in the same ball of
height `s`, then they separate at `s`. -/
theorem IsSpace.isSep_of_near (hA : A.IsSpace) (hs : A.le s s)
    (h : ∀ t, A.le t t → ¬ A.le s t → A.E t w a) (h' : ¬ A.E s w a) : A.IsSep s w a :=
  ⟨hs, fun t ht => ⟨fun hE hst => h' (hA.E_mono hst hE), h t ht⟩⟩

/-- Among the points of a finite nonempty set `F` there is one, `a`, that is nearest to `b`: if `s`
is the height at which `b` and `a` separate, then no point of `F` lies in the ball of height `s`
around `b`. -/
theorem IsSpace.exists_nearest (hA : A.IsSpace) {F : Set X} (hF : F.Finite) (hne : F.Nonempty)
    (hFp : ∀ v ∈ F, ¬ A.le v v) (hb : ¬ A.le b b) (hbF : b ∉ F) :
    ∃ a ∈ F, ∃ s, A.IsSep s b a ∧ ∀ v ∈ F, ¬ A.E s b v := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact (Set.not_nonempty_empty hne).elim
  | @insert v F _ _ ih =>
    have hbv : b ≠ v := fun h => hbF (h ▸ Set.mem_insert _ _)
    obtain ⟨s', hs'⟩ := hA.sep hb (hFp v (Set.mem_insert _ _)) hbv
    have hs'v : ¬ A.E s' b v := fun h => (hs'.2 s' hs'.1).1 h hs'.1
    rcases F.eq_empty_or_nonempty with rfl | hF'
    · exact ⟨v, by simp, s', hs', by simpa using hs'v⟩
    obtain ⟨a, ha, s, hs, hn⟩ := ih hF' (fun v hv => hFp v (Set.mem_insert_of_mem _ hv))
      fun h => hbF (Set.mem_insert_of_mem _ h)
    by_cases h : A.E s b v
    · refine ⟨v, Set.mem_insert _ _, s', hs', ?_⟩
      have hlt : ¬ A.le s' s := (hs'.2 s hs.1).1 h
      have hss' : A.le s s' := (hA.total hs.1 hs'.1).resolve_right hlt
      rintro x (rfl | hx)
      · exact hs'v
      · exact fun hE => hn x hx (hA.E_mono hss' hE)
    · refine ⟨a, Set.mem_insert_of_mem _ ha, s, hs, ?_⟩
      rintro x (rfl | hx)
      · exact h
      · exact hn x hx

/-- Let `b` and `a` separate at the height `s`, and let `v` be a point that does not lie in the ball
of height `s` around `b`. Then `b` and `v` lie in the same ball of height `t` if and only if `t < s`
and `a` and `v` do. -/
theorem IsSep.E_iff_of_near (hA : A.IsSpace) (h : A.IsSep s b a) (hv : ¬ A.E s b v) :
    A.E t b v ↔ ¬ A.le s t ∧ A.E t a v := by
  constructor
  · intro hE
    have hst : ¬ A.le s t := fun hst => hv (hA.E_mono hst hE)
    exact ⟨hst, hA.E_trans (hA.E_symm ((h.2 t (hA.E_height hE)).2 hst)) hE⟩
  · rintro ⟨hst, hE⟩
    exact hA.E_trans ((h.2 t (hA.E_height hE)).2 hst) hE

/-- In the situation of `IsSep.E_iff_of_near`, if `a` and `v` separate at a height `d ≥ s`, then `b`
and `v` separate at `s`. -/
theorem IsSep.of_near_of_le (hA : A.IsSpace) (h : A.IsSep s b a) (hv : ¬ A.E s b v)
    (hd : A.IsSep d a v) (hsd : A.le s d) : A.IsSep s b v := by
  refine ⟨h.1, fun t ht => ?_⟩
  rw [h.E_iff_of_near hA hv, hd.2 t ht]
  exact ⟨fun h => h.1, fun h => ⟨h, fun hdt => h (hA.trans hsd hdt)⟩⟩

/-- In the situation of `IsSep.E_iff_of_near`, if `a` and `v` separate at a height `d < s`, then `b`
and `v` separate at `d`. -/
theorem IsSep.of_near_of_not_le (hA : A.IsSpace) (h : A.IsSep s b a) (hv : ¬ A.E s b v)
    (hd : A.IsSep d a v) (hsd : ¬ A.le s d) : A.IsSep d b v := by
  refine ⟨hd.1, fun t ht => ?_⟩
  rw [h.E_iff_of_near hA hv, hd.2 t ht]
  refine ⟨fun h => h.2, fun h' => ⟨fun hst => hsd (hA.trans hst ?_), h'⟩⟩
  exact (hA.total hd.1 ht).resolve_left h'

end Basic

/-! ### Closed sets -/

/-- Every finite set is contained in a finite closed set, which is not much larger. The new elements
are separating heights. -/
theorem IsSpace.exists_closed (hA : A.IsSpace) (F : Finset X) :
    ∃ V : Finset X, F ⊆ V ∧ A.Closed V ∧ V.card ≤ F.card + F.card ^ 2 ∧
      ∀ x ∈ V, x ∈ F ∨ ∃ u ∈ F, ∃ v ∈ F, ¬ A.le u u ∧ ¬ A.le v v ∧ u ≠ v ∧ A.IsSep x u v := by
  classical
  have h : ∀ q : X × X, ∃ d, (¬ A.le q.1 q.1 → ¬ A.le q.2 q.2 → q.1 ≠ q.2 → A.IsSep d q.1 q.2) ∧
      ((A.le q.1 q.1 ∨ A.le q.2 q.2 ∨ q.1 = q.2) → d = q.1) := by
    intro q
    by_cases hq : A.le q.1 q.1 ∨ A.le q.2 q.2 ∨ q.1 = q.2
    · exact ⟨q.1, by tauto, fun _ => rfl⟩
    · obtain ⟨d, hd⟩ := hA.sep (u := q.1) (v := q.2) (by tauto) (by tauto) (by tauto)
      exact ⟨d, fun _ _ _ => hd, by tauto⟩
  choose f hf hf' using h
  have key : ∀ x ∈ F ∪ (F ×ˢ F).image f, x ∈ F ∨
      ∃ u ∈ F, ∃ v ∈ F, ¬ A.le u u ∧ ¬ A.le v v ∧ u ≠ v ∧ A.IsSep x u v := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact .inl hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_product] at hq
    by_cases hq' : A.le q.1 q.1 ∨ A.le q.2 q.2 ∨ q.1 = q.2
    · rw [hf' q hq']
      exact .inl hq.1
    · exact .inr ⟨q.1, hq.1, q.2, hq.2, by tauto, by tauto, by tauto,
        hf q (by tauto) (by tauto) (by tauto)⟩
  have hpt : ∀ x ∈ F ∪ (F ×ˢ F).image f, ¬ A.le x x → x ∈ F := fun x hx hxp =>
    (key x hx).resolve_right fun ⟨_, _, _, _, _, _, _, hs⟩ => hxp hs.1
  refine ⟨F ∪ (F ×ˢ F).image f, Finset.subset_union_left, ?_, ?_, key⟩
  · intro u hu v hv hup hvp huv
    exact ⟨f (u, v), Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_product.2 ⟨hpt u hu hup, hpt v hv hvp⟩))), hf (u, v) hup hvp huv⟩
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans ?_) _)
    rw [Finset.card_product, sq]

/-! ### Operations on partial isomorphisms -/

/-- The identity of the set `V`, as a set of pairs. -/
def diag (V : Set X) : Set (X × X) := (fun x => (x, x)) '' V

theorem mem_diag {V : Set X} {x : X} (hx : x ∈ V) : (x, x) ∈ diag V := ⟨x, hx, rfl⟩

/-- The identity of a finite closed set is a partial isomorphism. -/
theorem PIso.diag {V : Set X} (hV : V.Finite) (hV' : A.Closed V) : PIso A A (diag V) where
  finite := hV.image _
  eq_iff := by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; rfl
  le_iff := by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; rfl
  E_iff := by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩; rfl
  sep := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxp hyp hxy
    obtain ⟨d, hd, hs⟩ := hV' x hx y hy hxp hyp hxy
    exact ⟨_, mem_diag hd, hs, hs⟩

theorem Coloured.diag (V : Set X) : Coloured A A (diag V) := by
  rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
  rfl

/-- The inverse of a partial isomorphism. -/
theorem PIso.symm {G : Set (X × Y)} (h : PIso A B G) : PIso B A (Prod.swap ⁻¹' G) where
  finite := h.finite.preimage Prod.swap_injective.injOn
  eq_iff p hp q hq := (h.eq_iff _ hp _ hq).symm
  le_iff p hp q hq := (h.le_iff _ hp _ hq).symm
  E_iff p hp q hq r hr := (h.E_iff _ hp _ hq _ hr).symm
  sep p hp q hq hp' hq' hpq := by
    obtain ⟨d, hd, h₁, h₂⟩ := h.sep _ hp _ hq (fun hn => hp' ((h.le_iff _ hp _ hp).1 hn))
      (fun hn => hq' ((h.le_iff _ hq _ hq).1 hn)) fun hn => hpq ((h.eq_iff _ hp _ hq).1 hn)
    exact ⟨d.swap, hd, h₂, h₁⟩

theorem Coloured.symm {G : Set (X × Y)} (h : Coloured A B G) : Coloured B A (Prod.swap ⁻¹' G) :=
  fun _ hp _ hq => (h _ hp _ hq).symm

/-- The restriction of a partial isomorphism to a closed set. -/
theorem PIso.restrict (hA : A.IsSpace) {G : Set (X × Y)} (h : PIso A B G) {V : Set X}
    (hV : A.Closed V) : PIso A B {p ∈ G | p.1 ∈ V} where
  finite := h.finite.subset fun _ hp => hp.1
  eq_iff p hp q hq := h.eq_iff p hp.1 q hq.1
  le_iff p hp q hq := h.le_iff p hp.1 q hq.1
  E_iff p hp q hq r hr := h.E_iff p hp.1 q hq.1 r hr.1
  sep p hp q hq hp' hq' hpq := by
    obtain ⟨d, hd, h₁, h₂⟩ := h.sep p hp.1 q hq.1 hp' hq' hpq
    obtain ⟨d', hd', h₃⟩ := hV p.1 hp.2 q.1 hq.2 hp' hq' hpq
    exact ⟨d, ⟨hd, by rwa [h₁.unique hA h₃]⟩, h₁, h₂⟩

theorem Coloured.mono {G G' : Set (X × Y)} (h : Coloured A B G) (hG : G' ⊆ G) :
    Coloured A B G' :=
  fun p hp q hq => h p (hG hp) q (hG hq)

/-- The composition of two relations. -/
def relComp (G : Set (X × Y)) (G' : Set (Y × Z)) : Set (X × Z) :=
  {p | ∃ y, (p.1, y) ∈ G ∧ (y, p.2) ∈ G'}

/-- The composition of two partial isomorphisms. -/
theorem PIso.comp (hB : B.IsSpace) {G : Set (X × Y)} {G' : Set (Y × Z)} (h : PIso A B G)
    (h' : PIso B C G') : PIso A C (relComp G G') where
  finite := by
    refine ((h.finite.prod h'.finite).image fun p => (p.1.1, p.2.2)).subset ?_
    rintro ⟨x, z⟩ ⟨y, hy, hy'⟩
    exact ⟨((x, y), (y, z)), ⟨hy, hy'⟩, rfl⟩
  eq_iff := by
    rintro ⟨x₁, z₁⟩ ⟨y₁, h₁, h₁'⟩ ⟨x₂, z₂⟩ ⟨y₂, h₂, h₂'⟩
    exact (h.eq_iff _ h₁ _ h₂).trans (h'.eq_iff _ h₁' _ h₂')
  le_iff := by
    rintro ⟨x₁, z₁⟩ ⟨y₁, h₁, h₁'⟩ ⟨x₂, z₂⟩ ⟨y₂, h₂, h₂'⟩
    exact (h.le_iff _ h₁ _ h₂).trans (h'.le_iff _ h₁' _ h₂')
  E_iff := by
    rintro ⟨x₁, z₁⟩ ⟨y₁, h₁, h₁'⟩ ⟨x₂, z₂⟩ ⟨y₂, h₂, h₂'⟩ ⟨x₃, z₃⟩ ⟨y₃, h₃, h₃'⟩
    exact (h.E_iff _ h₁ _ h₂ _ h₃).trans (h'.E_iff _ h₁' _ h₂' _ h₃')
  sep := by
    rintro ⟨x₁, z₁⟩ ⟨y₁, h₁, h₁'⟩ ⟨x₂, z₂⟩ ⟨y₂, h₂, h₂'⟩ hx₁ hx₂ hx
    obtain ⟨⟨d, e⟩, hd, hs₁, hs₂⟩ := h.sep _ h₁ _ h₂ hx₁ hx₂ hx
    obtain ⟨⟨e', f⟩, he, hs₃, hs₄⟩ := h'.sep _ h₁' _ h₂'
      (fun hn => hx₁ ((h.le_iff _ h₁ _ h₁).2 hn)) (fun hn => hx₂ ((h.le_iff _ h₂ _ h₂).2 hn))
      fun hn => hx ((h.eq_iff _ h₁ _ h₂).2 hn)
    obtain rfl : e = e' := hs₂.unique hB hs₃
    exact ⟨(d, f), ⟨e, hd, he⟩, hs₁, hs₄⟩

theorem Coloured.comp {G : Set (X × Y)} {G' : Set (Y × Z)} (h : Coloured A B G)
    (h' : Coloured B C G') : Coloured A C (relComp G G') := by
  rintro ⟨x₁, z₁⟩ ⟨y₁, h₁, h₁'⟩ ⟨x₂, z₂⟩ ⟨y₂, h₂, h₂'⟩
  exact (h _ h₁ _ h₂).trans (h' _ h₁' _ h₂')

/-! ### Adding one pair to a partial isomorphism -/

/-- A pair of heights can be added to a partial isomorphism if they compare in the same way with the
heights that occur in it. -/
theorem PIso.insert_height (hA : A.IsSpace) (hB : B.IsSpace) {G : Set (X × Y)} (hG : PIso A B G)
    {b : X} {b' : Y} (hb : A.le b b) (hb' : B.le b' b')
    (h : ∀ p ∈ G, A.le p.1 p.1 → ((A.le p.1 b ↔ B.le p.2 b') ∧ (A.le b p.1 ↔ B.le b' p.2))) :
    PIso A B (insert (b, b') G) := by
  have h₁ : ∀ p ∈ G, (A.le p.1 b ↔ B.le p.2 b') ∧ (A.le b p.1 ↔ B.le b' p.2) := by
    intro p hp
    by_cases hp' : A.le p.1 p.1
    · exact h p hp hp'
    · have hp'' : ¬ B.le p.2 p.2 := fun hn => hp' ((hG.le_iff p hp p hp).2 hn)
      exact ⟨iff_of_false (fun hn => hp' (hA.left hn)) (fun hn => hp'' (hB.left hn)),
        iff_of_false (fun hn => hp' (hA.right hn)) (fun hn => hp'' (hB.right hn))⟩
  refine ⟨hG.finite.insert _, ?_, ?_, ?_, ?_⟩
  · have key : ∀ q ∈ G, (b = q.1 ↔ b' = q.2) := fun q hq => by
      obtain ⟨h₂, h₃⟩ := h₁ q hq
      constructor
      · rintro rfl
        exact hB.antisymm (h₃.1 hb) (h₂.1 hb)
      · rintro rfl
        exact hA.antisymm (h₃.2 hb') (h₂.2 hb')
    rintro p (rfl | hp) q (rfl | hq)
    · simp
    · exact key q hq
    · rw [eq_comm, key p hp, eq_comm]
    · exact hG.eq_iff p hp q hq
  · rintro p (rfl | hp) q (rfl | hq)
    · exact iff_of_true hb hb'
    · exact (h₁ q hq).2
    · exact (h₁ p hp).1
    · exact hG.le_iff p hp q hq
  · rintro p hp q (rfl | hq) r hr
    · exact iff_of_false (fun hn => hA.E_point hn hb) fun hn => hB.E_point hn hb'
    rcases hr with rfl | hr
    · exact iff_of_false (fun hn => hA.E_point' hn hb) fun hn => hB.E_point' hn hb'
    rcases hp with rfl | hp
    swap
    · exact hG.E_iff p hp q hq r hr
    by_cases hq' : A.le q.1 q.1
    · exact iff_of_false (fun hn => hA.E_point hn hq') fun hn =>
        hB.E_point hn ((hG.le_iff q hq q hq).1 hq')
    by_cases hr' : A.le r.1 r.1
    · exact iff_of_false (fun hn => hA.E_point' hn hr') fun hn =>
        hB.E_point' hn ((hG.le_iff r hr r hr).1 hr')
    by_cases hqr : q.1 = r.1
    · rw [← hqr, ← (hG.eq_iff q hq r hr).1 hqr]
      exact iff_of_true (hA.E_refl hb hq')
        (hB.E_refl hb' fun hn => hq' ((hG.le_iff q hq q hq).2 hn))
    · obtain ⟨d, hd, hs, hs'⟩ := hG.sep q hq r hr hq' hr' hqr
      rw [hs.2 b hb, hs'.2 b' hb', (h₁ d hd).1]
  · rintro p (rfl | hp) q (rfl | hq) hp' hq' hpq
    · exact (hpq rfl).elim
    · exact (hp' hb).elim
    · exact (hq' hb).elim
    · obtain ⟨d, hd, hs⟩ := hG.sep p hp q hq hp' hq' hpq
      exact ⟨d, Set.mem_insert_of_mem _ hd, hs⟩

/-- A pair of points can be added to a partial isomorphism if both are near corresponding points
`a`, at corresponding distances `s`. -/
theorem PIso.insert_point (hA : A.IsSpace) (hB : B.IsSpace) {G : Set (X × Y)} (hG : PIso A B G)
    {b : X} {b' : Y} (hb : ¬ A.le b b) (hb' : ¬ B.le b' b') {a s : X × Y} (ha : a ∈ G) (hs : s ∈ G)
    (hap : ¬ A.le a.1 a.1) (h : A.IsSep s.1 b a.1) (h' : B.IsSep s.2 b' a.2)
    (hn : ∀ q ∈ G, ¬ A.E s.1 b q.1) (hn' : ∀ q ∈ G, ¬ B.E s.2 b' q.2) :
    PIso A B (insert (b, b') G) := by
  have hne : ∀ q ∈ G, b ≠ q.1 := fun q hq hbq => hn q hq (hbq ▸ hA.E_refl h.1 hb)
  have hne' : ∀ q ∈ G, b' ≠ q.2 := fun q hq hbq => hn' q hq (hbq ▸ hB.E_refl h'.1 hb')
  have hE : ∀ t ∈ G, ∀ q ∈ G, (A.E t.1 b q.1 ↔ B.E t.2 b' q.2) := fun t ht q hq => by
    rw [h.E_iff_of_near hA (hn q hq), h'.E_iff_of_near hB (hn' q hq), hG.le_iff s hs t ht,
      hG.E_iff t ht a ha q hq]
  have hsep : ∀ q ∈ G, ¬ A.le q.1 q.1 → ∃ d ∈ insert (b, b') G,
      A.IsSep d.1 b q.1 ∧ B.IsSep d.2 b' q.2 := by
    intro q hq hq'
    by_cases haq : a.1 = q.1
    · refine ⟨s, Set.mem_insert_of_mem _ hs, haq ▸ h, ?_⟩
      rw [← (hG.eq_iff a ha q hq).1 haq]
      exact h'
    · obtain ⟨d, hd, hd₁, hd₂⟩ := hG.sep a ha q hq hap hq' haq
      by_cases hsd : A.le s.1 d.1
      · exact ⟨s, Set.mem_insert_of_mem _ hs, h.of_near_of_le hA (hn q hq) hd₁ hsd,
          h'.of_near_of_le hB (hn' q hq) hd₂ ((hG.le_iff s hs d hd).1 hsd)⟩
      · exact ⟨d, Set.mem_insert_of_mem _ hd, h.of_near_of_not_le hA (hn q hq) hd₁ hsd,
          h'.of_near_of_not_le hB (hn' q hq) hd₂ fun hn => hsd ((hG.le_iff s hs d hd).2 hn)⟩
  refine ⟨hG.finite.insert _, ?_, ?_, ?_, ?_⟩
  · rintro p (rfl | hp) q (rfl | hq)
    · simp
    · exact iff_of_false (hne q hq) (hne' q hq)
    · exact iff_of_false (hne p hp).symm (hne' p hp).symm
    · exact hG.eq_iff p hp q hq
  · rintro p (rfl | hp) q (rfl | hq)
    · exact iff_of_false hb hb'
    · exact iff_of_false (fun hn => hb (hA.left hn)) fun hn => hb' (hB.left hn)
    · exact iff_of_false (fun hn => hb (hA.right hn)) fun hn => hb' (hB.right hn)
    · exact hG.le_iff p hp q hq
  · rintro p (rfl | hp) q hq r hr
    · exact iff_of_false (fun hn => hb (hA.E_height hn)) fun hn => hb' (hB.E_height hn)
    rcases hq with rfl | hq <;> rcases hr with rfl | hr
    · exact ⟨fun hn => hB.E_refl ((hG.le_iff p hp p hp).1 (hA.E_height hn)) hb',
        fun hn => hA.E_refl ((hG.le_iff p hp p hp).2 (hB.E_height hn)) hb⟩
    · exact hE p hp r hr
    · exact ⟨fun hn => hB.E_symm ((hE p hp q hq).1 (hA.E_symm hn)),
        fun hn => hA.E_symm ((hE p hp q hq).2 (hB.E_symm hn))⟩
    · exact hG.E_iff p hp q hq r hr
  · rintro p (rfl | hp) q (rfl | hq) hp' hq' hpq
    · exact (hpq rfl).elim
    · exact hsep q hq hq'
    · obtain ⟨d, hd, h₁, h₂⟩ := hsep p hp hp'
      exact ⟨d, hd, h₁.symm hA, h₂.symm hB⟩
    · obtain ⟨d, hd, hs⟩ := hG.sep p hp q hq hp' hq' hpq
      exact ⟨d, Set.mem_insert_of_mem _ hd, hs⟩

/-- A pair of points can be added to a partial isomorphism that contains only heights. -/
theorem PIso.insert_point_of_forall_height (hA : A.IsSpace) (hB : B.IsSpace) {G : Set (X × Y)}
    (hG : PIso A B G) {b : X} {b' : Y} (hb : ¬ A.le b b) (hb' : ¬ B.le b' b')
    (h : ∀ p ∈ G, A.le p.1 p.1) : PIso A B (insert (b, b') G) := by
  have h' : ∀ p ∈ G, B.le p.2 p.2 := fun p hp => (hG.le_iff p hp p hp).1 (h p hp)
  refine ⟨hG.finite.insert _, ?_, ?_, ?_, ?_⟩
  · rintro p (rfl | hp) q (rfl | hq)
    · simp
    · exact iff_of_false (fun hn : b = q.1 => hb (hn ▸ h q hq))
        fun hn : b' = q.2 => hb' (hn ▸ h' q hq)
    · exact iff_of_false (fun hn : p.1 = b => hb (hn ▸ h p hp))
        fun hn : p.2 = b' => hb' (hn ▸ h' p hp)
    · exact hG.eq_iff p hp q hq
  · rintro p (rfl | hp) q (rfl | hq)
    · exact iff_of_false hb hb'
    · exact iff_of_false (fun hn => hb (hA.left hn)) fun hn => hb' (hB.left hn)
    · exact iff_of_false (fun hn => hb (hA.right hn)) fun hn => hb' (hB.right hn)
    · exact hG.le_iff p hp q hq
  · rintro p (rfl | hp) q hq r hr
    · exact iff_of_false (fun hn => hb (hA.E_height hn)) fun hn => hb' (hB.E_height hn)
    rcases hq with rfl | hq
    swap
    · exact iff_of_false (fun hn => hA.E_point hn (h q hq)) fun hn => hB.E_point hn (h' q hq)
    rcases hr with rfl | hr
    · exact iff_of_true (hA.E_refl (h p hp) hb) (hB.E_refl (h' p hp) hb')
    · exact iff_of_false (fun hn => hA.E_point' hn (h r hr)) fun hn => hB.E_point' hn (h' r hr)
  · rintro p (rfl | hp) q (rfl | hq) hp' hq' hpq
    · exact (hpq rfl).elim
    · exact (hq' (h q hq)).elim
    · exact (hp' (h p hp)).elim
    · exact (hp' (h p hp)).elim

theorem Coloured.insert (hA : A.IsSpace) (hB : B.IsSpace) {G : Set (X × Y)} (hG : Coloured A B G)
    {b : X} {b' : Y} (h₁ : ∀ q ∈ G, (A.R b q.1 ↔ B.R b' q.2))
    (h₂ : ∀ q ∈ G, (A.R q.1 b ↔ B.R q.2 b')) : Coloured A B (insert (b, b') G) := by
  rintro p (rfl | hp) q (rfl | hq)
  · exact iff_of_false (fun hn => hA.R_point hn (hA.R_height hn))
      fun hn => hB.R_point hn (hB.R_height hn)
  · exact h₁ q hq
  · exact h₂ p hp
  · exact hG p hp q hq

/-! ### The back-and-forth step -/

/-- The back-and-forth step for a height. -/
theorem PIso.exists_insert_height (hA : A.IsSpace) (hB : B.IsSpace) (hB' : B.IsGeneric)
    {G : Set (X × Y)} (hG : PIso A B G) {b : X} (hb : A.le b b) : ∃ b',
      PIso A B (insert (b, b') G) ∧ (Coloured A B G → Coloured A B (insert (b, b') G)) := by
  by_cases hbG : ∃ b', (b, b') ∈ G
  · obtain ⟨b', hb'⟩ := hbG
    refine ⟨b', ?_⟩
    rw [Set.insert_eq_of_mem hb']
    exact ⟨hG, id⟩
  have hne : ∀ p ∈ G, p.1 ≠ b := fun p hp hpb => hbG ⟨p.2, hpb ▸ hp⟩
  have hfin : ∀ S : X × Y → Prop, (Prod.snd '' {p ∈ G | S p}).Finite := fun S =>
    (hG.finite.sep S).image _
  obtain ⟨t, ht, h₁, h₂, hP, hQ⟩ := hB'.exists_height (Prod.snd '' {p ∈ G | A.le p.1 b})
    (Prod.snd '' {p ∈ G | A.le b p.1}) (Prod.snd '' {p ∈ G | A.R p.1 b})
    (Prod.snd '' {p ∈ G | ¬ A.le p.1 p.1 ∧ ¬ A.R p.1 b}) (hfin _) (hfin _) (hfin _) (hfin _)
    (by rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩; exact (hG.le_iff p hp p hp).1 (hA.left hpb))
    (by rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩; exact (hG.le_iff p hp p hp).1 (hA.right hpb))
    (by
      rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩ _ ⟨q, ⟨hq, hqb⟩, rfl⟩ hqp
      exact hne p hp (hA.antisymm hpb (hA.trans hqb ((hG.le_iff q hq p hp).2 hqp))))
    (by
      rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩ hp'
      exact hA.R_point hpb ((hG.le_iff p hp p hp).2 hp'))
    (by
      rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩ _ ⟨q, ⟨hq, hq', hqb⟩, rfl⟩
      obtain ⟨d, hd, hs, hs'⟩ := hG.sep p hp q hq (hA.R_point hpb) hq' fun h => hqb (h ▸ hpb)
      refine ⟨d.2, ⟨d, ⟨hd, by_contra fun hn => ?_⟩, rfl⟩, fun hE => (hs'.2 _ hs'.1).1 hE hs'.1⟩
      exact hqb (hA.R_congr ((hs.2 b hb).2 hn) hpb))
  refine ⟨t, hG.insert_height hA hB hb ht fun p hp hp' => ?_, fun hc => hc.insert hA hB ?_ ?_⟩
  · by_cases hpb : A.le p.1 b
    · have h₃ : ¬ B.le t p.2 := h₁ _ ⟨p, ⟨hp, hpb⟩, rfl⟩
      exact ⟨iff_of_true hpb ((hB.total ht ((hG.le_iff p hp p hp).1 hp')).resolve_left h₃),
        iff_of_false (fun hn => hne p hp (hA.antisymm hpb hn)) h₃⟩
    · have hbp : A.le b p.1 := (hA.total hb hp').resolve_right hpb
      have h₃ : ¬ B.le p.2 t := h₂ _ ⟨p, ⟨hp, hbp⟩, rfl⟩
      exact ⟨iff_of_false hpb h₃,
        iff_of_true hbp ((hB.total ht ((hG.le_iff p hp p hp).1 hp')).resolve_right h₃)⟩
  · exact fun q hq => iff_of_false (fun hn => hA.R_point hn hb) fun hn => hB.R_point hn ht
  · intro q hq
    by_cases hq' : A.R q.1 b
    · exact iff_of_true hq' (hP _ ⟨q, ⟨hq, hq'⟩, rfl⟩)
    refine iff_of_false hq' ?_
    by_cases hq'' : A.le q.1 q.1
    · exact fun hn => hB.R_point hn ((hG.le_iff q hq q hq).1 hq'')
    · exact hQ _ ⟨q, ⟨hq, hq'', hq'⟩, rfl⟩

/-- **Back and forth.** A finite partial isomorphism from a space to a generic space can be extended
to every element `b` of the first space. If it preserves colours, then so does the extension. -/
theorem PIso.forth (hA : A.IsSpace) (hB : B.IsSpace) (hB' : B.IsGeneric) {G : Set (X × Y)}
    (hG : PIso A B G) (b : X) :
    ∃ G', G ⊆ G' ∧ PIso A B G' ∧ (Coloured A B G → Coloured A B G') ∧ ∃ b', (b, b') ∈ G' := by
  by_cases hbG : ∃ b', (b, b') ∈ G
  · exact ⟨G, subset_rfl, hG, id, hbG⟩
  by_cases hb : A.le b b
  · obtain ⟨b', h, h'⟩ := hG.exists_insert_height hA hB hB' hb
    exact ⟨_, Set.subset_insert _ _, h, h', b', Set.mem_insert _ _⟩
  -- `b` is a new point
  have hfin : ∀ {G : Set (X × Y)}, G.Finite → ∀ S : X × Y → Prop,
      (Prod.snd '' {p ∈ G | S p}).Finite := fun hG S => (hG.sep S).image _
  by_cases hpt : ∀ p ∈ G, A.le p.1 p.1
  · -- there are only heights in `G`
    have hpt' : ∀ p ∈ G, B.le p.2 p.2 := fun p hp => (hG.le_iff p hp p hp).1 (hpt p hp)
    obtain ⟨a', ha'⟩ := hB'.exists_point
    obtain ⟨s', hs', -, hs'', -⟩ := hB'.exists_height ∅ (Prod.snd '' G) ∅ ∅ Set.finite_empty
      (hG.finite.image _) Set.finite_empty Set.finite_empty (by simp)
      (by rintro _ ⟨p, hp, rfl⟩; exact hpt' p hp) (by simp) (by simp) (by simp)
    have hs : ∀ p ∈ G, B.le s' p.2 := fun p hp =>
      (hB.total hs' (hpt' p hp)).resolve_right (hs'' _ ⟨p, hp, rfl⟩)
    obtain ⟨w, hw, -, -, h₁, h₂⟩ := hB'.exists_near a' s' ha' hs' ∅
      (Prod.snd '' {p ∈ G | A.R b p.1}) (Prod.snd '' {p ∈ G | ¬ A.R b p.1}) Set.finite_empty
      (hfin hG.finite _) (hfin hG.finite _) (by rintro _ ⟨p, hp, rfl⟩; exact hs p hp.1)
      (by rintro _ ⟨p, hp, rfl⟩; exact hs p hp.1) (by
        rw [Set.disjoint_left]
        rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩ ⟨q, ⟨hq, hqb⟩, hqp⟩
        exact hqb ((hG.eq_iff q hq p hp).2 hqp ▸ hpb))
    refine ⟨insert (b, w) G, Set.subset_insert _ _,
      hG.insert_point_of_forall_height hA hB hb hw hpt, fun hc => hc.insert hA hB ?_ ?_, w,
      Set.mem_insert _ _⟩
    · intro q hq
      by_cases hq' : A.R b q.1
      · exact iff_of_true hq' (h₁ _ ⟨q, ⟨hq, hq'⟩, rfl⟩)
      · exact iff_of_false hq' (h₂ _ ⟨q, ⟨hq, hq'⟩, rfl⟩)
    · exact fun q hq => iff_of_false (fun hn => hb (hA.R_height hn)) fun hn => hw (hB.R_height hn)
  · -- there is a point in `G`
    push Not at hpt
    obtain ⟨p₀, hp₀, hp₀'⟩ := hpt
    obtain ⟨_, ⟨a, ⟨ha, hap⟩, rfl⟩, s, hs, hn⟩ :=
      hA.exists_nearest (F := Prod.fst '' {p ∈ G | ¬ A.le p.1 p.1}) (b := b)
        ((hG.finite.sep _).image _) ⟨_, p₀, ⟨hp₀, hp₀'⟩, rfl⟩
        (by rintro _ ⟨p, hp, rfl⟩; exact hp.2) hb
        (by rintro ⟨p, hp, rfl⟩; exact hbG ⟨p.2, hp.1⟩)
    obtain ⟨s', hG₁, hc₁⟩ := hG.exists_insert_height hA hB hB' hs.1
    have hsG : (s, s') ∈ insert (s, s') G := Set.mem_insert _ _
    have haG : a ∈ insert (s, s') G := Set.mem_insert_of_mem _ ha
    have hn₁ : ∀ q ∈ insert (s, s') G, ¬ A.E s b q.1 := by
      rintro q (rfl | hq) hE
      · exact hA.E_point' hE hs.1
      · exact hn q.1 ⟨q, ⟨hq, hA.E_point' hE⟩, rfl⟩ hE
    have hGG : G ⊆ insert (s, s') G := Set.subset_insert _ _
    generalize insert (s, s') G = G₁ at hG₁ hc₁ hsG haG hn₁ hGG
    have hs' : B.le s' s' := (hG₁.le_iff _ hsG _ hsG).1 hs.1
    obtain ⟨w, hw, hwa, hwF, h₁, h₂⟩ := hB'.exists_near a.2 s'
      (fun hn => hap ((hG₁.le_iff _ haG _ haG).2 hn)) hs' (Prod.snd '' G₁)
      (Prod.snd '' {p ∈ G₁ | A.le s p.1 ∧ A.R b p.1})
      (Prod.snd '' {p ∈ G₁ | A.le s p.1 ∧ ¬ A.R b p.1}) (hG₁.finite.image _)
      (hfin hG₁.finite _) (hfin hG₁.finite _)
      (by rintro _ ⟨p, hp, rfl⟩; exact (hG₁.le_iff _ hsG _ hp.1).1 hp.2.1)
      (by rintro _ ⟨p, hp, rfl⟩; exact (hG₁.le_iff _ hsG _ hp.1).1 hp.2.1) (by
        rw [Set.disjoint_left]
        rintro _ ⟨p, ⟨hp, -, hpb⟩, rfl⟩ ⟨q, ⟨hq, -, hqb⟩, hqp⟩
        exact hqb ((hG₁.eq_iff q hq p hp).2 hqp ▸ hpb))
    have hwn : ∀ q ∈ G₁, ¬ B.E s' w q.2 := fun q hq => hwF _ ⟨q, hq, rfl⟩
    have hsw : B.IsSep s' w a.2 := hB.isSep_of_near hs' hwa (hwn a haG)
    refine ⟨insert (b, w) G₁, hGG.trans (Set.subset_insert _ _),
      hG₁.insert_point hA hB hb hw haG hsG hap hs hsw hn₁ hwn,
      fun hc => (hc₁ hc).insert hA hB ?_ ?_, w, Set.mem_insert _ _⟩
    · intro q hq
      by_cases hq' : A.le q.1 q.1
      swap
      · exact iff_of_false (fun hn => hq' (hA.R_height hn)) fun hn =>
          hq' ((hG₁.le_iff q hq q hq).2 (hB.R_height hn))
      have hq'' := (hG₁.le_iff q hq q hq).1 hq'
      by_cases hsq : A.le s q.1
      · by_cases hqb : A.R b q.1
        · exact iff_of_true hqb (h₁ _ ⟨q, ⟨hq, hsq, hqb⟩, rfl⟩)
        · exact iff_of_false hqb (h₂ _ ⟨q, ⟨hq, hsq, hqb⟩, rfl⟩)
      · have hE : A.E q.1 b a.1 := (hs.2 _ hq').2 hsq
        have hE' : B.E q.2 w a.2 := hwa _ hq'' fun hn => hsq ((hG₁.le_iff _ hsG q hq).2 hn)
        have hR := hc₁ hc a haG q hq
        exact ⟨fun hn => hB.R_congr (hB.E_symm hE') (hR.1 (hA.R_congr hE hn)),
          fun hn => hA.R_congr (hA.E_symm hE) (hR.2 (hB.R_congr hE' hn))⟩
    · exact fun q hq => iff_of_false (fun hn => hb (hA.R_height hn)) fun hn => hw (hB.R_height hn)

/-- Back and forth for the elements of a finite set. -/
theorem PIso.forth_set (hA : A.IsSpace) (hB : B.IsSpace) (hB' : B.IsGeneric) {G : Set (X × Y)}
    (hG : PIso A B G) {S : Set X} (hS : S.Finite) : ∃ G', G ⊆ G' ∧ PIso A B G' ∧
      (Coloured A B G → Coloured A B G') ∧ ∀ x ∈ S, ∃ y, (x, y) ∈ G' := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨G, subset_rfl, hG, id, by simp⟩
  | @insert x S _ _ ih =>
    obtain ⟨G₁, h₁, hG₁, hc₁, hS⟩ := ih
    obtain ⟨G₂, h₂, hG₂, hc₂, hx⟩ := hG₁.forth hA hB hB' x
    refine ⟨G₂, h₁.trans h₂, hG₂, fun hc => hc₂ (hc₁ hc), ?_⟩
    rintro y (rfl | hy)
    · exact hx
    · exact (hS y hy).imp fun _ h => h₂ h

/-- Back and forth for a finite tuple. -/
theorem PIso.forth_tuple (hA : A.IsSpace) (hB : B.IsSpace) (hB' : B.IsGeneric) {G : Set (X × Y)}
    (hG : PIso A B G) {n : ℕ} (b : Fin n → X) : ∃ G', G ⊆ G' ∧ PIso A B G' ∧
      (Coloured A B G → Coloured A B G') ∧ ∃ b' : Fin n → Y, ∀ i, (b i, b' i) ∈ G' := by
  obtain ⟨G', h, hG', hc, hS⟩ := hG.forth_set hA hB hB' (Set.finite_range b)
  choose b' hb' using fun i => hS (b i) (Set.mem_range_self i)
  exact ⟨G', h, hG', hc, b', hb'⟩

/-! ### Three consequences in a generic space -/

section Generic

variable {z t₀ : X}

/-- There is a height above any finite set of heights. -/
theorem IsGeneric.exists_height_above (hA' : A.IsGeneric) (F : Finset X) :
    ∃ t, A.le t t ∧ ∀ x ∈ F, A.le x x → ¬ A.le t x := by
  obtain ⟨t, ht, h, -⟩ := hA'.exists_height {x ∈ F | A.le x x} ∅ ∅ ∅
    (F.finite_toSet.sep _) Set.finite_empty Set.finite_empty Set.finite_empty (fun _ hs => hs.2)
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨t, ht, fun x hx hx' => h x ⟨hx, hx'⟩⟩

/-- Let `F` be a finite set that does not contain the point `z`. In every ball around `z` there is
another point `v` that is connected with the same colours and distances to the elements of `F`. -/
theorem IsSpace.exists_twin (hA : A.IsSpace) (hA' : A.IsGeneric) (hz : ¬ A.le z z) (F : Finset X)
    (hzF : z ∉ F) (ht₀ : A.le t₀ t₀) : ∃ v, v ≠ z ∧ ¬ A.le v v ∧ A.E t₀ v z ∧
      ∃ G, PIso A A G ∧ Coloured A A G ∧ (z, v) ∈ G ∧ ∀ x ∈ F, (x, x) ∈ G := by
  classical
  obtain ⟨V, hFV, hV, -, -⟩ := hA.exists_closed (insert z (insert t₀ F))
  have hzV : z ∈ V := hFV (by simp)
  have ht₀V : t₀ ∈ V := hFV (by simp)
  obtain ⟨t, ht, htV⟩ := hA'.exists_height_above V
  obtain ⟨v, hv, hvz, hvz', -⟩ := hA'.exists_near z t hz ht {z} ∅ ∅ (Set.finite_singleton z)
    Set.finite_empty Set.finite_empty (by simp) (by simp) (by simp)
  have hE : ∀ r ∈ V, A.le r r → A.E r v z := fun r hr hr' => hvz r hr' (htV r hr hr')
  have hW : A.Closed ((V : Set X) \ {z}) := by
    intro u hu w hw hup hwp huw
    obtain ⟨d, hd, hs⟩ := hV u hu.1 w hw.1 hup hwp huw
    exact ⟨d, ⟨hd, fun h => hz (Set.mem_singleton_iff.1 h ▸ hs.1)⟩, hs⟩
  have hWfin : ((V : Set X) \ {z}).Finite := V.finite_toSet.sdiff
  refine ⟨v, fun h => hvz' z rfl (h ▸ hA.E_refl ht hv), hv, hE t₀ ht₀V ht₀,
    insert (z, v) (diag ((V : Set X) \ {z})), ?_, (Coloured.diag _).insert hA hA ?_ ?_,
    Set.mem_insert _ _, fun x hx => Set.mem_insert_of_mem _ (mem_diag
      ⟨hFV (by simp [hx]), fun h => hzF (Set.mem_singleton_iff.1 h ▸ hx)⟩)⟩
  · by_cases hpt : ∀ p ∈ diag ((V : Set X) \ {z}), A.le p.1 p.1
    · exact (PIso.diag hWfin hW).insert_point_of_forall_height hA hA hz hv hpt
    push Not at hpt
    obtain ⟨_, ⟨a₀, ha₀, rfl⟩, ha₀'⟩ := hpt
    obtain ⟨a, ⟨ha, hap⟩, s, hs, hn⟩ :=
      hA.exists_nearest (F := {a ∈ (V : Set X) \ {z} | ¬ A.le a a}) (b := z) (hWfin.sep _)
        ⟨a₀, ha₀, ha₀'⟩ (fun _ h => h.2) hz fun h => h.1.2 rfl
    obtain ⟨s', hs', hss'⟩ := hV z hzV a ha.1 hz hap fun h => ha.2 h.symm
    obtain rfl := hs.unique hA hss'
    have hsv : A.E s v z := hE s hs' hs.1
    have hn₁ : ∀ q ∈ diag ((V : Set X) \ {z}), ¬ A.E s z q.1 := by
      rintro _ ⟨q, hq, rfl⟩ hE
      exact hn q ⟨hq, hA.E_point' hE⟩ hE
    have hn₂ : ∀ q ∈ diag ((V : Set X) \ {z}), ¬ A.E s v q.2 := by
      rintro _ ⟨q, hq, rfl⟩ hE
      exact hn₁ (q, q) (mem_diag hq) (hA.E_trans (hA.E_symm hsv) hE)
    refine (PIso.diag hWfin hW).insert_point hA hA hz hv (a := (a, a)) (s := (s, s)) (mem_diag ha)
      (mem_diag ⟨hs', fun h => hz (Set.mem_singleton_iff.1 h ▸ hs.1)⟩) hap hs ?_ hn₁ hn₂
    refine hA.isSep_of_near hs.1 (fun r hr hsr => ?_) (hn₂ (a, a) (mem_diag ha))
    exact hA.E_trans (hA.E_mono ((hA.total hs.1 hr).resolve_left hsr) hsv) ((hs.2 r hr).2 hsr)
  · rintro _ ⟨r, hr, rfl⟩
    by_cases hr' : A.le r r
    · exact ⟨hA.R_congr (hA.E_symm (hE r hr.1 hr')), hA.R_congr (hE r hr.1 hr')⟩
    · exact iff_of_false (fun hn => hr' (hA.R_height hn)) fun hn => hr' (hA.R_height hn)
  · exact fun q _ => iff_of_false (fun hn => hz (hA.R_height hn)) fun hn => hv (hA.R_height hn)

/-- Let `F` be a finite set that does not contain the point `z`. There is a height `t` above the
heights in `F` such that the balls of height `t` around the points of `F` are not red, and the ball
of height `t` around `z` has the prescribed colour. -/
theorem IsSpace.exists_cofinal_height (hA : A.IsSpace) (hA' : A.IsGeneric) (hz : ¬ A.le z z)
    (F : Finset X) (hzF : z ∉ F) (ε : Prop) : ∃ t, A.le t t ∧ (∀ x ∈ F, A.le x x → ¬ A.le t x) ∧
      (∀ x ∈ F, ¬ A.R x t) ∧ (A.R z t ↔ ε) := by
  classical
  obtain ⟨V, hFV, hV, -, -⟩ := hA.exists_closed (insert z F)
  have hzV : z ∈ V := hFV (by simp)
  have hΛ : ∀ q ∈ F, ¬ A.le q q → ∃ s ∈ {x ∈ (V : Set X) | A.le x x}, ¬ A.E s z q := by
    intro q hq hq'
    obtain ⟨d, hd, hs⟩ := hV z hzV q (hFV (by simp [hq])) hz hq' fun h => hzF (h ▸ hq)
    exact ⟨d, ⟨hd, hs.1⟩, fun hE => (hs.2 d hs.1).1 hE hs.1⟩
  have key : ∃ t, A.le t t ∧ (∀ s ∈ {x ∈ (V : Set X) | A.le x x}, ¬ A.le t s) ∧
      (∀ x ∈ F, ¬ A.le x x → ¬ A.R x t) ∧ (A.R z t ↔ ε) := by
    by_cases hε : ε
    · obtain ⟨t, ht, h₁, -, h₂, h₃⟩ := hA'.exists_height {x ∈ (V : Set X) | A.le x x} ∅ {z}
        {x ∈ (F : Set X) | ¬ A.le x x} (V.finite_toSet.sep _) Set.finite_empty
        (Set.finite_singleton z) (F.finite_toSet.sep _) (fun _ h => h.2) (by simp) (by simp)
        (by simpa using hz) (by rintro _ rfl q hq; exact hΛ q hq.1 hq.2)
      exact ⟨t, ht, h₁, fun x hx hx' => h₃ x ⟨hx, hx'⟩, iff_of_true (h₂ z rfl) hε⟩
    · obtain ⟨t, ht, h₁, -, -, h₃⟩ := hA'.exists_height {x ∈ (V : Set X) | A.le x x} ∅ ∅
        (insert z {x ∈ (F : Set X) | ¬ A.le x x}) (V.finite_toSet.sep _) Set.finite_empty
        Set.finite_empty ((F.finite_toSet.sep _).insert z) (fun _ h => h.2) (by simp) (by simp)
        (by simp) (by simp)
      exact ⟨t, ht, h₁, fun x hx hx' => h₃ x (Set.mem_insert_of_mem _ ⟨hx, hx'⟩),
        iff_of_false (h₃ z (Set.mem_insert _ _)) hε⟩
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := key
  refine ⟨t, ht, fun x hx hx' => h₁ x ⟨hFV (by simp [hx]), hx'⟩, fun x hx => ?_, h₃⟩
  by_cases hx' : A.le x x
  · exact fun hn => hA.R_point hn hx'
  · exact h₂ x hx hx'

/-- Let `z` be a point. There are a height `e` above any given finite set of heights and another
point `y` in the ball of height `e` around `z`. -/
theorem IsSpace.exists_cofinal_pair (hA : A.IsSpace) (hA' : A.IsGeneric) (hz : ¬ A.le z z)
    (F : Finset X) : ∃ y e, y ≠ z ∧ A.le e e ∧ (∀ x ∈ F, A.le x x → ¬ A.le e x) ∧ A.E e y z := by
  obtain ⟨e, he, heF⟩ := hA'.exists_height_above F
  obtain ⟨v, hvz, -, hE, -⟩ := hA.exists_twin hA' hz ∅ (by simp) he
  exact ⟨v, e, hvz, he, heF, hE⟩

end Generic

end Space

end P0045
