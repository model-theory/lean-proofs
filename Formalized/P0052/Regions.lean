module

public import Formalized.P0052.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
import Formalized.Common.EncardUnion
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# P0052: regions in a forest

This is the first part of Section 3 of the paper. Let `β` be a set with a partial order in which the
elements above a given element form a chain, for example a directed family of nonempty sets with the
inclusion. A *region* (`P0052.region`) consists of all elements below its top that are not below one
of its finitely many holes. In `P0052.ChoiceData` a family of regions with at most `K` holes is
given, together with functions on the sets of components inside of these regions.

* If finitely many regions have a common element, then at most `1 + K * 2 ^ K` of them have the same
  union (`P0052.ChoiceData.cover_of_common`). This is Lemma 3.3 (i) of the paper.
* If finitely many regions meet a region `s`, then their union is covered by the region `s` and by
  at most `(K + 1) * (1 + K * 2 ^ K)` of them (`P0052.ChoiceData.cover_of_meeting`). This is
  Lemma 3.3 (ii) of the paper.
* For any two indices `s` and `t` such that the top of the region `s` belongs to the region `t`,
  there is a set `P0052.ChoiceData.window A H s t` that contains both regions. For fixed `s` these
  sets form a chain, and also for fixed `t`. Two functions that agree with all given functions up to
  boundedly many exceptions differ only at boundedly many components that meet the window
  (`P0052.ChoiceData.encard_ne_window_le`).

The windows are defined almost as in Section 3.3 of the paper. They are intersections of two sets.
The first one (`P0052.ChoiceData.down`) is the set `V_s` of the paper. The second one
(`P0052.ChoiceData.up`) contains the set `V'_t` of the paper and can be larger. Therefore the window
contains the region `s`, too. In the paper, a window consists of the components that meet the
intersection. Every finite subset of a window is covered by boundedly many regions
(`P0052.ChoiceData.exists_cover_window`).
-/

@[expose] public section

namespace P0052

/-- The data for the invariant choice. The elements of the forest `β` stand for balls, and `comp x`
stands for the component of the ball `x`. For every index `s` there are a region with the top `A s`
and the holes `H s`, a set `U s` of components, and a function `r s` on `U s`. All elements of the
components in `U s` belong to the region, and at most `K` of the components that meet the region do
not belong to `U s`. Any two of the functions agree up to `N` exceptions. -/
structure ChoiceData {β Λ S Ω : Type*} [PartialOrder β] (comp : β → Λ) (A : S → β)
    (H : S → Finset β) (U : S → Set Λ) (r : S → Λ → Ω) (K N : ℕ) : Prop where
  tree : ∀ x y z : β, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y
  card_le : ∀ s, (H s).card ≤ K
  lt_top : ∀ s, ∀ h ∈ H s, h < A s
  subset_range : ∀ s, U s ⊆ Set.range comp
  mem_region : ∀ s x, comp x ∈ U s → x ∈ region (A s) (H s)
  encard_diff_le : ∀ s, (comp '' region (A s) (H s) \ U s).encard ≤ K
  encard_ne_le : ∀ s t, {l | l ∈ U s ∧ l ∈ U t ∧ r s l ≠ r t l}.encard ≤ N

namespace ChoiceData

variable {β Λ S Ω : Type*} [PartialOrder β] {comp : β → Λ} {A : S → β} {H : S → Finset β}
  {U : S → Set Λ} {r : S → Λ → Ω} {K N : ℕ} (D : ChoiceData comp A H U r K N)

/-! ### Regions that meet each other -/

theorem mem_region_of_le {s : S} {X Y : β} (hX : X ∈ region (A s) (H s)) (hXY : X ≤ Y)
    (hY : Y ≤ A s) : Y ∈ region (A s) (H s) :=
  ⟨hY, fun h hh hYh => hX.2 h hh (hXY.trans hYh)⟩

include D

theorem top_mem (s : S) : A s ∈ region (A s) (H s) :=
  ⟨le_rfl, fun h hh hle => (D.lt_top s h hh).not_ge hle⟩

/-- The sets of all elements below a given element form a directed family. -/
theorem isDirected_range_Iic : P0077.IsDirected (Set.range (Set.Iic : β → Set β)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  by_cases h : Disjoint (Set.Iic x) (Set.Iic y)
  · exact .inr (.inr h)
  · obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.1 h
    exact (D.tree z x y hzx hzy).imp Set.Iic_subset_Iic.2 fun h => .inl (Set.Iic_subset_Iic.2 h)

/-- If finitely many regions have a common element, then boundedly many of them have the same
union. -/
theorem cover_of_common {X : β} (S₀ : Finset S) (hX : ∀ s ∈ S₀, X ∈ region (A s) (H s)) :
    ∃ S₁ ⊆ S₀, S₁.card ≤ 1 + K * 2 ^ K ∧
      ∀ s ∈ S₀, ∀ Y ∈ region (A s) (H s), ∃ t ∈ S₁, Y ∈ region (A t) (H t) := by
  classical
  rcases S₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, by simp⟩
  -- The tops of the regions form a chain. Let `s₀` be an index with the largest top.
  obtain ⟨s₀, hs₀, hmax⟩ : ∃ s₀ ∈ S₀, ∀ s ∈ S₀, A s ≤ A s₀ := by
    obtain ⟨s₀, hs₀, hmax⟩ := S₀.exists_maximalFor A hne
    refine ⟨s₀, hs₀, fun s hs => ?_⟩
    exact (D.tree X (A s) (A s₀) (hX s hs).1 (hX s₀ hs₀).1).elim id fun h => hmax hs h
  -- For every hole `h` of this region we choose as few regions as possible that cover all elements
  -- below `h` of the union.
  have key (h : β) (hh : h ∈ H s₀) : ∃ T ⊆ S₀, T.card ≤ 2 ^ K ∧
      ∀ s ∈ S₀, ∀ Y ∈ region (A s) (H s), Y ≤ h → ∃ t ∈ T, Y ∈ region (A t) (H t) := by
    have hex : ∃ n, ∃ T ⊆ S₀, T.card = n ∧
        ∀ s ∈ S₀, ∀ Y ∈ region (A s) (H s), Y ≤ h → ∃ t ∈ T, Y ∈ region (A t) (H t) :=
      ⟨_, S₀, subset_rfl, rfl, fun s hs Y hY _ => ⟨s, hs, hY⟩⟩
    obtain ⟨T, hTS, hTcard, hT⟩ := Nat.find_spec hex
    refine ⟨T, hTS, ?_, hT⟩
    -- For every `t` in `T` there is an element `Y t` below `h` that lies in no other region.
    have hY : ∀ t ∈ T, ∃ Y, Y ≤ h ∧ ∀ t' ∈ T, Y ∈ region (A t') (H t') ↔ t' = t := by
      intro t ht
      by_contra! hcon
      refine Nat.find_min hex (m := (T.erase t).card) ?_ ⟨T.erase t, (T.erase_subset t).trans hTS,
        rfl, fun s hs Y hY hYh => ?_⟩
      · rw [← hTcard]
        exact Finset.card_erase_lt_of_mem ht
      · obtain ⟨t₁, ht₁, hYt₁⟩ := hT s hs Y hY hYh
        by_cases h₁ : t₁ = t
        · subst h₁
          obtain ⟨t', ht', h'⟩ := hcon Y hYh
          rcases h' with ⟨h₂, h₃⟩ | ⟨h₂, h₃⟩
          · exact ⟨t', Finset.mem_erase.2 ⟨h₃, ht'⟩, h₂⟩
          · exact absurd (h₃ ▸ hYt₁) h₂
        · exact ⟨t₁, Finset.mem_erase.2 ⟨h₁, ht₁⟩, hYt₁⟩
    have : Nonempty β := ⟨h⟩
    choose! Y hYh hY using hY
    refine P0077.card_le_two_pow_of_cover D.isDirected_range_Iic Y K T
      (fun t => (H t).image Set.Iic) (fun t _ => by simp)
      (fun t _ => Finset.card_image_le.trans (D.card_le t)) (fun t ht B hB => ?_)
      fun t ht t' ht' hne => ?_
    · obtain ⟨h', hh', rfl⟩ := Finset.mem_image.1 hB
      exact ((hY t ht t ht).2 rfl).2 h' hh'
    · -- The hole `h` lies below the top of the region `t`, because `X` is not below `h`.
      have hYt := (hY t ht t ht).2 rfl
      have hht : h ≤ A t := (D.tree _ _ _ (hYh t ht) hYt.1).resolve_right fun hle =>
        (hX s₀ hs₀).2 h hh ((hX t (hTS ht)).1.trans hle)
      have hnot : Y t' ∉ region (A t) (H t) := fun h' => hne ((hY t' ht' t ht).1 h').symm
      obtain ⟨h', hh', hle⟩ : ∃ h' ∈ H t, Y t' ≤ h' := by
        by_contra! hcon
        exact hnot ⟨(hYh t' ht').trans hht, hcon⟩
      exact ⟨Set.Iic h', Finset.mem_image_of_mem _ hh', hle⟩
  choose! T hTS hTcard hT using key
  refine ⟨insert s₀ ((H s₀).biUnion T), ?_, ?_, fun s hs Y hY => ?_⟩
  · exact Finset.insert_subset hs₀ (Finset.biUnion_subset.2 hTS)
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm]
    gcongr
    exact (Finset.card_biUnion_le_card_mul _ _ _ hTcard).trans
      (Nat.mul_le_mul_right _ (D.card_le s₀))
  · by_cases hY₀ : Y ∈ region (A s₀) (H s₀)
    · exact ⟨s₀, Finset.mem_insert_self _ _, hY₀⟩
    · obtain ⟨h, hh, hYh⟩ : ∃ h ∈ H s₀, Y ≤ h := by
        by_contra! hcon
        exact hY₀ ⟨hY.1.trans (hmax s hs), hcon⟩
      obtain ⟨t, ht, hYt⟩ := hT h hh s hs Y hY hYh
      exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨h, hh, ht⟩), hYt⟩

/-- Let finitely many regions meet the region `s`. Then boundedly many of them, together with the
region `s`, cover their union. -/
theorem cover_of_meeting (s : S) (S₀ : Finset S)
    (hS₀ : ∀ t ∈ S₀, (region (A s) (H s) ∩ region (A t) (H t)).Nonempty) :
    ∃ S₁ ⊆ S₀, S₁.card ≤ (K + 1) * (1 + K * 2 ^ K) ∧ ∀ t ∈ S₀, ∀ Y ∈ region (A t) (H t),
      Y ∈ region (A s) (H s) ∨ ∃ t' ∈ S₁, Y ∈ region (A t') (H t') := by
  classical
  -- A region that is not contained in the region `s` contains the top or a hole of this region.
  have key (t : S) (ht : t ∈ S₀) (Y : β) (hY : Y ∈ region (A t) (H t))
      (hYs : Y ∉ region (A s) (H s)) : ∃ X ∈ insert (A s) (H s), X ∈ region (A t) (H t) := by
    obtain ⟨Z, hZs, hZt⟩ := hS₀ t ht
    rcases D.tree Z (A s) (A t) hZs.1 hZt.1 with hle | hle
    · exact ⟨A s, Finset.mem_insert_self _ _, mem_region_of_le hZt hZs.1 hle⟩
    · obtain ⟨h, hh, hYh⟩ : ∃ h ∈ H s, Y ≤ h := by
        by_contra! hcon
        exact hYs ⟨hY.1.trans hle, hcon⟩
      refine ⟨h, Finset.mem_insert_of_mem hh, mem_region_of_le hY hYh ?_⟩
      exact (D.tree Y h (A t) hYh hY.1).resolve_right fun h' => hZs.2 h hh (hZt.1.trans h')
  choose T hTS hTcard hT using fun X : β =>
    D.cover_of_common (X := X) (S₀.filter fun t => X ∈ region (A t) (H t))
      fun t ht => (Finset.mem_filter.1 ht).2
  refine ⟨(insert (A s) (H s)).biUnion T, ?_, ?_, fun t ht Y hY => ?_⟩
  · exact Finset.biUnion_subset.2 fun X _ => (hTS X).trans (Finset.filter_subset _ _)
  · refine (Finset.card_biUnion_le_card_mul _ _ _ fun X _ => hTcard X).trans ?_
    gcongr
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (D.card_le s) 1)
  · rw [or_iff_not_imp_left]
    intro hYs
    obtain ⟨X, hX, hXt⟩ := key t ht Y hY hYs
    obtain ⟨t', ht', hYt'⟩ := hT X t (Finset.mem_filter.2 ⟨ht, hXt⟩) Y hY
    exact ⟨t', Finset.mem_biUnion.2 ⟨X, hX, ht'⟩, hYt'⟩

omit D

/-! ### Pairs of indices -/

/-- All elements below the top of a region that contains the top of the region `s`. -/
def down (A : S → β) (H : S → Finset β) (s : S) : Set β :=
  {Z | ∃ r, A s ∈ region (A r) (H r) ∧ Z ≤ A r}

/-- All elements of regions that meet a region `r₂` with `A t ≤ A r₂`. -/
def up (A : S → β) (H : S → Finset β) (t : S) : Set β :=
  {Z | ∃ r₁ r₂, Z ∈ region (A r₁) (H r₁) ∧
    (region (A r₁) (H r₁) ∩ region (A r₂) (H r₂)).Nonempty ∧ A t ≤ A r₂}

/-- The set on which the functions with the indices `s` and `t` are compared. It is used only if the
top of the region `s` belongs to the region `t`. -/
def window (A : S → β) (H : S → Finset β) (s t : S) : Set β := down A H s ∩ up A H t

include D

theorem region_subset_window_left {s t : S} (h : A s ∈ region (A t) (H t)) :
    region (A s) (H s) ⊆ window A H s t := fun _ hZ =>
  ⟨⟨s, D.top_mem s, hZ.1⟩, s, t, hZ, ⟨A s, D.top_mem s, h⟩, le_rfl⟩

theorem region_subset_window_right {s t : S} (h : A s ∈ region (A t) (H t)) :
    region (A t) (H t) ⊆ window A H s t := fun _ hZ =>
  ⟨⟨t, h, hZ.1⟩, t, t, hZ, ⟨A t, D.top_mem t, D.top_mem t⟩, le_rfl⟩

theorem isChain_window_left (s : S) :
    IsChain (· ⊆ ·) {W | ∃ t, A s ∈ region (A t) (H t) ∧ window A H s t = W} := by
  have key {t t' : S} (h : A t ≤ A t') : window A H s t' ⊆ window A H s t :=
    fun _ ⟨hd, r₁, r₂, h₁, h₂, h₃⟩ => ⟨hd, r₁, r₂, h₁, h₂, h.trans h₃⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ -
  exact (D.tree _ _ _ ht'.1 ht.1).imp key key

/-- Let `A s` belong to the region `t`. Then in the definition of `down A H s` it suffices to take
the regions `r` with `A t ≤ A r`. -/
theorem exists_of_mem_down {s t : S} (h : A s ∈ region (A t) (H t)) {Z : β} (hZ : Z ∈ down A H s) :
    ∃ r, A s ∈ region (A r) (H r) ∧ Z ≤ A r ∧ A t ≤ A r := by
  obtain ⟨r, hr, hZr⟩ := hZ
  rcases D.tree _ _ _ h.1 hr.1 with hle | hle
  · exact ⟨r, hr, hZr, hle⟩
  · exact ⟨t, h, hZr.trans hle, le_rfl⟩

theorem isChain_window_right (t : S) :
    IsChain (· ⊆ ·) {W | ∃ s, A s ∈ region (A t) (H t) ∧ window A H s t = W} := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ -
  refine (?_ : down A H s ⊆ down A H s' ∨ down A H s' ⊆ down A H s).imp
    (Set.inter_subset_inter_left _) (Set.inter_subset_inter_left _)
  by_contra! hcon
  obtain ⟨⟨Z, hZ, hZ'⟩, Y, hY, hY'⟩ := And.imp Set.not_subset.1 Set.not_subset.1 hcon
  obtain ⟨r, hr, hZr, htr⟩ := D.exists_of_mem_down hs hZ
  obtain ⟨r', hr', hYr', htr'⟩ := D.exists_of_mem_down hs' hY
  rcases D.tree _ _ _ htr htr' with hle | hle
  · exact hZ' ⟨r', hr', hZr.trans hle⟩
  · exact hY' ⟨r, hr, hYr'.trans hle⟩

/-- Every finite subset of a window is covered by boundedly many regions. -/
theorem exists_cover_window {s t : S} (h : A s ∈ region (A t) (H t)) (Q : Finset β)
    (hQ : (Q : Set β) ⊆ window A H s t) :
    ∃ T : Finset S, T.card ≤ 1 + K * ((1 + K * 2 ^ K) +
        (1 + K * 2 ^ K) * (1 + (K + 1) * (1 + K * 2 ^ K))) ∧
      ∀ Z ∈ Q, ∃ t ∈ T, Z ∈ region (A t) (H t) := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp⟩
  have : Nonempty S := ⟨s⟩
  choose! r hr hZr htr using fun Z (hZ : Z ∈ Q) => D.exists_of_mem_down h (hQ hZ).1
  choose! r₁ r₂ hr₁ hr₁₂ hr₂ using fun Z (hZ : Z ∈ Q) => (hQ hZ).2
  -- The tops of the regions `r Z` form a chain. Let `r Z₀` be the region with the largest top.
  obtain ⟨Z₀, hZ₀, hmax⟩ : ∃ Z₀ ∈ Q, ∀ Z ∈ Q, A (r Z) ≤ A (r Z₀) := by
    obtain ⟨Z₀, hZ₀, hmax⟩ := Q.exists_maximalFor (fun Z => A (r Z)) hne
    refine ⟨Z₀, hZ₀, fun Z hZ => ?_⟩
    exact (D.tree _ _ _ (htr Z hZ) (htr Z₀ hZ₀)).elim id fun h => hmax hZ h
  -- For every hole `x` of this region we cover the elements of `Q` below `x`.
  have key (x : β) (hx : x ∈ H (r Z₀)) : ∃ T : Finset S, T.card ≤ (1 + K * 2 ^ K) +
      (1 + K * 2 ^ K) * (1 + (K + 1) * (1 + K * 2 ^ K)) ∧
        ∀ Z ∈ Q, Z ≤ x → ∃ t ∈ T, Z ∈ region (A t) (H t) := by
    -- first the elements `Z` for which `x` belongs to the region `r₁ Z`
    obtain ⟨T₁, -, hT₁card, hT₁⟩ := D.cover_of_common (X := x)
      ((Q.filter fun Z => x ∈ region (A (r₁ Z)) (H (r₁ Z))).image r₁)
      (Finset.forall_mem_image.2 fun Z hZ => (Finset.mem_filter.1 hZ).2)
    -- otherwise `x` belongs to the region `r₂ Z`
    obtain ⟨S₁, -, hS₁card, hS₁⟩ := D.cover_of_common (X := x)
      ((Q.filter fun Z => x ∈ region (A (r₂ Z)) (H (r₂ Z))).image r₂)
      (Finset.forall_mem_image.2 fun Z hZ => (Finset.mem_filter.1 hZ).2)
    have hx₂ (Z : β) (hZ : Z ∈ Q) (hZx : Z ≤ x) (hxZ : x ∉ region (A (r₁ Z)) (H (r₁ Z))) :
        x ∈ region (A (r₂ Z)) (H (r₂ Z)) := by
      have hle : A (r₁ Z) ≤ x := (D.tree _ _ _ hZx (hr₁ Z hZ).1).resolve_left fun hle =>
        hxZ (mem_region_of_le (hr₁ Z hZ) hZx hle)
      obtain ⟨V, hV₁, hV₂⟩ := hr₁₂ Z hZ
      refine mem_region_of_le hV₂ (hV₁.1.trans hle) ?_
      refine (D.tree _ _ _ (hV₁.1.trans hle) hV₂.1).resolve_right fun hle' => ?_
      exact (hr Z₀ hZ₀).2 x hx (h.1.trans ((hr₂ Z hZ).trans hle'))
    choose T₂ _ hT₂card hT₂ using fun t' : S => D.cover_of_meeting t'
      ((Q.image r₁).filter fun t => (region (A t') (H t') ∩ region (A t) (H t)).Nonempty)
      fun t ht => (Finset.mem_filter.1 ht).2
    refine ⟨T₁ ∪ S₁.biUnion fun t' => insert t' (T₂ t'), ?_, fun Z hZ hZx => ?_⟩
    · refine (Finset.card_union_le _ _).trans (Nat.add_le_add hT₁card ?_)
      refine (Finset.card_biUnion_le_card_mul _ _ (1 + (K + 1) * (1 + K * 2 ^ K))
        fun t' _ => ?_).trans (Nat.mul_le_mul_right _ hS₁card)
      rw [add_comm 1]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hT₂card t') 1)
    · by_cases hxZ : x ∈ region (A (r₁ Z)) (H (r₁ Z))
      · obtain ⟨t', ht', hZt'⟩ := hT₁ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hZ, hxZ⟩))
          Z (hr₁ Z hZ)
        exact ⟨t', Finset.mem_union_left _ ht', hZt'⟩
      · -- a common element of the regions `r₁ Z` and `r₂ Z` belongs to a region in `S₁`
        obtain ⟨V, hV₁, hV₂⟩ := hr₁₂ Z hZ
        obtain ⟨t', ht', hVt'⟩ := hS₁ _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨hZ, hx₂ Z hZ hZx hxZ⟩)) V hV₂
        rcases hT₂ t' (r₁ Z) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hZ, V, hVt', hV₁⟩) Z
          (hr₁ Z hZ) with hZt' | ⟨t'', ht'', hZt''⟩
        · exact ⟨t', Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨t', ht', Finset.mem_insert_self _ _⟩), hZt'⟩
        · exact ⟨t'', Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨t', ht', Finset.mem_insert_of_mem ht''⟩), hZt''⟩
  choose! T hTcard hT using key
  refine ⟨insert (r Z₀) ((H (r Z₀)).biUnion T), ?_, fun Z hZ => ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm]
    gcongr
    exact (Finset.card_biUnion_le_card_mul _ _ _ hTcard).trans
      (Nat.mul_le_mul_right _ (D.card_le _))
  · by_cases hZ₁ : Z ∈ region (A (r Z₀)) (H (r Z₀))
    · exact ⟨r Z₀, Finset.mem_insert_self _ _, hZ₁⟩
    · obtain ⟨x, hx, hZx⟩ : ∃ x ∈ H (r Z₀), Z ≤ x := by
        by_contra! hcon
        exact hZ₁ ⟨(hZr Z hZ).trans (hmax Z hZ), hcon⟩
      obtain ⟨t', ht', hZt'⟩ := hT x hx Z hZ hZx
      exact ⟨t', Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, ht'⟩), hZt'⟩

/-- The bound in `P0052.ChoiceData.encard_ne_window_le`. -/
def windowBound (K n : ℕ) : ℕ :=
  (1 + K * ((1 + K * 2 ^ K) + (1 + K * 2 ^ K) * (1 + (K + 1) * (1 + K * 2 ^ K)))) * (2 * n + K)

/-- Two functions that almost agree with all given functions differ only at boundedly many places of
a window. -/
theorem encard_ne_window_le {s t : S} (h : A s ∈ region (A t) (H t)) {N₁ : ℕ}
    {κ κ' : Λ → Option Ω} (hκ : ∀ s, {l ∈ U s | κ l ≠ some (r s l)}.encard ≤ N₁)
    (hκ' : ∀ s, {l ∈ U s | κ' l ≠ some (r s l)}.encard ≤ N₁) :
    {l ∈ comp '' window A H s t | κ l ≠ κ' l}.encard ≤ windowBound K N₁ := by
  classical
  by_contra! hlt
  -- a finite set `F` of such places that has one element too many
  obtain ⟨F, hF, hFcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  rw [← Nat.cast_add_one] at hFcard
  have hFfin : F.Finite := Set.finite_of_encard_eq_coe hFcard
  have : Nonempty β := ⟨A s⟩
  choose! Z hZ hZl using fun l (hl : l ∈ F) => (hF hl).1
  obtain ⟨T, hTcard, hT⟩ := D.exists_cover_window h (hFfin.toFinset.image Z) (by
    rw [Finset.coe_image, hFfin.coe_toFinset]
    exact Set.image_subset_iff.2 hZ)
  -- one of the two functions differs from the function `r t'` for a region `t'` of the cover, if
  -- this function is defined
  have hcover : F ⊆ ⋃ t' ∈ (T : Set S), (comp '' region (A t') (H t') \ U t') ∪
      ({l ∈ U t' | κ l ≠ some (r t' l)} ∪ {l ∈ U t' | κ' l ≠ some (r t' l)}) := fun l hl => by
    obtain ⟨t', ht', hZt'⟩ := hT (Z l) (Finset.mem_image_of_mem _ (hFfin.mem_toFinset.2 hl))
    refine Set.mem_biUnion ht' ?_
    by_cases hlU : l ∈ U t'
    · by_cases hκl : κ l = some (r t' l)
      · exact .inr (.inr ⟨hlU, fun h' => (hF hl).2 (hκl.trans h'.symm)⟩)
      · exact .inr (.inl ⟨hlU, hκl⟩)
    · exact .inl ⟨⟨Z l, hZt', hZl l hl⟩, hlU⟩
  have hle := (Set.encard_le_encard hcover).trans (Set.encard_biUnion_le_mul
    (b := (2 * N₁ + K : ℕ)) ((Set.encard_coe_eq_coe_finsetCard T).trans_le (Nat.cast_le.2 hTcard))
    fun t' _ => (Set.encard_union_le _ _).trans ((add_le_add (D.encard_diff_le t')
      ((Set.encard_union_le _ _).trans (add_le_add (hκ t') (hκ' t')))).trans_eq
        (by push_cast; ring)))
  rw [hFcard, ← Nat.cast_mul, Nat.cast_le, windowBound] at hle
  exact Nat.not_succ_le_self _ hle

omit D

end ChoiceData

end P0052
