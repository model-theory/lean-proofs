module

public import Formalized.P0052.Components
public import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0052: balls, ultrafilters and representations

Let `𝓑` be a family of balls on a set `X`, and let `l` be a component of balls that does not contain
the whole set.

* `P0052.IsBallFamily.exists_isOuter`: there is an ultrafilter that contains exactly those balls
  that surround `l`. It stands for a point just outside of the component.
* `P0052.IsBallFamily.exists_isInner`: for every point `x` of a member of `l` there is an
  ultrafilter that contains exactly those balls that surround `l` and those members of `l` that
  contain `x`. It stands for a generic point of the component near `x`.

A finite set `R` of balls *represents* the set `P0052.oddSet R` of the points that lie in an odd
number of members of `R`.

* `P0052.IsBallFamily.exists_oddSet_eq`: every Boolean combination of balls has a representation.
* `P0052.exists_isReduced_subset`: every representation contains a reduced one of the same set.
* `P0052.notMem_of_isReduced`: suppose that the outer ultrafilter and all inner ultrafilters of the
  component `l` agree on the set `Y`. Then no reduced representation of `Y` contains a member of
  `l`.
* `P0052.mem_iff_of_disjoint`: conversely, these ultrafilters agree on `Y` if some representation of
  `Y` contains no member of `l`.
* `P0052.IsBallFamily.countable_isReduced`: the balls that occur in the reduced representations of a
  given set form a countable set.
-/

@[expose] public section

namespace P0052

variable {X : Type*} {𝓑 : Set (Set X)}

/-! ### Ultrafilters just outside of a component and inside of it -/

/-- If for every finite set of balls there is a point that lies in exactly those of them that have
the property `P`, then there is an ultrafilter that contains exactly the balls with the property
`P`. -/
theorem exists_ultrafilter_of_finset {P : Set X → Prop}
    (h : ∀ 𝒟 : Finset (Set X), ∃ u, ∀ D ∈ 𝒟, D ∈ 𝓑 → (u ∈ D ↔ P D)) :
    ∃ 𝒰 : Ultrafilter X, ∀ D ∈ 𝓑, D ∈ 𝒰 ↔ P D := by
  classical
  choose u hu using h
  refine ⟨(Ultrafilter.of Filter.atTop).map u, fun D hD => ?_⟩
  have h₁ : ∀ᶠ 𝒟 in (Ultrafilter.of Filter.atTop : Ultrafilter (Finset (Set X))),
      (u 𝒟 ∈ D ↔ P D) :=
    Ultrafilter.of_le _ (Filter.mem_atTop_sets.2 ⟨{D}, fun 𝒟 h𝒟 =>
      hu 𝒟 D (h𝒟 (Finset.mem_singleton_self D)) hD⟩)
  exact (Filter.eventually_congr h₁).trans Filter.eventually_const

/-- If a ball lies finitely below `A`, then `A` belongs to its component. -/
theorem FinBelow.mem_component {A C : Set X} (h : FinBelow 𝓑 C A) : A ∈ component 𝓑 C :=
  ⟨A, h, .refl h.right_mem⟩

/-- If a ball lies finitely below `A`, then it belongs to the component of `A`. -/
theorem FinBelow.mem_component' {A C : Set X} (h : FinBelow 𝓑 C A) : C ∈ component 𝓑 A :=
  ⟨A, .refl h.right_mem, h⟩

namespace IsBallFamily

variable (h𝓑 : IsBallFamily 𝓑)

include h𝓑

/-- Let `𝒟` be a finite set of balls and `A` a ball. If no member of a splitting of `A` belongs to
`𝒟`, then there is a point that lies in exactly those members of `𝒟` that contain `A`. -/
theorem exists_forall_mem_iff_subset {A : Set X} (hA : A ∈ 𝓑) (𝒟 : Finset (Set X))
    (h : ∀ 𝒞 : Finset (Set X), 𝒞 ⊆ 𝒟 → ¬ IsSplitting 𝓑 A 𝒞) :
    ∃ u, ∀ D ∈ 𝒟, D ∈ 𝓑 → (u ∈ D ↔ A ⊆ D) := by
  classical
  by_cases hcover : A ⊆ ⋃₀ ((𝒟.filter fun D => D ∈ 𝓑 ∧ D ⊂ A : Finset (Set X)) : Set (Set X))
  · obtain ⟨𝒞, h𝒞𝒟, h𝒞, -⟩ := h𝓑.exists_isSplitting hA
      (fun C hC => (Finset.mem_filter.1 hC).2) hcover
    exact absurd h𝒞 (h 𝒞 (h𝒞𝒟.trans (Finset.filter_subset _ _)))
  · obtain ⟨u, huA, hu⟩ := Set.not_subset.1 hcover
    refine ⟨u, fun D hD hD𝓑 => ⟨fun huD => ?_, fun hAD => hAD huA⟩⟩
    by_contra hAD
    have hDA := (h𝓑.subset_or_subset hA hD𝓑 huA huD).resolve_left hAD
    exact hu ⟨D, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hD, hD𝓑, hDA, hAD⟩), huD⟩

/-- For every component `l` that does not contain the whole set there is an ultrafilter that
contains exactly the balls that surround `l`. -/
theorem exists_isOuter {B : Set X} (hB : B ∈ 𝓑) (huniv : Set.univ ∉ component 𝓑 B) :
    ∃ 𝒰, IsOuter 𝓑 (component 𝓑 B) 𝒰 := by
  classical
  refine exists_ultrafilter_of_finset fun 𝒟 => ?_
  have hBB := h𝓑.mem_component_self hB
  obtain ⟨p, hp⟩ := h𝓑.nonempty B hB
  -- the smallest ball `A` that surrounds the component, among the members of `𝒟` and the whole set
  obtain ⟨A, hA, hmin⟩ := ((insert Set.univ 𝒟).filter
    fun D => D ∈ 𝓑 ∧ Surrounds D (component 𝓑 B)).exists_minimal ⟨Set.univ, Finset.mem_filter.2
      ⟨Finset.mem_insert_self _ _, h𝓑.univ_mem, huniv, fun C _ => Set.subset_univ C⟩⟩
  obtain ⟨-, hA𝓑, hAB⟩ := Finset.mem_filter.1 hA
  have hmin' {D : Set X} (hD : D ∈ 𝒟) (hD𝓑 : D ∈ 𝓑) (hDB : Surrounds D (component 𝓑 B)) :
      A ⊆ D := by
    rcases h𝓑.subset_or_subset hA𝓑 hD𝓑 (hAB.2 B hBB hp) (hDB.2 B hBB hp) with h | h
    · exact h
    · exact hmin (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hD, hD𝓑, hDB⟩) h
  have hsplit : ∀ 𝒞 ⊆ 𝒟, ¬ IsSplitting 𝓑 A 𝒞 := by
    intro 𝒞 h𝒞𝒟 h𝒞
    -- a member `C` of the splitting has a common point with `B`
    obtain ⟨C, hC, hpC⟩ : p ∈ ⋃₀ (𝒞 : Set (Set X)) := h𝒞.sUnion_eq.symm ▸ hAB.2 B hBB hp
    have hC𝓑 := h𝒞.mem C hC
    have hCA := h𝓑.finBelow_of_isSplitting hA𝓑 h𝒞 hC
    apply hAB.1
    rcases h𝓑.subset_or_subset hB hC𝓑 hp hpC with hBC | hCB
    · by_cases hCB : C ∈ component 𝓑 B
      · exact h𝓑.component_eq_of_mem hCB ▸ hCA.mem_component
      · exact absurd (hmin' (h𝒞𝒟 hC) hC𝓑 (h𝓑.surrounds_of_subset hBB hC𝓑 hBC hCB))
          (h𝒞.ssubset C hC).2
    · exact (hCA.of_subset_left hB hCB (hAB.2 B hBB)).mem_component
  obtain ⟨u, hu⟩ := h𝓑.exists_forall_mem_iff_subset hA𝓑 𝒟 hsplit
  refine ⟨u, fun D hD hD𝓑 => (hu D hD hD𝓑).trans ⟨fun hAD => ⟨fun hDB => ?_, fun C hC =>
    (hAB.2 C hC).trans hAD⟩, hmin' hD hD𝓑⟩⟩
  exact hAB.1 (hAD.antisymm (hAB.2 D hDB) ▸ hDB)

/-- For every point `x` of a component `l` there is an ultrafilter that contains exactly the balls
that surround `l` and the members of `l` that contain `x`. -/
theorem exists_isInner {B : Set X} {x : X} (hx : x ∈ ⋃₀ component 𝓑 B) :
    ∃ 𝒰, IsInner 𝓑 (component 𝓑 B) x 𝒰 := by
  classical
  refine exists_ultrafilter_of_finset fun 𝒟 => ?_
  obtain ⟨B₁, hB₁, hxB₁⟩ := hx
  -- the smallest member `A` of the component that contains `x`, among `B₁` and the members of `𝒟`
  obtain ⟨A, hA, hmin⟩ := ((insert B₁ 𝒟).filter
    fun D => D ∈ component 𝓑 B ∧ x ∈ D).exists_minimal ⟨B₁, Finset.mem_filter.2
      ⟨Finset.mem_insert_self _ _, hB₁, hxB₁⟩⟩
  obtain ⟨-, hAB, hxA⟩ := Finset.mem_filter.1 hA
  have hcomp {D : Set X} (hD : D ∈ component 𝓑 B) : D ∈ 𝓑 := by
    obtain ⟨E, -, hE⟩ := hD
    exact hE.left_mem
  have hmin' {D : Set X} (hD : D ∈ 𝒟) (hDB : D ∈ component 𝓑 B) (hxD : x ∈ D) : A ⊆ D := by
    rcases h𝓑.subset_or_subset (hcomp hAB) (hcomp hDB) hxA hxD with h | h
    · exact h
    · exact hmin (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hD, hDB, hxD⟩) h
  have hsplit : ∀ 𝒞 ⊆ 𝒟, ¬ IsSplitting 𝓑 A 𝒞 := by
    intro 𝒞 h𝒞𝒟 h𝒞
    obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ (𝒞 : Set (Set X)) := h𝒞.sUnion_eq.symm ▸ hxA
    have hCB : C ∈ component 𝓑 B := h𝓑.component_eq_of_mem hAB ▸
      (h𝓑.finBelow_of_isSplitting (hcomp hAB) h𝒞 hC).mem_component'
    exact (h𝒞.ssubset C hC).2 (hmin' (h𝒞𝒟 hC) hCB hxC)
  obtain ⟨u, hu⟩ := h𝓑.exists_forall_mem_iff_subset (hcomp hAB) 𝒟 hsplit
  refine ⟨u, fun D hD hD𝓑 => (hu D hD hD𝓑).trans ⟨fun hAD => ?_, ?_⟩⟩
  · by_cases hDB : D ∈ component 𝓑 B
    · exact Or.inr ⟨hDB, hAD hxA⟩
    · exact Or.inl (h𝓑.surrounds_of_subset hAB hD𝓑 hAD hDB)
  · rintro (hDB | ⟨hDB, hxD⟩)
    exacts [hDB.2 A hAB, hmin' hD hDB hxD]

end IsBallFamily

/-! ### Representations -/

/-- An ultrafilter contains `oddSet R` if and only if it contains an odd number of members of
`R`. -/
theorem oddSet_mem_iff [DecidableEq (Set X)] (R : Finset (Set X)) (𝒰 : Ultrafilter X)
    [DecidablePred fun B : Set X => B ∈ 𝒰] :
    oddSet R ∈ 𝒰 ↔ Odd (R.filter fun B => B ∈ 𝒰).card := by
  classical
  have h : ∀ᶠ u in 𝒰, ∀ B ∈ R, (u ∈ B ↔ B ∈ 𝒰) := by
    rw [Filter.eventually_all_finset]
    intro B _
    by_cases hB : B ∈ 𝒰
    · filter_upwards [hB] with u hu using iff_of_true hu hB
    · filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hB] with u hu using iff_of_false hu hB
  refine (Filter.eventually_congr (h.mono fun u hu => ?_)).trans Filter.eventually_const
  rw [← Finset.filter_congr hu]

theorem mem_oddSet [DecidableEq (Set X)] {R : Finset (Set X)} {x : X}
    [DecidablePred fun B : Set X => x ∈ B] :
    x ∈ oddSet R ↔ Odd (R.filter fun B => x ∈ B).card := by
  simp only [oddSet, Set.mem_ofPred_eq]
  convert Iff.rfl

@[simp]
theorem oddSet_empty : oddSet (∅ : Finset (Set X)) = ∅ := by
  classical
  ext x
  simp [mem_oddSet]

@[simp]
theorem oddSet_singleton (B : Set X) : oddSet {B} = B := by
  classical
  ext x
  by_cases hx : x ∈ B <;> simp [mem_oddSet, Finset.filter_singleton, hx]

/-- The sum of the symmetric difference of two families is the symmetric difference of the sums. -/
theorem oddSet_symmDiff [DecidableEq (Set X)] (R R' : Finset (Set X)) :
    oddSet (symmDiff R R') = symmDiff (oddSet R) (oddSet R') := by
  classical
  ext x
  have h₁ : (symmDiff R R').filter (fun B => x ∈ B) =
      (R.filter (fun B => x ∈ B) \ R'.filter fun B => x ∈ B) ∪
        (R'.filter (fun B => x ∈ B) \ R.filter fun B => x ∈ B) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h₂ := Finset.card_sdiff_add_card_inter (R.filter fun B => x ∈ B) (R'.filter fun B => x ∈ B)
  have h₃ := Finset.card_sdiff_add_card_inter (R'.filter fun B => x ∈ B) (R.filter fun B => x ∈ B)
  rw [Finset.inter_comm] at h₃
  rw [Set.mem_symmDiff, mem_oddSet, mem_oddSet, mem_oddSet, h₁,
    Finset.card_union_of_disjoint (disjoint_sdiff_sdiff)]
  simp only [Nat.odd_iff]
  omega

theorem oddSet_insert_of_notMem [DecidableEq (Set X)] {R : Finset (Set X)} {B : Set X}
    (hB : B ∉ R) : oddSet (insert B R) = symmDiff B (oddSet R) := by
  have h : insert B R = symmDiff {B} R := by
    rw [(Finset.disjoint_singleton_left.2 hB).symmDiff_eq_sup]
    rfl
  rw [h, oddSet_symmDiff, oddSet_singleton]

/-- A representation contains a reduced representation of the same set. -/
theorem exists_isReduced_subset (R : Finset (Set X)) :
    ∃ R' ⊆ R, oddSet R' = oddSet R ∧ IsReduced R' := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    by_cases hR : IsReduced R
    · exact ⟨R, subset_rfl, rfl, hR⟩
    · simp only [IsReduced, not_forall, Set.not_nonempty_iff_eq_empty] at hR
      obtain ⟨S, hSR, hS, hS₀⟩ := hR
      obtain ⟨R', hR', hR'eq, hred⟩ := ih (R \ S) (Finset.sdiff_ssubset hSR hS)
      refine ⟨R', hR'.trans Finset.sdiff_subset, hR'eq.trans ?_, hred⟩
      rw [← symmDiff_of_ge hSR, oddSet_symmDiff, hS₀]
      exact symmDiff_bot _

theorem oddSet_image [DecidableEq (Set X)] (σ : X ≃ X) (R : Finset (Set X)) :
    oddSet (R.image (σ '' ·)) = σ '' oddSet R := by
  classical
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  rw [σ.injective.mem_set_image, mem_oddSet, mem_oddSet, Finset.filter_image,
    Finset.card_image_of_injective _ σ.injective.image_injective]
  simp only [σ.injective.mem_set_image]

/-- If a representation of `Y` contains no member of a component, then `Y` does not distinguish the
points just outside of the component from the points inside. -/
theorem mem_iff_of_disjoint {R : Finset (Set X)} (hR : (R : Set (Set X)) ⊆ 𝓑) {l : Set (Set X)}
    (hRl : ∀ B ∈ R, B ∉ l) {𝒰 𝒱 : Ultrafilter X} (h𝒰 : IsOuter 𝓑 l 𝒰) {x : X}
    (h𝒱 : IsInner 𝓑 l x 𝒱) : oddSet R ∈ 𝒰 ↔ oddSet R ∈ 𝒱 := by
  classical
  have h : ∀ B ∈ R, B ∈ 𝒰 ↔ B ∈ 𝒱 := fun B hB => by
    rw [h𝒰 B (hR hB), h𝒱 B (hR hB)]
    exact ⟨Or.inl, fun h => h.resolve_right fun h' => hRl B hB h'.1⟩
  rw [oddSet_mem_iff, oddSet_mem_iff, Finset.filter_congr h]

/-- A reduced representation of a set `Y` that does not distinguish the points just outside of a
component from the points inside contains no member of the component. -/
theorem notMem_of_isReduced {R : Finset (Set X)} (hR : (R : Set (Set X)) ⊆ 𝓑) (hred : IsReduced R)
    {l : Set (Set X)} (h : ∀ x ∈ ⋃₀ l, ∃ 𝒰 𝒱 : Ultrafilter X, IsOuter 𝓑 l 𝒰 ∧ IsInner 𝓑 l x 𝒱 ∧
      (oddSet R ∈ 𝒰 ↔ oddSet R ∈ 𝒱)) : ∀ B ∈ R, B ∉ l := by
  classical
  -- the members of `R` that belong to the component have the sum zero
  have h₀ : oddSet (R.filter (· ∈ l)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    rw [mem_oddSet] at hx
    obtain ⟨B, hB⟩ := Finset.card_pos.1 hx.pos
    simp only [Finset.mem_filter] at hB
    obtain ⟨𝒰, 𝒱, h𝒰, h𝒱, hiff⟩ := h x ⟨B, hB.1.2, hB.2⟩
    have h₁ : R.filter (· ∈ 𝒱) = R.filter (· ∈ 𝒰) ∪ (R.filter (· ∈ l)).filter (x ∈ ·) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hC, hC𝒱⟩
        exact ((h𝒱 C (hR hC)).1 hC𝒱).imp (fun hC' => ⟨hC, (h𝒰 C (hR hC)).2 hC'⟩)
          fun hC' => ⟨⟨hC, hC'.1⟩, hC'.2⟩
      · rintro (⟨hC, hC𝒰⟩ | ⟨⟨hC, hCl⟩, hxC⟩)
        exacts [⟨hC, (h𝒱 C (hR hC)).2 (Or.inl ((h𝒰 C (hR hC)).1 hC𝒰))⟩,
          ⟨hC, (h𝒱 C (hR hC)).2 (Or.inr ⟨hCl, hxC⟩)⟩]
    have h₂ : Disjoint (R.filter (· ∈ 𝒰)) ((R.filter (· ∈ l)).filter (x ∈ ·)) := by
      refine Finset.disjoint_left.2 fun C hC hC' => ?_
      simp only [Finset.mem_filter] at hC hC'
      exact ((h𝒰 C (hR hC.1)).1 hC.2).1 hC'.1.2
    rw [oddSet_mem_iff, oddSet_mem_iff, h₁, Finset.card_union_of_disjoint h₂] at hiff
    simp only [Nat.odd_iff] at hiff hx
    omega
  intro B hB hBl
  exact (hred _ (Finset.filter_subset _ _) ⟨B, Finset.mem_filter.2 ⟨hB, hBl⟩⟩).ne_empty h₀

namespace IsBallFamily

variable (h𝓑 : IsBallFamily 𝓑)

/-- The sets that have a representation are closed under symmetric differences. -/
theorem exists_oddSet_eq_symmDiff {Y Y' : Set X}
    (hY : ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y)
    (hY' : ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y') :
    ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = symmDiff Y Y' := by
  classical
  obtain ⟨R, hR, rfl⟩ := hY
  obtain ⟨R', hR', rfl⟩ := hY'
  refine ⟨symmDiff R R', fun B hB => ?_, oddSet_symmDiff R R'⟩
  rcases Finset.mem_symmDiff.1 (Finset.mem_coe.1 hB) with h | h
  exacts [hR h.1, hR' h.1]

include h𝓑

/-- The sets that have a representation are closed under intersections. -/
theorem exists_oddSet_eq_inter {R R' : Finset (Set X)} (hR : (R : Set (Set X)) ⊆ 𝓑)
    (hR' : (R' : Set (Set X)) ⊆ 𝓑) :
    ∃ S : Finset (Set X), (S : Set (Set X)) ⊆ 𝓑 ∧ oddSet S = oddSet R ∩ oddSet R' := by
  classical
  -- the intersection of a ball and a represented set
  have h₁ : ∀ B ∈ 𝓑, ∀ R' : Finset (Set X), (R' : Set (Set X)) ⊆ 𝓑 →
      ∃ S : Finset (Set X), (S : Set (Set X)) ⊆ 𝓑 ∧ oddSet S = B ∩ oddSet R' := by
    intro B hB R' hR'
    induction R' using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | insert B' R' hB' ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hR'
      rw [oddSet_insert_of_notMem hB', Set.inter_symmDiff_distrib_left]
      refine exists_oddSet_eq_symmDiff ?_ (ih hR'.2)
      rcases h𝓑.isDirected B hB B' hR'.1 with h | h | h
      · exact ⟨{B}, by simpa using hB, by simpa using h⟩
      · exact ⟨{B'}, by simpa using hR'.1, by simpa using h⟩
      · exact ⟨∅, by simp, by simpa using h.inter_eq.symm⟩
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert B R hB ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hR
    rw [oddSet_insert_of_notMem hB, Set.inter_symmDiff_distrib_right]
    exact exists_oddSet_eq_symmDiff (h₁ B hR.1 R' hR') (ih hR.2)

/-- Every Boolean combination of balls is a sum of balls modulo two. -/
theorem exists_oddSet_eq {Y : Set X} (hY : Y ∈ BooleanSubalgebra.closure 𝓑) :
    ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y := by
  have hcompl {Y : Set X} (hY : ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y) :
      ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Yᶜ := by
    have h : Yᶜ = symmDiff Set.univ Y := (top_symmDiff Y).symm
    exact h ▸ exists_oddSet_eq_symmDiff ⟨{Set.univ}, by simpa using h𝓑.univ_mem, by simp⟩ hY
  induction hY using BooleanSubalgebra.closure_bot_sup_induction with
  | mem B hB => exact ⟨{B}, by simpa using hB, by simp⟩
  | bot => exact ⟨∅, by simp, by simp⟩
  | sup Y _ Y' _ hY hY' =>
    obtain ⟨R, hR, hRY⟩ := hcompl hY
    obtain ⟨R', hR', hRY'⟩ := hcompl hY'
    have h : Y ⊔ Y' = (Yᶜ ∩ Y'ᶜ)ᶜ := Set.union_eq_compl_compl_inter_compl Y Y'
    rw [h, ← hRY, ← hRY']
    exact hcompl (h𝓑.exists_oddSet_eq_inter hR hR')
  | compl Y _ hY => exact hcompl hY

/-- The balls that occur in reduced representations of a given set form a countable set. -/
theorem countable_isReduced (Y : Set X) :
    {B | ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y ∧ IsReduced R ∧
      B ∈ R}.Countable := by
  classical
  by_cases hY : ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y
  · obtain ⟨R₀, hR₀, rfl⟩ := hY
    refine ((h𝓑.countable_component Set.univ).union (R₀.countable_toSet.biUnion fun B _ =>
      h𝓑.countable_component B)).mono ?_
    rintro B ⟨R, hR, hRY, hred, hB⟩
    have hBB := h𝓑.mem_component_self (hR hB)
    by_cases huniv : Set.univ ∈ component 𝓑 B
    · exact Or.inl (h𝓑.component_eq_of_mem huniv ▸ hBB)
    · by_cases hB₀ : ∃ B₀ ∈ R₀, B₀ ∈ component 𝓑 B
      · obtain ⟨B₀, hB₀, hB₀B⟩ := hB₀
        exact Or.inr (Set.mem_biUnion hB₀ (h𝓑.component_eq_of_mem hB₀B ▸ hBB))
      · refine absurd hBB (notMem_of_isReduced hR hred (fun x hx => ?_) B hB)
        obtain ⟨𝒰, h𝒰⟩ := h𝓑.exists_isOuter (hR hB) huniv
        obtain ⟨𝒱, h𝒱⟩ := h𝓑.exists_isInner hx
        exact ⟨𝒰, 𝒱, h𝒰, h𝒱, hRY ▸ mem_iff_of_disjoint hR₀
          (fun B₀ hB₀' hB₀B => hB₀ ⟨B₀, hB₀', hB₀B⟩) h𝒰 h𝒱⟩
  · refine Set.countable_empty.mono ?_
    rintro B ⟨R, hR, hRY, -, -⟩
    exact hY ⟨R, hR, hRY⟩

end IsBallFamily

end P0052
