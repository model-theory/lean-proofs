module

public import Formalized.P0052.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# P0052: splittings and children of balls

Let `𝓑` be a family of balls on a set `X`. Any two balls are nested or disjoint. A splitting of a
ball `A` is a finite partition of `A` into balls that are properly contained in `A`, and a child of
`A` is a maximal one among the balls that are properly contained in `A`.

* `P0052.IsBallFamily.exists_isSplitting`: if `A` is covered by finitely many balls that are
  properly contained in `A`, then the maximal ones among them form a splitting of `A`.
* `P0052.IsBallFamily.sUnion_eq_of_between`: let `C` be a member of a splitting of `A`. Then every
  ball between `C` and `A` is a union of members of the splitting. So there are only finitely many
  balls between `C` and `A`, and all of them except `C` have splittings
  (`P0052.IsBallFamily.finBelow_of_isSplitting`).
* `P0052.IsBallFamily.encard_isSplitting_le`: at most `k` balls have a splitting with at most `k`
  members, one of which is a given ball `C`.
* `P0052.IsBallFamily.encard_isChild_le`, `P0052.IsBallFamily.exists_isChild`: if `A` has a
  splitting with `k` members, then `A` has at most `k` children, and every ball that is properly
  contained in `A` is contained in a child.
-/

@[expose] public section

namespace P0052

variable {X : Type*} {𝓑 : Set (Set X)}

namespace IsBallFamily

variable (h𝓑 : IsBallFamily 𝓑)

include h𝓑

/-- Two balls with a common point are comparable. -/
theorem subset_or_subset {A B : Set X} (hA : A ∈ 𝓑) (hB : B ∈ 𝓑) {x : X} (hxA : x ∈ A)
    (hxB : x ∈ B) : A ⊆ B ∨ B ⊆ A := by
  rcases h𝓑.isDirected A hA B hB with h | h | h
  exacts [.inl h, .inr h, absurd hxB (Set.disjoint_left.1 h hxA)]

/-- Two balls that contain a common ball are comparable. -/
theorem subset_or_subset_of_subset {A B C : Set X} (hA : A ∈ 𝓑) (hB : B ∈ 𝓑) (hC : C ∈ 𝓑)
    (hCA : C ⊆ A) (hCB : C ⊆ B) : A ⊆ B ∨ B ⊆ A :=
  let ⟨_, hx⟩ := h𝓑.nonempty C hC
  h𝓑.subset_or_subset hA hB (hCA hx) (hCB hx)

/-- If a ball is covered by finitely many balls that are properly contained in it, then some of them
form a splitting. -/
theorem exists_isSplitting {A : Set X} (hA : A ∈ 𝓑) {𝓖 : Finset (Set X)}
    (h𝓖 : ∀ C ∈ 𝓖, C ∈ 𝓑 ∧ C ⊂ A) (hcover : A ⊆ ⋃₀ (𝓖 : Set (Set X))) :
    ∃ 𝒞 ⊆ 𝓖, IsSplitting 𝓑 A 𝒞 ∧ 𝒞.Nonempty := by
  classical
  have hunion : A ⊆ ⋃₀ (𝓖.filter (Maximal (· ∈ 𝓖)) : Set (Set X)) := fun x hx => by
    obtain ⟨C, hC, hxC⟩ := hcover hx
    obtain ⟨D, hCD, hD⟩ := 𝓖.exists_le_maximal (Finset.mem_coe.1 hC)
    exact ⟨D, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hD.prop, hD⟩), hCD hxC⟩
  refine ⟨𝓖.filter (Maximal (· ∈ 𝓖)), Finset.filter_subset _ _,
    ⟨fun C hC => (h𝓖 C (Finset.mem_of_mem_filter C hC)).1,
      fun C hC => (h𝓖 C (Finset.mem_of_mem_filter C hC)).2, fun C hC D hD hne => ?_,
      (Set.sUnion_subset fun C hC => (h𝓖 C (Finset.mem_of_mem_filter C hC)).2.subset).antisymm
        hunion⟩, ?_⟩
  · have hC' := (Finset.mem_filter.1 hC).2
    have hD' := (Finset.mem_filter.1 hD).2
    refine Set.disjoint_left.2 fun x hxC hxD => hne ?_
    rcases h𝓑.subset_or_subset (h𝓖 C hC'.prop).1 (h𝓖 D hD'.prop).1 hxC hxD with h | h
    exacts [hC'.eq_of_le hD'.prop h, (hD'.eq_of_le hC'.prop h).symm]
  · obtain ⟨x, hx⟩ := h𝓑.nonempty A hA
    obtain ⟨C, hC, -⟩ := hunion hx
    exact ⟨C, hC⟩

/-- A ball between a member `C` of a splitting and the ball that is split is the union of the
members that it contains. -/
theorem sUnion_eq_of_between {A : Set X} {𝒞 : Finset (Set X)} (h𝒞 : IsSplitting 𝓑 A 𝒞) {C D : Set X}
    (hC : C ∈ 𝒞) (hD : D ∈ 𝓑) (hCD : C ⊆ D) (hDA : D ⊆ A) : ⋃₀ {C' ∈ 𝒞 | C' ⊆ D} = D := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun C' hC' => hC'.2) fun x hx => ?_
  obtain ⟨C', hC', hxC'⟩ : x ∈ ⋃₀ (𝒞 : Set (Set X)) := h𝒞.sUnion_eq ▸ hDA hx
  refine ⟨C', ⟨hC', ?_⟩, hxC'⟩
  rcases h𝓑.subset_or_subset (h𝒞.mem C' hC') hD hxC' hx with h | h
  · exact h
  · -- the member `C` is contained in `C'`, so it is equal to `C'`
    obtain ⟨y, hy⟩ := h𝓑.nonempty C (h𝒞.mem C hC)
    rwa [← h𝒞.pairwiseDisjoint.elim_set hC hC' y hy (h (hCD hy))]

/-- Let `D` be a ball between a member `C` of a splitting `𝒞` of `A` and the ball `A`, and let `D`
be different from `C`. Then some members of `𝒞`, one of which is `C`, form a splitting of `D`. If
`D` is different from `A`, then the splitting of `D` has fewer members than `𝒞`. -/
theorem exists_isSplitting_of_between {A : Set X} {𝒞 : Finset (Set X)} (h𝒞 : IsSplitting 𝓑 A 𝒞)
    {C D : Set X} (hC : C ∈ 𝒞) (hD : D ∈ 𝓑) (hCD : C ⊂ D) (hDA : D ⊆ A) :
    ∃ 𝒞' ⊆ 𝒞, IsSplitting 𝓑 D 𝒞' ∧ C ∈ 𝒞' ∧ (D ≠ A → 𝒞'.card < 𝒞.card) := by
  classical
  refine ⟨𝒞.filter (· ⊆ D), Finset.filter_subset _ _, ⟨fun C' hC' =>
    h𝒞.mem C' (Finset.mem_of_mem_filter _ hC'), fun C' hC' => ?_,
    h𝒞.pairwiseDisjoint.subset (Finset.coe_subset.2 (Finset.filter_subset _ _)), ?_⟩,
    Finset.mem_filter.2 ⟨hC, hCD.subset⟩, fun hne => Finset.card_lt_card ?_⟩
  · obtain ⟨hC'𝒞, hC'D⟩ := Finset.mem_filter.1 hC'
    refine hC'D.ssubset_of_ne ?_
    rintro rfl
    obtain ⟨x, hx⟩ := h𝓑.nonempty C (h𝒞.mem C hC)
    exact hCD.ne (h𝒞.pairwiseDisjoint.elim_set hC hC'𝒞 x hx (hCD.subset hx))
  · simpa using h𝓑.sUnion_eq_of_between h𝒞 hC hD hCD.subset hDA
  · obtain ⟨x, hxA, hxD⟩ := Set.exists_of_ssubset (hDA.ssubset_of_ne hne)
    rw [← h𝒞.sUnion_eq] at hxA
    obtain ⟨C', hC', hxC'⟩ := hxA
    exact Finset.filter_ssubset.2 ⟨C', hC', fun h => hxD (h hxC')⟩

/-- The members of a splitting lie finitely below the ball that is split. -/
theorem finBelow_of_isSplitting {A : Set X} (hA : A ∈ 𝓑) {𝒞 : Finset (Set X)}
    (h𝒞 : IsSplitting 𝓑 A 𝒞) {C : Set X} (hC : C ∈ 𝒞) : FinBelow 𝓑 C A := by
  classical
  refine ⟨h𝒞.mem C hC, hA, (h𝒞.ssubset C hC).subset, ?_, fun D hD hCD hDA => ?_⟩
  · refine (𝒞.powerset.finite_toSet.image fun 𝒟 : Finset (Set X) => ⋃₀ (𝒟 : Set (Set X))).subset ?_
    rintro D ⟨hD, hCD, hDA⟩
    refine ⟨𝒞.filter (· ⊆ D),
      Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)), ?_⟩
    simpa using h𝓑.sUnion_eq_of_between h𝒞 hC hD hCD hDA
  · obtain ⟨𝒞', -, h𝒞', -⟩ := h𝓑.exists_isSplitting_of_between h𝒞 hC hD hCD hDA
    exact ⟨𝒞', h𝒞'⟩

/-- For a given ball `C` and a given number `k` there are at most `k` balls that have a splitting
with at most `k` members, one of which is `C`. These balls form a chain. If `𝒞` is a splitting of
the largest one, then different balls in the chain contain different numbers of members of `𝒞`. -/
theorem encard_isSplitting_le (C : Set X) (k : ℕ) :
    {A ∈ 𝓑 | ∃ 𝒞, IsSplitting 𝓑 A 𝒞 ∧ C ∈ 𝒞 ∧ 𝒞.card ≤ k}.encard ≤ k := by
  classical
  by_contra! hlt
  obtain ⟨𝒯, h𝒯sub, h𝒯card⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have h𝒯fin : 𝒯.Finite := Set.finite_of_encard_eq_coe (k := k + 1) (by simpa using h𝒯card)
  lift 𝒯 to Finset (Set X) using h𝒯fin
  have hcard : 𝒯.card = k + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at h𝒯card
    exact_mod_cast h𝒯card
  have hCA (A : Set X) (hA : A ∈ 𝒯) : A ∈ 𝓑 ∧ C ∈ 𝓑 ∧ C ⊆ A := by
    obtain ⟨hA𝓑, 𝒞, h𝒞, hC, -⟩ := h𝒯sub hA
    exact ⟨hA𝓑, h𝒞.mem C hC, (h𝒞.ssubset C hC).subset⟩
  have hcomp (A : Set X) (hA : A ∈ 𝒯) (B : Set X) (hB : B ∈ 𝒯) : A ⊆ B ∨ B ⊆ A :=
    h𝓑.subset_or_subset_of_subset (hCA A hA).1 (hCA B hB).1 (hCA A hA).2.1 (hCA A hA).2.2
      (hCA B hB).2.2
  -- the largest ball
  obtain ⟨A₀, hA₀⟩ := 𝒯.exists_maximal (Finset.card_pos.1 (by omega))
  have hle (A : Set X) (hA : A ∈ 𝒯) : A ⊆ A₀ := by
    rcases hcomp A hA A₀ hA₀.prop with h | h
    exacts [h, hA₀.le_of_ge hA h]
  obtain ⟨-, 𝒞, h𝒞, hC, h𝒞card⟩ := h𝒯sub hA₀.prop
  have hunion (A : Set X) (hA : A ∈ 𝒯) : ⋃₀ (𝒞.filter (· ⊆ A) : Set (Set X)) = A := by
    simpa using h𝓑.sUnion_eq_of_between h𝒞 hC (hCA A hA).1 (hCA A hA).2.2 (hle A hA)
  have hinj {A B : Set X} (hA : A ∈ 𝒯) (hB : B ∈ 𝒯) (hAB : A ⊆ B)
      (h : (𝒞.filter (· ⊆ A)).card = (𝒞.filter (· ⊆ B)).card) : A = B := by
    have : 𝒞.filter (· ⊆ A) = 𝒞.filter (· ⊆ B) := Finset.eq_of_subset_of_card_le
      (Finset.monotone_filter_right _ fun C' _ hC' => hC'.trans hAB) h.ge
    rw [← hunion A hA, this, hunion B hB]
  have := Finset.card_le_card_of_injOn (t := Finset.Icc 1 k) (fun A => (𝒞.filter (· ⊆ A)).card)
    (fun A hA => ?_) (s := 𝒯) fun A hA B hB h => ?_
  · rw [Nat.card_Icc] at this
    omega
  · refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Finset.card_pos.2 ⟨C, ?_⟩, ?_⟩)
    · exact Finset.mem_filter.2 ⟨hC, (hCA A hA).2.2⟩
    · exact (Finset.card_filter_le _ _).trans h𝒞card
  · rcases hcomp A hA B hB with hAB | hBA
    exacts [hinj hA hB hAB h, (hinj hB hA hBA h.symm).symm]

/-- If a ball has a splitting with `k` members, then it has at most `k` children. Different children
are disjoint, and every child contains a member of the splitting. -/
theorem encard_isChild_le {A : Set X} {𝒞 : Finset (Set X)} (h𝒞 : IsSplitting 𝓑 A 𝒞) :
    {C | IsChild 𝓑 C A}.encard ≤ 𝒞.card := by
  have hex (C : Set X) (hC : C ∈ {C | IsChild 𝓑 C A}) : ∃ C' ∈ 𝒞, C' ⊆ C := by
    obtain ⟨x, hx⟩ := h𝓑.nonempty C hC.1
    obtain ⟨C', hC', hxC'⟩ : x ∈ ⋃₀ (𝒞 : Set (Set X)) := h𝒞.sUnion_eq ▸ hC.2.1.subset hx
    refine ⟨C', hC', ?_⟩
    rcases h𝓑.subset_or_subset (h𝒞.mem C' hC') hC.1 hxC' hx with h | h
    exacts [h, (hC.2.2 C' (h𝒞.mem C' hC') h (h𝒞.ssubset C' hC')).subset]
  choose! g hg hgsub using hex
  rw [← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := g) (fun C hC => hg C hC) fun C hC D hD h => ?_
  have hD' : g C ⊆ D := h ▸ hgsub D hD
  rcases h𝓑.subset_or_subset_of_subset hC.1 hD.1 (h𝒞.mem _ (hg C hC)) (hgsub C hC) hD' with h' | h'
  exacts [(hC.2.2 D hD.1 h' hD.2.1).symm, hD.2.2 C hC.1 h' hC.2.1]

/-- If a ball has a splitting, then every ball that is properly contained in it is contained in a
child. -/
theorem exists_isChild {A : Set X} (hA : A ∈ 𝓑) {𝒞 : Finset (Set X)} (h𝒞 : IsSplitting 𝓑 A 𝒞)
    {D : Set X} (hD : D ∈ 𝓑) (hDA : D ⊂ A) : ∃ C, IsChild 𝓑 C A ∧ D ⊆ C := by
  -- the larger one of the ball `D` and a member of the splitting that meets it
  obtain ⟨C, hC, E, hE, hCE, hDE, hEA⟩ : ∃ C ∈ 𝒞, ∃ E ∈ 𝓑, C ⊆ E ∧ D ⊆ E ∧ E ⊂ A := by
    obtain ⟨x, hx⟩ := h𝓑.nonempty D hD
    obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ (𝒞 : Set (Set X)) := h𝒞.sUnion_eq ▸ hDA.subset hx
    rcases h𝓑.subset_or_subset (h𝒞.mem C hC) hD hxC hx with h | h
    exacts [⟨C, hC, D, hD, h, subset_rfl, hDA⟩,
      ⟨C, hC, C, h𝒞.mem C hC, subset_rfl, h, h𝒞.ssubset C hC⟩]
  have hfin : {F ∈ 𝓑 | C ⊆ F ∧ F ⊂ A}.Finite :=
    (h𝓑.finBelow_of_isSplitting hA h𝒞 hC).finite.subset fun F hF => ⟨hF.1, hF.2.1, hF.2.2.subset⟩
  obtain ⟨F, hEF, hF⟩ := hfin.exists_le_maximal ⟨hE, hCE, hEA⟩
  exact ⟨F, ⟨hF.prop.1, hF.prop.2.2, fun G hG hFG hGA =>
    (hF.eq_of_le ⟨hG, hF.prop.2.1.trans hFG, hGA⟩ hFG).symm⟩, hDE.trans hEF⟩

end IsBallFamily

end P0052
