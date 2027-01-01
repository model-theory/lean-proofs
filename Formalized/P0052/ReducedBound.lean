module

public import Formalized.P0052.Splittings
import Formalized.Common.EncardUnion
import Formalized.P0052.Balls

/-!
# P0052: the number of balls in reduced representations

Let `𝓑` be a family of balls on a set `X`. A set `Y` can have several reduced representations as a
sum of balls modulo two, because a ball with a splitting is the sum of the members of the splitting.
In this file we show that only boundedly many balls occur in the reduced representations of `Y` with
at most `n` members, and that the bound depends only on `n`.

* `P0052.IsBallFamily.encard_mem_isSplitting_le`: for every ball `A` there are at most
  `splittingBound k` balls that belong to splittings of `A` with at most `k` members.
* `P0052.IsBallFamily.exists_isSplitting_of_oddSet_eq_empty`: if the sum of a finite family of balls
  is zero modulo two, then every member of the family belongs to a splitting that takes place in the
  family.
* `P0052.IsBallFamily.encard_isReduced_le`: there are at most `reducedBound n` balls that occur in
  reduced representations of a given set with at most `n` members.
* `P0052.encard_boundary_le`: the set `boundary 𝓑 f n S` has at most
  `2 ^ S.card * (q * reducedBound n)` members.

In the paper, the number of balls in the shortest representations is bounded by a compactness
argument for the members of a definable family. The argument in this file is combinatorial, it
applies to all reduced representations, and it gives an explicit bound.
-/

@[expose] public section

namespace P0052

variable {X I : Type*} {𝓑 : Set (Set X)}

/-! ### Splittings of a given ball -/

/-- A bound for the number of balls that belong to splittings of a given ball with at most `k`
members. -/
def splittingBound : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (1 + splittingBound k)

/-- There are at most `splittingBound k` balls that belong to splittings of the ball `A` with at
most `k` members. Such a ball is a child of `A`, or it belongs to a splitting of a child with fewer
members. -/
theorem IsBallFamily.encard_mem_isSplitting_le (h𝓑 : IsBallFamily 𝓑) (k : ℕ) {A : Set X}
    (hA : A ∈ 𝓑) :
    {B | ∃ 𝒞, IsSplitting 𝓑 A 𝒞 ∧ 𝒞.card ≤ k ∧ B ∈ 𝒞}.encard ≤ splittingBound k := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rcases Set.eq_empty_or_nonempty {B | ∃ 𝒞, IsSplitting 𝓑 A 𝒞 ∧ 𝒞.card ≤ k + 1 ∧ B ∈ 𝒞} with
      h | ⟨-, 𝒞₀, h𝒞₀, hcard₀, -⟩
    · simp [h]
    have hchild : {C | IsChild 𝓑 C A}.encard ≤ (k + 1 : ℕ) :=
      (h𝓑.encard_isChild_le h𝒞₀).trans (Nat.cast_le.2 hcard₀)
    refine (Set.encard_le_encard ?_).trans ((Set.encard_biUnion_le_mul hchild
      (t := fun C => {C} ∪ {B | ∃ 𝒞, IsSplitting 𝓑 C 𝒞 ∧ 𝒞.card ≤ k ∧ B ∈ 𝒞})
      (b := (1 + splittingBound k : ℕ)) fun C hC => ?_).trans_eq ?_)
    · rintro B ⟨𝒞, h𝒞, hcard, hB⟩
      obtain ⟨C, hC, hBC⟩ := h𝓑.exists_isChild hA h𝒞 (h𝒞.mem B hB) (h𝒞.ssubset B hB)
      refine Set.mem_biUnion (show C ∈ {C | IsChild 𝓑 C A} from hC) ?_
      rcases hBC.eq_or_ssubset with rfl | hBC
      · exact .inl rfl
      · obtain ⟨𝒞', -, h𝒞', hB', hlt⟩ :=
          h𝓑.exists_isSplitting_of_between h𝒞 hB hC.1 hBC hC.2.1.subset
        exact .inr ⟨𝒞', h𝒞', Nat.le_of_lt_succ ((hlt hC.2.1.ne).trans_le hcard), hB'⟩
    · refine (Set.encard_union_le _ _).trans ?_
      rw [Set.encard_singleton, Nat.cast_add, Nat.cast_one]
      gcongr
      exact ih hC.1
    · rw [splittingBound, Nat.cast_mul]

/-! ### Families whose sum is zero -/

open scoped Classical in
/-- Let `R` be a finite family of balls whose sum modulo two is zero, and let `A` be a member of `R`
that is contained in an odd number of members of `R`. Then the maximal ones among the members of `R`
that are properly contained in `A` form a splitting of `A`. -/
theorem IsBallFamily.exists_isSplitting_of_odd (h𝓑 : IsBallFamily 𝓑) {R : Finset (Set X)}
    (hR : (R : Set (Set X)) ⊆ 𝓑) (h : oddSet R = ∅) {A : Set X} (hA : A ∈ R)
    (hodd : Odd (R.filter (A ⊆ ·)).card) : ∃ 𝒞 ⊆ R, IsSplitting 𝓑 A 𝒞 ∧
      ∀ C ∈ R, C ⊂ A → (∀ D ∈ R, C ⊆ D → D ⊂ A → D = C) → C ∈ 𝒞 := by
  refine ⟨R.filter fun C => C ⊂ A ∧ ∀ D ∈ R, C ⊆ D → D ⊂ A → D = C, Finset.filter_subset _ _,
    ⟨fun C hC => hR (Finset.mem_of_mem_filter _ hC), fun C hC => (Finset.mem_filter.1 hC).2.1,
      fun C hC D hD hne => ?_, ?_⟩, fun C hC hCA hmax => Finset.mem_filter.2 ⟨hC, hCA, hmax⟩⟩
  · obtain ⟨hCR, hCA, hCmax⟩ := Finset.mem_filter.1 hC
    obtain ⟨hDR, hDA, hDmax⟩ := Finset.mem_filter.1 hD
    refine Set.disjoint_left.2 fun x hxC hxD => hne ?_
    rcases h𝓑.subset_or_subset (hR hCR) (hR hDR) hxC hxD with h' | h'
    · exact (hCmax D hDR h' hDA).symm
    · exact hDmax C hCR h' hCA
  · refine Set.Subset.antisymm
      (Set.sUnion_subset fun C hC => (Finset.mem_filter.1 hC).2.1.subset) fun x hx => ?_
    -- An even number of members contain `x`, so they are not just the members that contain `A`.
    obtain ⟨D, hDR, hDA, hxD⟩ : ∃ D ∈ R, D ⊂ A ∧ x ∈ D := by
      by_contra! hno
      have hfilter : R.filter (x ∈ ·) = R.filter (A ⊆ ·) := by
        refine Finset.filter_congr fun D hD => ⟨fun hxD => ?_, fun hAD => hAD hx⟩
        rcases h𝓑.subset_or_subset (hR hA) (hR hD) hx hxD with h' | h'
        · exact h'
        · by_contra hAD
          exact hno D hD ⟨h', hAD⟩ hxD
      have hx' : x ∈ oddSet R := by
        rw [oddSet, Set.mem_ofPred_eq, hfilter]
        exact hodd
      simp [h] at hx'
    obtain ⟨C, hDC, hC⟩ := (R.filter (· ⊂ A)).exists_le_maximal (Finset.mem_filter.2 ⟨hDR, hDA⟩)
    obtain ⟨hCR, hCA⟩ := Finset.mem_filter.1 hC.prop
    exact ⟨C, Finset.mem_filter.2 ⟨hCR, hCA, fun D' hD' hCD' hD'A =>
      (hC.eq_of_le (Finset.mem_filter.2 ⟨hD', hD'A⟩) hCD').symm⟩, hDC hxD⟩

/-- Let `R` be a finite family of balls whose sum modulo two is zero. Then every member `B` of `R`
belongs to a splitting that takes place in `R`: there are a member `A` of `R` and a splitting of `A`
into members of `R` such that `B` is one of these balls. -/
theorem IsBallFamily.exists_isSplitting_of_oddSet_eq_empty (h𝓑 : IsBallFamily 𝓑)
    {R : Finset (Set X)} (hR : (R : Set (Set X)) ⊆ 𝓑) (h : oddSet R = ∅) {B : Set X} (hB : B ∈ R) :
    ∃ A ∈ R, ∃ 𝒞 ⊆ R, IsSplitting 𝓑 A 𝒞 ∧ (B = A ∨ B ∈ 𝒞) := by
  classical
  rcases Nat.even_or_odd (R.filter (B ⊆ ·)).card with heven | hodd
  swap
  · obtain ⟨𝒞, h𝒞R, h𝒞, -⟩ := h𝓑.exists_isSplitting_of_odd hR h hB hodd
    exact ⟨B, hB, 𝒞, h𝒞R, h𝒞, .inl rfl⟩
  -- the smallest member `A` of `R` that properly contains `B`
  obtain ⟨A, hA⟩ : ∃ A, Minimal (· ∈ R.filter (B ⊂ ·)) A := by
    refine Finset.exists_minimal ?_
    by_contra hne
    have : R.filter (B ⊆ ·) = {B} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hD, hBD⟩ => ?_, by rintro rfl; exact ⟨hB, subset_rfl⟩⟩
      by_contra hDB
      exact hne ⟨D, Finset.mem_filter.2 ⟨hD, hBD.ssubset_of_ne (Ne.symm hDB)⟩⟩
    simp [this] at heven
  obtain ⟨hAR, hBA⟩ := Finset.mem_filter.1 hA.prop
  have hmin (D : Set X) (hD : D ∈ R) (hBD : B ⊆ D) (hDA : D ⊂ A) : D = B := by
    by_contra hne
    exact hA.not_lt (Finset.mem_filter.2 ⟨hD, hBD.ssubset_of_ne (Ne.symm hne)⟩) hDA
  have hinsert : R.filter (B ⊆ ·) = insert B (R.filter (A ⊆ ·)) := by
    ext D
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hD, hBD⟩
      obtain ⟨x, hx⟩ := h𝓑.nonempty B (hR hB)
      rcases h𝓑.subset_or_subset (hR hAR) (hR hD) (hBA.subset hx) (hBD hx) with h' | h'
      · exact .inr ⟨hD, h'⟩
      · rcases h'.eq_or_ssubset with rfl | h'
        · exact .inr ⟨hD, subset_rfl⟩
        · exact .inl (hmin D hD hBD h')
    · rintro (rfl | ⟨hD, hAD⟩)
      · exact ⟨hB, subset_rfl⟩
      · exact ⟨hD, hBA.subset.trans hAD⟩
  have hodd : Odd (R.filter (A ⊆ ·)).card := by
    rw [hinsert, Finset.card_insert_of_notMem (by simp [hBA.not_subset]), Nat.even_add_one,
      Nat.not_even_iff_odd] at heven
    exact heven
  obtain ⟨𝒞, h𝒞R, h𝒞, hmem⟩ := h𝓑.exists_isSplitting_of_odd hR h hAR hodd
  exact ⟨A, hAR, 𝒞, h𝒞R, h𝒞, .inr (hmem B hB hBA hmin)⟩

/-- A ball and the members of a splitting of this ball have the sum zero modulo two. -/
theorem IsSplitting.oddSet_insert [DecidableEq (Set X)] {A : Set X} {𝒞 : Finset (Set X)}
    (h𝒞 : IsSplitting 𝓑 A 𝒞) : oddSet (insert A 𝒞) = ∅ := by
  classical
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  simp only [oddSet, Set.mem_ofPred_eq] at hx
  have hA : A ∉ 𝒞 := fun hA => (h𝒞.ssubset A hA).ne rfl
  by_cases hxA : x ∈ A
  · obtain ⟨C, hC, hxC⟩ : ∃ C ∈ 𝒞, x ∈ C := by simpa [← h𝒞.sUnion_eq] using hxA
    have : (insert A 𝒞).filter (x ∈ ·) = {A, C} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hD, hxD⟩ => hD.imp_right fun hD => ?_, ?_⟩
      · exact h𝒞.pairwiseDisjoint.elim_set hD hC x hxD hxC
      · rintro (rfl | rfl)
        exacts [⟨.inl rfl, hxA⟩, ⟨.inr hC, hxC⟩]
    rw [this, Finset.card_pair (ne_of_mem_of_not_mem hC hA).symm] at hx
    exact absurd hx (by decide)
  · have : (insert A 𝒞).filter (x ∈ ·) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun D hD hxD => hxA ?_
      rcases Finset.mem_insert.1 hD with rfl | hD
      exacts [hxD, (h𝒞.ssubset D hD).subset hxD]
    simp [this] at hx

/-! ### Reduced representations -/

/-- A bound for the number of balls that belong to reduced representations of a given set with at
most `n` members. -/
def reducedBound (n : ℕ) : ℕ := n + n * ((2 * n + 1) * (1 + splittingBound (2 * n)))

/-- There are at most `reducedBound n` balls that occur in the reduced representations of a given
set with at most `n` members.

Let `R₀` be one of these representations. If a ball `B` belongs to another one, `R`, but not to
`R₀`, then the symmetric difference of `R` and `R₀` has the sum zero, so it contains a ball `A` and
a splitting of `A` such that `B` is one of these balls. Since `R` is reduced, one of these balls,
`D`, belongs to `R₀`. The numbers of possibilities for `D`, for `A` if `D` is given, and for `B` if
`A` is given, are bounded. -/
theorem IsBallFamily.encard_isReduced_le (h𝓑 : IsBallFamily 𝓑) (n : ℕ) (Y : Set X) :
    {B | ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y ∧ IsReduced R ∧ R.card ≤ n ∧
      B ∈ R}.encard ≤ reducedBound n := by
  classical
  rcases Set.eq_empty_or_nonempty {B | ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧ oddSet R = Y ∧
    IsReduced R ∧ R.card ≤ n ∧ B ∈ R} with h | ⟨-, R₀, hR₀, hY₀, -, hn₀, -⟩
  · simp [h]
  -- the possibilities for `A` if `D` is given, and for `B` if `A` is given
  let 𝒜 (D : Set X) : Set (Set X) :=
    {D} ∪ {A ∈ 𝓑 | ∃ 𝒞, IsSplitting 𝓑 A 𝒞 ∧ D ∈ 𝒞 ∧ 𝒞.card ≤ 2 * n}
  let 𝒮 (A : Set X) : Set (Set X) := {A} ∪ {B | ∃ 𝒞, IsSplitting 𝓑 A 𝒞 ∧ 𝒞.card ≤ 2 * n ∧ B ∈ 𝒞}
  have h𝒜 (D : Set X) : (𝒜 D).encard ≤ (2 * n + 1 : ℕ) := by
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_singleton, Nat.cast_add, Nat.cast_one, add_comm]
    gcongr
    exact h𝓑.encard_isSplitting_le D (2 * n)
  have h𝒮 (A : Set X) (hA : A ∈ 𝓑) : (𝒮 A).encard ≤ (1 + splittingBound (2 * n) : ℕ) := by
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_singleton, Nat.cast_add, Nat.cast_one]
    gcongr
    exact h𝓑.encard_mem_isSplitting_le (2 * n) hA
  have hR₀card : (R₀ : Set (Set X)).encard ≤ n := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 hn₀
  refine (Set.encard_le_encard (t := (R₀ : Set (Set X)) ∪ ⋃ D ∈ (R₀ : Set (Set X)), ⋃ A ∈ 𝒜 D, 𝒮 A)
    ?_).trans ((Set.encard_union_le _ _).trans ?_)
  · rintro B ⟨R, hR, hY, hred, hn, hB⟩
    by_cases hB₀ : B ∈ R₀
    · exact .inl hB₀
    have hsymm : ((symmDiff R R₀ : Finset (Set X)) : Set (Set X)) ⊆ 𝓑 := fun D hD => by
      rcases Finset.mem_symmDiff.1 (Finset.mem_coe.1 hD) with ⟨hD, -⟩ | ⟨hD, -⟩
      exacts [hR hD, hR₀ hD]
    have hzero : oddSet (symmDiff R R₀) = ∅ := by
      rw [oddSet_symmDiff, hY, hY₀, symmDiff_self, Set.bot_eq_empty]
    obtain ⟨A, hA, 𝒞, h𝒞sub, h𝒞, hBA⟩ := h𝓑.exists_isSplitting_of_oddSet_eq_empty hsymm hzero
      (Finset.mem_symmDiff.2 (.inl ⟨hB, hB₀⟩))
    have hcard : 𝒞.card ≤ 2 * n :=
      calc 𝒞.card ≤ (R ∪ R₀).card := Finset.card_le_card (h𝒞sub.trans symmDiff_le_sup)
        _ ≤ R.card + R₀.card := Finset.card_union_le R R₀
        _ ≤ 2 * n := by omega
    -- Since `R` is reduced, one of the balls belongs to `R₀`.
    obtain ⟨D, hD, hDR⟩ : ∃ D ∈ insert A 𝒞, D ∉ R := by
      by_contra! hsub
      have := hred (insert A 𝒞) hsub (Finset.insert_nonempty A 𝒞)
      simp [h𝒞.oddSet_insert] at this
    have hDsymm : D ∈ symmDiff R R₀ := by
      rcases Finset.mem_insert.1 hD with rfl | hD
      exacts [hA, h𝒞sub hD]
    have hDR₀ : D ∈ R₀ := by
      rcases Finset.mem_symmDiff.1 hDsymm with ⟨hD, -⟩ | ⟨hD, -⟩
      exacts [absurd hD hDR, hD]
    refine .inr (Set.mem_biUnion (Finset.mem_coe.2 hDR₀) (Set.mem_biUnion (x := A) ?_ ?_))
    · rcases Finset.mem_insert.1 hD with rfl | hD
      exacts [.inl rfl, .inr ⟨hsymm hA, 𝒞, h𝒞, hD, hcard⟩]
    · rcases hBA with rfl | hB𝒞
      exacts [.inl rfl, .inr ⟨𝒞, h𝒞, hcard, hB𝒞⟩]
  · rw [reducedBound, Nat.cast_add]
    refine add_le_add hR₀card ?_
    rw [Nat.cast_mul]
    refine Set.encard_biUnion_le_mul hR₀card fun D hD => ?_
    rw [Nat.cast_mul]
    refine Set.encard_biUnion_le_mul (h𝒜 D) fun A hA => h𝒮 A ?_
    rcases hA with rfl | hA
    exacts [hR₀ hD, hA.1]

/-- The boundary for a finite set `S` has at most `2 ^ S.card * (q * reducedBound n)` members. -/
theorem encard_boundary_le (h𝓑 : IsBallFamily 𝓑) {q : ℕ} (f : X → Fin q → Set I) (n : ℕ)
    (S : Finset I) : (boundary 𝓑 f n S).encard ≤ (2 ^ S.card * (q * reducedBound n) : ℕ) := by
  have hsub : boundary 𝓑 f n S ⊆ ⋃ α ∈ (S.powerset : Set (Finset I)),
      ⋃ k ∈ (Finset.range q : Set ℕ), {B | ∃ R : Finset (Set X), (R : Set (Set X)) ⊆ 𝓑 ∧
        oddSet R = level f S α k ∧ IsReduced R ∧ R.card ≤ n ∧ B ∈ R} := by
    rintro B ⟨α, hα, -, k, hk, hB⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_powerset.2 hα))
      (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) hB)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  refine Set.encard_biUnion_le_mul ?_ fun α _ => Set.encard_biUnion_le_mul ?_ fun k _ =>
    h𝓑.encard_isReduced_le n _
  · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_powerset]
  · rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

end P0052
