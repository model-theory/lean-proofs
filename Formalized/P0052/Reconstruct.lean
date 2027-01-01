module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

/-!
# P0052: sets that are determined by their patterns on small sets

The *pattern* of a set `Z` on a finite set `S` is the set `{i ∈ S | i ∈ Z}`. Let `I'` be a set, and
suppose that for every set `S ⊆ I'` with at most `2 * q - 1` elements a set `P S` of at most `q`
patterns on `S` is given, such that `P S'` consists of the restrictions of the members of `P S`
whenever `S' ⊆ S` (`P0052.IsPatternSystem`).

Then there are at most `q` sets `Z ⊆ I'` that have only patterns from `P` on the subsets of `I'`
with at most `q` elements (`P0052.IsPatternSystem.encard_isRealized_le`). They are determined by the
patterns on a fixed set `S₀` with at most `q - 1` elements: such a pattern has only one extension to
`S₀ ∪ {i}` for every `i ∈ I'`, and `Z` is the set of all `i` that belong to this extension
(`P0052.extensionSet`). If a set `Y` has only patterns from `P` on the subsets of a set `J ⊆ I'`
with at most `q` elements, then `Y` agrees on `J` with one of the sets `Z`
(`P0052.IsPatternSystem.exists_extensionSet`).
-/

@[expose] public section

namespace P0052

variable {I : Type*}

/-- `k` different sets can be told apart by `k - 1` points, and these points can be chosen in the
union of the sets. -/
theorem exists_separating (𝓩 : Finset (Set I)) (h𝓩 : 𝓩.Nonempty) :
    ∃ S : Finset I, S.card + 1 ≤ 𝓩.card ∧ (∀ i ∈ S, ∃ Z ∈ 𝓩, i ∈ Z) ∧
      ∀ Z ∈ 𝓩, ∀ Z' ∈ 𝓩, (∀ i ∈ S, i ∈ Z ↔ i ∈ Z') → Z = Z' := by
  classical
  induction h𝓩 using Finset.Nonempty.cons_induction with
  | singleton Z => exact ⟨∅, by simp, by simp, by simp⟩
  | cons Z₀ 𝓩 hZ₀ h𝓩 ih =>
    obtain ⟨S, hcard, hS, hsep⟩ := ih
    by_cases h : ∃ Z ∈ 𝓩, ∀ i ∈ S, i ∈ Z ↔ i ∈ Z₀
    · -- at most one of the old sets agrees with the new set on `S`, and one more point is enough
      obtain ⟨Z₁, hZ₁, h⟩ := h
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ Z₁ ↔ i ∈ Z₀) := by
        by_contra! h'
        exact hZ₀ (Set.ext h' ▸ hZ₁)
      have key : ∀ Z ∈ 𝓩, (∀ k ∈ insert i S, k ∈ Z ↔ k ∈ Z₀) → Z = Z₀ := fun Z hZ hk =>
        absurd (hsep Z hZ Z₁ hZ₁ (fun k hkS =>
          (hk k (Finset.mem_insert_of_mem hkS)).trans (h k hkS).symm) ▸
            hk i (Finset.mem_insert_self i S)) hi
      refine ⟨insert i S, ?_, ?_, ?_⟩
      · rw [Finset.card_cons]
        exact Nat.succ_le_succ ((Finset.card_insert_le i S).trans hcard)
      · intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · by_cases hk : k ∈ Z₀
          · exact ⟨Z₀, Finset.mem_cons_self _ _, hk⟩
          · exact ⟨Z₁, Finset.mem_cons_of_mem hZ₁, by tauto⟩
        · obtain ⟨Z, hZ, hkZ⟩ := hS k hk
          exact ⟨Z, Finset.mem_cons_of_mem hZ, hkZ⟩
      · intro Z hZ Z' hZ' hk
        rcases Finset.mem_cons.1 hZ with rfl | h1 <;> rcases Finset.mem_cons.1 hZ' with rfl | h2
        · rfl
        · exact (key Z' h2 fun k hkS => (hk k hkS).symm).symm
        · exact key Z h1 hk
        · exact hsep Z h1 Z' h2 fun k hkS => hk k (Finset.mem_insert_of_mem hkS)
    · refine ⟨S, hcard.trans (Finset.card_le_card (Finset.subset_cons _)), fun k hk => ?_, ?_⟩
      · obtain ⟨Z, hZ, hkZ⟩ := hS k hk
        exact ⟨Z, Finset.mem_cons_of_mem hZ, hkZ⟩
      · intro Z hZ Z' hZ' hk
        rcases Finset.mem_cons.1 hZ with rfl | h1 <;> rcases Finset.mem_cons.1 hZ' with rfl | h2
        · rfl
        · exact absurd ⟨Z', h2, fun k hkS => (hk k hkS).symm⟩ h
        · exact absurd ⟨Z, h1, hk⟩ h
        · exact hsep Z h1 Z' h2 hk

/-- A system of at most `q` patterns on every subset of `I'` with at most `2 * q - 1` elements. The
pattern of a set `Z` on `S` is the set `{i ∈ S | i ∈ Z}`. -/
structure IsPatternSystem (q : ℕ) (I' : Set I) (P : Finset I → Set (Finset I)) : Prop where
  subset : ∀ S : Finset I, ↑S ⊆ I' → S.card ≤ 2 * q - 1 → ∀ α ∈ P S, α ⊆ S
  nonempty : ∀ S : Finset I, ↑S ⊆ I' → S.card ≤ 2 * q - 1 → (P S).Nonempty
  encard_le : ∀ S : Finset I, ↑S ⊆ I' → S.card ≤ 2 * q - 1 → (P S).encard ≤ q
  restrict : ∀ S S' : Finset I, ↑S ⊆ I' → S.card ≤ 2 * q - 1 → S' ⊆ S → ∀ α' : Finset I,
    α' ∈ P S' ↔ ∃ α ∈ P S, ∀ i, i ∈ α' ↔ i ∈ S' ∧ i ∈ α

/-- The set `Z` has only patterns from `P` on the subsets of `I'` with at most `q` elements. -/
def IsRealized (q : ℕ) (I' : Set I) (P : Finset I → Set (Finset I)) (Z : Set I) : Prop :=
  Z ⊆ I' ∧ ∀ S : Finset I, ↑S ⊆ I' → S.card ≤ q → ∃ α ∈ P S, ∀ i ∈ S, i ∈ α ↔ i ∈ Z

open scoped Classical in
/-- The set of all `i ∈ I'` for which the pattern `α` on `S₀` has an extension to `S₀ ∪ {i}` in `P`
that contains `i`. -/
def extensionSet (I' : Set I) (P : Finset I → Set (Finset I)) (S₀ α : Finset I) : Set I :=
  {i ∈ I' | ∃ β ∈ P (insert i S₀), (∀ j ∈ S₀, j ∈ β ↔ j ∈ α) ∧ i ∈ β}

variable {q : ℕ} {I' : Set I} {P : Finset I → Set (Finset I)}

/-- The set `S₀` has fewer than `q` elements, and no other set has more patterns than `S₀`. -/
structure IsBase (q : ℕ) (I' : Set I) (P : Finset I → Set (Finset I)) (S₀ : Finset I) : Prop where
  subset : ↑S₀ ⊆ I'
  card_lt : S₀.card + 1 ≤ q
  encard_le : ∀ S : Finset I, ↑S ⊆ I' → S.card ≤ 2 * q - 1 → (P S).encard ≤ (P S₀).encard

/-- The restriction of a pattern on `S` to a subset `S'` of `S`. -/
theorem IsPatternSystem.exists_restrict (h : IsPatternSystem q I' P) {S S' : Finset I}
    (hS : ↑S ⊆ I') (hcard : S.card ≤ 2 * q - 1) (hS' : S' ⊆ S) {β : Finset I} (hβ : β ∈ P S) :
    ∃ γ ∈ P S', ∀ i, i ∈ γ ↔ i ∈ S' ∧ i ∈ β := by
  classical
  have h1 (i : I) : i ∈ {i ∈ S' | i ∈ β} ↔ i ∈ S' ∧ i ∈ β := Finset.mem_filter
  exact ⟨{i ∈ S' | i ∈ β}, (h.restrict S S' hS hcard hS' _).2 ⟨β, hβ, h1⟩, h1⟩

/-- There are only finitely many patterns on every small set. -/
theorem IsPatternSystem.finite (h : IsPatternSystem q I' P) {S : Finset I} (hS : ↑S ⊆ I')
    (hcard : S.card ≤ 2 * q - 1) : (P S).Finite :=
  Set.finite_of_encard_le_coe (h.encard_le S hS hcard)

/-- There is a base. We choose a set with the largest number of patterns. Fewer than `q` of its
elements are enough to distinguish these patterns. -/
theorem IsPatternSystem.exists_isBase (h : IsPatternSystem q I' P) : ∃ S₀, IsBase q I' P S₀ := by
  classical
  obtain ⟨S, hS, hcard, hmax⟩ : ∃ S : Finset I, ↑S ⊆ I' ∧ S.card ≤ 2 * q - 1 ∧
      ∀ S' : Finset I, ↑S' ⊆ I' → S'.card ≤ 2 * q - 1 → (P S').encard ≤ (P S).encard := by
    have hfin : ((fun S => (P S).encard) '' {S | ↑S ⊆ I' ∧ S.card ≤ 2 * q - 1}).Finite := by
      refine ((Set.finite_le_nat q).image ((↑) : ℕ → ℕ∞)).subset ?_
      rintro _ ⟨S, ⟨hS, hcard⟩, rfl⟩
      obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.1 (h.encard_le S hS hcard)
      exact ⟨n, hle, hn.symm⟩
    obtain ⟨S, ⟨hS, hcard⟩, hmax⟩ := Set.Finite.exists_maximalFor' _ _ hfin ⟨∅, by simp⟩
    exact ⟨S, hS, hcard, fun S' hS' hcard' =>
      (le_total (P S).encard (P S').encard).elim (hmax ⟨hS', hcard'⟩) id⟩
  let 𝓩 : Finset (Set I) := (h.finite hS hcard).toFinset.image fun α : Finset I => (α : Set I)
  have h𝓩 {α : Finset I} (hα : α ∈ P S) : (α : Set I) ∈ 𝓩 :=
    Finset.mem_image_of_mem _ ((h.finite hS hcard).mem_toFinset.2 hα)
  obtain ⟨α₀, hα₀⟩ := h.nonempty S hS hcard
  obtain ⟨S₀, hcard₀, hS₀, hsep⟩ := exists_separating 𝓩 ⟨_, h𝓩 hα₀⟩
  have hS₀S : S₀ ⊆ S := by
    intro i hi
    obtain ⟨Z, hZ, hiZ⟩ := hS₀ i hi
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hZ
    exact h.subset S hS hcard α ((h.finite hS hcard).mem_toFinset.1 hα) hiZ
  refine ⟨S₀, (Finset.coe_subset.2 hS₀S).trans hS, ?_, fun S' hS' hcard' => ?_⟩
  · refine hcard₀.trans (Finset.card_image_le.trans ?_)
    rw [← Set.ncard_eq_toFinset_card _ (h.finite hS hcard)]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (h.encard_le S hS hcard)).2
  · refine (hmax S' hS' hcard').trans
      (Set.encard_le_encard_of_injOn (f := fun α => {i ∈ S₀ | i ∈ α}) (fun α hα => ?_) ?_)
    · obtain ⟨γ, hγ, h1⟩ := h.exists_restrict hS hcard hS₀S hα
      rwa [show γ = {i ∈ S₀ | i ∈ α} by ext i; rw [h1, Finset.mem_filter]] at hγ
    · intro α hα β hβ hαβ
      refine Finset.coe_injective (hsep _ (h𝓩 hα) _ (h𝓩 hβ) fun i hi => ?_)
      have := Finset.ext_iff.1 hαβ i
      simpa [hi] using this

variable {S₀ S S₁ α β : Finset I}

/-- If `S₀` is a base, then a pattern on `S₀` has at most one extension to a larger set. -/
theorem IsBase.eq_of_forall_iff (h₀ : IsBase q I' P S₀) (h : IsPatternSystem q I' P)
    (hS : ↑S ⊆ I') (hcard : S.card ≤ 2 * q - 1) (hS₀ : S₀ ⊆ S) (hα : α ∈ P S) (hβ : β ∈ P S)
    (hαβ : ∀ i ∈ S₀, i ∈ α ↔ i ∈ β) : α = β := by
  classical
  let ρ (α : Finset I) : Finset I := {i ∈ S₀ | i ∈ α}
  have h1 : P S₀ ⊆ ρ '' P S := by
    intro γ hγ
    obtain ⟨α, hα, h2⟩ := (h.restrict S S₀ hS hcard hS₀ γ).1 hγ
    exact ⟨α, hα, by ext i; rw [h2, Finset.mem_filter]⟩
  have h2 : (ρ '' P S).encard = (P S).encard := (Set.encard_image_le _ _).antisymm
    ((h₀.encard_le S hS hcard).trans (Set.encard_le_encard h1))
  exact (h.finite hS hcard).injOn_of_encard_image_eq h2 hα hβ (Finset.filter_congr hαβ)

/-- A base together with `q` more points is small enough for the assumptions on `P`. -/
theorem IsBase.card_union_le (h₀ : IsBase q I' P S₀) [DecidableEq I] (hcard : S₁.card ≤ q) :
    (S₀ ∪ S₁).card ≤ 2 * q - 1 := by
  have h1 := Finset.card_union_le S₀ S₁
  have h2 := h₀.card_lt
  lia

/-- The set `extensionSet I' P S₀ α` is given by the unique extensions of the pattern `α`. -/
theorem IsBase.mem_extensionSet_iff (h₀ : IsBase q I' P S₀) (h : IsPatternSystem q I' P)
    (hS : ↑S ⊆ I') (hcard : S.card ≤ 2 * q - 1) (hS₀ : S₀ ⊆ S) (hβ : β ∈ P S)
    (hαβ : ∀ i ∈ S₀, i ∈ β ↔ i ∈ α) {i : I} (hi : i ∈ S) :
    i ∈ extensionSet I' P S₀ α ↔ i ∈ β := by
  classical
  have hiS : insert i S₀ ⊆ S := Finset.insert_subset hi hS₀
  constructor
  · rintro ⟨-, β', hβ', h1, h2⟩
    obtain ⟨γ, hγ, h3⟩ := (h.restrict S _ hS hcard hiS β').1 hβ'
    have h4 : γ = β := h₀.eq_of_forall_iff h hS hcard hS₀ hγ hβ fun j hj => by
      rw [hαβ j hj, ← h1 j hj, h3, and_iff_right (Finset.mem_insert_of_mem hj)]
    exact h4 ▸ ((h3 i).1 h2).2
  · intro h1
    obtain ⟨γ, hγ, h2⟩ := h.exists_restrict hS hcard hiS hβ
    refine ⟨hS hi, γ, hγ, fun j hj => ?_, (h2 i).2 ⟨Finset.mem_insert_self _ _, h1⟩⟩
    rw [h2, and_iff_right (Finset.mem_insert_of_mem hj), hαβ j hj]

/-- For a pattern `α` on a base, the set `extensionSet I' P S₀ α` has only patterns from `P`. -/
theorem IsBase.isRealized_extensionSet (h₀ : IsBase q I' P S₀) (h : IsPatternSystem q I' P)
    (hα : α ∈ P S₀) : IsRealized q I' P (extensionSet I' P S₀ α) := by
  classical
  refine ⟨fun i hi => hi.1, fun S₁ hS₁ hcard => ?_⟩
  have hS : ↑(S₀ ∪ S₁) ⊆ I' := by simpa using ⟨h₀.subset, hS₁⟩
  have hcard := h₀.card_union_le hcard
  obtain ⟨β, hβ, h1⟩ := (h.restrict _ S₀ hS hcard Finset.subset_union_left α).1 hα
  obtain ⟨γ, hγ, h2⟩ := h.exists_restrict hS hcard Finset.subset_union_right hβ
  refine ⟨γ, hγ, fun i hi => ?_⟩
  rw [h2, and_iff_right hi, h₀.mem_extensionSet_iff h hS hcard Finset.subset_union_left hβ
    (fun j hj => by rw [h1, and_iff_right hj]) (Finset.mem_union_right _ hi)]

/-- Every pattern on a set with at most `q` elements is the pattern of one of the sets
`extensionSet I' P S₀ α`. -/
theorem IsBase.exists_forall_iff (h₀ : IsBase q I' P S₀) (h : IsPatternSystem q I' P)
    (hS₁ : ↑S₁ ⊆ I') (hcard : S₁.card ≤ q) (hβ : β ∈ P S₁) :
    ∃ α ∈ P S₀, ∀ i ∈ S₁, i ∈ β ↔ i ∈ extensionSet I' P S₀ α := by
  classical
  have hS : ↑(S₀ ∪ S₁) ⊆ I' := by simpa using ⟨h₀.subset, hS₁⟩
  have hcard := h₀.card_union_le hcard
  obtain ⟨γ, hγ, h1⟩ := (h.restrict _ S₁ hS hcard Finset.subset_union_right β).1 hβ
  obtain ⟨α, hα, h2⟩ := h.exists_restrict hS hcard Finset.subset_union_left hγ
  refine ⟨α, hα, fun i hi => ?_⟩
  rw [h1, and_iff_right hi, h₀.mem_extensionSet_iff h hS hcard Finset.subset_union_left hγ
    (fun j hj => by rw [h2, and_iff_right hj]) (Finset.mem_union_right _ hi)]

/-- Let `S₀` be a base. If `Y` has only patterns from `P` on the subsets of `J` with at most `q`
elements, then `Y` agrees on `J` with one of the sets `extensionSet I' P S₀ α`. Otherwise we choose
for every `α` a point of `J` at which the two sets differ. There are at most `q` such points, and
the pattern of `Y` on the set of these points does not belong to `P`. -/
theorem IsBase.exists_extensionSet (h₀ : IsBase q I' P S₀) (h : IsPatternSystem q I' P) {J : Set I}
    (hJ : J ⊆ I') {Y : Set I}
    (hY : ∀ S : Finset I, ↑S ⊆ J → S.card ≤ q → ∃ α ∈ P S, ∀ i ∈ S, i ∈ α ↔ i ∈ Y) :
    ∃ α ∈ P S₀, ∀ i ∈ J, i ∈ extensionSet I' P S₀ α ↔ i ∈ Y := by
  classical
  by_contra! hne
  have h1 : ∀ α : P S₀, ∃ i ∈ J, ¬ (i ∈ extensionSet I' P S₀ α ↔ i ∈ Y) := fun α => by
    obtain ⟨i, hiJ, hi⟩ := hne α α.2
    exact ⟨i, hiJ, by tauto⟩
  choose i hiJ hi using h1
  have hcard₀ : S₀.card ≤ 2 * q - 1 := by
    have := h₀.card_lt
    lia
  have hfin := h.finite h₀.subset hcard₀
  have := hfin.fintype
  let S₁ : Finset I := Finset.univ.image i
  have hS₁ : ↑S₁ ⊆ J := by
    intro k hk
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hk)
    exact hiJ α
  have hcard : S₁.card ≤ q := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 (h.encard_le S₀ h₀.subset hcard₀)).2
  obtain ⟨β, hβ, h2⟩ := hY S₁ hS₁ hcard
  obtain ⟨α, hα, h3⟩ := h₀.exists_forall_iff h (hS₁.trans hJ) hcard hβ
  have h4 : i ⟨α, hα⟩ ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact hi ⟨α, hα⟩ ((h3 _ h4).symm.trans (h2 _ h4))

/-- At most `q` sets have only patterns from `P` on the subsets of `I'` with at most `q`
elements. -/
theorem IsPatternSystem.encard_isRealized_le (h : IsPatternSystem q I' P) (_hq : 1 ≤ q) :
    {Z | IsRealized q I' P Z}.encard ≤ q := by
  obtain ⟨S₀, h₀⟩ := h.exists_isBase
  have h1 : {Z | IsRealized q I' P Z} ⊆ (fun α => extensionSet I' P S₀ α) '' P S₀ := by
    rintro Z ⟨hZ, hZP⟩
    obtain ⟨α, hα, h2⟩ := h₀.exists_extensionSet h subset_rfl hZP
    exact ⟨α, hα, Set.ext fun i => ⟨fun hi => (h2 i hi.1).1 hi, fun hi => (h2 i (hZ hi)).2 hi⟩⟩
  refine (Set.encard_le_encard h1).trans ((Set.encard_image_le _ _).trans ?_)
  have := h₀.card_lt
  exact h.encard_le S₀ h₀.subset (by lia)

/-- If `Y` has only patterns from `P` on the subsets of `J` with at most `q` elements, then `Y`
agrees on `J` with a set that has only patterns from `P` on the subsets of `I'` with at most `q`
elements. This set is given by a pattern `α` on a set `S₀` with at most `q - 1` elements, and `S₀`
is not empty if `2 ≤ q`. -/
theorem IsPatternSystem.exists_extensionSet (h : IsPatternSystem q I' P) (hq : 1 ≤ q)
    {J : Set I} (hJ : J ⊆ I') (hJne : J.Nonempty) {Y : Set I}
    (hY : ∀ S : Finset I, ↑S ⊆ J → S.card ≤ q → ∃ α ∈ P S, ∀ i ∈ S, i ∈ α ↔ i ∈ Y) :
    ∃ S₀ α : Finset I, ↑S₀ ⊆ I' ∧ S₀.card + 1 ≤ q ∧ (S₀.Nonempty ∨ q = 1) ∧ α ⊆ S₀ ∧
      IsRealized q I' P (extensionSet I' P S₀ α) ∧ ∀ i ∈ J, i ∈ extensionSet I' P S₀ α ↔ i ∈ Y := by
  classical
  obtain ⟨S₀, h₀, hne⟩ : ∃ S₀, IsBase q I' P S₀ ∧ (S₀.Nonempty ∨ q = 1) := by
    obtain ⟨S₀, h₀⟩ := h.exists_isBase
    rcases S₀.eq_empty_or_nonempty with rfl | hne
    · -- if the empty set is a base and `2 ≤ q`, then every set with one element is a base
      rcases hq.eq_or_lt with rfl | hq
      · exact ⟨∅, h₀, .inr rfl⟩
      · obtain ⟨i, hi⟩ := hJne
        have hi' : ↑({i} : Finset I) ⊆ I' := by simpa using hJ hi
        have h1 : (P ∅).encard ≤ 1 := Set.encard_le_one_iff.2 fun α β hα hβ => by
          rw [Finset.subset_empty.1 (h.subset ∅ (by simp) (by simp) α hα),
            Finset.subset_empty.1 (h.subset ∅ (by simp) (by simp) β hβ)]
        have h2 : (P {i}).Nonempty := h.nonempty {i} hi' (by rw [Finset.card_singleton]; lia)
        exact ⟨{i}, ⟨hi', by rw [Finset.card_singleton]; exact hq, fun S hS hcard =>
          (h₀.encard_le S hS hcard).trans (h1.trans (Set.one_le_encard_iff_nonempty.2 h2))⟩,
          .inl (Finset.singleton_nonempty i)⟩
    · exact ⟨S₀, h₀, .inl hne⟩
  obtain ⟨α, hα, h1⟩ := h₀.exists_extensionSet h hJ hY
  have := h₀.card_lt
  exact ⟨S₀, α, h₀.subset, h₀.card_lt, hne, h.subset S₀ h₀.subset (by lia) α hα,
    h₀.isRealized_extensionSet h hα, h1⟩

end P0052
