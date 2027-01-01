module

public import Formalized.P0052.Energy
public import Formalized.P0052.Regions
public import Mathlib.Order.Hom.Basic
import Formalized.Common.EncardUnion
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# P0052: an invariant choice

This is the second part of Section 3 of the paper. For the indices `s` of a set `S` let functions
`r s` on sets `U s` of components be given, such that any two of them agree up to boundedly many
exceptions. The domains `U s` can be different, but they come from regions in a forest. The main
result `P0052.exists_invariant_choice` gives one function `w` that agrees with every `r s` up to
boundedly many exceptions and that is invariant under all symmetries of the data
(Proposition 3.1 of the paper).

1. There is a function that agrees with all given functions up to boundedly many exceptions
   (`P0052.ChoiceData.exists_almost_agreeing`). For finitely many components we take as few regions
   as possible that cover them, and use the functions of these regions. Then we take a limit along
   an ultrafilter. For this last step the paper uses the compactness theorem for propositional
   logic.
2. The set of all these functions is invariant, but none of its elements has to be. Any two elements
   differ only at boundedly many places of a window. So every window has at each place at most one
   dominant value in the sense of `P0052.Dominant`. It replaces the centre of a bounded set in a
   Hilbert space in the paper.
3. A place `l` is regular for an index `s` if `r s l` is the dominant value for all windows that
   belong to `s`. All but boundedly many places in `U s` are regular
   (`P0052.ChoiceData.encard_not_regular_le`), and if `l` is regular for `s` and for `t`, then
   `r s l = r t l` (`P0052.ChoiceData.regular_eq`). This gives the function `w`.
-/

@[expose] public section

namespace P0052

namespace ChoiceData

variable {β Λ S Ω : Type*} [PartialOrder β] {comp : β → Λ} {A : S → β} {H : S → Finset β}
  {U : S → Set Λ} {r : S → Λ → Ω} {K N : ℕ} (D : ChoiceData comp A H U r K N)

/-! ### Functions that almost agree with all given functions -/

/-- The bound in `P0052.ChoiceData.exists_almost_agreeing`. -/
def agreeBound (K N : ℕ) : ℕ := (1 + (K + 1) * (1 + K * 2 ^ K)) * (K + N)

include D

/-- For every finite set `Λ₀` there is a function that almost agrees on `Λ₀` with all given
functions. -/
theorem exists_almost_agreeing_on (Λ₀ : Finset Λ) : ∃ κ : Λ → Option Ω,
    ∀ s, {l ∈ U s | l ∈ Λ₀ ∧ κ l ≠ some (r s l)}.encard ≤ agreeBound K N := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨fun _ => none, fun s => isEmptyElim s⟩
  have : Nonempty β := hS.map A
  -- We choose a representative of every component.
  choose! rep hrep using fun l (hl : l ∈ Set.range comp) => hl
  -- Let `T` be a smallest set of indices whose regions contain all representatives of members of
  -- `Λ₀` that lie in any region.
  have hex : ∃ n, ∃ T : Finset S, T.card = n ∧ ∀ l ∈ Λ₀, (∃ s, rep l ∈ region (A s) (H s)) →
      ∃ t ∈ T, rep l ∈ region (A t) (H t) := by
    choose! g hg using fun l (h : ∃ s, rep l ∈ region (A s) (H s)) => h
    exact ⟨_, Λ₀.image g, rfl, fun l hl h => ⟨g l, Finset.mem_image_of_mem _ hl, hg l h⟩⟩
  obtain ⟨T, hTcard, hT⟩ := Nat.find_spec hex
  have hmin (T' : Finset S) (hT' : ∀ l ∈ Λ₀, (∃ s, rep l ∈ region (A s) (H s)) →
      ∃ t ∈ T', rep l ∈ region (A t) (H t)) : T.card ≤ T'.card :=
    hTcard ▸ Nat.find_min' hex ⟨T', rfl, hT'⟩
  -- By minimality, every region meets boundedly many of the regions with an index in `T`.
  let near (s : S) : Finset S :=
    T.filter fun t => (region (A s) (H s) ∩ region (A t) (H t)).Nonempty
  have hnear (s : S) : (near s).card ≤ 1 + (K + 1) * (1 + K * 2 ^ K) := by
    obtain ⟨S₁, -, hcard, hcov⟩ :=
      D.cover_of_meeting s (near s) fun t ht => (Finset.mem_filter.1 ht).2
    have h₁ := hmin (insert s ((T \ near s) ∪ S₁)) fun l hl h => by
      obtain ⟨t, ht, hlt⟩ := hT l hl h
      by_cases hts : t ∈ near s
      · rcases hcov t hts _ hlt with h' | ⟨t', ht', h'⟩
        · exact ⟨s, Finset.mem_insert_self _ _, h'⟩
        · exact ⟨t', by simp [ht'], h'⟩
      · exact ⟨t, by simp [ht, hts], hlt⟩
    have h₂ := (Finset.card_insert_le s ((T \ near s) ∪ S₁)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
    have h₃ : (T \ near s).card = T.card - (near s).card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    have h₄ : (near s).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  -- At every component we take the value of one of these functions.
  choose! τ hτT hτ using fun l (h : ∃ t ∈ T, rep l ∈ region (A t) (H t)) => h
  refine ⟨fun l => if l ∈ U (τ l) then some (r (τ l) l) else none, fun s => ?_⟩
  have hsub : {l ∈ U s | l ∈ Λ₀ ∧ (if l ∈ U (τ l) then some (r (τ l) l) else none) ≠ some (r s l)} ⊆
      ⋃ t ∈ (near s : Set S), (comp '' region (A t) (H t) \ U t) ∪
        {l | l ∈ U s ∧ l ∈ U t ∧ r s l ≠ r t l} := by
    rintro l ⟨hl, hlΛ, hne⟩
    have hcomp := hrep l (D.subset_range s hl)
    have hls : rep l ∈ region (A s) (H s) := D.mem_region s _ (hcomp.symm ▸ hl)
    have hT' := hT l hlΛ ⟨s, hls⟩
    refine Set.mem_iUnion₂.2 ⟨τ l, ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hτT l hT', _, hls, hτ l hT'⟩)
    · by_cases h : l ∈ U (τ l)
      · rw [ite_eq_left h] at hne
        exact .inr ⟨hl, h, fun h' => hne (congrArg some h'.symm)⟩
      · exact .inl ⟨⟨_, hτ l hT', hcomp⟩, h⟩
  refine (Set.encard_le_encard hsub).trans ((Set.encard_biUnion_le_mul (b := (K + N : ℕ))
    ((Set.encard_coe_eq_coe_finsetCard _).le.trans (Nat.cast_le.2 (hnear s))) fun t _ => ?_).trans
      (le_of_eq (by rw [agreeBound]; push_cast; rfl)))
  exact (Set.encard_union_le _ _).trans
    ((add_le_add (D.encard_diff_le t) (D.encard_ne_le s t)).trans (by push_cast; rfl))

/-- There is a function that almost agrees with all given functions. -/
theorem exists_almost_agreeing : ∃ κ : Λ → Option Ω,
    ∀ s, {l ∈ U s | κ l ≠ some (r s l)}.encard ≤ agreeBound K N := by
  classical
  -- We take a limit of the functions for the finite subsets of `Λ`.
  choose κ hκ using D.exists_almost_agreeing_on
  let 𝒰 : Ultrafilter (Finset Λ) := .of Filter.atTop
  have h𝒰 : (𝒰 : Filter (Finset Λ)) ≤ Filter.atTop := Ultrafilter.of_le _
  let κ' (l : Λ) : Option Ω :=
    if h : ∃ w, ∀ᶠ F in (𝒰 : Filter (Finset Λ)), κ F l = some w then some h.choose else none
  have key (l : Λ) (w : Ω) (hl : κ' l ≠ some w) :
      ∀ᶠ F in (𝒰 : Filter (Finset Λ)), κ F l ≠ some w := by
    rw [Ultrafilter.eventually_not]
    intro hw
    have h : ∃ w, ∀ᶠ F in (𝒰 : Filter (Finset Λ)), κ F l = some w := ⟨w, hw⟩
    obtain ⟨F, h₁, h₂⟩ := (hw.and h.choose_spec).exists
    exact hl ((dite_eq_left h).trans (h₂.symm.trans h₁))
  refine ⟨κ', fun s => ?_⟩
  by_contra! hlt
  obtain ⟨V, hV, hVcard⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hVfin : V.Finite := Set.finite_of_encard_eq_coe (k := agreeBound K N + 1)
    (by rw [hVcard]; push_cast; rfl)
  lift V to Finset Λ using hVfin
  obtain ⟨F, hF, hVF⟩ := (((Filter.eventually_all_finset V).2 fun l hl =>
    key l (r s l) (hV hl).2).and (h𝒰 (Filter.eventually_ge_atTop V))).exists
  have hsub : (V : Set Λ) ⊆ {l ∈ U s | l ∈ F ∧ κ F l ≠ some (r s l)} :=
    fun l hl => ⟨(hV hl).1, hVF hl, hF l hl⟩
  have := (Set.encard_le_encard hsub).trans (hκ F s)
  rw [hVcard] at this
  exact absurd this (not_le.2 (by exact_mod_cast Nat.lt_succ_self _))

omit D

/-! ### Regular places -/

/-- The functions that agree with all given functions up to `n` exceptions. -/
abbrev Agreeing (U : S → Set Λ) (r : S → Λ → Ω) (n : ℕ) : Type _ :=
  {κ : Λ → Option Ω // ∀ s, {l ∈ U s | κ l ≠ some (r s l)}.encard ≤ n}

/-- The place `l` is *regular* for the index `s` if the value `r s l` is dominant with respect to
all windows that belong to `s`. -/
def Regular (comp : β → Λ) (A : S → β) (H : S → Finset β) (U : S → Set Λ) (r : S → Λ → Ω) (n : ℕ)
    (s : S) (l : Λ) : Prop :=
  l ∈ U s ∧ ∀ t,
    (A s ∈ region (A t) (H t) → Dominant (Subtype.val : Agreeing U r n → Λ → Option Ω)
      (comp '' window A H s t) l (some (r s l))) ∧
    (A t ∈ region (A s) (H s) → Dominant (Subtype.val : Agreeing U r n → Λ → Option Ω)
      (comp '' window A H t s) l (some (r s l)))

include D

theorem differLE_window {s t : S} (h : A s ∈ region (A t) (H t)) (n : ℕ) :
    DifferLE (Subtype.val : Agreeing U r n → Λ → Option Ω) (comp '' window A H s t)
      (windowBound K n) :=
  fun κ κ' => D.encard_ne_window_le h κ.2 κ'.2

theorem subset_image_region (s : S) : U s ⊆ comp '' region (A s) (H s) := by
  intro l hl
  obtain ⟨x, rfl⟩ := D.subset_range s hl
  exact ⟨x, D.mem_region s x hl, rfl⟩

/-- If `l` is regular for `s` and for `t`, then the given functions with the indices `s` and `t`
have the same value at `l`. -/
theorem regular_eq {n : ℕ} [Nonempty (Agreeing U r n)] {s t : S} {l : Λ}
    (hs : Regular comp A H U r n s l) (ht : Regular comp A H U r n t l) : r s l = r t l := by
  obtain ⟨x, rfl⟩ := D.subset_range s hs.1
  have hxs := D.mem_region s x hs.1
  have hxt := D.mem_region t x ht.1
  rcases D.tree x (A s) (A t) hxs.1 hxt.1 with h | h
  · have hst : A s ∈ region (A t) (H t) := mem_region_of_le hxt hxs.1 h
    exact Option.some_injective _
      (((hs.2 t).1 hst).unique (D.differLE_window hst n) ((ht.2 s).2 hst))
  · have hts : A t ∈ region (A s) (H s) := mem_region_of_le hxs hxt.1 h
    exact Option.some_injective _
      (((hs.2 t).2 hts).unique (D.differLE_window hts n) ((ht.2 s).1 hts))

/-- All but boundedly many members of `U s` are regular for `s`. -/
theorem encard_not_regular_le (n : ℕ) [Nonempty (Agreeing U r n)] (s : S) :
    {l ∈ U s | ¬ Regular comp A H U r n s l}.encard ≤
      (2 * ((64 * windowBound K n + 1) * (8 * n)) : ℕ) := by
  let f : Agreeing U r n → Λ → Option Ω := Subtype.val
  have h₁ := encard_not_dominant_le (f := f) (n := windowBound K n) (n₁ := n) (U := U s)
    (𝓕 := {F | ∃ t, A s ∈ region (A t) (H t) ∧ comp '' window A H s t = F})
    (r := fun l => some (r s l))
    (by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ -
      exact ((D.isChain_window_left s).total ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩).imp
        (Set.image_mono ·) (Set.image_mono ·))
    (by rintro _ ⟨t, ht, rfl⟩; exact D.differLE_window ht n)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact (D.subset_image_region s).trans (Set.image_mono (D.region_subset_window_left ht)))
    fun κ => κ.2 s
  have h₂ := encard_not_dominant_le (f := f) (n := windowBound K n) (n₁ := n) (U := U s)
    (𝓕 := {F | ∃ t, A t ∈ region (A s) (H s) ∧ comp '' window A H t s = F})
    (r := fun l => some (r s l))
    (by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ -
      exact ((D.isChain_window_right s).total ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩).imp
        (Set.image_mono ·) (Set.image_mono ·))
    (by rintro _ ⟨t, ht, rfl⟩; exact D.differLE_window ht n)
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact (D.subset_image_region s).trans (Set.image_mono (D.region_subset_window_right ht)))
    fun κ => κ.2 s
  refine (Set.encard_le_encard (t := _ ∪ _) ?_).trans ((Set.encard_union_le _ _).trans
    ((add_le_add h₁ h₂).trans (le_of_eq (by push_cast; ring))))
  rintro l ⟨hl, hnot⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_exists, not_not] at hcon
  exact hnot ⟨hl, fun t =>
    ⟨fun ht => hcon.1 hl _ ⟨t, ht, rfl⟩, fun ht => hcon.2 hl _ ⟨t, ht, rfl⟩⟩⟩

omit D

/-! ### Symmetries -/

/-- The symmetries of the data. -/
structure IsSymmetry (comp : β → Λ) (A : S → β) (H : S → Finset β) (U : S → Set Λ)
    (r : S → Λ → Ω) (eβ : β ≃o β) (eΛ : Λ ≃ Λ) (eS : S ≃ S) (eΩ : Ω ≃ Ω) : Prop where
  comp_apply : ∀ x, comp (eβ x) = eΛ (comp x)
  top_apply : ∀ s, A (eS s) = eβ (A s)
  mem_region_iff : ∀ s x, eβ x ∈ region (A (eS s)) (H (eS s)) ↔ x ∈ region (A s) (H s)
  mem_iff : ∀ s l, eΛ l ∈ U (eS s) ↔ l ∈ U s
  apply_eq : ∀ s, ∀ l ∈ U s, r (eS s) (eΛ l) = eΩ (r s l)

namespace IsSymmetry

variable {eβ : β ≃o β} {eΛ : Λ ≃ Λ} {eS : S ≃ S} {eΩ : Ω ≃ Ω}
  (h : IsSymmetry comp A H U r eβ eΛ eS eΩ)

include h

theorem symm : IsSymmetry comp A H U r eβ.symm eΛ.symm eS.symm eΩ.symm where
  comp_apply x := eΛ.injective (by rw [← h.comp_apply]; simp)
  top_apply s := eβ.injective (by rw [← h.top_apply]; simp)
  mem_region_iff s x := by rw [← h.mem_region_iff]; simp
  mem_iff s l := by rw [← h.mem_iff]; simp
  apply_eq s l hl := eΩ.injective (by
    rw [← h.apply_eq _ _ ((h.mem_iff _ _).1 (by simpa using hl))]
    simp)

/-- A symmetry maps functions that almost agree with all given functions to such functions. -/
theorem encard_map_le {n : ℕ} {κ : Λ → Option Ω}
    (hκ : ∀ s, {l ∈ U s | κ l ≠ some (r s l)}.encard ≤ n) (s : S) :
    {l ∈ U s | (κ (eΛ.symm l)).map eΩ ≠ some (r s l)}.encard ≤ n := by
  refine le_trans ?_ ((eΛ.injective.encard_image _).le.trans (hκ (eS.symm s)))
  refine Set.encard_le_encard fun l hl => ⟨eΛ.symm l, ⟨?_, fun h' => hl.2 ?_⟩, by simp⟩
  · exact (h.symm.mem_iff s l).2 hl.1
  · rw [h', h.symm.apply_eq s l hl.1]
    simp

/-- The action of a symmetry on the functions that almost agree with all given functions. -/
def agreeingEquiv (n : ℕ) : Agreeing U r n ≃ Agreeing U r n where
  toFun κ := ⟨fun l => (κ.1 (eΛ.symm l)).map eΩ, h.encard_map_le κ.2⟩
  invFun κ := ⟨fun l => (κ.1 (eΛ l)).map eΩ.symm, h.symm.encard_map_le κ.2⟩
  left_inv κ := by ext1; funext l; simp
  right_inv κ := by ext1; funext l; simp

theorem top_mem_iff (s t : S) :
    A (eS s) ∈ region (A (eS t)) (H (eS t)) ↔ A s ∈ region (A t) (H t) := by
  rw [h.top_apply s]
  exact h.mem_region_iff t (A s)

theorem mem_window_iff (s t : S) (Z : β) :
    eβ Z ∈ window A H (eS s) (eS t) ↔ Z ∈ window A H s t := by
  refine and_congr ?_ ?_
  · refine eS.surjective.exists.trans (exists_congr fun r => ?_)
    exact and_congr (h.top_mem_iff s r) (by rw [h.top_apply, eβ.le_iff_le])
  · refine eS.surjective.exists.trans (exists_congr fun r₁ =>
      eS.surjective.exists.trans (exists_congr fun r₂ => ?_))
    refine and_congr (h.mem_region_iff r₁ Z) (and_congr ?_ ?_)
    · exact eβ.surjective.exists.trans (exists_congr fun x =>
        and_congr (h.mem_region_iff r₁ x) (h.mem_region_iff r₂ x))
    · rw [h.top_apply, h.top_apply, eβ.le_iff_le]

theorem image_window (s t : S) :
    comp '' window A H (eS s) (eS t) = eΛ '' (comp '' window A H s t) := by
  have : window A H (eS s) (eS t) = eβ '' window A H s t := by
    ext Z
    obtain ⟨Z, rfl⟩ := eβ.surjective Z
    rw [h.mem_window_iff, eβ.injective.mem_set_image]
  rw [this, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => h.comp_apply x

theorem dominant_iff (n : ℕ) (s t : S) (l : Λ) (o : Ω) :
    Dominant (Subtype.val : Agreeing U r n → Λ → Option Ω)
        (comp '' window A H (eS s) (eS t)) (eΛ l) (some (eΩ o)) ↔
      Dominant (Subtype.val : Agreeing U r n → Λ → Option Ω)
        (comp '' window A H s t) l (some o) := by
  rw [h.image_window]
  exact dominant_image_iff (f := Subtype.val) (h.agreeingEquiv n) eΛ eΩ.optionCongr
    (fun κ l => by simp [agreeingEquiv]) _ l (some o)

theorem regular_iff (n : ℕ) (s : S) (l : Λ) :
    Regular comp A H U r n (eS s) (eΛ l) ↔ Regular comp A H U r n s l := by
  unfold Regular
  rw [h.mem_iff]
  refine and_congr_right fun hl => ?_
  rw [h.apply_eq s l hl, eS.surjective.forall]
  refine forall_congr' fun t => ?_
  rw [h.dominant_iff, h.dominant_iff, h.top_mem_iff, h.top_mem_iff]

end IsSymmetry

end ChoiceData

/-! ### The invariant choice -/

/-- The bound in `P0052.exists_invariant_choice`. -/
def choiceBound (K N : ℕ) : ℕ :=
  2 * ((64 * ChoiceData.windowBound K (ChoiceData.agreeBound K N) + 1) *
    (8 * ChoiceData.agreeBound K N))

/-- **The invariant choice.** Let `β` be a set with a partial order in which the elements above a
given element form a chain, and let `comp : β → Λ` be a function. For every index `s` let a region
with the top `A s` and at most `K` holes, a set `U s` of values of `comp` and a function `r s` be
given. Suppose that every element with a value in `U s` belongs to the region, that `U s` contains
all but `K` of the values on the region, and that any two functions `r s` and `r t` differ at no
more than `N` points of `U s ∩ U t`. Then there is one function `w` on a set `V` that agrees with
every `r s` at all but `choiceBound K N` points of `U s`, takes only values of the functions `r s`,
and is invariant under all symmetries of the data. -/
theorem exists_invariant_choice {β Λ S Ω : Type*} [PartialOrder β] [Nonempty Ω]
    (htree : ∀ x y z : β, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y) (comp : β → Λ) {K N : ℕ}
    (A : S → β) (H : S → Finset β) (U : S → Set Λ) (r : S → Λ → Ω)
    (hH : ∀ s, (H s).card ≤ K) (hHA : ∀ s, ∀ h ∈ H s, h < A s)
    (hU : ∀ s, U s ⊆ Set.range comp)
    (hUA : ∀ s x, comp x ∈ U s → x ∈ region (A s) (H s))
    (hK : ∀ s, (comp '' region (A s) (H s) \ U s).encard ≤ K)
    (hN : ∀ s t, {l | l ∈ U s ∧ l ∈ U t ∧ r s l ≠ r t l}.encard ≤ N) :
    ∃ (V : Set Λ) (w : Λ → Ω),
      (∀ s, {l ∈ U s | ¬ (l ∈ V ∧ w l = r s l)}.encard ≤ choiceBound K N) ∧
      (∀ l ∈ V, ∃ s, l ∈ U s ∧ w l = r s l) ∧
      ∀ (eβ : β ≃o β) (eΛ : Λ ≃ Λ) (eS : S ≃ S) (eΩ : Ω ≃ Ω),
        (∀ x, comp (eβ x) = eΛ (comp x)) →
        (∀ s, A (eS s) = eβ (A s)) →
        (∀ s x, eβ x ∈ region (A (eS s)) (H (eS s)) ↔ x ∈ region (A s) (H s)) →
        (∀ s l, eΛ l ∈ U (eS s) ↔ l ∈ U s) →
        (∀ s, ∀ l ∈ U s, r (eS s) (eΛ l) = eΩ (r s l)) →
        ∀ l, (eΛ l ∈ V ↔ l ∈ V) ∧ (l ∈ V → w (eΛ l) = eΩ (w l)) := by
  classical
  have D : ChoiceData comp A H U r K N := ⟨htree, hH, hHA, hU, hUA, hK, hN⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ChoiceData.agreeBound K N := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ := D.exists_almost_agreeing
  have : Nonempty (ChoiceData.Agreeing U r n) := ⟨⟨κ, hn ▸ hκ⟩⟩
  let R := ChoiceData.Regular comp A H U r n
  let w (l : Λ) : Ω := if h : ∃ s, R s l then r h.choose l else Classical.arbitrary Ω
  have hw {s : S} {l : Λ} (h : R s l) : w l = r s l := by
    have h' : ∃ s, R s l := ⟨s, h⟩
    exact (dite_eq_left h').trans (D.regular_eq h'.choose_spec h)
  refine ⟨{l | ∃ s, R s l}, w, fun s => ?_, ?_, ?_⟩
  · refine (Set.encard_le_encard ?_).trans
      ((D.encard_not_regular_le n s).trans (le_of_eq (by rw [choiceBound, hn])))
    exact fun l hl => ⟨hl.1, fun h => hl.2 ⟨⟨s, h⟩, hw h⟩⟩
  · rintro l ⟨s, h⟩
    exact ⟨s, h.1, hw h⟩
  · intro eβ eΛ eS eΩ h₁ h₂ h₃ h₄ h₅ l
    have h : ChoiceData.IsSymmetry comp A H U r eβ eΛ eS eΩ := ⟨h₁, h₂, h₃, h₄, h₅⟩
    have hiff (s : S) : R (eS s) (eΛ l) ↔ R s l := h.regular_iff n s l
    refine ⟨eS.surjective.exists.trans (exists_congr hiff), ?_⟩
    rintro ⟨s, hs⟩
    rw [hw ((hiff s).2 hs), hw hs]
    exact h₅ s l hs.1

end P0052
