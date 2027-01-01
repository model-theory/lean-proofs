module

public import Formalized.P0052.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# P0052: lists that enumerate a finite family of sets

The proof works with lists of a fixed length `q` instead of finite families of sets, because the
entries of a list can be counted by a definable condition. A list *enumerates* a family of subsets
of `I` (`P0052.Enumerates`) if every nonempty member of the family occurs exactly once in the list
and all other entries are empty.

* `P0052.exists_enumerates`: every family with at most `p` members is enumerated by a list with
  `p + 1` entries.
* `P0052.Enumerates.lt_traceCount_iff`: the number of entries with a given nonempty trace on a
  finite set is the number of members of the family with this trace.
* `P0052.Enumerates.exists_perm`: two lists that enumerate the same family agree up to a
  permutation of the entries. More generally, the family may be moved by a permutation of `I`.
-/

@[expose] public section

namespace P0052

variable {I : Type*} {q : ℕ}

/-- The list `g` *enumerates* the family `𝓕`: every nonempty member of `𝓕` occurs exactly once in
the list, and all other entries are empty. There is at least one empty entry. -/
structure Enumerates (g : Fin q → Set I) (𝓕 : Set (Set I)) : Prop where
  /-- Every nonempty entry of the list is a member of the family. -/
  mem : ∀ j, (g j).Nonempty → g j ∈ 𝓕
  /-- Every nonempty member of the family occurs exactly once. -/
  existsUnique : ∀ Z ∈ 𝓕, Z.Nonempty → ∃! j, g j = Z
  /-- There is an empty entry. -/
  exists_eq_empty : ∃ j, g j = ∅

/-- Every family with at most `p` members is enumerated by a list with `p + 1` entries. -/
theorem exists_enumerates {𝓕 : Set (Set I)} {p : ℕ} (h𝓕 : 𝓕.encard ≤ p) :
    ∃ g : Fin (p + 1) → Set I, Enumerates g 𝓕 := by
  have hfin : 𝓕.Finite := Set.finite_of_encard_le_coe h𝓕
  have := hfin.fintype
  obtain ⟨e⟩ : Nonempty (𝓕 ↪ Fin p) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_fin, ← Set.toFinset_card]
    rwa [Set.encard_eq_coe_toFinset_card, Nat.cast_le] at h𝓕
  have he : Function.Injective fun Z : 𝓕 => (e Z).castSucc :=
    (Fin.castSucc_injective p).comp e.injective
  let g : Fin (p + 1) → Set I := Function.extend (fun Z : 𝓕 => (e Z).castSucc) (↑) fun _ => ∅
  have hg (Z : 𝓕) : g (e Z).castSucc = Z := he.extend_apply _ _ Z
  have hg' {j : Fin (p + 1)} (hj : (g j).Nonempty) : ∃ Z : 𝓕, (e Z).castSucc = j := by
    by_contra h
    rw [show g j = ∅ from Function.extend_apply' _ _ _ h] at hj
    exact Set.not_nonempty_empty hj
  refine ⟨g, fun j hj => ?_, fun Z hZ hZ' => ⟨(e ⟨Z, hZ⟩).castSucc, hg _, fun j hj => ?_⟩,
    Fin.last p, Function.extend_apply' _ _ _ fun ⟨Z, hZ⟩ => (Fin.castSucc_lt_last _).ne hZ⟩
  · obtain ⟨Z, rfl⟩ := hg' hj
    exact (hg Z).symm ▸ Z.2
  · obtain ⟨Z', rfl⟩ := hg' (hj.symm ▸ hZ' : (g j).Nonempty)
    exact congrArg (fun Z => (e Z).castSucc) (Subtype.ext ((hg Z').symm.trans hj))

namespace Enumerates

variable {g g' : Fin q → Set I} {𝓕 : Set (Set I)}

/-- A nonempty entry of the list occurs only once. -/
theorem eq_of_eq (hg : Enumerates g 𝓕) {j j' : Fin q} (hj : (g j).Nonempty) (h : g j = g j') :
    j = j' :=
  (hg.existsUnique _ (hg.mem j hj) hj).unique rfl h.symm

/-- For a nonempty trace `α`, the number of entries with this trace is the number of members of the
family with this trace. -/
theorem lt_traceCount_iff (hg : Enumerates g 𝓕) {S α : Finset I} (hαS : α ⊆ S) (hα : α.Nonempty)
    (k : ℕ) :
    k < traceCount g S α ↔ ∃ Z : Fin (k + 1) → Set I, Function.Injective Z ∧
      ∀ l, Z l ∈ 𝓕 ∧ ∀ i ∈ S, i ∈ Z l ↔ i ∈ α := by
  classical
  obtain ⟨i₀, hi₀⟩ := hα
  -- a set with the trace `α` is not empty
  have hne {Z : Set I} (h : ∀ i ∈ S, i ∈ Z ↔ i ∈ α) : Z.Nonempty :=
    ⟨i₀, (h i₀ (hαS hi₀)).2 hi₀⟩
  constructor
  · intro h
    obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt h)
    have hT' {j : Fin q} (hj : j ∈ T) : ∀ i ∈ S, i ∈ g j ↔ i ∈ α := (Finset.mem_filter.1 (hT hj)).2
    refine ⟨fun l => g (T.equivFinOfCardEq hTk |>.symm l), fun l l' hl => ?_, fun l => ?_⟩
    · exact (T.equivFinOfCardEq hTk).symm.injective
        (Subtype.ext (hg.eq_of_eq (hne (hT' (Subtype.prop _))) hl))
    · exact ⟨hg.mem _ (hne (hT' (Subtype.prop _))), hT' (Subtype.prop _)⟩
  · rintro ⟨Z, hZ, h⟩
    choose j hj using fun l => (hg.existsUnique (Z l) (h l).1 (hne (h l).2)).exists
    have hj' : Function.Injective j := fun l l' hl => hZ (by rw [← hj, ← hj, hl])
    calc k < (Finset.univ : Finset (Fin (k + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact k.lt_succ_self
      _ = (Finset.univ.map ⟨j, hj'⟩).card := (Finset.card_map _).symm
      _ ≤ traceCount g S α := Finset.card_le_card fun x hx => by
          obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [Function.Embedding.coeFn_mk, hj]
          exact (h l).2

/-- Two enumerations of the same family agree up to a permutation, also if a symmetry is applied to
the family. -/
theorem exists_perm (hg : Enumerates g 𝓕) (τ : I ≃ I) (hg' : Enumerates g' ((τ '' ·) '' 𝓕)) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, g' j = τ '' g (π j) := by
  classical
  have hτ : Function.Injective (τ '' · : Set I → Set I) := Set.image_injective.2 τ.injective
  -- the nonempty entries of `g'` correspond to the nonempty entries of `g`
  have key (j : {j // (g' j).Nonempty}) : ∃ j₀ : {j // (g j).Nonempty}, g' j = τ '' g j₀ := by
    obtain ⟨Z, hZ, hj⟩ := hg'.mem j j.2
    have hZ' : Z.Nonempty := by
      rw [← Set.image_nonempty (f := τ), show τ '' Z = g' j from hj]
      exact j.2
    obtain ⟨j₀, rfl, -⟩ := hg.existsUnique Z hZ hZ'
    exact ⟨⟨j₀, hZ'⟩, hj.symm⟩
  choose f hf using key
  have hfb : Function.Bijective f := by
    refine ⟨fun j j' h => ?_, fun j₀ => ?_⟩
    · exact Subtype.ext (hg'.eq_of_eq j.2 (by rw [hf, hf, h]))
    · obtain ⟨j, hj, -⟩ := hg'.existsUnique (τ '' g j₀) ⟨_, hg.mem j₀ j₀.2, rfl⟩ (j₀.2.image τ)
      have hj' : (g' j).Nonempty := hj.symm ▸ j₀.2.image τ
      exact ⟨⟨j, hj'⟩, (Subtype.ext (hg.eq_of_eq j₀.2
        (hτ (hj.symm.trans (hf ⟨j, hj'⟩))))).symm⟩
  let π := (Equiv.ofBijective f hfb).extendSubtype
  refine ⟨π, fun j => ?_⟩
  by_cases hj : (g' j).Nonempty
  · rw [show π j = f ⟨j, hj⟩ from Equiv.extendSubtype_apply_of_mem _ j hj]
    exact hf ⟨j, hj⟩
  · have hj' : ¬ (g (π j)).Nonempty := (Equiv.ofBijective f hfb).extendSubtype_not_mem j hj
    rw [Set.not_nonempty_iff_eq_empty.1 hj, Set.not_nonempty_iff_eq_empty.1 hj', Set.image_empty]

end Enumerates

end P0052
