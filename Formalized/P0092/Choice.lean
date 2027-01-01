module

public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# P0092: countable closure, and a recursion of length `𝔠`

Two general facts that are used in the construction of the model.

* `P0092.exists_countable_closed`: a countable set can be enlarged to a countable set that is closed
  under countably many requirements.
* `P0092.exists_set_of_diagonal`: a recursion of length `𝔠` that treats at most `𝔠` tasks. Each task
  puts one point into a set `S`, and may keep one other point out of it.
-/

@[expose] public section

open Cardinal

universe u

namespace P0092

/-- A countable set `s` can be enlarged to a countable set `t` that is closed under the requirements
`R i`: for all finite lists of elements of `t` there is an element of `t` that meets the requirement
`R i` for this list. -/
theorem exists_countable_closed {α : Type*} {ι : Type*} [Countable ι] (R : ι → List α → α → Prop)
    (hR : ∀ i l, ∃ a, R i l a) (s : Set α) (hs : s.Countable) :
    ∃ t : Set α, s ⊆ t ∧ t.Countable ∧ ∀ i l, (∀ a ∈ l, a ∈ t) → ∃ a ∈ t, R i l a := by
  choose f hf using hR
  let step : Set α → Set α := fun u =>
    u ∪ Set.range fun p : ι × List u => f p.1 (p.2.map Subtype.val)
  let t : ℕ → Set α := fun k => step^[k] s
  have ht : ∀ k, t (k + 1) = step (t k) := fun k => Function.iterate_succ_apply' _ _ _
  have hmono : Monotone t := monotone_nat_of_le_succ fun k => by
    rw [ht]
    exact Set.subset_union_left
  have hcount : ∀ k, (t k).Countable := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [ht]
      have := ih.to_subtype
      exact ih.union (Set.countable_range _)
  refine ⟨⋃ k, t k, Set.subset_iUnion t 0, Set.countable_iUnion hcount, fun i l hl => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ a ∈ l, a ∈ t k := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons b l ih =>
      obtain ⟨k, hk⟩ := ih fun a ha => hl a (List.mem_cons_of_mem b ha)
      obtain ⟨k', hk'⟩ := Set.mem_iUnion.1 (hl b List.mem_cons_self)
      refine ⟨max k k', fun a ha => ?_⟩
      obtain rfl | ha := List.mem_cons.1 ha
      · exact hmono (le_max_right k k') hk'
      · exact hmono (le_max_left k k') (hk a ha)
  refine ⟨f i l, Set.mem_iUnion.2 ⟨k + 1, ?_⟩, hf i l⟩
  rw [ht]
  refine .inr ⟨(i, l.attach.map fun a => ⟨a.1, hk a.1 a.2⟩), ?_⟩
  simp [List.map_map, Function.comp_def]

/-- *Recursion of length `𝔠`.* Let `ℱ` be a set of at most `𝔠` tasks. Suppose that for every task
`F` and every set `U` of fewer than `𝔠` points there is a point `i ∉ U` that is good for `F`, or for
which there is a point `j ∉ U` different from `i` such that `F` is solved by `i` if `j` is kept out.
Then there is a set `S` such that for every task `F` there is a point `i ∈ S` that is good for `F`,
or for which there is such a point `j` outside of `S`. -/
theorem exists_set_of_diagonal {C ℱ : Type u} (hℱ : #ℱ ≤ 𝔠) (Good : ℱ → C → Prop)
    (Kill : ℱ → C → C → Prop)
    (h : ∀ F, ∀ U : Set C, #U < 𝔠 → ∃ i ∉ U, Good F i ∨ ∃ j ∉ U, j ≠ i ∧ Kill F i j) :
    ∃ S : Set C, ∀ F, ∃ i ∈ S, Good F i ∨ ∃ j ∉ S, Kill F i j := by
  obtain hE | ⟨⟨F₀⟩⟩ := isEmpty_or_nonempty ℱ
  · exact ⟨∅, fun F => hE.elim F⟩
  obtain ⟨i₀, -⟩ := h F₀ ∅ (by simp [continuum_pos])
  have h' : ∀ F, ∀ U : Set C, ∃ p : C × C, #U < 𝔠 →
      p.1 ∉ U ∧ (Good F p.1 ∨ (p.2 ∉ U ∧ p.2 ≠ p.1 ∧ Kill F p.1 p.2)) := by
    intro F U
    by_cases hU : #U < 𝔠
    · obtain ⟨i, hi, hG | ⟨j, hj, hji, hK⟩⟩ := h F U hU
      · exact ⟨(i, i), fun _ => ⟨hi, .inl hG⟩⟩
      · exact ⟨(i, j), fun _ => ⟨hi, .inr ⟨hj, hji, hK⟩⟩⟩
    · exact ⟨(i₀, i₀), fun h => absurd h hU⟩
  choose pick hpick using h'
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt ℱ
  let p : ℱ → C × C := WellFoundedLT.fix fun F ih =>
    pick F {c | ∃ F', ∃ hF : F' < F, c = (ih F' hF).1 ∨ c = (ih F' hF).2}
  let U : ℱ → Set C := fun F => {c | ∃ F', ∃ _ : F' < F, c = (p F').1 ∨ c = (p F').2}
  have hp : ∀ F, p F = pick F (U F) := fun F => WellFoundedLT.fix_eq _ _
  have hU : ∀ F, #(U F) < 𝔠 := by
    intro F
    have hsub : U F ⊆ (fun F' => (p F').1) '' Set.Iio F ∪ (fun F' => (p F').2) '' Set.Iio F := by
      rintro c ⟨F', hF, rfl | rfl⟩
      · exact .inl ⟨F', hF, rfl⟩
      · exact .inr ⟨F', hF, rfl⟩
    have hlt : #(Set.Iio F) < 𝔠 := (mk_Iio_lt F hord).trans_le hℱ
    calc #(U F) ≤ _ := mk_le_mk_of_subset hsub
      _ ≤ _ := mk_union_le _ _
      _ < 𝔠 := add_lt_of_lt aleph0_lt_continuum.le (mk_image_le.trans_lt hlt)
        (mk_image_le.trans_lt hlt)
  have hprop : ∀ F, (p F).1 ∉ U F ∧
      (Good F (p F).1 ∨ ((p F).2 ∉ U F ∧ (p F).2 ≠ (p F).1 ∧ Kill F (p F).1 (p F).2)) := by
    intro F
    have := hpick F (U F) (hU F)
    rwa [← hp F] at this
  refine ⟨Set.range fun F => (p F).1, fun F => ⟨(p F).1, ⟨F, rfl⟩, ?_⟩⟩
  obtain hG | ⟨hj, hji, hK⟩ := (hprop F).2
  · exact .inl hG
  · refine .inr ⟨(p F).2, ?_, hK⟩
    rintro ⟨F', hF' : (p F').1 = (p F).2⟩
    obtain hlt | rfl | hlt := lt_trichotomy F' F
    · exact hj ⟨F', hlt, .inl hF'.symm⟩
    · exact hji hF'.symm
    · exact (hprop F').1 ⟨F, hlt, .inr hF'⟩

end P0092
