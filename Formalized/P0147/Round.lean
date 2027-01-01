module

public import Formalized.P0147.Stage
public import Formalized.P0147.Patterns
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One round adds few patterns

This file proves Lemma 6 of S. Hanneke and A. Shaeiri, *Proper sample compression requires
exponential size*, arXiv:2612.44200, with other constants.

For every element `i` of a finite set `ι`, let an outcome `ω i` of a stage and a set `R i` of at
most `k` slots be given. Every concept `h` gives a subset of `ι`, the set of all `i` for which one
of the tests in the slots in `R i`, for the outcome `ω i`, rejects `h` (`P0147.Stage.Hit`). We count
these subsets, which we call *patterns* (`P0147.Stage.FewPatterns`). The theorem
`P0147.Stage.FewPatterns.next` says that one round adds only few patterns to the maximal number.

We have to allow sets of several tests, although only sets of one test are needed in the end: if the
last word `z` of the new concepts `(h, z)` is fixed, then a new test rejects `(h, z)` if and only if
one of several old tests rejects `h`, or if and only if none of them does.

The proof applies `P0147.exists_word` from `Formalized.P0147.Patterns`. For every `i`, we compare
the pattern with the default test: `i` belongs to the set `B` if exactly one of the following is
true: some test in `R i` rejects the concept; the default test belongs to `R i`. For concepts whose
last word is different from the last word of the outcome `ω i`, this depends only on the candidate,
and it is false if there is no candidate (`P0147.Stage.bits`, `P0147.Stage.hit_next_of_cand`,
`P0147.Stage.hit_next_of_not_cand`).
-/

@[expose] public section

open Finset

namespace P0147

namespace Stage

variable {s : Stage} {k q : ℕ} {ι : Type*} [Fintype ι]

/-- The concept `h` is rejected by a test in one of the slots in `R`, for the outcome `ω`. -/
def Hit (s : Stage) (ω : s.Ω) (R : Finset s.T) (h : s.H) : Prop := ∃ t ∈ R, s.rej (s.test ω t) h

open Classical in
/-- For every `i ∈ ι`, let an outcome `ω i` and a set `R i` of at most `k` slots be given. Every
concept `h` gives the set of all `i` for which a test in `R i` rejects it. There are at most `E`
such sets. -/
def FewPatterns (s : Stage) (ι : Type*) [Fintype ι] (k E : ℕ) : Prop :=
  ∀ (ω : ι → s.Ω) (R : ι → Finset s.T), (∀ i, #(R i) ≤ k) →
    (Set.range fun h : s.H => ({i | s.Hit (ω i) (R i) h} : Finset ι)).ncard ≤ E

section Kinds

variable (ω' : ι → s.NextΩ k q) (R' : ι → Finset (Option (s.T × Fin 4)))

open Classical in
/-- The set of all `i` for which exactly one of two new tests belongs to `R' i`: the default test,
and the test that would reject a concept with the candidate `f`. -/
noncomputable def bits (f : s.Name) : Finset ι :=
  {i | Xor (some (f.1, kind (s.path (ω' i).1 (ω' i).2.1 f.1) f.2) ∈ R' i) (none ∈ R' i)}

/-- There are few different sets `bits f`. An old slot that occurs in none of the sets `R' i` gives
always the same set. For every other slot, the set depends only on the kinds of the name with
respect to the paths of this slot, and `ncard_kinds_le` applies. -/
theorem ncard_bits_le (hR' : ∀ i, #(R' i) ≤ k) : (Set.range (bits ω' R')).ncard ≤
    1 + Fintype.card ι * k * (1 + Fintype.card ι * (Fintype.card ι + 1) ^ 4) := by
  classical
  -- the old slots that occur in one of the sets `R' i`
  let T₀ : Finset s.T := univ.biUnion fun i => (R' i).biUnion fun t' => t'.elim ∅ fun p => {p.1}
  have hT₀ : #T₀ ≤ Fintype.card ι * k := by
    refine (card_biUnion_le_card_mul _ _ k fun i _ => ?_).trans (by rw [card_univ])
    refine (card_biUnion_le_card_mul _ _ 1 fun t' _ => ?_).trans (by simpa using hR' i)
    rcases t' with _ | ⟨t, κ⟩ <;> simp
  have hmem : ∀ {t κ i}, some (t, κ) ∈ R' i → t ∈ T₀ := fun h =>
    mem_biUnion.2 ⟨_, mem_univ _, mem_biUnion.2 ⟨_, h, by simp⟩⟩
  let K (t : s.T) : Finset (ι → Fin 4) := (Set.toFinite (Set.range fun (D : Datum s.X) (i : ι) =>
    kind (s.path (ω' i).1 (ω' i).2.1 t) D)).toFinset
  have hK : ∀ t, #(K t) ≤ 1 + Fintype.card ι * (Fintype.card ι + 1) ^ 4 := fun t => by
    rw [← Set.ncard_eq_toFinset_card]
    exact ncard_kinds_le _
  let F (t : s.T) (κ : ι → Fin 4) : Finset ι :=
    {i | Xor (some (t, κ i) ∈ R' i) (none ∈ R' i)}
  have hsub : Set.range (bits ω' R') ⊆ (({({i | none ∈ R' i} : Finset ι)} : Finset (Finset ι)) ∪
      T₀.biUnion fun t => (K t).image (F t) : Finset (Finset ι)) := by
    rintro _ ⟨⟨t, D⟩, rfl⟩
    by_cases ht : t ∈ T₀
    · refine mem_coe.2 (mem_union_right _ (mem_biUnion.2 ⟨t, ht, mem_image.2
        ⟨fun i => kind (s.path (ω' i).1 (ω' i).2.1 t) D, by simp [K], rfl⟩⟩))
    · refine mem_coe.2 (mem_union_left _ (mem_singleton.2 ?_))
      ext i
      have : ∀ κ, some (t, κ) ∉ R' i := fun κ h => ht (hmem h)
      simp [bits, this]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_union_le _ _).trans (Nat.add_le_add (card_singleton _).le ?_)
  refine (card_biUnion_le_card_mul _ _ _ fun t _ => card_image_le.trans (hK t)).trans ?_
  gcongr

end Kinds

/-! ### Which new concepts are rejected by one of several new tests -/

section Hit

variable {ω : s.Ω} {θ : s.T → Seed s.X} {a z : s.Word k q} {h : s.H}
  {R' : Finset (Option (s.T × Fin 4))}

/-- If the last word of the concept is the one of the outcome, then only tests in old slots can
reject the concept, and they do so if the old tests in these slots do. -/
theorem hit_next_self [DecidableEq s.T] :
    (∃ t' ∈ R', s.NextRej k q (s.nextTest k q (ω, θ, a) t') (h, a)) ↔
      s.Hit ω {t | some (t, 0) ∈ R'} h := by
  constructor
  · rintro ⟨_ | ⟨t, κ⟩, ht', H⟩
    · exact absurd rfl ((next_rej_none (ω := ω) (θ := θ)).1 H).1
    · obtain ⟨h1, f, ⟨h2, -⟩, rfl, h4⟩ := next_rej_some.1 H
      obtain rfl : κ = 0 := by_contra fun hκ => h1 hκ rfl
      have : f = s.name ω θ f.1 := Prod.ext rfl (kind_eq_zero_iff.1 h4)
      rw [this, nrej_name] at h2
      exact ⟨f.1, mem_filter.2 ⟨mem_univ _, ht'⟩, h2⟩
  · rintro ⟨t, ht, H⟩
    exact ⟨some (t, 0), (mem_filter.1 ht).2, next_rej_some.2 ⟨fun h => absurd rfl h,
      s.name ω θ t, ⟨nrej_name.2 H, fun i hi => absurd rfl hi⟩, rfl, kind_eq_zero_iff.2 rfl⟩⟩

/-- A candidate determines which test rejects the concept. -/
theorem hit_next_of_cand (hs : s.Exact) (haz : a ≠ z) {f : s.Name} (hf : s.nrej f h)
    (hf' : ∀ i, a i ≠ z i → f ∈ s.nset k i) :
    (∃ t' ∈ R', s.NextRej k q (s.nextTest k q (ω, θ, a) t') (h, z)) ↔
      some (f.1, kind (s.path ω θ f.1) f.2) ∈ R' := by
  constructor
  · rintro ⟨_ | ⟨t, κ⟩, ht', H⟩
    · exact absurd ⟨f, hf, hf'⟩ ((next_rej_none (ω := ω) (θ := θ)).1 H).2
    · obtain ⟨-, f₁, ⟨h2, h3⟩, rfl, h4⟩ := next_rej_some.1 H
      obtain ⟨i, hi⟩ := Function.ne_iff.1 haz
      obtain rfl := hs.eq_of_mem_nset (hf' i hi) (h3 i hi) hf h2
      rwa [h4]
  · exact fun H => ⟨_, H, next_rej_some.2 ⟨fun _ => haz, f, ⟨hf, hf'⟩, rfl, rfl⟩⟩

/-- If there is no candidate, then only the default test rejects the concept. -/
theorem hit_next_of_not_cand (haz : a ≠ z)
    (hf : ¬ ∃ f, s.nrej f h ∧ ∀ i, a i ≠ z i → f ∈ s.nset k i) :
    (∃ t' ∈ R', s.NextRej k q (s.nextTest k q (ω, θ, a) t') (h, z)) ↔ none ∈ R' := by
  constructor
  · rintro ⟨_ | ⟨t, κ⟩, ht', H⟩
    · exact ht'
    · obtain ⟨-, f₁, h2, -, -⟩ := next_rej_some.1 H
      exact absurd ⟨f₁, h2⟩ hf
  · exact fun H => ⟨none, H, (next_rej_none (ω := ω) (θ := θ)).2 ⟨haz, hf⟩⟩

end Hit

/-! ### The number of patterns -/

/-- **One round adds only few patterns.** The concepts with one particular last word `w` give at
most as many patterns as the old concepts; all other concepts together give few patterns. -/
theorem FewPatterns.next [DecidableEq ι] (hs : s.Exact) {μ E : ℕ} (hμ : 0 < μ)
    (hι : Fintype.card ι = 12 * μ) (hE : s.FewPatterns ι k E) :
    (s.next k q).FewPatterns ι k (E + ((Fintype.card ι * (1 + Fintype.card ι * k *
      (1 + Fintype.card ι * (Fintype.card ι + 1) ^ 4)) + Fintype.card ι * Fintype.card ι *
        (k * (Fintype.card ι + 1))) * 2 ^ (Fintype.card ι - μ) + 2 * 3456 ^ μ)) := by
  classical
  intro ω' R' hR'
  change ι → s.NextΩ k q at ω'
  change ι → Finset (Option (s.T × Fin 4)) at R'
  let b := bits ω' R'
  obtain ⟨w, P, hP, hwP⟩ := exists_word hμ hι (fun i => (ω' i).2.2) (s.nset k) b card_nset_le
    (ncard_bits_le ω' R' hR')
  let hit (i : ι) (c : s.H × s.Word k q) : Prop :=
    ∃ t' ∈ R' i, s.NextRej k q (s.nextTest k q (ω' i) t') c
  let B (c : s.H × s.Word k q) : Finset ι := {i | Xor (hit i c) (none ∈ R' i)}
  -- it is sufficient to count the sets `B c`
  have hB : (Set.range fun c => ({i | hit i c} : Finset ι)).ncard ≤ (Set.range B).ncard := by
    refine le_trans (Set.ncard_le_ncard (t := (fun D : Finset ι => ({i | Xor (i ∈ D)
      (none ∈ R' i)} : Finset ι)) '' Set.range B) ?_ (Set.toFinite _))
      (Set.ncard_image_le (Set.toFinite _))
    rintro _ ⟨c, rfl⟩
    refine ⟨B c, ⟨c, rfl⟩, ?_⟩
    ext i
    simp only [B, mem_filter, mem_univ, true_and]
    by_cases h1 : hit i c <;> by_cases h2 : none ∈ R' i <;> simp [h1, h2]
  refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) (hB.trans ?_)
  · rintro _ ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hpat : ∀ h z, IsPattern (fun i => (ω' i).2.2) (s.nset k) b z (fun f => s.nrej f h)
      (B (h, z)) := by
    refine fun h z => ⟨fun i f hf f' hf' h1 h2 => hs.eq_of_mem_nset hf hf' h1 h2, fun i hi => ?_⟩
    simp only [B, mem_filter, mem_univ, true_and, hit]
    by_cases hf : ∃ f, s.nrej f h ∧ ∀ j, (ω' i).2.2 j ≠ z j → f ∈ s.nset k j
    · obtain ⟨f, hf, hf'⟩ := hf
      rw [hit_next_of_cand hs hi hf hf']
      constructor
      · exact fun H => ⟨f, hf, hf', mem_filter.2 ⟨mem_univ _, H⟩⟩
      · rintro ⟨f₁, h2, h3, h4⟩
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
        obtain rfl := hs.eq_of_mem_nset (hf' j hj) (h3 j hj) hf h2
        exact (mem_filter.1 h4).2
    · rw [hit_next_of_not_cand hi hf]
      simp only [xor_self, false_iff]
      exact fun ⟨f, h2, h3, _⟩ => hf ⟨f, h2, h3⟩
  -- the concepts with the word `w` give patterns of the old stage
  have h2 : (Set.range fun h => B (h, w)).ncard ≤ E := by
    have key : ∀ i, ∃ (ω₁ : s.Ω) (R₁ : Finset s.T) (c₁ : Prop), #R₁ ≤ k ∧
        ∀ h, i ∈ B (h, w) ↔ Xor (s.Hit ω₁ R₁ h) c₁ := by
      intro i
      by_cases hi : (ω' i).2.2 = w
      · refine ⟨(ω' i).1, univ.filter fun t => some (t, 0) ∈ R' i, none ∈ R' i,
          le_trans ?_ (hR' i), fun h => ?_⟩
        · exact card_le_card_of_injOn (fun t => some (t, 0)) (fun t ht => (mem_filter.1 ht).2)
            fun t _ t' _ h => (Prod.mk.inj (Option.some.inj h)).1
        · simp only [B, mem_filter, mem_univ, true_and, hit, ← hi]
          rw [← hit_next_self]
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
        refine ⟨j.1, {t ∈ j.2.2.1 | (∀ j', (ω' i).2.2 j' ≠ w j' →
          s.name j.1 j.2.1 t ∈ s.nset k j') ∧ i ∈ b (s.name j.1 j.2.1 t)}, False,
          (card_filter_le _ _).trans j.2.2.2, fun h => ?_⟩
        rw [(hpat h w).mem_iff i hi, xor_comm, xor_false, id]
        constructor
        · rintro ⟨f, hf, hf', hb⟩
          obtain ⟨t, ht, rfl⟩ := mem_nset.1 (hf' j hj)
          exact ⟨t, mem_filter.2 ⟨ht, hf', hb⟩, nrej_name.1 hf⟩
        · rintro ⟨t, ht, H⟩
          exact ⟨_, nrej_name.2 H, (mem_filter.1 ht).2.1, (mem_filter.1 ht).2.2⟩
    choose ω₁ R₁ c₁ hR₁ hω₁ using key
    refine le_trans (Set.ncard_le_ncard (t := (fun D : Finset ι => ({i | Xor (i ∈ D)
      (c₁ i)} : Finset ι)) '' Set.range fun h : s.H => ({i | s.Hit (ω₁ i) (R₁ i) h} : Finset ι))
      ?_ (Set.toFinite _)) ((Set.ncard_image_le (Set.toFinite _)).trans (hE ω₁ R₁ hR₁))
    rintro _ ⟨h, rfl⟩
    refine ⟨_, ⟨h, rfl⟩, ?_⟩
    ext i
    simp [hω₁]
  have h3 : Set.range B ⊆ (Set.range fun h => B (h, w)) ∪ P := by
    rintro _ ⟨⟨h, z⟩, rfl⟩
    by_cases hz : z = w
    · exact Or.inl ⟨h, by rw [hz]⟩
    · exact Or.inr (hwP z _ _ hz (hpat h z))
  refine (Set.ncard_le_ncard h3 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Set.ncard_coe_finset]
  exact Nat.add_le_add h2 hP

end Stage

end P0147
