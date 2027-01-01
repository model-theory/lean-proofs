module

public import Formalized.P0147.Names
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Algebra.Group.TransferInstance

/-!
# The construction

This file contains the construction of S. Hanneke and A. Shaeiri, *Proper sample compression
requires exponential size*, arXiv:2612.44200, Section 2.1, and its first property, Lemma 4.

We construct finite classes in rounds. After every round, there are a finite set `H` of *concepts*
and a finite set `X` of *tests*. A test *rejects* some of the concepts; later, the concepts become
functions on `X`, which have the value `1` at the tests that reject them. There are also a finite
set `Ω` of *outcomes*, and for every outcome a list of tests and a concept, the *target*. The places
of the list are called *slots*. Together this is a *stage* (`P0147.Stage`). The following property
(`P0147.Stage.Exact`) is true after every round:

*the target passes all tests in the list, and every other concept is rejected by exactly one of
them.*

**One round** (`P0147.Stage.next`). Let `k` and `q` be two numbers.

* *Names.* For every slot `t`, we choose a seed. By `Formalized.P0147.Names`, the seed and the test
  in the slot `t` give a path whose marked index has the test as its colour. The slot `t` and the
  name with the marked index on this path form the name that is assigned to the test
  (`P0147.Stage.name`).
* *Words.* A word has one letter for each index `(ω, θ, R)`, where `ω` is an outcome, `θ` is a
  choice of seeds, and `R` is a set of at most `k` slots. The names that are assigned to the tests
  in the slots in `R` form the set of names `P0147.Stage.nset` of this index. The alphabet has `q`
  letters.
* *Concepts.* The new concepts are all pairs `(h, z)` of an old concept `h` and a word `z`.
* *Outcomes.* A new outcome consists of an old outcome, of seeds for all slots and of a word `a`. If
  `h` is the old target, then `(h, a)` is the new target.
* *Tests.* For every old slot `t`, the new list has four slots `(t, κ)`. The test in the slot
  `(t, 0)` shows the name of the old test and all letters of `a` whose index does not contain this
  name. The test in the slot `(t, κ)` for `κ = 1, 2, 3` shows the display `κ` of the path and the
  word `a`. There is one more slot, for the *default test*, which shows only the word `a`.
* *Which tests reject which concepts.* Let `(h, z)` be a concept with `z ≠ a`. A name `f` is a
  *candidate* if it rejects `h` and belongs to the sets of names of all indices at which `z` and `a`
  differ. By the property above there is at most one candidate. If there is none, then the default
  test rejects `(h, z)`. If `f` is the candidate and belongs to the slot `t`, then the test in the
  slot `(t, κ)` rejects `(h, z)`, where `κ` is the kind of `f` with respect to the path of the slot
  `t`. Concepts `(h, a)` are rejected by the test in the slot `(t, 0)` if the old test in the slot
  `t` rejects `h`.

A test is given by what it shows, and this determines which concepts it rejects
(`P0147.Stage.NextRej`).
-/

@[expose] public section

namespace P0147

/-! ### Stages -/

/-- A *stage* is a finite set `H` of concepts and a finite set `X` of tests together with a random
list of tests, whose places are called slots, and a random concept, the *target*. The random choice
is a uniform choice from the finite set `Ω` of outcomes.

The group structure and the linear order of `X` have no meaning. They are used for the names and for
the displays of the tests. -/
structure Stage where
  /-- The concepts. -/
  H : Type
  /-- The slots of the list. -/
  T : Type
  /-- The tests. -/
  X : Type
  /-- The outcomes of the random choice. -/
  Ω : Type
  [fintypeH : Fintype H]
  [fintypeT : Fintype T]
  [fintypeX : Fintype X]
  [fintypeΩ : Fintype Ω]
  [group : AddCommGroup X]
  [order : LinearOrder X]
  /-- The test `x` rejects the concept `h`. -/
  rej : X → H → Prop
  /-- The test in the slot `t` of the list, for the outcome `ω`. -/
  test : Ω → T → X
  /-- The target for the outcome `ω`. -/
  target : Ω → H

attribute [instance] Stage.fintypeH Stage.fintypeT Stage.fintypeX Stage.fintypeΩ Stage.group
  Stage.order

namespace Stage

/-- For every outcome, the target passes all tests in the list, and every other concept is rejected
by exactly one of them. -/
structure Exact (s : Stage) : Prop where
  not_rej_target : ∀ ω t, ¬ s.rej (s.test ω t) (s.target ω)
  existsUnique : ∀ ω h, h ≠ s.target ω → ∃! t, s.rej (s.test ω t) h

/-- No concept is rejected by two tests of the same list. -/
theorem Exact.unique {s : Stage} (hs : s.Exact) {ω : s.Ω} {h : s.H} {t t' : s.T}
    (ht : s.rej (s.test ω t) h) (ht' : s.rej (s.test ω t') h) : t = t' := by
  refine (hs.existsUnique ω h ?_).unique ht ht'
  rintro rfl
  exact hs.not_rej_target ω t ht

/-! ### One round -/

variable (s : Stage) (k q : ℕ)

/-- A *name* consists of a slot and of an index with two sequences. -/
abbrev Name : Type := s.T × Datum s.X

/-- A name rejects a concept if the test that is the colour of the name does so. -/
def nrej (f : s.Name) (h : s.H) : Prop := s.rej (col f.2) h

/-- The path that belongs to the slot `t`, for the outcome `ω` and the seeds `θ`. -/
def path (ω : s.Ω) (θ : s.T → Seed s.X) (t : s.T) : Path s.X := shift (s.test ω t) (θ t)

/-- The name that is assigned to the test in the slot `t`. -/
def name (ω : s.Ω) (θ : s.T → Seed s.X) (t : s.T) : s.Name := (t, disp 0 (s.path ω θ t))

/-- The letters of the words are indexed by an outcome, seeds and a set of at most `k` slots. -/
abbrev Idx : Type := s.Ω × (s.T → Seed s.X) × {R : Finset s.T // R.card ≤ k}

open Classical in
/-- The names that belong to an index of a letter: at most `k` names that can be assigned at the
same time. -/
noncomputable def nset (i : s.Idx k) : Finset s.Name := i.2.2.1.image (s.name i.1 i.2.1)

/-- The words over an alphabet with `q` letters. -/
abbrev Word : Type := s.Idx k → Fin q

/-- Let `w` be a word of which some letters may be hidden. The name `f` is a *candidate* for the
concept `(h, z)` if it rejects `h` and belongs to all those sets of names at which `w` does not show
the letter of `z`. -/
def Cand (w : s.Idx k → Option (Fin q)) (h : s.H) (z : s.Word k q) (f : s.Name) : Prop :=
  s.nrej f h ∧ ∀ i, w i ≠ some (z i) → f ∈ s.nset k i

/-- The tests after one round. They show the slot and the display of an old test, or nothing, and a
word, of which some letters may be hidden. -/
abbrev NextX : Type := Option (s.T × Fin 4 × Datum s.X) × (s.Idx k → Option (Fin q))

/-- The new tests reject the following concepts `(h, z)`. The *default test* with the word `w`
rejects `(h, z)` if `z ≠ w` and there is no candidate. The test for the slot `t` and the display `κ`
rejects `(h, z)` if there is a candidate in the slot `t` whose kind is `κ`; for `κ ≠ 0` we require
that `z ≠ w`. -/
def NextRej : s.NextX k q → s.H × s.Word k q → Prop
  | (none, w), (h, z) => (∃ i, w i ≠ some (z i)) ∧ ¬ ∃ f, s.Cand k q w h z f
  | (some (t, κ, D), w), (h, z) => (κ ≠ 0 → ∃ i, w i ≠ some (z i)) ∧
      ∃ f, s.Cand k q w h z f ∧ f.1 = t ∧ ∃ p, disp κ p = D ∧ kind p f.2 = κ

/-- The outcomes after one round: an old outcome, a seed for every old slot, and a word. -/
abbrev NextΩ : Type := s.Ω × (s.T → Seed s.X) × s.Word k q

open Classical in
/-- The new list. For every old slot `t` it has four slots `(t, κ)`. The test in the slot `(t, 0)`
shows the name of the old test and all letters of the word `a` whose index does not contain this
name. All other tests show the word `a`. -/
noncomputable def nextTest : s.NextΩ k q → Option (s.T × Fin 4) → s.NextX k q
  | (_, _, a), none => (none, fun i => some (a i))
  | (ω, θ, a), some (t, κ) => (some (t, κ, disp κ (s.path ω θ t)),
      fun i => if κ = 0 ∧ s.name ω θ t ∈ s.nset k i then none else some (a i))

/-- Every nonempty finite set carries the structure of an abelian group. -/
@[instance_reducible]
noncomputable def finiteAddCommGroup (α : Type) [Fintype α] [Nonempty α] : AddCommGroup α :=
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin α).addCommGroup

/-- Every finite set has a linear order. -/
@[instance_reducible]
noncomputable def finiteLinearOrder (α : Type) [Fintype α] : LinearOrder α :=
  LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective

open Classical in
/-- The stage after one more round. -/
noncomputable def next : Stage where
  H := s.H × s.Word k q
  T := Option (s.T × Fin 4)
  X := s.NextX k q
  Ω := s.NextΩ k q
  group := finiteAddCommGroup _
  order := finiteLinearOrder _
  rej := s.NextRej k q
  test := s.nextTest k q
  target := fun ω => (s.target ω.1, ω.2.2)

/-! ### Which new tests reject which new concepts -/

variable {s k q} {ω : s.Ω} {θ : s.T → Seed s.X} {a z : s.Word k q} {h : s.H} {t : s.T} {κ : Fin 4}

/-- The assigned name rejects the same concepts as the test. -/
theorem nrej_name : s.nrej (s.name ω θ t) h ↔ s.rej (s.test ω t) h := by
  rw [nrej, name, path, col_disp_zero]

theorem mem_nset {i : s.Idx k} {f : s.Name} :
    f ∈ s.nset k i ↔ ∃ t ∈ i.2.2.1, s.name i.1 i.2.1 t = f := by
  simp [nset]

open Classical in
/-- At most `k` names belong to each index. -/
theorem card_nset_le (i : s.Idx k) : (s.nset k i).card ≤ k :=
  Finset.card_image_le.trans i.2.2.2

/-- At most one name in each of the sets `s.nset k i` rejects a given concept. -/
theorem Exact.eq_of_mem_nset (hs : s.Exact) {i : s.Idx k} {f f' : s.Name} (hf : f ∈ s.nset k i)
    (hf' : f' ∈ s.nset k i) (h1 : s.nrej f h) (h2 : s.nrej f' h) : f = f' := by
  obtain ⟨t, -, rfl⟩ := mem_nset.1 hf
  obtain ⟨t', -, rfl⟩ := mem_nset.1 hf'
  rw [hs.unique (nrej_name.1 h1) (nrej_name.1 h2)]

/-- The concepts that the default test rejects. -/
theorem next_rej_none : (s.next k q).rej ((s.next k q).test (ω, θ, a) none) (h, z) ↔
    a ≠ z ∧ ¬ ∃ f, s.nrej f h ∧ ∀ i, a i ≠ z i → f ∈ s.nset k i := by
  change (∃ i, some (a i) ≠ some (z i)) ∧ ¬ (∃ f, s.Cand k q (fun i => some (a i)) h z f) ↔ _
  simp only [Cand, ne_eq, Option.some.injEq, Function.ne_iff]

/-- The concepts that the test in the slot `(t, κ)` rejects. Here `κ = 0` is allowed: then the only
possible candidate is the name that is assigned to the old test. -/
theorem next_rej_some :
    (s.next k q).rej ((s.next k q).test (ω, θ, a) (some (t, κ))) (h, z) ↔
      (κ ≠ 0 → a ≠ z) ∧ ∃ f, (s.nrej f h ∧ ∀ i, a i ≠ z i → f ∈ s.nset k i) ∧ f.1 = t ∧
        kind (s.path ω θ t) f.2 = κ := by
  classical
  have h1 : ∀ f : s.Name, (∃ p, disp κ p = disp κ (s.path ω θ t) ∧ kind p f.2 = κ) ↔
      kind (s.path ω θ t) f.2 = κ := fun f =>
    ⟨fun ⟨p, hp, hf⟩ => (kind_congr hp _).1 hf, fun hf => ⟨_, rfl, hf⟩⟩
  change (κ ≠ 0 → ∃ i, (if κ = 0 ∧ s.name ω θ t ∈ s.nset k i then none else some (a i)) ≠
    some (z i)) ∧ (∃ f, s.Cand k q (fun i => if κ = 0 ∧ s.name ω θ t ∈ s.nset k i then none else
      some (a i)) h z f ∧ f.1 = t ∧ ∃ p, disp κ p = disp κ (s.path ω θ t) ∧ kind p f.2 = κ) ↔ _
  simp only [h1]
  by_cases hκ : κ = 0
  · subst hκ
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and, kind_eq_zero_iff, Cand]
    refine exists_congr fun f => and_congr_left fun hf => and_congr_right fun _ =>
      forall_congr' fun i => ?_
    obtain rfl : f = s.name ω θ t := Prod.ext hf.1 hf.2
    by_cases hi : s.name ω θ t ∈ s.nset k i <;> simp [hi]
  · simp only [hκ, false_and, ↓reduceIte, Cand, ne_eq, Option.some.injEq, not_false_eq_true,
      forall_const, Function.ne_iff]

/-- The property of a list that the target passes all tests and that every other concept is rejected
by exactly one of them is preserved by a round (Lemma 4 of the source). -/
theorem Exact.next (hs : s.Exact) : (s.next k q).Exact where
  not_rej_target := by
    rintro ⟨ω, θ, a⟩ (_ | ⟨t, κ⟩) H
    · exact (next_rej_none.1 H).1 rfl
    · obtain ⟨h1, f, ⟨h2, -⟩, rfl, h4⟩ := next_rej_some.1 H
      obtain rfl : κ = 0 := by_contra fun hκ => h1 hκ rfl
      have : f = s.name ω θ f.1 := Prod.ext rfl (kind_eq_zero_iff.1 h4)
      rw [this, nrej_name] at h2
      exact hs.not_rej_target ω _ h2
  existsUnique := by
    rintro ⟨ω, θ, a⟩ ⟨h, z⟩ hne
    by_cases haz : a = z
    · -- the word is the one of the target
      subst haz
      have hh : h ≠ s.target ω := fun h' => hne (by rw [h']; rfl)
      obtain ⟨t, ht, ht'⟩ := hs.existsUnique ω h hh
      refine ⟨some (t, 0), next_rej_some.2 ⟨fun h => absurd rfl h, s.name ω θ t,
        ⟨nrej_name.2 ht, fun i hi => absurd rfl hi⟩, rfl, kind_eq_zero_iff.2 rfl⟩, ?_⟩
      rintro (_ | ⟨t', κ⟩) H
      · exact absurd rfl (next_rej_none.1 H).1
      · obtain ⟨h1, f, ⟨h2, -⟩, rfl, h4⟩ := next_rej_some.1 H
        obtain rfl : κ = 0 := by_contra fun hκ => h1 hκ rfl
        have : f = s.name ω θ f.1 := Prod.ext rfl (kind_eq_zero_iff.1 h4)
        rw [this, nrej_name] at h2
        rw [ht' _ h2]
    · by_cases hf : ∃ f, s.nrej f h ∧ ∀ i, a i ≠ z i → f ∈ s.nset k i
      · -- there is a candidate
        obtain ⟨f, hf, hf'⟩ := hf
        refine ⟨some (f.1, kind (s.path ω θ f.1) f.2),
          next_rej_some.2 ⟨fun _ => haz, f, ⟨hf, hf'⟩, rfl, rfl⟩, ?_⟩
        rintro (_ | ⟨t', κ⟩) H
        · exact absurd ⟨f, hf, hf'⟩ (next_rej_none.1 H).2
        · obtain ⟨-, f₁, ⟨h2, h3⟩, rfl, h4⟩ := next_rej_some.1 H
          obtain ⟨i, hi⟩ := Function.ne_iff.1 haz
          obtain rfl := hs.eq_of_mem_nset (hf' i hi) (h3 i hi) hf h2
          rw [h4]
      · refine ⟨none, next_rej_none.2 ⟨haz, hf⟩, ?_⟩
        rintro (_ | ⟨t', κ⟩) H
        · rfl
        · obtain ⟨-, f₁, h2, -, -⟩ := next_rej_some.1 H
          exact absurd ⟨f₁, h2⟩ hf

/-! ### All stages -/

/-- The stage before the first round, with one concept and an empty list. -/
def zero : Stage where
  H := Unit
  T := Empty
  X := Unit
  Ω := Unit
  rej := fun _ _ => False
  test := fun _ _ => ()
  target := fun _ => ()

theorem exact_zero : zero.Exact where
  not_rej_target _ t := t.elim
  existsUnique _ _ h := absurd rfl h

end Stage

/-- The stage after `j` rounds, with sets of at most `k` names and with `q` letters. -/
noncomputable def stage (k q : ℕ) : ℕ → Stage
  | 0 => Stage.zero
  | j + 1 => (stage k q j).next k q

/-- After every round, the target passes all tests in the list, and every other concept is rejected
by exactly one of them. -/
theorem exact_stage (k q : ℕ) : ∀ j, (stage k q j).Exact
  | 0 => Stage.exact_zero
  | j + 1 => (exact_stage k q j).next

end P0147
