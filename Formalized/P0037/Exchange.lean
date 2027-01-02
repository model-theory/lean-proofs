module

public import Formalized.P0037.Weight

/-!
# Exchange for independent tuples of weight one

`Pieces` records an independent family whose members have weight one and satisfy an additional
condition. This lets us compare two families when every member of one forks with the other.
The proof inserts one member and then works over it to compare the remaining members.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0037

variable {L : Language.{u, v}} {K : Type w} [L.Structure K] {κ : Cardinal.{w}}
  {A B C D E F X Y : Set K} {m n : ℕ} {P Q : Set K → Prop}

variable (L κ) in
/-- The union `X` of `n` independent tuples of weight one, each satisfying `P`. -/
inductive Pieces (C : Set K) (P : Set K → Prop) : ℕ → Set K → Prop
  | nil : Pieces C P 0 ∅
  | cons {n : ℕ} {A X : Set K} (ha : One L κ C A) (hp : P A)
      (hx : Pieces C P n X) (hi : L.ForkIndep C A X) : Pieces C P (n + 1) (A ∪ X)

variable (L κ) in
/-- An independent family of tuples of weight one, specified by its size and its union. -/
abbrev Frame (C : Set K) (n : ℕ) (X : Set K) := Pieces L κ C (fun _ => True) n X

theorem Pieces.finite (h : Pieces L κ C P n X) : X.Finite := by
  induction h with
  | nil => exact finite_empty
  | cons ha _ _ _ ih => exact ha.finite.union ih

theorem Pieces.change (h : Pieces L κ C P n X) (f : ∀ b ⊆ X, One L κ C b → P b → Q b) :
    Pieces L κ C Q n X := by
  induction h with
  | nil => exact .nil
  | cons ha hp hx hi ih =>
    exact .cons ha (f _ subset_union_left ha hp)
      (ih fun _ hs => f _ (hs.trans subset_union_right)) hi

theorem Pieces.frame (h : Pieces L κ C P n X) : Frame L κ C n X :=
  h.change fun _ _ _ _ => trivial

theorem Pieces.image (h : Pieces L κ C P n X) {σ : K ≃[L] K} (hσ : σ.Fixes C)
    (f : ∀ b, P b → Q (σ '' b)) : Pieces L κ C Q n (σ '' X) := by
  induction h with
  | nil => rw [image_empty]; exact .nil
  | cons ha hp _ hi ih =>
    rw [image_union]
    exact .cons (ha.image hσ) (f _ hp) ih (hi.image_of_fixes forkSmall_isInvariant hσ)

theorem Frame.image (h : Frame L κ C n X) {σ : K ≃[L] K} (hσ : σ.Fixes C) :
    Frame L κ C n (σ '' X) := Pieces.image h hσ (fun _ _ => trivial)

theorem Pieces.dep (h : Pieces L κ C P n X) (hd : L.Dominates C E X) :
    Pieces L κ C (fun b => ¬ L.ForkIndep C E b) n X :=
  h.change fun _ hs hb _ hi => hb.nonalg ((hd _ hi).mono_left hs)

theorem One.fork_of_dom (ha : One L κ C A) (hd : L.Dominates C X A) :
    ¬ L.ForkIndep C X A := fun hi => ha.nonalg (hd _ hi)

variable [BigMonster L κ K] [RegularUncountable κ] [IsSimpleIn L K] [SmallerThan κ C]

include κ

theorem Pieces.union (hx : Pieces L κ C P n X) (hy : Pieces L κ C P m Y)
    (hi : L.ForkIndep C X Y) : Pieces L κ C P (m + n) (X ∪ Y) := by
  have := hy.finite.to_subtype
  induction hx with
  | nil => simpa using hy
  | cons ha hp hx hi' ih =>
    have := hx.finite.to_subtype
    have := ha.finite.to_subtype
    rw [union_assoc, Nat.add_succ]
    exact .cons ha hp (ih (hi.mono_left subset_union_right)) (by indep only [hi, hi'])

theorem Pieces.extend [SmallerThan κ D] (h : Pieces L κ C P n X) (hCD : C ⊆ D)
    (hi : L.ForkIndep C X D) : Pieces L κ D P n X := by
  induction h with
  | nil => exact .nil
  | cons ha hp hx hi' ih =>
    have := hx.finite.to_subtype
    have := ha.finite.to_subtype
    exact .cons (ha.extend hCD (hi.mono_left subset_union_left)) hp
      (ih (hi.mono_left subset_union_right)) (by indep only [hi, hi', hCD])

/-- Two dependent tuples of weight one dominate each other. -/
theorem One.same (ha : One L κ C A) (hb : One L κ C B) (h : ¬ L.ForkIndep C A B) :
    Same L C A B := by
  have := ha.finite.to_subtype
  have := hb.finite.to_subtype
  exact ⟨hb.dominated fun hi => h hi.symm, ha.dominated h⟩

/-- Insert a dependent tuple of weight one in a frame, preserving domination equivalence. -/
theorem Frame.exchange (hx : Frame L κ C n X) (ha : One L κ C A)
    (hd : ¬ L.ForkIndep C A X) :
    ∃ k Y, n = k + 1 ∧ Frame L κ C k Y ∧ L.ForkIndep C A Y ∧ Same L C X (A ∪ Y) := by
  have := ha.finite.to_subtype
  induction hx with
  | nil => exact (hd (forkIndep_of_subset (empty_subset _) _).symm).elim
  | @cons n B X hb _ hx hi ih =>
    have := hx.finite.to_subtype
    have := hb.finite.to_subtype
    by_cases h : L.ForkIndep C A X
    · refine ⟨n, X, rfl, hx, h, Same.lower ?_⟩
      exact (hb.extend subset_union_left hi.union_base).same
        (ha.extend subset_union_left h.union_base) fun h' => hd (by indep only [h, h'])
    obtain ⟨k, Y, rfl, hy, hi', he⟩ := ih h
    have := hy.finite.to_subtype
    have hb' : L.ForkIndep C B (A ∪ Y) := (he.forward _ hi.symm).symm
    refine ⟨k+1, B ∪ Y, rfl, .cons hb trivial hy (hb'.mono_right subset_union_right),
      by indep only [hi', hb'], ?_⟩
    rw [union_left_comm A B Y]
    exact (Same.refl _ _ _).union he hi

/-- Compare independent families of weight-one tuples. If every member of the second family
forks with the first, the first dominates the second and has at least as many members.
Equality of the two lengths gives domination equivalence. -/
theorem Frame.compare (hx : Frame L κ C n X)
    (hy : Pieces L κ C (fun b => ¬ L.ForkIndep C X b) m Y) :
    m ≤ n ∧ L.Dominates C X Y ∧ (m = n → L.Dominates C Y X) := by
  induction m generalizing C n X Y with
  | zero =>
    cases hy
    refine ⟨Nat.zero_le _, .of_subset (empty_subset _), fun h => ?_⟩
    subst n
    cases hx
    exact .of_subset Subset.rfl
  | succ m ih =>
    cases hy with
    | @cons _ A Y ha hxa hy hi =>
    have := ha.finite.to_subtype
    have := hy.finite.to_subtype
    have := hx.finite.to_subtype
    obtain ⟨k, Z, rfl, hz, haz, he⟩ := hx.exchange ha fun h => hxa h.symm
    have := hz.finite.to_subtype
    have hy' : Pieces L κ (C ∪ A) (fun b => ¬ L.ForkIndep (C ∪ A) Z b) m Y := by
      refine (hy.extend subset_union_left hi.symm.union_base).change ?_
      intro b hs hb hxb h
      have := hb.finite.to_subtype
      have h' : L.ForkIndep C A b := hi.mono_right hs
      exact hxb (he.backward _ (by indep only [h, h']))
    obtain ⟨hle, hf, hg⟩ := ih (hz.extend subset_union_left haz.symm.union_base) hy'
    refine ⟨Nat.succ_le_succ hle, he.forward.trans ?_, fun h => Dominates.trans ?_ he.backward⟩
    · rw [union_comm A Z, union_comm A Y]
      exact domLower hf
    · rw [union_comm A Z, union_comm A Y]
      exact domLower (hg (Nat.succ.inj h))

theorem Frame.size_le (hx : Frame L κ C n X) (hy : Frame L κ C m Y)
    (h : L.Dominates C X Y) : m ≤ n :=
  (hx.compare (hy.dep h)).1

theorem Frame.reverse (hx : Frame L κ C n X) (hy : Frame L κ C n Y)
    (h : L.Dominates C X Y) : L.Dominates C Y X :=
  (hx.compare (hy.dep h)).2.2 rfl

/-- When a frame dominates both of two independent frames, it dominates their union. -/
theorem Frame.join {r : ℕ} (he : Frame L κ C r E) (hx : Frame L κ C n X)
    (hy : Frame L κ C m Y) (h : L.Dominates C E X) (h' : L.Dominates C E Y)
    (hi : L.ForkIndep C X Y) : L.Dominates C E (X ∪ Y) :=
  (he.compare ((hx.dep h).union (hy.dep h') hi)).2.1

/-- Extend a frame until it dominates a given second frame. -/
theorem Frame.complete (hx : Frame L κ C n X) (hy : Frame L κ C m Y) :
    ∃ k Z, k ≤ n + m ∧ Frame L κ C k Z ∧ X ⊆ Z ∧ L.Dominates C Z Y := by
  induction hy with
  | nil => exact ⟨n, X, le_rfl, hx, Subset.rfl, .of_subset (empty_subset _)⟩
  | @cons m A Y ha _ hy hi ih =>
    obtain ⟨k, Z, hk, hz, hs, hd⟩ := ih
    have := hy.finite.to_subtype
    have := hz.finite.to_subtype
    have := ha.finite.to_subtype
    by_cases h : L.ForkIndep C A Z
    · have hz' : Frame L κ C (k + 1) (A ∪ Z) := .cons ha trivial hz h
      refine ⟨k + 1, _, Nat.succ_le_succ hk, hz', hs.trans subset_union_right, ?_⟩
      exact domUnion (.of_subset Subset.rfl) hd h
    refine ⟨k, Z, Nat.le_succ_of_le hk, hz, hs, ?_⟩
    have h' := ha.dominated h
    exact (hz.compare (.cons ha (ha.fork_of_dom h') (hy.dep hd) hi)).2.1

end P0037
