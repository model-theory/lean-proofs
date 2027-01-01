module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Nat

/-!
# P0118: Ehrenfeucht–Fraïssé games with positions that are sets of pairs

A position of the game on two sets `M` and `N` is a set `S` of pairs, the pairs of elements that
have been chosen so far. `P0118.Game P X Y k S` says that Duplicator can go on for `k` more rounds
from the position `S`. Here Spoiler plays in `X ⊆ M` or in `Y ⊆ N`, Duplicator answers in the other
one of these two sets, and all positions must have the property `P`.

With sets of pairs there is no need to speak of tuples and their indices, and with subsets `X` and
`Y` there is no need to speak of substructures. The lemmas of this file are the usual ones: if
Duplicator can go on from a position, then she can also go on from a smaller one
(`P0118.Game.anti`) and for fewer rounds (`P0118.Game.of_le`); strategies can be composed
(`P0118.Game.comp`); an isomorphism is a strategy (`P0118.Game.iso`); and two strategies on
different parts can be used at the same time (`P0118.Game.union`).

At the end of the file there are the positions for two structures with relations:
`P0118.PartialIso` and `P0118.FullIso`.
-/

@[expose] public section

namespace P0118

universe u v w

variable {M : Type u} {N : Type v} {K : Type w}

/-- Duplicator can go on for `k` more rounds from the position `S ⊆ M × N`. In each round Spoiler
chooses an element of `X` or an element of `Y`, and Duplicator answers with an element of the other
set. All positions, also the first one, must have the property `P`. -/
def Game (P : Set (M × N) → Prop) (X : Set M) (Y : Set N) : ℕ → Set (M × N) → Prop
  | 0, S => P S
  | k + 1, S => P S ∧ (∀ x ∈ X, ∃ y ∈ Y, Game P X Y k (insert (x, y) S)) ∧
      ∀ y ∈ Y, ∃ x ∈ X, Game P X Y k (insert (x, y) S)

namespace Game

variable {P P₁ P₂ : Set (M × N) → Prop} {X X₁ X₂ : Set M} {Y Y₁ Y₂ : Set N} {k j : ℕ}
  {S T : Set (M × N)}

theorem pos : ∀ {k : ℕ}, Game P X Y k S → P S
  | 0, h => h
  | _ + 1, h => h.1

/-- Duplicator can also go on from a smaller position. -/
theorem anti (hP : ∀ ⦃S T⦄, S ⊆ T → P T → P S) :
    ∀ {k : ℕ} {S T : Set (M × N)}, S ⊆ T → Game P X Y k T → Game P X Y k S
  | 0, _, _, hST, h => hP hST h
  | k + 1, S, T, hST, h => by
    refine ⟨hP hST h.1, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h.2.1 x hx
      exact ⟨y, hy, anti hP (Set.insert_subset_insert hST) hxy⟩
    · obtain ⟨x, hx, hxy⟩ := h.2.2 y hy
      exact ⟨x, hx, anti hP (Set.insert_subset_insert hST) hxy⟩

theorem of_succ : ∀ {k : ℕ} {S : Set (M × N)}, Game P X Y (k + 1) S → Game P X Y k S
  | 0, _, h => h.1
  | k + 1, S, h => by
    refine ⟨h.1, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h.2.1 x hx
      exact ⟨y, hy, of_succ hxy⟩
    · obtain ⟨x, hx, hxy⟩ := h.2.2 y hy
      exact ⟨x, hx, of_succ hxy⟩

/-- Duplicator can also go on for fewer rounds. -/
theorem of_le (hjk : j ≤ k) (h : Game P X Y k S) : Game P X Y j S := by
  induction k, hjk using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih h.of_succ

/-- The property of the positions can be weakened. -/
theorem weaken (hP : ∀ S, P₁ S → P₂ S) :
    ∀ {k : ℕ} {S : Set (M × N)}, Game P₁ X Y k S → Game P₂ X Y k S
  | 0, _, h => hP _ h
  | k + 1, S, h => by
    refine ⟨hP _ h.1, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h.2.1 x hx
      exact ⟨y, hy, weaken hP hxy⟩
    · obtain ⟨x, hx, hxy⟩ := h.2.2 y hy
      exact ⟨x, hx, weaken hP hxy⟩

/-- Restriction to smaller sets, if every answer to a move in the smaller sets must lie in the
smaller sets. -/
theorem restrict (hX : X₁ ⊆ X) (hY : Y₁ ⊆ Y)
    (hP : ∀ S x y, P (insert (x, y) S) → (x ∈ X₁ ↔ y ∈ Y₁)) :
    ∀ {k : ℕ} {S : Set (M × N)}, Game P X Y k S → Game P X₁ Y₁ k S
  | 0, _, h => h
  | k + 1, S, h => by
    refine ⟨h.1, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, -, hxy⟩ := h.2.1 x (hX hx)
      exact ⟨y, (hP _ _ _ hxy.pos).1 hx, restrict hX hY hP hxy⟩
    · obtain ⟨x, -, hxy⟩ := h.2.2 y (hY hy)
      exact ⟨x, (hP _ _ _ hxy.pos).2 hy, restrict hX hY hP hxy⟩

/-- An isomorphism, given as a set of pairs, is a strategy for any number of rounds. -/
theorem iso (hT : P T) (hX : ∀ x ∈ X, ∃ y ∈ Y, (x, y) ∈ T) (hY : ∀ y ∈ Y, ∃ x ∈ X, (x, y) ∈ T) :
    ∀ k : ℕ, Game P X Y k T
  | 0 => hT
  | k + 1 => by
    refine ⟨hT, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := hX x hx
      exact ⟨y, hy, by rw [Set.insert_eq_of_mem hxy]; exact iso hT hX hY k⟩
    · obtain ⟨x, hx, hxy⟩ := hY y hy
      exact ⟨x, hx, by rw [Set.insert_eq_of_mem hxy]; exact iso hT hX hY k⟩

/-- Two strategies on different parts of the structures can be used at the same time. -/
theorem union (hP : ∀ S T, P₁ S → P₂ T → P (S ∪ T)) :
    ∀ {k : ℕ} {S T : Set (M × N)}, Game P₁ X₁ Y₁ k S → Game P₂ X₂ Y₂ k T →
      Game P (X₁ ∪ X₂) (Y₁ ∪ Y₂) k (S ∪ T)
  | 0, _, _, hS, hT => hP _ _ hS hT
  | k + 1, S, T, hS, hT => by
    refine ⟨hP _ _ hS.1 hT.1, fun x hx => ?_, fun y hy => ?_⟩
    · rcases hx with hx | hx
      · obtain ⟨y, hy, hxy⟩ := hS.2.1 x hx
        refine ⟨y, Or.inl hy, ?_⟩
        rw [← Set.insert_union]
        exact union hP hxy hT.of_succ
      · obtain ⟨y, hy, hxy⟩ := hT.2.1 x hx
        refine ⟨y, Or.inr hy, ?_⟩
        rw [← Set.union_insert]
        exact union hP hS.of_succ hxy
    · rcases hy with hy | hy
      · obtain ⟨x, hx, hxy⟩ := hS.2.2 y hy
        refine ⟨x, Or.inl hx, ?_⟩
        rw [← Set.insert_union]
        exact union hP hxy hT.of_succ
      · obtain ⟨x, hx, hxy⟩ := hT.2.2 y hy
        refine ⟨x, Or.inr hx, ?_⟩
        rw [← Set.union_insert]
        exact union hP hS.of_succ hxy

theorem cast {X' : Set M} {Y' : Set N} {S' : Set (M × N)} (h : Game P X Y k S) (hX : X = X')
    (hY : Y = Y') (hS : S = S') : Game P X' Y' k S' := by
  rwa [← hX, ← hY, ← hS]

/-- All positions consist of pairs of elements of `X` and `Y` if this holds for the first one. -/
theorem mem : ∀ {k : ℕ} {S : Set (M × N)}, (∀ q ∈ S, q.1 ∈ X ∧ q.2 ∈ Y) → Game P X Y k S →
      Game (fun S => P S ∧ ∀ q ∈ S, q.1 ∈ X ∧ q.2 ∈ Y) X Y k S
  | 0, _, hS, h => ⟨h, hS⟩
  | k + 1, S, hS, h => by
    refine ⟨⟨h.1, hS⟩, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := h.2.1 x hx
      refine ⟨y, hy, mem ?_ hxy⟩
      rintro q (rfl | hq)
      exacts [⟨hx, hy⟩, hS q hq]
    · obtain ⟨x, hx, hxy⟩ := h.2.2 y hy
      refine ⟨x, hx, mem ?_ hxy⟩
      rintro q (rfl | hq)
      exacts [⟨hx, hy⟩, hS q hq]

/-- The roles of the two structures can be exchanged. -/
theorem swap {Q : Set (N × M) → Prop} (hQ : ∀ S, P S → Q (Prod.swap ⁻¹' S)) :
    ∀ {k : ℕ} {S : Set (M × N)}, Game P X Y k S → Game Q Y X k (Prod.swap ⁻¹' S)
  | 0, _, h => hQ _ h
  | k + 1, S, h => by
    have key : ∀ x y, (Prod.swap ⁻¹' insert (x, y) S : Set (N × M)) =
        insert (y, x) (Prod.swap ⁻¹' S) := by
      intro x y
      ext ⟨a, b⟩
      simp [and_comm]
    refine ⟨hQ _ h.1, fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, hxy⟩ := h.2.2 y hy
      exact ⟨x, hx, by rw [← key]; exact swap hQ hxy⟩
    · obtain ⟨y, hy, hxy⟩ := h.2.1 x hx
      exact ⟨y, hy, by rw [← key]; exact swap hQ hxy⟩

/-- Strategies can be composed. -/
theorem comp {Q : Set (N × K) → Prop} {O : Set (M × K) → Prop} {Z : Set K}
    (hO : ∀ ⦃S T⦄, S ⊆ T → O T → O S)
    (hPQ : ∀ S T, P S → Q T → O {p | ∃ y, (p.1, y) ∈ S ∧ (y, p.2) ∈ T}) :
    ∀ {k : ℕ} {S : Set (M × N)} {T : Set (N × K)}, Game P X Y k S → Game Q Y Z k T →
      Game O X Z k {p | ∃ y, (p.1, y) ∈ S ∧ (y, p.2) ∈ T}
  | 0, _, _, hS, hT => hPQ _ _ hS hT
  | k + 1, S, T, hS, hT => by
    have key : ∀ x y z, (insert (x, z) {p | ∃ y, (p.1, y) ∈ S ∧ (y, p.2) ∈ T} : Set (M × K)) ⊆
        {p | ∃ y', (p.1, y') ∈ insert (x, y) S ∧ (y', p.2) ∈ insert (y, z) T} := by
      rintro x y z ⟨a, b⟩ (hab | ⟨y', h₁, h₂⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        exact ⟨y, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨y', Or.inr h₁, Or.inr h₂⟩
    refine ⟨hPQ _ _ hS.1 hT.1, fun x hx => ?_, fun z hz => ?_⟩
    · obtain ⟨y, hy, hxy⟩ := hS.2.1 x hx
      obtain ⟨z, hz, hyz⟩ := hT.2.1 y hy
      exact ⟨z, hz, anti hO (key x y z) (comp hO hPQ hxy hyz)⟩
    · obtain ⟨y, hy, hyz⟩ := hT.2.2 z hz
      obtain ⟨x, hx, hxy⟩ := hS.2.2 y hy
      exact ⟨x, hx, anti hO (key x y z) (comp hO hPQ hxy hyz)⟩

/-- **Naming.** If Duplicator can go on for `card F + j` rounds, then after the elements of `F` have
been chosen she can go on for `j` rounds. -/
theorem exists_extend [DecidableEq M] (F : Finset M) :
    ∀ {S : Set (M × N)}, Game P Set.univ Set.univ (F.card + j) S →
      ∃ T, S ⊆ T ∧ Game P Set.univ Set.univ j T ∧ (∀ x ∈ F, ∃ y, (x, y) ∈ T) ∧
        ∀ p ∈ T, p ∈ S ∨ p.1 ∈ F := by
  induction F using Finset.induction_on with
  | empty =>
    intro S h
    exact ⟨S, subset_rfl, by simpa using h, by simp, fun p hp => Or.inl hp⟩
  | insert a F ha ih =>
    intro S h
    rw [Finset.card_insert_of_notMem ha, show F.card + 1 + j = F.card + j + 1 by omega] at h
    obtain ⟨y, -, hy⟩ := h.2.1 a (Set.mem_univ a)
    obtain ⟨T, hST, hT, hF, hTS⟩ := ih hy
    refine ⟨T, (Set.subset_insert _ _).trans hST, hT, fun x hx => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨y, hST (Set.mem_insert _ _)⟩
      · exact hF x hx
    · rcases hTS p hp with (rfl | h) | h
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inl h
      · exact Or.inr (Finset.mem_insert_of_mem h)

end Game

/-! ### Positions between relational structures -/

/-- A structure on `V` for a family `σ` of relation symbols, where `σ n` is the set of the symbols
with `n` arguments. -/
abbrev Str (σ : ℕ → Type w) (V : Type u) : Type (max u w) :=
  ∀ n, σ n → (Fin n → V) → Prop

variable {σ : ℕ → Type w} {a : Str σ M} {b : Str σ N} {S T : Set (M × N)}

/-- The set `S` of pairs is a partial isomorphism between two structures, where relation symbols
without arguments are ignored. -/
structure PartialIso (a : Str σ M) (b : Str σ N) (S : Set (M × N)) : Prop where
  /-- `S` is the graph of an injective partial function. -/
  eq_iff : ∀ ⦃x y⦄, (x, y) ∈ S → ∀ ⦃x' y'⦄, (x', y') ∈ S → (x = x' ↔ y = y')
  /-- The relations agree on corresponding tuples. -/
  rel_iff : ∀ ⦃n⦄ (r : σ (n + 1)) ⦃x : Fin (n + 1) → M⦄ ⦃y : Fin (n + 1) → N⦄,
    (∀ i, (x i, y i) ∈ S) → (a _ r x ↔ b _ r y)

/-- The set `S` of pairs is a partial isomorphism between two structures, and the relation symbols
without arguments have the same truth values. -/
def FullIso (a : Str σ M) (b : Str σ N) (S : Set (M × N)) : Prop :=
  PartialIso a b S ∧ ∀ (r : σ 0) (x : Fin 0 → M) (y : Fin 0 → N), a 0 r x ↔ b 0 r y

theorem PartialIso.anti (h : S ⊆ T) (hT : PartialIso a b T) : PartialIso a b S where
  eq_iff _ _ hp _ _ hq := hT.eq_iff (h hp) (h hq)
  rel_iff _ r _ _ hxy := hT.rel_iff r fun i => h (hxy i)

theorem FullIso.anti (h : S ⊆ T) (hT : FullIso a b T) : FullIso a b S :=
  ⟨hT.1.anti h, hT.2⟩

theorem PartialIso.swap (hS : PartialIso a b S) : PartialIso b a (Prod.swap ⁻¹' S) where
  eq_iff _ _ hp _ _ hq := (hS.eq_iff hp hq).symm
  rel_iff _ r _ _ hxy := (hS.rel_iff r hxy).symm

theorem FullIso.swap (hS : FullIso a b S) : FullIso b a (Prod.swap ⁻¹' S) :=
  ⟨hS.1.swap, fun r x y => (hS.2 r y x).symm⟩

theorem Game.anti_fullIso {X : Set M} {Y : Set N} {k : ℕ} (h : S ⊆ T)
    (hT : Game (FullIso a b) X Y k T) : Game (FullIso a b) X Y k S :=
  Game.anti (fun _ _ h h' => FullIso.anti h h') h hT

end P0118
