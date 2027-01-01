module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Complexity

/-!
# P0153: a local back-and-forth argument in graphs

Let `G` be a graph on a set `M` with a label from a finite set for every vertex, and let `θ(x, y)`
be a formula of quantifier rank `q` about `G` and the labels. This file shows that `θ` does not
distinguish between two vertices `b` and `b'` that look alike in their neighbourhoods, as long as
the other vertex is far from both of them (`P0153.realize_iff_of_code_eq`). It is used in
`Formalized.P0153.Wide` to show that certain classes of graphs are monadically dependent.

* `P0153.Within G r x y`: there is a walk of length at most `r` from `x` to `y`.
* `P0153.code G P R b j z`: the *code* of rank `j` of a tuple `z` in the ball of radius `R` around
  the vertex `b`. It describes the entries of `z`, their labels given by `P`, and their distances
  from `b`, and it says how these data can be extended by `j` further vertices of the ball. The
  codes belong to a finite set that depends only on `j`, `R`, the length of `z` and the number of
  labels (`P0153.Code`).
* `P0153.Position`: a position of an Ehrenfeucht–Fraïssé game in which both boards are the graph
  `G`. It consists of pairs of vertices. Some of them lead from the ball around `b` to the ball
  around `b'`, others lead back, and all vertices that are far from `b` and `b'` correspond to
  themselves (`P0153.Corresponds`). If `j` moves remain, then the chosen vertices in the two balls
  have distance at most `ρ` from the centres, and the vertices that count as far have distance
  greater than `ρ + 2 ^ j`. So there are no edges between chosen vertices of the two kinds.
* `P0153.Position.exists_forth`: every move can be answered. A vertex near `b` or `b'` is answered
  by means of the codes, and every other vertex is answered by itself.
* `P0153.Position.realize_iff`: corresponding tuples in a position with `j` remaining moves satisfy
  the same formulas of quantifier rank at most `j`.

That the truth of a formula depends only on the neighbourhoods of its variables, as long as these
are far from each other, is known from H. Gaifman's theorem on local formulas. Here it is enough to
exchange two vertices of the same graph, and for this the argument above is short.
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

namespace P0153

variable {M : Type w} {Pal : Type} (G : SimpleGraph M) (P : M → Pal) (R : ℕ)

/-! ### Short walks -/

/-- There is a walk of length at most `r` from `x` to `y`. -/
def Within (r : ℕ) (x y : M) : Prop := ∃ p : G.Walk x y, p.length ≤ r

variable {G} {r r' : ℕ} {x y z : M}

theorem Within.refl (r : ℕ) (x : M) : Within G r x x := ⟨.nil, Nat.zero_le r⟩

theorem Within.symm (h : Within G r x y) : Within G r y x :=
  let ⟨p, hp⟩ := h
  ⟨p.reverse, by simpa using hp⟩

theorem Within.trans (h : Within G r x y) (h' : Within G r' y z) : Within G (r + r') x z :=
  let ⟨p, hp⟩ := h
  let ⟨p', hp'⟩ := h'
  ⟨p.append p', by simpa using Nat.add_le_add hp hp'⟩

theorem Within.mono (h : Within G r x y) (hr : r ≤ r') : Within G r' x y :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans hr⟩

theorem Within.of_adj (h : G.Adj x y) : Within G 1 x y := ⟨.cons h .nil, by simp⟩

/-! ### Codes -/

/-- The type of the codes of rank `j` for `k`-tuples. A code of rank `0` consists of the equations
and the edges between the entries and, for every entry, of its label and of the distance from the
centre, as far as it is at most `R`. A code of rank `j + 1` consists of a code of rank `j` and of a
set of codes of rank `j` for tuples with one more entry. -/
def Code (Pal : Type) (R : ℕ) : ℕ → ℕ → Type
  | 0, k => Set (Fin k × Fin k) × Set (Fin k × Fin k) × (Fin k → Pal × Set (Fin (R + 1)))
  | j + 1, k => Code Pal R j k × Set (Code Pal R j (k + 1))

instance [Finite Pal] : ∀ j k, Finite (Code Pal R j k)
  | 0, k => by unfold Code; infer_instance
  | j + 1, k => by
    have := instFiniteCode j k
    have := instFiniteCode j (k + 1)
    unfold Code
    infer_instance

variable (G)

/-- The code of rank `j` of the tuple `z` in the ball of radius `R` around `b`. The entries that are
added one after the other to get the codes of smaller rank are taken from this ball. -/
def code (b : M) : ∀ (j : ℕ) {k : ℕ}, (Fin k → M) → Code Pal R j k
  | 0, _, z => ({p | z p.1 = z p.2}, {p | G.Adj (z p.1) (z p.2)},
      fun i => (P (z i), {r | Within G r b (z i)}))
  | j + 1, _, z => (code b j z, {c | ∃ x, Within G R b x ∧ code b j (Fin.snoc z x) = c})

variable {G P R} {b b' : M} {j k : ℕ} {z z' : Fin k → M}

/-- Tuples with the same code of rank `j + 1` have the same code of rank `j`. -/
theorem code_of_succ (h : code G P R b (j + 1) z = code G P R b' (j + 1) z') :
    code G P R b j z = code G P R b' j z' := (Prod.mk.inj h).1

/-- Tuples with the same code of rank `j + 1` can be extended to tuples with the same code of
rank `j`. -/
theorem exists_code_snoc_eq (h : code G P R b (j + 1) z = code G P R b' (j + 1) z') {x : M}
    (hx : Within G R b x) :
    ∃ x', code G P R b j (Fin.snoc z x : Fin (k + 1) → M) = code G P R b' j (Fin.snoc z' x') := by
  have h1 : code G P R b j (Fin.snoc z x : Fin (k + 1) → M) ∈
      {c | ∃ x, Within G R b' x ∧ code G P R b' j (Fin.snoc z' x) = c} :=
    (Prod.mk.inj h).2 ▸ ⟨x, hx, rfl⟩
  obtain ⟨x', -, hx'⟩ := h1
  exact ⟨x', hx'.symm⟩

/-- Tuples with the same code of any rank have the same code of rank `0`. -/
theorem code_zero_of_code (h : code G P R b j z = code G P R b' j z') :
    code G P R b 0 z = code G P R b' 0 z' := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (code_of_succ h)

/-- Tuples with the same code have the same equations between their entries. -/
theorem eq_iff_of_code (h : code G P R b j z = code G P R b' j z') (i i' : Fin k) :
    z i = z i' ↔ z' i = z' i' :=
  iff_of_eq (congrArg (fun c => (i, i') ∈ c.1) (code_zero_of_code h))

/-- Tuples with the same code have the same edges between their entries. -/
theorem adj_iff_of_code (h : code G P R b j z = code G P R b' j z') (i i' : Fin k) :
    G.Adj (z i) (z i') ↔ G.Adj (z' i) (z' i') :=
  iff_of_eq (congrArg (fun c => (i, i') ∈ c.2.1) (code_zero_of_code h))

/-- The entries of tuples with the same code have the same labels. -/
theorem label_eq_of_code (h : code G P R b j z = code G P R b' j z') (i : Fin k) :
    P (z i) = P (z' i) := congrArg (fun c => (c.2.2 i).1) (code_zero_of_code h)

/-- The entries of tuples with the same code have the same distances from the centres. -/
theorem within_iff_of_code (h : code G P R b j z = code G P R b' j z') (i : Fin k) (hr : r ≤ R) :
    Within G r b (z i) ↔ Within G r b' (z' i) :=
  iff_of_eq (congrArg (fun c => (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (R + 1)) ∈ (c.2.2 i).2)
    (code_zero_of_code h))

/-! ### Positions of the game -/

section Position

variable (G P R) in
/-- The pairs `(u, w)` with `S u w` are pairs of entries of two tuples with the same code of rank
`j`. The first tuple lies in the ball of radius `ρ` around `b`, and the second one in the ball of
radius `ρ` around `b'`. -/
def Near (b b' : M) (j ρ : ℕ) (S : M → M → Prop) : Prop :=
  ∃ (k : ℕ) (z z' : Fin k → M), code G P R b j z = code G P R b' j z' ∧
    (∀ i, Within G ρ b (z i)) ∧ ∀ u w, S u w → ∃ i, u = z i ∧ w = z' i

variable {ρ ρ' : ℕ} {S S' : M → M → Prop} {u u' w w' : M}

/-- The pairs in `S` lead from the ball around `b` to the ball around `b'`. -/
theorem Near.within (h : Near G P R b b' j ρ S) (hρ : ρ ≤ R) (hS : S u w) :
    Within G ρ b u ∧ Within G ρ b' w := by
  obtain ⟨k, z, z', hz, hzρ, hSz⟩ := h
  obtain ⟨i, rfl, rfl⟩ := hSz u w hS
  exact ⟨hzρ i, (within_iff_of_code hz i hρ).1 (hzρ i)⟩

/-- The pairs can be read in the other direction. -/
theorem Near.inv (h : Near G P R b b' j ρ S) (hρ : ρ ≤ R) :
    Near G P R b' b j ρ fun u w => S w u := by
  obtain ⟨k, z, z', hz, hzρ, hSz⟩ := h
  exact ⟨k, z', z, hz.symm, fun i => (within_iff_of_code hz i hρ).1 (hzρ i), fun u w hS =>
    (hSz w u hS).imp fun _ hi => hi.symm⟩

/-- A position with more remaining moves can be used as a position with fewer moves. -/
theorem Near.of_succ (h : Near G P R b b' (j + 1) ρ S) (hρ : ρ ≤ ρ') : Near G P R b b' j ρ' S := by
  obtain ⟨k, z, z', hz, hzρ, hSz⟩ := h
  exact ⟨k, z, z', code_of_succ hz, fun i => (hzρ i).mono hρ, hSz⟩

/-- Every vertex near `b` can be answered by a vertex near `b'`. -/
theorem Near.exists_extend (h : Near G P R b b' (j + 1) ρ S) (hρ : ρ ≤ ρ') (hρ' : ρ' ≤ R)
    (hu : Within G ρ' b u) :
    ∃ w S', Near G P R b b' j ρ' S' ∧ (∀ u w, S u w → S' u w) ∧ S' u w := by
  obtain ⟨k, z, z', hz, hzρ, hSz⟩ := h
  obtain ⟨w, hw⟩ := exists_code_snoc_eq hz (hu.mono hρ')
  refine ⟨w, fun u₁ w₁ => S u₁ w₁ ∨ (u₁ = u ∧ w₁ = w), ⟨k + 1, _, _, hw, fun i => ?_, ?_⟩,
    fun _ _ => .inl, .inr ⟨rfl, rfl⟩⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hu
    · simpa using (hzρ i).mono hρ
  · rintro u₁ w₁ (hS | ⟨rfl, rfl⟩)
    · obtain ⟨i, rfl, rfl⟩ := hSz u₁ w₁ hS
      exact ⟨i.castSucc, by simp, by simp⟩
    · exact ⟨Fin.last k, by simp, by simp⟩

variable (G P R) in
/-- A position of the game with `j` further moves. The pairs in `S` lead from the ball around `b` to
the ball around `b'`, and those in `S'` lead back. -/
structure Position (b b' : M) (j ρ : ℕ) (S S' : M → M → Prop) : Prop where
  /-- The pairs that lead from `b` to `b'`. -/
  near : Near G P R b b' j ρ S
  /-- The pairs that lead from `b'` to `b`. -/
  near' : Near G P R b' b j ρ S'
  /-- There is enough space in the balls of radius `R` for the remaining moves. -/
  le : ρ + 2 ^ j ≤ R

variable (G) in
/-- Two vertices correspond to each other in a position if they are a pair in `S` or in `S'`, or if
they are equal and far from `b` and `b'`. -/
def Corresponds (b b' : M) (j ρ : ℕ) (S S' : M → M → Prop) (u w : M) : Prop :=
  S u w ∨ S' u w ∨ (u = w ∧ ¬ Within G (ρ + 2 ^ j) b u ∧ ¬ Within G (ρ + 2 ^ j) b' u)

/-- The two boards can be exchanged. -/
theorem Position.inv (h : Position G P R b b' j ρ S S') :
    Position G P R b b' j ρ (fun u w => S' w u) fun u w => S w u :=
  ⟨h.near'.inv ((Nat.le_add_right _ _).trans h.le), h.near.inv ((Nat.le_add_right _ _).trans h.le),
    h.le⟩

/-- The pairs of a position become the pairs of the position with exchanged boards. -/
theorem Corresponds.inv (h : Corresponds G b b' j ρ S S' u w) :
    Corresponds G b b' j ρ (fun u w => S' w u) (fun u w => S w u) w u := by
  rcases h with h | h | ⟨rfl, h⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨rfl, h⟩)

/-- **The next move.** Every vertex on the first board can be answered on the second board. -/
theorem Position.exists_forth (h : Position G P R b b' (j + 1) ρ S S') (u : M) :
    ∃ w ρ₁ S₁ S₁', Position G P R b b' j ρ₁ S₁ S₁' ∧
      (∀ u w, Corresponds G b b' (j + 1) ρ S S' u w → Corresponds G b b' j ρ₁ S₁ S₁' u w) ∧
        Corresponds G b b' j ρ₁ S₁ S₁' u w := by
  have h1 := Nat.two_pow_pos j
  have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
  have hle := h.le
  have hfar {ρ₁ : ℕ} (hρ₁ : ρ₁ ≤ ρ + 2 ^ j) {u : M} (hb : ¬ Within G (ρ + 2 ^ (j + 1)) b u ∧
      ¬ Within G (ρ + 2 ^ (j + 1)) b' u) :
      ¬ Within G (ρ₁ + 2 ^ j) b u ∧ ¬ Within G (ρ₁ + 2 ^ j) b' u :=
    ⟨fun h => hb.1 (h.mono (by omega)), fun h => hb.2 (h.mono (by omega))⟩
  by_cases hu : Within G (ρ + 2 ^ j) b u
  · obtain ⟨w, S₁, h1, h3, h4⟩ := h.near.exists_extend (Nat.le_add_right _ _) (by omega) hu
    refine ⟨w, ρ + 2 ^ j, S₁, S', ⟨h1, h.near'.of_succ (Nat.le_add_right _ _), by omega⟩, ?_,
      .inl h4⟩
    rintro u w (h | h | ⟨rfl, h⟩)
    · exact .inl (h3 _ _ h)
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨rfl, hfar le_rfl h⟩)
  by_cases hu' : Within G (ρ + 2 ^ j) b' u
  · obtain ⟨w, S₁, h1, h3, h4⟩ := h.near'.exists_extend (Nat.le_add_right _ _) (by omega) hu'
    refine ⟨w, ρ + 2 ^ j, S, S₁, ⟨h.near.of_succ (Nat.le_add_right _ _), h1, by omega⟩, ?_,
      .inr (.inl h4)⟩
    rintro u w (h | h | ⟨rfl, h⟩)
    · exact .inl h
    · exact .inr (.inl (h3 _ _ h))
    · exact .inr (.inr ⟨rfl, hfar le_rfl h⟩)
  · refine ⟨u, ρ, S, S', ⟨h.near.of_succ le_rfl, h.near'.of_succ le_rfl, by omega⟩, ?_,
      .inr (.inr ⟨rfl, hu, hu'⟩)⟩
    rintro u w (h | h | ⟨rfl, h⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨rfl, hfar (Nat.le_add_right _ _) h⟩)

/-- **Positions are partial isomorphisms.** Let `b` and `b'` have distance greater than `2 R + 1`.
Then corresponding vertices have the same equations and edges. -/
theorem Position.eq_iff_and_adj_iff (hb : ¬ Within G (2 * R + 1) b b')
    (h : Position G P R b b' j ρ S S') (h₁ : Corresponds G b b' j ρ S S' u w)
    (h₂ : Corresponds G b b' j ρ S S' u' w') : (u = u' ↔ w = w') ∧ (G.Adj u u' ↔ G.Adj w w') := by
  have hle := h.le
  have h2 := Nat.two_pow_pos j
  have hρ : ρ ≤ R := by omega
  -- if there is no walk of length one on both sides, then there is nothing to show
  have apart {u w u' w' : M} (hu : ¬ Within G 1 u u') (hw : ¬ Within G 1 w w') :
      (u = u' ↔ w = w') ∧ (G.Adj u u' ↔ G.Adj w w') :=
    ⟨iff_of_false (fun h => hu (h ▸ .refl _ _)) fun h => hw (h ▸ .refl _ _),
      iff_of_false (fun h => hu (.of_adj h)) fun h => hw (.of_adj h)⟩
  have symm {u w u' w' : M} (h : (u' = u ↔ w' = w) ∧ (G.Adj u' u ↔ G.Adj w' w)) :
      (u = u' ↔ w = w') ∧ (G.Adj u u' ↔ G.Adj w w') := by
    rwa [eq_comm, G.adj_comm, @eq_comm _ w, G.adj_comm w]
  have same {b b' : M} {S : M → M → Prop} (h : Near G P R b b' j ρ S) {u w u' w' : M}
      (h₁ : S u w) (h₂ : S u' w') : (u = u' ↔ w = w') ∧ (G.Adj u u' ↔ G.Adj w w') := by
    obtain ⟨k, z, z', hz, -, hSz⟩ := h
    obtain ⟨i, rfl, rfl⟩ := hSz _ _ h₁
    obtain ⟨i', rfl, rfl⟩ := hSz _ _ h₂
    exact ⟨eq_iff_of_code hz i i', adj_iff_of_code hz i i'⟩
  have cross {u w u' w' : M} (h₁ : S u w) (h₂ : S' u' w') :
      (u = u' ↔ w = w') ∧ (G.Adj u u' ↔ G.Adj w w') := by
    obtain ⟨h3, h4⟩ := h.near.within hρ h₁
    obtain ⟨h5, h6⟩ := h.near'.within hρ h₂
    exact apart (fun h7 => hb (((h3.trans h7).trans h5.symm).mono (by omega)))
      fun h7 => hb (((h6.trans h7.symm).trans h4.symm).mono (by omega))
  have far {b b' : M} {S : M → M → Prop} (h : Near G P R b b' j ρ S) {u w x : M} (h₁ : S u w)
      (hx : ¬ Within G (ρ + 2 ^ j) b x) (hx' : ¬ Within G (ρ + 2 ^ j) b' x) :
      (u = x ↔ w = x) ∧ (G.Adj u x ↔ G.Adj w x) := by
    obtain ⟨h3, h4⟩ := h.within hρ h₁
    exact apart (fun h5 => hx ((h3.trans h5).mono (by omega)))
      fun h5 => hx' ((h4.trans h5).mono (by omega))
  rcases h₁ with h₁ | h₁ | ⟨rfl, hu, hu'⟩ <;> rcases h₂ with h₂ | h₂ | ⟨rfl, hx, hx'⟩
  · exact same h.near h₁ h₂
  · exact cross h₁ h₂
  · exact far h.near h₁ hx hx'
  · exact symm (cross h₂ h₁)
  · exact same h.near' h₁ h₂
  · exact far h.near' h₁ hx' hx
  · exact symm (far h.near h₂ hu hu')
  · exact symm (far h.near' h₂ hu' hu)
  · exact ⟨Iff.rfl, Iff.rfl⟩

/-- Corresponding vertices have the same labels. -/
theorem Position.label_eq (h : Position G P R b b' j ρ S S')
    (h₁ : Corresponds G b b' j ρ S S' u w) : P u = P w := by
  rcases h₁ with h₁ | h₁ | ⟨rfl, -⟩
  · obtain ⟨k, z, z', hz, -, hSz⟩ := h.near
    obtain ⟨i, rfl, rfl⟩ := hSz _ _ h₁
    exact label_eq_of_code hz i
  · obtain ⟨k, z, z', hz, -, hSz⟩ := h.near'
    obtain ⟨i, rfl, rfl⟩ := hSz _ _ h₁
    exact label_eq_of_code hz i
  · rfl

end Position

/-! ### Formulas -/

section Formulas

variable {L : Language.{u, v}} [L.Structure M] {α : Type*}

variable (L) (G P) in
/-- The relations of the structure `M` are *determined* by the graph `G` and the labels `P`: whether
a relation holds for a tuple depends only on the equations and edges between its entries and on
their labels. -/
def Determined : Prop :=
  ∀ {n : ℕ} (A : L.Relations n) (u w : Fin n → M), (∀ i i', u i = u i' ↔ w i = w i') →
    (∀ i i', G.Adj (u i) (u i') ↔ G.Adj (w i) (w i')) → (∀ i, P (u i) = P (w i)) →
      (RelMap A u ↔ RelMap A w)

/-- Corresponding tuples in a position with `j` further moves satisfy the same formulas of
quantifier rank at most `j`. -/
theorem Position.realize_iff [L.IsRelational] (hL : Determined G P L)
    (hb : ¬ Within G (2 * R + 1) b b') {k : ℕ} (φ : L.BoundedFormula α k) :
    ∀ {j ρ : ℕ} {S S' : M → M → Prop}, φ.foRank ≤ j → Position G P R b b' j ρ S S' →
      ∀ (v w : α → M) (x y : Fin k → M), (∀ a, Corresponds G b b' j ρ S S' (v a) (w a)) →
        (∀ i, Corresponds G b b' j ρ S S' (x i) (y i)) → (φ.Realize v x ↔ φ.Realize w y) := by
  have hterm {k : ℕ} (s : L.Term (α ⊕ Fin k)) : ∃ a, s = .var a := by
    cases s with
    | var a => exact ⟨a, rfl⟩
    | func f _ => exact isEmptyElim f
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ _ => Iff.rfl
  | equal s₁ s₂ =>
    intro j ρ S S' _ hS v w x y hvw hxy
    obtain ⟨a, rfl⟩ := hterm s₁
    obtain ⟨a', rfl⟩ := hterm s₂
    have h (a) : Corresponds G b b' j ρ S S' (Sum.elim v x a) (Sum.elim w y a) := by
      cases a with
      | inl a => exact hvw a
      | inr i => exact hxy i
    exact (hS.eq_iff_and_adj_iff hb (h a) (h a')).1
  | rel A ts =>
    intro j ρ S S' _ hS v w x y hvw hxy
    choose g hg using fun i => hterm (ts i)
    obtain rfl : ts = fun i => .var (g i) := funext hg
    have h (a) : Corresponds G b b' j ρ S S' (Sum.elim v x a) (Sum.elim w y a) := by
      cases a with
      | inl a => exact hvw a
      | inr i => exact hxy i
    exact hL A _ _ (fun i i' => (hS.eq_iff_and_adj_iff hb (h (g i)) (h (g i'))).1)
      (fun i i' => (hS.eq_iff_and_adj_iff hb (h (g i)) (h (g i'))).2) fun i => hS.label_eq (h (g i))
  | imp φ₁ φ₂ h₁ h₂ =>
    intro j ρ S S' hj hS v w x y hvw hxy
    rw [BoundedFormula.foRank_imp, max_le_iff] at hj
    exact imp_congr (h₁ hj.1 hS v w x y hvw hxy) (h₂ hj.2 hS v w x y hvw hxy)
  | all φ ih =>
    intro j ρ S S' hj hS v w x y hvw hxy
    rw [BoundedFormula.foRank_all] at hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hj' := Nat.le_of_succ_le_succ hj
    constructor
    · intro h c
      obtain ⟨c', ρ₁, S₁, S₁', hS₁, hle, hc⟩ := hS.inv.exists_forth c
      refine (ih hj' hS₁ w v _ _ (fun a => hle _ _ (hvw a).inv) fun i => ?_).2 (h c')
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hc
      · simpa using hle _ _ (hxy i).inv
    · intro h c
      obtain ⟨c', ρ₁, S₁, S₁', hS₁, hle, hc⟩ := hS.exists_forth c
      refine (ih hj' hS₁ v w _ _ (fun a => hle _ _ (hvw a)) fun i => ?_).2 (h c')
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hc
      · simpa using hle _ _ (hxy i)

/-- **Exchanging two vertices.** Let `θ(x, y)` be a formula of quantifier rank at most `q`, and let
`R = 2 ^ q`. Suppose that the vertices `b` and `b'` have the same code of rank `q` for the radius
`R`, and that their distance is greater than `2 R + 1`. Then `θ` does not distinguish between `b`
and `b'` with respect to any vertex `v` whose distance from both of them is greater than `R`. -/
theorem realize_iff_of_code_eq [L.IsRelational] (hL : Determined G P L) {q : ℕ}
    (θ : L.Formula (Fin 2)) (hθ : θ.foRank ≤ q) {b b' v : M}
    (hbb : ¬ Within G (2 * 2 ^ q + 1) b b')
    (hcode : code G P (2 ^ q) b q ![b] = code G P (2 ^ q) b' q ![b'])
    (hv : ¬ Within G (2 ^ q) b v) (hv' : ¬ Within G (2 ^ q) b' v) :
    (θ.Realize ![b, v] ↔ θ.Realize ![b', v]) ∧ (θ.Realize ![v, b] ↔ θ.Realize ![v, b']) := by
  have hS : Position G P (2 ^ q) b b' q 0 (fun u w => u = b ∧ w = b') fun u w => u = b' ∧ w = b :=
    ⟨⟨1, ![b], ![b'], hcode, fun i => by simp [Within.refl], fun u w h => ⟨0, h⟩⟩,
      ⟨1, ![b'], ![b], hcode.symm, fun i => by simp [Within.refl], fun u w h => ⟨0, h⟩⟩, by simp⟩
  have h1 : Corresponds G b b' q 0 (fun u w => u = b ∧ w = b') (fun u w => u = b' ∧ w = b) b b' :=
    .inl ⟨rfl, rfl⟩
  have h2 : Corresponds G b b' q 0 (fun u w => u = b ∧ w = b') (fun u w => u = b' ∧ w = b) v v :=
    .inr (.inr ⟨rfl, by simpa using hv, by simpa using hv'⟩)
  exact ⟨hS.realize_iff hL hbb θ hθ _ _ _ _ (Fin.forall_fin_two.2 ⟨h1, h2⟩) fun i => i.elim0,
    hS.realize_iff hL hbb θ hθ _ _ _ _ (Fin.forall_fin_two.2 ⟨h2, h1⟩) fun i => i.elim0⟩

end Formulas

end P0153
