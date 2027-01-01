module

public import Formalized.P0118.Game
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# P0118: distances in the Gaifman graph

* `P0118.Near G r x y`: in the graph `G` there is a walk from `x` to `y` of length at most `r`.
* `P0118.ncard_near_le`: if every vertex of a finite graph has at most `d` neighbours, then at most
  `card E * (d + 1) ^ r` vertices are at distance at most `r` from a set `E`.
* `P0118.gaif a`: the Gaifman graph of the structure `a`.
* `P0118.Good D a b S`: the set `S` of pairs is a partial isomorphism of the structures `a` and `b`
  which preserves distances up to `D`, and if `S` is defined on the ball around a point, then its
  image contains the ball around the image of the point. If Duplicator can go on for enough rounds
  from the position `S`, then `S` has this property (`P0118.Good.of_game`).
-/

@[expose] public section

namespace P0118

universe u v w

variable {A : Type u} {B : Type v}

/-! ### Distances in a graph -/

/-- The distance of `x` and `y` in the graph `G` is at most `r`. -/
def Near (G : SimpleGraph A) (r : ℕ) (x y : A) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ r

namespace Near

variable {G : SimpleGraph A} {r s t : ℕ} {x y z : A}

theorem refl (G : SimpleGraph A) (r : ℕ) (x : A) : Near G r x x :=
  ⟨.nil, Nat.zero_le _⟩

theorem symm : Near G r x y → Near G r y x
  | ⟨p, hp⟩ => ⟨p.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

theorem comm : Near G r x y ↔ Near G r y x := ⟨symm, symm⟩

theorem trans (ht : r + s ≤ t) : Near G r x y → Near G s y z → Near G t x z
  | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem mono (h : r ≤ s) : Near G r x y → Near G s x y
  | ⟨p, hp⟩ => ⟨p, hp.trans h⟩

theorem of_adj (h : G.Adj x y) : Near G 1 x y :=
  ⟨h.toWalk, by simp⟩

theorem eq_of_zero : Near G 0 x y → x = y
  | ⟨_, hp⟩ => SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)

theorem succ_iff : Near G (r + 1) x y ↔ x = y ∨ ∃ z, G.Adj x z ∧ Near G r z y := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h p =>
      rw [SimpleGraph.Walk.length_cons] at hp
      exact Or.inr ⟨_, h, p, by omega⟩
  · rintro (rfl | ⟨z, h, hz⟩)
    · exact refl G _ _
    · exact (of_adj h).trans (by omega) hz

end Near

section Card

theorem ncard_biUnion_le_mul {ι : Type v} {E : Set ι} (hE : E.Finite) {s : ι → Set A} {m : ℕ}
    (h : ∀ i ∈ E, (s i).ncard ≤ m) : (⋃ i ∈ E, s i).ncard ≤ E.ncard * m := by
  have key := hE.toFinset.set_ncard_biUnion_le s
  simp only [Set.Finite.mem_toFinset] at key
  refine key.trans ?_
  rw [Set.ncard_eq_toFinset_card _ hE, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => h i (hE.mem_toFinset.1 hi)

variable [Finite A] {G : SimpleGraph A} {d : ℕ}

theorem ncard_ball_le (hd : ∀ x, (G.neighborSet x).ncard ≤ d) (r : ℕ) :
    ∀ x, {y | Near G r x y}.ncard ≤ (d + 1) ^ r := by
  induction r with
  | zero =>
    intro x
    have hsub : {y | Near G 0 x y} ⊆ {x} := fun y hy => (Near.eq_of_zero hy).symm
    exact (Set.ncard_le_ncard hsub).trans (by simp)
  | succ r ih =>
    intro x
    have hsub : {y | Near G (r + 1) x y} ⊆
        ⋃ z ∈ insert x (G.neighborSet x), {y | Near G r z y} := by
      intro y hy
      simp only [Set.mem_iUnion]
      rcases Near.succ_iff.1 hy with rfl | ⟨z, hz, hzy⟩
      · exact ⟨x, Set.mem_insert _ _, Near.refl G r x⟩
      · exact ⟨z, Set.mem_insert_of_mem _ hz, hzy⟩
    refine (Set.ncard_le_ncard hsub).trans
      ((ncard_biUnion_le_mul (Set.toFinite _) fun z _ => ih z).trans ?_)
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ ((Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (hd x)))

/-- The number of points at distance at most `r` from a set `E`. -/
theorem ncard_near_le (hd : ∀ x, (G.neighborSet x).ncard ≤ d) (r : ℕ) (E : Set A) :
    {y | ∃ e ∈ E, Near G r e y}.ncard ≤ E.ncard * (d + 1) ^ r := by
  have hsub : {y | ∃ e ∈ E, Near G r e y} ⊆ ⋃ e ∈ E, {y | Near G r e y} := by
    rintro y ⟨e, he, hy⟩
    simp only [Set.mem_iUnion]
    exact ⟨e, he, hy⟩
  exact (Set.ncard_le_ncard hsub).trans
    (ncard_biUnion_le_mul (Set.toFinite _) fun z _ => ncard_ball_le hd r z)

end Card

/-! ### The Gaifman graph and the game -/

variable {σ : ℕ → Type w} {a : Str σ A} {b : Str σ B} {S : Set (A × B)}

/-- The Gaifman graph of a structure: two different elements are adjacent if they occur together in
a tuple of some relation. -/
def gaif (a : Str σ A) : SimpleGraph A where
  Adj x y := x ≠ y ∧ ∃ (n : ℕ) (r : σ n) (t : Fin n → A),
    a n r t ∧ x ∈ Set.range t ∧ y ∈ Set.range t
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨n, r, t, hr, hx, hy⟩ := h.2; ⟨n, r, t, hr, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two entries of a tuple in a relation are equal or adjacent in the Gaifman graph. -/
theorem near_of_rel {n : ℕ} {r : σ n} {t : Fin n → A} (h : a n r t) (i j : Fin n) :
    Near (gaif a) 1 (t i) (t j) := by
  by_cases hij : t i = t j
  · rw [hij]; exact Near.refl _ _ _
  · exact Near.of_adj ⟨hij, n, r, t, h, ⟨i, rfl⟩, ⟨j, rfl⟩⟩

theorem adj_of_game {m : ℕ} (hm : ∀ n, Nonempty (σ n) → n ≤ m)
    (h : Game (FullIso a b) Set.univ Set.univ m S) {x x' : A} {y y' : B} (hxy : (x, y) ∈ S)
    (hxy' : (x', y') ∈ S) (hadj : (gaif a).Adj x x') : (gaif b).Adj y y' := by
  classical
  obtain ⟨hne, n, r, t, ht, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hadj
  have hcard : (Finset.univ.image t).card ≤ m :=
    Finset.card_image_le.trans (by simpa using hm n ⟨r⟩)
  obtain ⟨T, hST, hT, hF, -⟩ := Game.exists_extend (j := 0) (Finset.univ.image t) (h.of_le hcard)
  choose u hu using fun l => hF (t l) (Finset.mem_image_of_mem t (Finset.mem_univ l))
  have hT : FullIso a b T := hT
  refine ⟨fun hyy => hne ((h.pos.1.eq_iff hxy hxy').2 hyy), n, r, u, ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
  · cases n with
    | zero => exact (hT.2 r t u).1 ht
    | succ n => exact (hT.1.rel_iff r hu).1 ht
  · exact (hT.1.eq_iff (hu i) (hST hxy)).1 rfl
  · exact (hT.1.eq_iff (hu j) (hST hxy')).1 rfl

theorem near_of_game {m : ℕ} (hm : ∀ n, Nonempty (σ n) → n ≤ m) (r : ℕ) :
    ∀ {S : Set (A × B)}, Game (FullIso a b) Set.univ Set.univ (m + r) S →
      ∀ {x x' : A} {y y' : B}, (x, y) ∈ S → (x', y') ∈ S →
        Near (gaif a) r x x' → Near (gaif b) r y y' := by
  induction r with
  | zero =>
    intro S h x x' y y' hxy hxy' hx
    rw [(h.pos.1.eq_iff hxy hxy').1 hx.eq_of_zero]
    exact Near.refl _ _ _
  | succ r ih =>
    intro S h x x' y y' hxy hxy' hx
    rcases Near.succ_iff.1 hx with rfl | ⟨z, hz, hzx⟩
    · rw [(h.pos.1.eq_iff hxy hxy').1 rfl]
      exact Near.refl _ _ _
    · obtain ⟨w, -, hw⟩ := h.2.1 z (Set.mem_univ z)
      refine Near.succ_iff.2 (Or.inr ⟨w, ?_, ?_⟩)
      · exact adj_of_game hm (hw.of_le (Nat.le_add_right m r)) (Or.inr hxy) (Or.inl rfl) hz
      · exact ih hw (Or.inl rfl) (Or.inr hxy') hzx

/-- The set `S` of pairs is a partial isomorphism which preserves distances up to `D`, and if `S` is
defined on the ball around a point, then its image contains the ball around the image of the
point. -/
structure Good (D : ℕ) (a : Str σ A) (b : Str σ B) (S : Set (A × B)) : Prop where
  /-- `S` is a partial isomorphism. -/
  iso : PartialIso a b S
  /-- `S` preserves distances up to `D`. -/
  near_iff : ∀ {r : ℕ}, r ≤ D → ∀ {x x' : A} {y y' : B}, (x, y) ∈ S → (x', y') ∈ S →
    (Near (gaif a) r x x' ↔ Near (gaif b) r y y')
  /-- The image of `S` contains the ball around `y` if `S` is defined on the ball around `x`. -/
  back : ∀ {r : ℕ}, r ≤ D → ∀ {x : A} {y : B}, (x, y) ∈ S →
    (∀ x', Near (gaif a) r x x' → ∃ y', (x', y') ∈ S) →
      ∀ y', Near (gaif b) r y y' → ∃ x', (x', y') ∈ S

theorem Good.of_game {m D : ℕ} (hm : ∀ n, Nonempty (σ n) → n ≤ m)
    (h : Game (FullIso a b) Set.univ Set.univ (m + D + 1) S) : Good D a b S := by
  have hswap : ∀ {T : Set (A × B)} {k : ℕ}, Game (FullIso a b) Set.univ Set.univ k T →
      Game (FullIso b a) Set.univ Set.univ k (Prod.swap ⁻¹' T) :=
    fun h => h.swap fun _ => FullIso.swap
  have near : ∀ {T : Set (A × B)}, Game (FullIso a b) Set.univ Set.univ (m + D) T → ∀ {r : ℕ},
      r ≤ D → ∀ {x x' : A} {y y' : B}, (x, y) ∈ T → (x', y') ∈ T →
        (Near (gaif a) r x x' ↔ Near (gaif b) r y y') := by
    intro T hT r hr x x' y y' hxy hxy'
    have hT := hT.of_le (Nat.add_le_add_left hr m)
    exact ⟨near_of_game hm r hT hxy hxy', near_of_game hm r (hswap hT) hxy hxy'⟩
  refine ⟨h.pos.1, fun hr => near h.of_succ hr, fun {r} hr {x y} hxy hdom y' hy' => ?_⟩
  obtain ⟨x', -, hx'⟩ := h.2.2 y' (Set.mem_univ y')
  obtain ⟨y'', hy''⟩ := hdom x' ((near hx' hr (Or.inr hxy) (Or.inl rfl)).2 hy')
  rw [(hx'.pos.1.eq_iff (Or.inl rfl) (Or.inr hy'')).1 rfl]
  exact ⟨x', hy''⟩

end P0118
