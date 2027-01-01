module

public import Formalized.P0118.Labels

/-!
# P0118: labelled structures with an order, and the reduction to one colour

`P0118.OStr σ Λ` is the type of structures with relations `σ`, with a label in `Λ` for every
element, and with a relation `<`. Here `<` will be a linear order, but only the comparison of
elements with the same label matters: a position of the game (`P0118.Pos`) is a partial isomorphism
which preserves the labels, and which preserves `<` for elements with the same label.

The main result is `P0118.game_of_colours`. Suppose that the labels are the distances to the colour
classes as in `P0118.lab`, in two structures. For every colour `p` consider the set of all points at
distance at most `2 ^ k` from a point of colour `p`. If for every `p` Duplicator can go on for `k`
rounds on these sets, then she can go on for `k` rounds on the whole structures. This takes the
place of the theorem of Gaifman on local formulas.

The proof uses two facts. The labels of adjacent points differ by at most one in every entry, and
the order has to be preserved for elements with the same label only. So it is enough to keep a
winning position on every ball of radius `2 ^ t` in the space of labels, where `t` is the number of
the remaining rounds. If Spoiler chooses a point `x`, Duplicator takes the answer from her strategy
on the ball around the label of `x`. In the space of labels the ball of radius `2 ^ k` around the
label of a point of colour `p` contains only labels of points at distance at most `2 ^ k` from
colour `p`.
-/

@[expose] public section

namespace P0118

universe u u' v w z

/-- A structure for the relation symbols `σ` with labels in `Λ` and with a relation `<`. -/
structure OStr (σ : ℕ → Type w) (Λ : Type z) where
  /-- The set of the elements. -/
  V : Type u
  /-- The relations. -/
  str : Str σ V
  /-- The labels. -/
  lab : V → Λ
  /-- The order. -/
  lt : V → V → Prop

variable {σ : ℕ → Type w} {Λ : Type z} {X : OStr.{u} σ Λ} {Y : OStr.{v} σ Λ}

/-- A position of the game on two structures with labels and orders: a partial isomorphism which
preserves the labels, and the order of elements with the same label. -/
structure Pos (X : OStr.{u} σ Λ) (Y : OStr.{v} σ Λ) (S : Set (X.V × Y.V)) : Prop where
  iso : PartialIso X.str Y.str S
  lab_eq : ∀ ⦃x y⦄, (x, y) ∈ S → X.lab x = Y.lab y
  lt_iff : ∀ ⦃x y⦄, (x, y) ∈ S → ∀ ⦃x' y'⦄, (x', y') ∈ S → X.lab x = X.lab x' →
    (X.lt x x' ↔ Y.lt y y')

namespace Pos

variable {S T : Set (X.V × Y.V)}

theorem anti (h : S ⊆ T) (hT : Pos X Y T) : Pos X Y S where
  iso := hT.iso.anti h
  lab_eq _ _ hxy := hT.lab_eq (h hxy)
  lt_iff _ _ hxy _ _ hxy' := hT.lt_iff (h hxy) (h hxy')

theorem swap (hS : Pos X Y S) : Pos Y X (Prod.swap ⁻¹' S) where
  iso := hS.iso.swap
  lab_eq _ _ hxy := (hS.lab_eq hxy).symm
  lt_iff _ _ hxy _ _ hxy' h :=
    (hS.lt_iff hxy hxy' (by rw [hS.lab_eq hxy, hS.lab_eq hxy', h])).symm

theorem comp {Z : OStr.{u'} σ Λ} {T : Set (Y.V × Z.V)} (hS : Pos X Y S) (hT : Pos Y Z T) :
    Pos X Z {p | ∃ y, (p.1, y) ∈ S ∧ (y, p.2) ∈ T} where
  iso :=
    { eq_iff := by
        rintro x z ⟨y, h1, h2⟩ x' z' ⟨y', h1', h2'⟩
        exact (hS.iso.eq_iff h1 h1').trans (hT.iso.eq_iff h2 h2')
      rel_iff := by
        intro n r x z h
        choose y hy using h
        exact (hS.iso.rel_iff r fun i => (hy i).1).trans (hT.iso.rel_iff r fun i => (hy i).2) }
  lab_eq := by
    rintro x z ⟨y, h1, h2⟩
    exact (hS.lab_eq h1).trans (hT.lab_eq h2)
  lt_iff := by
    rintro x z ⟨y, h1, h2⟩ x' z' ⟨y', h1', h2'⟩ h
    exact (hS.lt_iff h1 h1' h).trans (hT.lt_iff h2 h2' (by rw [← hS.lab_eq h1, ← hS.lab_eq h1', h]))

end Pos

theorem Game.anti_pos {P : Set X.V} {Q : Set Y.V} {k : ℕ} {S T : Set (X.V × Y.V)} (h : S ⊆ T)
    (hT : Game (Pos X Y) P Q k T) : Game (Pos X Y) P Q k S :=
  Game.anti (fun _ _ h h' => Pos.anti h h') h hT

/-- Restriction of a game to the points whose labels lie in a given set. -/
theorem Game.restrict_lab {k : ℕ} {S : Set (X.V × Y.V)} {I J : Set Λ} (hJI : J ⊆ I)
    (h : Game (Pos X Y) {x | X.lab x ∈ I} {y | Y.lab y ∈ I} k S) :
    Game (Pos X Y) {x | X.lab x ∈ J} {y | Y.lab y ∈ J} k S := by
  refine Game.restrict (X₁ := {x | X.lab x ∈ J}) (Y₁ := {y | Y.lab y ∈ J}) (fun x hx => hJI hx)
    (fun y hy => hJI hy) (fun S x y hP => ?_) h
  change X.lab x ∈ J ↔ Y.lab y ∈ J
  rw [hP.lab_eq (Or.inl rfl)]

/-! ### The reduction to one colour -/

section Labels

variable {s R : ℕ}

/-- The labels at distance at most `i` from `m` in the maximum metric. -/
def ball (i : ℕ) (m : Fin s → ℕ) : Set (Fin s → Fin (R + 2)) :=
  {l | ∀ p, (l p : ℕ) ≤ m p + i ∧ m p ≤ l p + i}

theorem ball_subset_ball {i : ℕ} {m : Fin s → ℕ} {l : Fin s → Fin (R + 2)}
    (hl : l ∈ ball i m) : ball i m ⊆ ball (R := R) (2 * i) fun p => l p := by
  intro l' hl' p
  have h1 := hl p
  have h2 := hl' p
  change (l' p : ℕ) ≤ l p + 2 * i ∧ (l p : ℕ) ≤ l' p + 2 * i
  constructor <;> omega

theorem self_mem_ball (i : ℕ) (l : Fin s → Fin (R + 2)) : l ∈ ball i fun p => (l p : ℕ) :=
  fun _ => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Let the labels of points which occur together in a relation differ by at most one in every
entry, and let every label have an entry `0`. If for every `p` Duplicator can go on for `k` rounds
on the sets of all points whose label has at the place `p` an entry at most `2 ^ k`, then she can go
on for `k` rounds on the whole structures. -/
theorem game_of_colours {X : OStr.{u} σ (Fin s → Fin (R + 2))}
    {Y : OStr.{v} σ (Fin s → Fin (R + 2))}
    (hX : ∀ {n : ℕ} {r : σ n} {t : Fin n → X.V}, X.str n r t → ∀ i j,
      X.lab (t i) ∈ ball 1 fun p => X.lab (t j) p)
    (hY : ∀ {n : ℕ} {r : σ n} {t : Fin n → Y.V}, Y.str n r t → ∀ i j,
      Y.lab (t i) ∈ ball 1 fun p => Y.lab (t j) p)
    (hX₀ : ∀ x, ∃ p, (X.lab x p : ℕ) = 0) (hY₀ : ∀ y, ∃ p, (Y.lab y p : ℕ) = 0) {k : ℕ}
    (h : ∀ p, Game (Pos X Y) {x | (X.lab x p : ℕ) ≤ 2 ^ k} {y | (Y.lab y p : ℕ) ≤ 2 ^ k} k ∅) :
    Game (Pos X Y) Set.univ Set.univ k ∅ := by
  -- the invariant: a winning position on every ball of radius `2 ^ t` in the space of labels
  let Inv : ℕ → Set (X.V × Y.V) → Prop := fun t S => ∀ m : Fin s → ℕ, (∃ p, m p = 0) →
    Game (Pos X Y) {x | X.lab x ∈ ball (2 ^ t) m} {y | Y.lab y ∈ ball (2 ^ t) m} t
      {q | q ∈ S ∧ X.lab q.1 ∈ ball (2 ^ t) m}
  have pos : ∀ {t S}, Inv t S → Pos X Y S := by
    intro t S hS
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hself : ∀ {x y}, (x, y) ∈ S → Pos X Y
        {q | q ∈ S ∧ X.lab q.1 ∈ ball (2 ^ t) fun p => (X.lab x p : ℕ)} := fun {x y} _ =>
      (hS _ (hX₀ x)).pos
    have hlab : ∀ {x y}, (x, y) ∈ S → X.lab x = Y.lab y := fun {x y} hxy =>
      (hself hxy).lab_eq ⟨hxy, self_mem_ball _ _⟩
    have hball : ∀ {l l' : Fin s → Fin (R + 2)}, l ∈ ball 1 (fun p => (l' p : ℕ)) →
        l ∈ ball (2 ^ t) fun p => (l' p : ℕ) := fun h p => by
      have := h p
      constructor <;> omega
    refine ⟨⟨?_, ?_⟩, fun x y hxy => hlab hxy, ?_⟩
    · intro x y hxy x' y' hxy'
      have key : X.lab x' = X.lab x → (x = x' ↔ y = y') := fun h =>
        (hself hxy).iso.eq_iff ⟨hxy, self_mem_ball _ _⟩
          ⟨hxy', by change X.lab x' ∈ _; rw [h]; exact self_mem_ball _ _⟩
      constructor
      · rintro rfl
        exact (key rfl).1 rfl
      · rintro rfl
        exact (key (by rw [hlab hxy, hlab hxy'])).2 rfl
    · intro n r x y hxy
      have key : (∀ i, X.lab (x i) ∈ ball 1 fun p => X.lab (x 0) p) →
          (X.str _ r x ↔ Y.str _ r y) := fun h =>
        (hself (hxy 0)).iso.rel_iff r fun i => ⟨hxy i, hball (h i)⟩
      constructor
      · intro hr
        exact (key fun i => hX hr i 0).1 hr
      · intro hr
        refine (key fun i => ?_).2 hr
        rw [hlab (hxy i), hlab (hxy 0)]
        exact hY hr i 0
    · intro x y hxy x' y' hxy' hll
      refine (hself hxy).lt_iff ⟨hxy, self_mem_ball _ _⟩ ⟨hxy', ?_⟩ hll
      change X.lab x' ∈ _
      rw [← hll]
      exact self_mem_ball _ _
  have main : ∀ t S, Inv t S → Game (Pos X Y) Set.univ Set.univ t S := by
    intro t
    induction t with
    | zero => exact fun S hS => pos hS
    | succ t ih =>
      intro S hS
      have hsub : ∀ m : Fin s → ℕ, ball (R := R) (2 ^ t) m ⊆ ball (2 ^ (t + 1)) m := by
        intro m l hl p
        have := hl p
        rw [pow_succ]
        constructor <;> omega
      -- the invariant after one more pair, if it was an answer in the ball around its label
      have step : ∀ x y, Game (Pos X Y)
          {x' | X.lab x' ∈ ball (2 ^ (t + 1)) fun p => (X.lab x p : ℕ)}
          {y' | Y.lab y' ∈ ball (2 ^ (t + 1)) fun p => (X.lab x p : ℕ)} t
          (insert (x, y) {q | q ∈ S ∧ X.lab q.1 ∈ ball (2 ^ (t + 1)) fun p => (X.lab x p : ℕ)}) →
          Inv t (insert (x, y) S) := by
        intro x y hxy m hm
        by_cases hx : X.lab x ∈ ball (2 ^ t) m
        · have hb : ball (R := R) (2 ^ t) m ⊆ ball (2 ^ (t + 1)) fun p => (X.lab x p : ℕ) := by
            rw [pow_succ, mul_comm]
            exact ball_subset_ball hx
          refine (Game.restrict_lab hb hxy).anti_pos ?_
          rintro q ⟨rfl | hq, hq'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hb hq'⟩
        · refine (Game.restrict_lab (hsub m) (hS m hm).of_succ).anti_pos ?_
          rintro q ⟨rfl | hq, hq'⟩
          · exact absurd hq' hx
          · exact ⟨hq, hsub m hq'⟩
      refine ⟨pos hS, fun x _ => ?_, fun y _ => ?_⟩
      · obtain ⟨y, -, hy⟩ := (hS _ (hX₀ x)).2.1 x (self_mem_ball _ _)
        exact ⟨y, trivial, ih _ (step x y hy)⟩
      · obtain ⟨x, -, hx⟩ := (hS _ (hY₀ y)).2.2 y (self_mem_ball _ _)
        have hl : X.lab x = Y.lab y := hx.pos.lab_eq (Or.inl rfl)
        refine ⟨x, trivial, ih _ (step x y ?_)⟩
        rw [hl]
        exact hx
  refine main k ∅ fun m ⟨p, hp⟩ => ?_
  have hsub : ball (R := R) (2 ^ k) m ⊆ {l | (l p : ℕ) ≤ 2 ^ k} := fun l hl => by
    have := (hl p).1
    rw [hp, zero_add] at this
    exact this
  refine (Game.restrict_lab hsub (h p)).anti_pos ?_
  rintro q ⟨hq, -⟩
  exact hq

end Labels

end P0118
