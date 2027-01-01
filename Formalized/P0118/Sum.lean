module

public import Formalized.P0118.Split

/-!
# P0118: sums of labelled structures with an order

The sum `X.sum Y` of two structures with labels and orders is their disjoint union, in which every
element of `X` comes before every element of `Y`, and in which no relation holds between elements of
`X` and elements of `Y`. In the game only the comparison of elements with the same label matters. So
this sum concatenates the two structures along every label at once.

* `P0118.Emb X Y f`: the map `f` is an embedding. Its graph is a strategy for any number of rounds
  (`P0118.Emb.game`).
* `P0118.Similar k X Y`: Duplicator can go on for `k` rounds on `X` and `Y` if nothing has been
  chosen yet. This is an equivalence relation, it is compatible with sums (`P0118.Similar.sum`), and
  sums are associative (`P0118.Similar.sum_assoc`).
-/

@[expose] public section

namespace P0118

universe u v w z

variable {σ : ℕ → Type w} {Λ : Type z}

/-- The sum of two structures: the disjoint union, in which the elements of `X` come before those
of `Y`. -/
def OStr.sum (X Y : OStr.{u} σ Λ) : OStr.{u} σ Λ where
  V := X.V ⊕ Y.V
  str n r t := (∃ t', t = Sum.inl ∘ t' ∧ X.str n r t') ∨ ∃ t', t = Sum.inr ∘ t' ∧ Y.str n r t'
  lab := Sum.elim X.lab Y.lab
  lt := Sum.Lex X.lt Y.lt

/-- Duplicator can go on for `k` rounds on the structures `X` and `Y` if nothing has been chosen
yet. -/
def Similar (k : ℕ) (X Y : OStr.{u} σ Λ) : Prop :=
  Game (Pos X Y) Set.univ Set.univ k ∅

/-- The map `f` is an embedding of structures with labels and orders: it is injective, and it
preserves the labels, the order and the relations. -/
structure Emb (X : OStr.{u} σ Λ) (Y : OStr.{v} σ Λ) (f : X.V → Y.V) : Prop where
  inj : Function.Injective f
  lab_eq : ∀ x, X.lab x = Y.lab (f x)
  lt_iff : ∀ x x', X.lt x x' ↔ Y.lt (f x) (f x')
  str_iff : ∀ n (r : σ (n + 1)) t, X.str _ r t ↔ Y.str _ r (f ∘ t)

/-- The graph of an embedding is a strategy on its domain and its image. -/
theorem Emb.game {X : OStr.{u} σ Λ} {Y : OStr.{v} σ Λ} {f : X.V → Y.V} (hf : Emb X Y f) (k : ℕ) :
    Game (Pos X Y) Set.univ (Set.range f) k {p | f p.1 = p.2} := by
  refine Game.iso (P := Pos X Y) (T := {p | f p.1 = p.2}) ⟨⟨?_, ?_⟩, ?_, ?_⟩
    (fun x _ => ⟨f x, Set.mem_range_self x, rfl⟩) ?_ k
  · intro x y (hxy : f x = y) x' y' (hxy' : f x' = y')
    rw [← hxy, ← hxy']
    exact hf.inj.eq_iff.symm
  · intro n r x y hxy
    obtain rfl : f ∘ x = y := funext hxy
    exact hf.str_iff n r x
  · intro x y (hxy : f x = y)
    rw [← hxy]
    exact hf.lab_eq x
  · intro x y (hxy : f x = y) x' y' (hxy' : f x' = y') _
    rw [← hxy, ← hxy']
    exact hf.lt_iff x x'
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, trivial, rfl⟩

namespace Similar

variable {k : ℕ} {X X' Y Y' Z : OStr.{u} σ Λ}

theorem of_emb {f : X.V → Y.V} (hf : Emb X Y f) (hs : Function.Surjective f) : Similar k X Y := by
  have h := hf.game k
  rw [hs.range_eq] at h
  exact h.anti_pos (Set.empty_subset _)

theorem refl (X : OStr.{u} σ Λ) : Similar k X X :=
  of_emb (f := id) ⟨Function.injective_id, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
    Function.surjective_id

theorem symm (h : Similar k X Y) : Similar k Y X :=
  (Game.swap (fun _ => Pos.swap) h).anti_pos (Set.empty_subset _)

theorem trans (h₁ : Similar k X Y) (h₂ : Similar k Y Z) : Similar k X Z :=
  (Game.comp (fun _ _ h h' => Pos.anti h h') (fun _ _ => Pos.comp) h₁ h₂).anti_pos
    (Set.empty_subset _)

/-- The position on two sums that consists of a position on the first summands and a position on
the second summands. -/
inductive SumPos (S : Set (X.V × X'.V)) (T : Set (Y.V × Y'.V)) :
    (X.sum Y).V × (X'.sum Y').V → Prop
  | inl {x x'} (h : (x, x') ∈ S) : SumPos S T (Sum.inl x, Sum.inl x')
  | inr {y y'} (h : (y, y') ∈ T) : SumPos S T (Sum.inr y, Sum.inr y')

theorem sumPos_swap {S : Set (X.V × X'.V)} {T : Set (Y.V × Y'.V)} {p} (h : SumPos S T p) :
    SumPos (Prod.swap ⁻¹' S) (Prod.swap ⁻¹' T) p.swap := by
  cases h with
  | inl h => exact .inl h
  | inr h => exact .inr h

/-- Such a position preserves the relations in one direction. -/
theorem str_of_sumPos {S : Set (X.V × X'.V)} {T : Set (Y.V × Y'.V)}
    (hS : PartialIso X.str X'.str S) (hT : PartialIso Y.str Y'.str T) {n : ℕ} {r : σ (n + 1)}
    {x : Fin (n + 1) → (X.sum Y).V} {y : Fin (n + 1) → (X'.sum Y').V}
    (hxy : ∀ i, SumPos S T (x i, y i)) (h : (X.sum Y).str _ r x) : (X'.sum Y').str _ r y := by
  rcases h with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
  · have key : ∀ i, ∃ u, y i = Sum.inl u ∧ (t i, u) ∈ S := fun i => by
      have := hxy i
      generalize y i = yi at this
      cases this with
      | inl h => exact ⟨_, rfl, h⟩
    choose u hu hu' using key
    exact Or.inl ⟨u, funext hu, (hS.rel_iff r hu').1 ht⟩
  · have key : ∀ i, ∃ u, y i = Sum.inr u ∧ (t i, u) ∈ T := fun i => by
      have := hxy i
      generalize y i = yi at this
      cases this with
      | inr h => exact ⟨_, rfl, h⟩
    choose u hu hu' using key
    exact Or.inr ⟨u, funext hu, (hT.rel_iff r hu').1 ht⟩

theorem pos_sumPos {S : Set (X.V × X'.V)} {T : Set (Y.V × Y'.V)} (hS : Pos X X' S)
    (hT : Pos Y Y' T) : Pos (X.sum Y) (X'.sum Y') {p | SumPos S T p} where
  iso :=
    { eq_iff := by
        rintro _ _ (h | h) _ _ (h' | h')
        · exact Sum.inl_injective.eq_iff.trans
            ((hS.iso.eq_iff h h').trans Sum.inl_injective.eq_iff.symm)
        · simp
        · simp
        · exact Sum.inr_injective.eq_iff.trans
            ((hT.iso.eq_iff h h').trans Sum.inr_injective.eq_iff.symm)
      rel_iff := by
        intro n r x y hxy
        exact ⟨str_of_sumPos hS.iso hT.iso hxy,
          str_of_sumPos hS.iso.swap hT.iso.swap fun i => sumPos_swap (hxy i)⟩ }
  lab_eq := by
    rintro _ _ (h | h)
    · exact hS.lab_eq h
    · exact hT.lab_eq h
  lt_iff := by
    rintro _ _ (h | h) _ _ (h' | h') hl
    · simpa [OStr.sum] using hS.lt_iff h h' hl
    · simp [OStr.sum]
    · simp [OStr.sum]
    · simpa [OStr.sum] using hT.lt_iff h h' hl

theorem game_sumPos : ∀ {k : ℕ} {S : Set (X.V × X'.V)} {T : Set (Y.V × Y'.V)},
    Game (Pos X X') Set.univ Set.univ k S → Game (Pos Y Y') Set.univ Set.univ k T →
      Game (Pos (X.sum Y) (X'.sum Y')) Set.univ Set.univ k {p | SumPos S T p}
  | 0, _, _, hS, hT => pos_sumPos hS hT
  | k + 1, S, T, hS, hT => by
    have hl : ∀ x x', insert (Sum.inl x, Sum.inl x') {p | SumPos S T p} ⊆
        {p | SumPos (insert (x, x') S) T p} := by
      rintro x x' p (rfl | h)
      · exact .inl (Or.inl rfl)
      · cases h with
        | inl h => exact .inl (Or.inr h)
        | inr h => exact .inr h
    have hr : ∀ y y', insert (Sum.inr y, Sum.inr y') {p | SumPos S T p} ⊆
        {p | SumPos S (insert (y, y') T) p} := by
      rintro y y' p (rfl | h)
      · exact .inr (Or.inl rfl)
      · cases h with
        | inl h => exact .inl h
        | inr h => exact .inr (Or.inr h)
    refine ⟨pos_sumPos hS.pos hT.pos, ?_, ?_⟩
    · rintro (x | y) -
      · obtain ⟨x', -, h⟩ := hS.2.1 x trivial
        exact ⟨Sum.inl x', trivial, (game_sumPos h hT.of_succ).anti_pos (hl x x')⟩
      · obtain ⟨y', -, h⟩ := hT.2.1 y trivial
        exact ⟨Sum.inr y', trivial, (game_sumPos hS.of_succ h).anti_pos (hr y y')⟩
    · rintro (x' | y') -
      · obtain ⟨x, -, h⟩ := hS.2.2 x' trivial
        exact ⟨Sum.inl x, trivial, (game_sumPos h hT.of_succ).anti_pos (hl x x')⟩
      · obtain ⟨y, -, h⟩ := hT.2.2 y' trivial
        exact ⟨Sum.inr y, trivial, (game_sumPos hS.of_succ h).anti_pos (hr y y')⟩

/-- The relation is compatible with sums. -/
theorem sum (h₁ : Similar k X X') (h₂ : Similar k Y Y') : Similar k (X.sum Y) (X'.sum Y') :=
  (game_sumPos h₁ h₂).anti_pos (Set.empty_subset _)

/-- Sums are associative. -/
theorem sum_assoc (X Y Z : OStr.{u} σ Λ) : Similar k ((X.sum Y).sum Z) (X.sum (Y.sum Z)) := by
  refine of_emb (X := (X.sum Y).sum Z) (Y := X.sum (Y.sum Z)) (f := Equiv.sumAssoc X.V Y.V Z.V)
    ⟨Equiv.injective _, ?_, ?_, ?_⟩ (Equiv.surjective _)
  · rintro ((x | y) | z) <;> rfl
  · rintro ((x | y) | z) ((x' | y') | z') <;> simp [OStr.sum]
  · intro n r t
    constructor
    · rintro (⟨_, rfl, ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩⟩ | ⟨t, rfl, ht⟩)
      · exact Or.inl ⟨t, rfl, ht⟩
      · exact Or.inr ⟨_, rfl, Or.inl ⟨t, rfl, ht⟩⟩
      · exact Or.inr ⟨_, rfl, Or.inr ⟨t, rfl, ht⟩⟩
    · intro h
      have key : ∀ {t' : Fin (n + 1) → ((X.sum Y).sum Z).V},
          (Equiv.sumAssoc X.V Y.V Z.V) ∘ t = (Equiv.sumAssoc X.V Y.V Z.V) ∘ t' →
            t = t' := fun h => (Equiv.injective _).comp_left h
      rcases h with ⟨t', h, ht⟩ | ⟨_, h, ⟨t', rfl, ht⟩ | ⟨t', rfl, ht⟩⟩
      · exact Or.inl ⟨Sum.inl ∘ t', key h, Or.inl ⟨t', rfl, ht⟩⟩
      · exact Or.inl ⟨Sum.inr ∘ t', key h, Or.inr ⟨t', rfl, ht⟩⟩
      · exact Or.inr ⟨t', key h, ht⟩

end Similar

end P0118
