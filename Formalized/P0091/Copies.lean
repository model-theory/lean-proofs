module

public import Formalized.Common.NSOP1.Sequences
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Copies of the blocks of an indiscernible sequence

Let `(e q)`, for `q ∈ ℚ`, be an indiscernible sequence of tuples in a monster model. A *block* is a
family of tuples that is indexed by `ℚ`. A finite list of blocks is a *copy* if it looks like a list
of consecutive parts of the sequence `(e q)`. That is, it is the image under an automorphism of a
list of parts `(e (g q))`, for strictly increasing maps `g : ℚ → ℚ`, where all values of `g` are
smaller than those of the next map.

* `P0091.IsCopy`: copies.
* `P0091.IsCopy.sublist`: we can leave out blocks.
* `P0091.piece`, `P0091.IsCopy.split`: a block can be cut into
  infinitely many consecutive blocks, and any two of them, in their order, can take its place.
* `P0091.IsCopy.exists_equiv`: two copies with the same number of blocks are
  conjugate.
-/

@[expose] public section

universe u v w

open Cardinal Set

open scoped List

namespace P0091

open FirstOrder FirstOrder.Language

variable {L : Language.{u, v}} {𝕄 : Type w} [L.Structure 𝕄] {n : ℕ} {e : ℚ → Fin n → 𝕄}

/-! ### Pieces of the rational numbers -/

/-- Infinitely many consecutive copies of the rational numbers inside of the rational numbers. -/
theorem exists_piece : ∃ ε : ℕ → ℚ → ℚ, (∀ i, StrictMono (ε i)) ∧
    ∀ i j, i < j → ∀ q q', ε i q < ε j q' := by
  have : Countable (ℕ ×ₗ ℚ) := inferInstanceAs (Countable (ℕ × ℚ))
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (ℕ ×ₗ ℚ) ℚ
  refine ⟨fun i q => f (toLex (i, q)), fun i q q' h => f.strictMono ?_,
    fun i j h q q' => f.strictMono ?_⟩
  exacts [Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, h⟩), Prod.Lex.toLex_lt_toLex.2 (.inl h)]

/-- The part number `i` of the rational numbers, in an order of type `ω`. -/
noncomputable def piece : ℕ → ℚ → ℚ := exists_piece.choose

theorem piece_strictMono (i : ℕ) : StrictMono (piece i) := exists_piece.choose_spec.1 i

theorem piece_lt_piece {i j : ℕ} (h : i < j) (q q' : ℚ) : piece i q < piece j q' :=
  exists_piece.choose_spec.2 i j h q q'

/-! ### Blocks and copies -/

/-- A **block** is a family of `n`-tuples that is indexed by the rational numbers. -/
abbrev Block (𝕄 : Type w) (n : ℕ) : Type w := ℚ × Fin n → 𝕄

/-- The set of all elements that occur in the blocks of a list. -/
def blockEntries (l : List (Block 𝕄 n)) : Set 𝕄 :=
  range fun p : Fin l.length × ℚ × Fin n => l.get p.1 p.2

omit [L.Structure 𝕄] in
instance {κ : Cardinal.{w}} [RegularUncountable κ] {l : List (Block 𝕄 n)} :
    SmallerThan κ (blockEntries l) :=
  inferInstanceAs (SmallerThan κ (range fun p : Fin l.length × ℚ × Fin n => l.get p.1 p.2))

omit [L.Structure 𝕄] in
theorem mem_blockEntries {l : List (Block 𝕄 n)} {x : 𝕄} :
    x ∈ blockEntries l ↔ ∃ B ∈ l, ∃ p, B p = x := by
  simp only [blockEntries, mem_range, Prod.exists, List.mem_iff_get]
  constructor
  · rintro ⟨i, q, j, h⟩
    exact ⟨_, ⟨i, rfl⟩, q, j, h⟩
  · rintro ⟨_, ⟨i, rfl⟩, q, j, h⟩
    exact ⟨i, q, j, h⟩

omit [L.Structure 𝕄] in
theorem blockEntries_subset {l l' : List (Block 𝕄 n)}
    (h : ∀ B ∈ l, ∃ B' ∈ l', ∀ p, ∃ p', B' p' = B p) : blockEntries l ⊆ blockEntries l' := by
  intro x hx
  obtain ⟨B, hB, p, rfl⟩ := mem_blockEntries.1 hx
  obtain ⟨B', hB', h'⟩ := h B hB
  obtain ⟨p', hp'⟩ := h' p
  exact mem_blockEntries.2 ⟨B', hB', p', hp'⟩

omit [L.Structure 𝕄] in
theorem blockEntries_mono {l l' : List (Block 𝕄 n)} (h : l ⊆ l') :
    blockEntries l ⊆ blockEntries l' :=
  blockEntries_subset fun B hB => ⟨B, h hB, fun p => ⟨p, rfl⟩⟩

/-- An automorphism that fixes all entries of the blocks of a list does not change the list. -/
theorem map_comp_eq_self_iff {l : List (Block 𝕄 n)} {σ : 𝕄 ≃[L] 𝕄} :
    (l.map fun B => σ ∘ B) = l ↔ σ.Fixes (blockEntries l) := by
  constructor
  · intro h x hx
    obtain ⟨B, hB, p, rfl⟩ := mem_blockEntries.1 hx
    exact congrFun (List.map_eq_map_iff.1 (h.trans (List.map_id l).symm) B hB) p
  · exact fun h => (List.map_congr_left fun B hB => funext fun p =>
      h _ (mem_blockEntries.2 ⟨B, hB, p, rfl⟩)).trans (List.map_id l)

variable (L) in
/-- A list `l` of blocks is a **copy** of parts of the sequence `e`: there are strictly increasing
maps `g₁, g₂, …` such that the values of each map are smaller than those of the following ones, and
an automorphism `σ` such that the blocks of `l` are the images of `(e (g₁ q)), (e (g₂ q)), …`. -/
def IsCopy (e : ℚ → Fin n → 𝕄) (l : List (Block 𝕄 n)) : Prop :=
  ∃ (σ : 𝕄 ≃[L] 𝕄) (G : List (ℚ → ℚ)), (∀ g ∈ G, StrictMono g) ∧
    G.Pairwise (fun g g' => ∀ q q', g q < g' q') ∧ l = G.map fun g p => σ (e (g p.1) p.2)

namespace IsCopy

variable {l l' l₁ l₂ : List (Block 𝕄 n)} {B : Block 𝕄 n}

/-- If we leave out blocks of a copy, then we obtain a copy. -/
theorem sublist (h : IsCopy L e l) (hl : l' <+ l) : IsCopy L e l' := by
  obtain ⟨σ, G, hG, hG', rfl⟩ := h
  obtain ⟨G', hG'', rfl⟩ := List.sublist_map_iff.1 hl
  exact ⟨σ, G', fun g hg => hG g (hG''.subset hg), hG'.sublist hG'', rfl⟩

/-- The image of a copy under an automorphism is a copy. -/
theorem image (h : IsCopy L e l) (τ : 𝕄 ≃[L] 𝕄) : IsCopy L e (l.map fun B => τ ∘ B) := by
  obtain ⟨σ, G, hG, hG', rfl⟩ := h
  refine ⟨τ.comp σ, G, hG, hG', ?_⟩
  rw [List.map_map]
  rfl

/-- **Cutting a block.** Two pieces of a block can take the place of this block. -/
theorem split (h : IsCopy L e (l₁ ++ B :: l₂)) {i j : ℕ} (hij : i < j) :
    IsCopy L e
      (l₁ ++ (fun p => B (piece i p.1, p.2)) :: (fun p => B (piece j p.1, p.2)) :: l₂) := by
  obtain ⟨σ, G, hG, hG', hl⟩ := h
  obtain ⟨G₁, G₂', rfl, rfl, h₂⟩ := List.append_eq_map_iff.1 hl
  obtain ⟨g, G₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h₂
  simp only [List.mem_append, List.mem_cons, List.pairwise_append, List.pairwise_cons,
    forall_eq_or_imp] at hG hG'
  refine ⟨σ, G₁ ++ (g ∘ piece i) :: (g ∘ piece j) :: G₂, ?_, ?_, by simp⟩
  · simp only [List.mem_append, List.mem_cons]
    rintro g' (hg' | rfl | rfl | hg')
    · exact hG g' (.inl hg')
    · exact (hG g (.inr (.inl rfl))).comp (piece_strictMono i)
    · exact (hG g (.inr (.inl rfl))).comp (piece_strictMono j)
    · exact hG g' (.inr (.inr hg'))
  · simp only [List.mem_cons, List.pairwise_append, List.pairwise_cons, forall_eq_or_imp]
    refine ⟨hG'.1, ⟨⟨fun q q' => hG g (.inr (.inl rfl)) (piece_lt_piece hij q q'),
      fun g' hg' q q' => hG'.2.1.1 g' hg' _ _⟩, fun g' hg' q q' => hG'.2.1.1 g' hg' _ _,
      hG'.2.1.2⟩, fun g' hg' => ⟨fun q q' => (hG'.2.2 g' hg').1 _ _,
        fun q q' => (hG'.2.2 g' hg').1 _ _, (hG'.2.2 g' hg').2⟩⟩

/-- **Two copies with the same number of blocks are conjugate.** -/
theorem exists_equiv {κ : Cardinal.{w}} [BigMonster L κ 𝕄] [RegularUncountable κ]
    (he : L.IsIndiscernibleSeq ∅ e) (h : IsCopy L e l) (h' : IsCopy L e l')
    (hl : l.length = l'.length) : ∃ σ : 𝕄 ≃[L] 𝕄, l.map (fun B => σ ∘ B) = l' := by
  obtain ⟨σ, G, hG, hG', rfl⟩ := h
  obtain ⟨σ', G', hG₁, hG₁', rfl⟩ := h'
  rw [List.length_map, List.length_map] at hl
  -- the order of the values of the maps
  have key {G : List (ℚ → ℚ)} (hG : ∀ g ∈ G, StrictMono g)
      (hG' : G.Pairwise fun g g' => ∀ q q', g q < g' q') (p p' : ℕ × ℚ) (hp : p.1 < G.length)
      (hp' : p'.1 < G.length) :
      G[p.1] p.2 < G[p'.1] p'.2 ↔ p.1 < p'.1 ∨ p.1 = p'.1 ∧ p.2 < p'.2 := by
    rcases lt_trichotomy p.1 p'.1 with h | h | h
    · exact iff_of_true (List.pairwise_iff_getElem.1 hG' _ _ hp hp' h _ _) (.inl h)
    · obtain ⟨i, q⟩ := p
      obtain ⟨i', q'⟩ := p'
      obtain rfl : i = i' := h
      simpa using (hG _ (List.getElem_mem hp)).lt_iff_lt
    · exact iff_of_false (List.pairwise_iff_getElem.1 hG' _ _ hp' hp h _ _).asymm (by omega)
  obtain ⟨τ, -, hτ⟩ := he.exists_fixes (J := Fin G.length × ℚ) (e := fun p => G.get p.1 p.2)
    (e' := fun p => G'.get (p.1.cast hl) p.2) fun p p' =>
      (key hG hG' (p.1, p.2) (p'.1, p'.2) p.1.2 p'.1.2).trans
        (key hG₁ hG₁' (p.1, p.2) (p'.1, p'.2) (p.1.cast hl).2 (p'.1.cast hl).2).symm
  refine ⟨(σ'.comp τ).comp σ.symm, List.ext_getElem (by simpa using hl) fun i h₁ h₂ => ?_⟩
  simp only [List.length_map] at h₁
  funext p
  have := congrFun (hτ (⟨i, h₁⟩, p.1)) p.2
  simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_cast] at this
  rw [List.getElem_map, List.getElem_map, List.getElem_map, Function.comp_apply,
    Language.Equiv.comp_apply, Language.Equiv.comp_apply, Language.Equiv.symm_apply_apply, this]

end IsCopy

end P0091
