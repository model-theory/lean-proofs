module

public import Formalized.Common.FiniteArrays
public import Formalized.Common.Indiscernible
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Range
import TauCeti.ModelTheory.Satisfiability

/-!
# P0047: equivalence relations that divide a sequence into intervals

A *word* is a finite sequence `w₁ w₂ … w_N` of letters. It is *convex* if equal letters stand next
to each other. For example, `AABBBC` is convex, and `ABAB` is not. Let `E(x, x'; v)` be a formula
that defines an equivalence relation `E_a` for every tuple `a`. We say that `a` *reads* the word on
the tuples `g₁, …, g_N` if `g_s` and `g_t` are equivalent for `E_a` exactly when `w_s = w_t`. So a
convex word stands for a division of the sequence into intervals.

* `P0047.exists_forall_exists_isConvexWord_not_reads`: if the theory `T` is NTP₂, then there is a
  number `N ≥ 1` such that on no `N` tuples in a model of `T` all convex words are read.

This part of the proof does not mention groups.

## The proof

Suppose that there is no such `N`. By compactness and Ramsey's theorem there is an indiscernible
sequence `d₀, d₁, …` in a model of `T` such that all convex words are read on it. A word is
*realized* if it is read on the members of this sequence with the indices `e₁ < … < e_N`. It does
not matter which indices we take, because the sequence is indiscernible.

**Words that are not convex.** We consider the words `(A₁ … Aₘ)ᵏ (B₁ … Bₘ)ᵏ …` that consist of
finitely many blocks with different letters, where each block is a word with `m` different letters,
repeated `k` times. For `m = 1` they are convex, and so they are realized. If they are realized for
`m`, for all numbers `k` and all numbers of blocks, then this is also true for `2m`
(`P0047.BlocksRealized.double`). For one block and `m = 1` the idea is as follows. We want to
realize the word `(AB)ᵏ`. We take indices `z < z'` and between them many pairs `t < t'`, one after
the other. If a tuple reads the word `AABB` on the elements with the indices `z, t, t', z'`, then
the element number `t` is equivalent to the one with the number `z`, and the element number `t'` is
equivalent to the one with the number `z'`. So if the same tuple does this for `k` of these pairs,
then it reads the word `(AB)ᵏ` on them. If there were no such tuple, then the formula "`v` reads the
word `AABB` on `y`" would have the tree property of the second kind: the rows of the array are many
copies of this situation, one after the other, and the columns are given by the pairs `t < t'`. A
choice of one pair in each row leads to a word `AABBCCDD…`, which is realized.

**An array.** So the words `(A₁ … Aₘ)ᵏ` are realized for arbitrarily large `m` and all `k`. If we
omit letters, then we see that all words are realized. Now it is easy to find arrays which show that
the formula `E(x; x', v)` has the tree property of the second kind
(`P0047.not_blocksRealized_unit`). This contradiction finishes the proof.
-/

@[expose] public section

universe u v w u₁ u₂

open FirstOrder FirstOrder.Language Cardinal Set

namespace P0047

variable {L : Language.{u, v}} {ξ : Type u₁} {ν : Type u₂} {J J' X X' : Type*}

/-! ### Words -/

/-- A word is **convex** if equal letters stand next to each other. The word is given by its letters
`w s`, where `s` ranges over an ordered set of places. -/
def IsConvexWord [Preorder J] (w : J → X) : Prop :=
  ∀ ⦃r s t⦄, r ≤ s → s ≤ t → w r = w t → w s = w t

theorem _root_.Monotone.isConvexWord [Preorder J] [PartialOrder X] {w : J → X} (h : Monotone w) :
    IsConvexWord w :=
  fun _ _ _ hr ht he => le_antisymm (h ht) (he ▸ h hr)

section Reads

variable {M : Type w} [L.Structure M] {E : L.Formula ((ξ ⊕ ξ) ⊕ ν)} {a : ν → M} {w : J → X}
  {g : J → ξ → M}

/-- The tuple `a` **reads** the word `w` on the family `g` of tuples: the formula `E(x, x'; a)` is
true for `g s` and `g t` if and only if the letters `w s` and `w t` are equal. -/
def Reads (E : L.Formula ((ξ ⊕ ξ) ⊕ ν)) (a : ν → M) (w : J → X) (g : J → ξ → M) : Prop :=
  ∀ s t, E.Realize (Sum.elim (Sum.elim (g s) (g t)) a) ↔ w s = w t

/-- We may omit letters and change their names. -/
theorem Reads.comp (h : Reads E a w g) (c : J' → J) {w' : J' → X'}
    (hw : ∀ s t, w (c s) = w (c t) ↔ w' s = w' t) : Reads E a w' (g ∘ c) :=
  fun s t => (h (c s) (c t)).trans (hw s t)

open Classical in
/-- The formula which says that the tuple `v` reads the word `w` on the family `y`. -/
noncomputable def readsFormula [Finite J] (E : L.Formula ((ξ ⊕ ξ) ⊕ ν)) (w : J → X) :
    L.Formula (ν ⊕ (J × ξ)) :=
  Formula.iInf fun p : J × J =>
    let χ := E.relabel (Sum.elim (Sum.elim (fun y => .inr (p.1, y)) fun y => .inr (p.2, y)) .inl)
    if w p.1 = w p.2 then χ else χ.not

theorem realize_readsFormula [Finite J] :
    (readsFormula E w).Realize (Sum.elim a fun y => g y.1 y.2) ↔ Reads E a w g := by
  rw [readsFormula, Formula.realize_iInf, Reads, Prod.forall]
  refine forall₂_congr fun s t => ?_
  have key y : Sum.elim a (fun y : J × ξ => g y.1 y.2)
      (Sum.elim (Sum.elim (fun y => .inr (s, y)) fun y => .inr (t, y)) .inl y) =
        Sum.elim (Sum.elim (g s) (g t)) a y := by
    rcases y with (y | y) | y <;> rfl
  split_ifs with h
  · simp only [h, iff_true, Formula.realize_relabel, Function.comp_def, key]
  · simp only [h, iff_false, Formula.realize_not, Formula.realize_relabel, Function.comp_def, key]

/-- The formula which says that some tuple reads the word `w` on the family `y`. -/
noncomputable def readableFormula [Finite J] [Finite ν] (E : L.Formula ((ξ ⊕ ξ) ⊕ ν)) (w : J → X) :
    L.Formula (J × ξ) :=
  ((readsFormula E w).relabel Sum.swap).iExs ν

theorem realize_readableFormula [Finite J] [Finite ν] :
    (readableFormula E w).Realize (fun y => g y.1 y.2) ↔ ∃ a, Reads E a w g := by
  rw [readableFormula, Formula.realize_iExs]
  refine exists_congr fun a => ?_
  rw [Formula.realize_relabel, Sum.elim_swap, realize_readsFormula]

end Reads

/-! ### Words that are realized on an indiscernible sequence -/

/-- For every finite family of places in a linear order there are natural numbers with the same
order. -/
theorem exists_nat_forall_lt_iff_lt {I : Type*} [LinearOrder I] [Finite J] (pos : J → I) :
    ∃ e : J → ℕ, ∀ j j', e j < e j' ↔ pos j < pos j' := by
  obtain ⟨o⟩ := nonempty_orderEmbedding_of_finite_infinite (Set.range pos) ℕ
  exact ⟨fun j => o ⟨pos j, j, rfl⟩, fun j j' => o.lt_iff_lt⟩

local instance {α : Type*} [Finite α] : Finite (Lex α) := ‹Finite α›

section Sequence

variable {M : Type w} [L.Structure M] {E : L.Formula ((ξ ⊕ ξ) ⊕ ν)} {d : ℕ → ξ → M}

variable (E d) in
/-- The word that has the letters `w j` at the places `pos j` is **realized** on the sequence `d` if
it is read on all members of `d` whose indices have the same order as these places. -/
def IsRealized {I : Type*} [LinearOrder I] (pos : J → I) (w : J → X) : Prop :=
  ∀ e : J → ℕ, (∀ j j', e j < e j' ↔ pos j < pos j') → ∃ a, Reads E a w (d ∘ e)

/-- On an indiscernible sequence every word that is read somewhere is realized. -/
theorem IsRealized.of_reads {I : Type*} [LinearOrder I] (hd : L.IsIndiscernibleSeq ∅ d) [Finite J]
    [Finite ν] {pos : J → I} {w : J → X} {e : J → ℕ} (he : ∀ j j', e j < e j' ↔ pos j < pos j')
    {a : ν → M} (ha : Reads E a w (d ∘ e)) : IsRealized E d pos w := fun _ he' =>
  realize_readableFormula.1 ((sameTypeOver_empty_iff.1 (hd.sameTypeOver fun j j' =>
    (he j j').trans (he' j j').symm) (readableFormula E w)).1 (realize_readableFormula.2 ⟨a, ha⟩))

variable (E d) in
/-- Let `D` be a linear order with `m` elements. This is the statement that all words
`(A₁ … Aₘ)ᵏ (B₁ … Bₘ)ᵏ …` are realized, where all the letters `A₁, …, Aₘ, B₁, …, Bₘ, …` are
different. The blocks of such a word are numbered by a finite linear order `P`. The letter number
`c ∈ D` in the block `p ∈ P` has the name `(p, c)`, and it stands at the places `(p, s, c)` with
`s < k`. -/
def BlocksRealized (D : Type) [LinearOrder D] : Prop :=
  ∀ (P : Type) [LinearOrder P] [Finite P] (k : ℕ),
    IsRealized E d (fun x : P × Fin k × D => toLex (x.1, toLex (x.2.1, x.2.2)))
      fun x => (x.1, x.2.2)

/-- **The main step.** Suppose that the words `(A₁ … Aₘ)ᵏ (B₁ … Bₘ)ᵏ …` are realized for a number
`m`. Then they are also realized for the number `2m`. Here we use that the theory is NTP₂. -/
theorem BlocksRealized.double {T : L.Theory} (hT : T.IsNTP2) [Nonempty M] [M ⊨ T] [Finite ξ]
    [Finite ν] (hd : L.IsIndiscernibleSeq ∅ d)
    (hE : ∀ a : ν → M, Equivalence fun x x' : ξ → M => E.Realize (Sum.elim (Sum.elim x x') a))
    {D : Type} [LinearOrder D] [Finite D] (h : BlocksRealized E d D) :
    BlocksRealized E d (Fin 2 ×ₗ D) := by
  intro P _ _ k
  -- The letters of the block `p` are `(p, ε, c)`. For `ε = 0` they are the first half of the
  -- letters, and for `ε = 1` they are the second half. In the word `u` we replace this block by two
  -- blocks for the two halves, and each letter occurs twice, for `δ = 0` and for `δ = 1`.
  let u : P × Fin 2 × Fin 2 × D → (P × Fin 2) × D := fun (p, ε, _, c) => ((p, ε), c)
  obtain ⟨m, hm⟩ := hT.exists_forall_not_isArray (readsFormula E u) k
  -- Now we choose places for the letters of `u`, for all rows `i` and all columns `j` of an array.
  -- The places with `ε = δ` do not depend on the column. For `ε = 0` they stand in front of all the
  -- other places of the block, and for `ε = 1` they stand behind them.
  let pos : Fin m × Fin m × P × Fin 2 × Fin 2 × D → Fin m ×ₗ P ×ₗ ℕ ×ₗ Fin 2 ×ₗ D :=
    fun (i, j, p, ε, δ, c) =>
      toLex (i, toLex (p, toLex (if ε = δ then ε * (m + 1) else j + 1, toLex (ε, c))))
  obtain ⟨e, he⟩ := exists_nat_forall_lt_iff_lt pos
  have hz (i j j' : Fin m) (p : P) (ε : Fin 2) (c : D) :
      e (i, j, p, ε, ε, c) = e (i, j', p, ε, ε, c) :=
    le_antisymm (not_lt.1 fun h => by simpa [pos] using (he _ _).1 h)
      (not_lt.1 fun h => by simpa [pos] using (he _ _).1 h)
  -- For every choice of one column in each row there is a tuple that reads `u` in all these places:
  -- together they give a word that is realized by assumption.
  have hpath (f : Fin m → Fin m) : ∃ a, ∀ i, Reads E a u fun x => d (e (i, f i, x)) := by
    let e' : (Fin m ×ₗ P ×ₗ Fin 2) × Fin 2 × D → ℕ := fun (x, δ, c) =>
      e ((ofLex x).1, f (ofLex x).1, (ofLex (ofLex x).2).1, (ofLex (ofLex x).2).2, δ, c)
    have he' (x x') : e' x < e' x' ↔ toLex (x.1, toLex x.2) < toLex (x'.1, toLex x'.2) := by
      obtain ⟨x, δ, c⟩ := x
      obtain ⟨x', δ', c'⟩ := x'
      obtain ⟨⟨i, y⟩, rfl⟩ := toLex.surjective x
      obtain ⟨⟨p, ε⟩, rfl⟩ := toLex.surjective y
      obtain ⟨⟨i', y'⟩, rfl⟩ := toLex.surjective x'
      obtain ⟨⟨p', ε'⟩, rfl⟩ := toLex.surjective y'
      simp only [e', ofLex_toLex, he, pos, Prod.Lex.toLex_lt_toLex, toLex_inj, Prod.mk.injEq]
      rcases eq_or_ne i i' with rfl | hi
      · revert ε δ ε' δ'
        simp [Fin.forall_fin_two, (f i).2.not_gt, (f i).2.ne']
      · simp [hi]
    obtain ⟨a, ha⟩ := h _ 2 e' he'
    exact ⟨a, fun i => ha.comp (fun (p, ε, δ, c) => (toLex (i, toLex (p, ε)), δ, c))
      (by simp [u, and_assoc])⟩
  -- Since there is no array, some tuple reads `u` in `k` columns of one row.
  obtain ⟨i, s, hs, a, ha⟩ : ∃ i, ∃ s : Finset (Fin m), s.card = k ∧ ∃ a, ∀ j ∈ s,
      Reads E a u fun x => d (e (i, j, x)) := by
    by_contra! hc
    refine hm M (fun i j y => d (e (i, j, y.1)) y.2) ⟨fun i s hs ⟨a, ha⟩ => ?_, fun f => ?_⟩
    · obtain ⟨j, hj, hj'⟩ := hc i s hs a
      exact hj' (realize_readsFormula.1 (ha j hj))
    · exact (hpath f).imp fun a ha i => realize_readsFormula.2 (ha i)
  -- The places with `ε ≠ δ` in these columns give the word that we want to realize.
  let r : Fin k ↪o Fin m := s.orderEmbOfFin hs
  let e' : P × Fin k × (Fin 2 ×ₗ D) → ℕ := fun (p, l, x) =>
    e (i, r l, p, (ofLex x).1, (ofLex x).1.rev, (ofLex x).2)
  have he' (x x') : e' x < e' x' ↔ toLex (x.1, toLex x.2) < toLex (x'.1, toLex x'.2) := by
    obtain ⟨p, l, x⟩ := x
    obtain ⟨p', l', x'⟩ := x'
    obtain ⟨⟨ε, c⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨ε', c'⟩, rfl⟩ := toLex.surjective x'
    have hε (ε : Fin 2) : ε ≠ ε.rev := by decide +revert
    simp [e', he, pos, Prod.Lex.toLex_lt_toLex, hε, Fin.val_inj]
  refine IsRealized.of_reads hd he' (a := a) ?_
  rintro ⟨p, l, x⟩ ⟨p', l', x'⟩
  obtain ⟨⟨ε, c⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨ε', c'⟩, rfl⟩ := toLex.surjective x'
  -- The elements at these places are equivalent to elements that do not depend on the column.
  have key l p ε c : E.Realize (Sum.elim (Sum.elim (d (e (i, r l, p, ε, ε.rev, c)))
      (d (e (i, r l', p, ε, ε, c)))) a) := by
    rw [hz i (r l') (r l)]
    exact (ha _ (s.orderEmbOfFin_mem hs l) (p, ε, ε.rev, c) (p, ε, ε, c)).2 rfl
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ((ha _ (s.orderEmbOfFin_mem hs l')
    (p, ε, ε, c) (p', ε', ε', c')).trans (by simp [u, and_assoc]))
  · exact (hE a).trans ((hE a).symm (key l p ε c)) ((hE a).trans h (key l' p' ε' c'))
  · exact (hE a).trans (key l p ε c) ((hE a).trans h ((hE a).symm (key l' p' ε' c')))

/-- Suppose that the convex words are read on the members of the sequence with the indices `e j`,
for every finite family of indices. Then the words `Aᵏ Bᵏ …` with only one letter in each block are
realized, because they are convex. Here the letters of the convex words are natural numbers that
increase. -/
theorem blocksRealized_unit (h : ∀ (J : Type) [Finite J] (e w : J → ℕ),
    (∀ j j', e j ≤ e j' → w j ≤ w j') → ∃ a, Reads E a w (d ∘ e)) : BlocksRealized E d Unit := by
  intro P _ _ k e he
  obtain ⟨o⟩ := nonempty_orderEmbedding_of_finite_infinite P ℕ
  obtain ⟨a, ha⟩ := h _ e (fun x => o x.1) fun j j' hj => o.monotone <| not_lt.1 fun hlt =>
    hj.not_gt ((he _ _).2 (Prod.Lex.toLex_lt_toLex.2 (.inl hlt)))
  exact ⟨a, ha.comp id (by simp)⟩

section NotRealized

variable {T : L.Theory} (hT : T.IsNTP2) [Nonempty M] [M ⊨ T] [Finite ξ] [Finite ν]
  (hd : L.IsIndiscernibleSeq ∅ d)
  (hE : ∀ a : ν → M, Equivalence fun x x' : ξ → M => E.Realize (Sum.elim (Sum.elim x x') a))

include hT hd hE

/-- If the words with one letter in each block are realized, then the words with arbitrarily many
letters in each block are realized. -/
theorem exists_blocksRealized (hu : BlocksRealized E d Unit) (r : ℕ) :
    ∃ (D : Type) (_ : LinearOrder D) (_ : Finite D), r < Nat.card D ∧ BlocksRealized E d D := by
  induction r with
  | zero => exact ⟨Unit, inferInstance, inferInstance, by simp, hu⟩
  | succ r ih =>
    obtain ⟨D, _, _, hr, hD⟩ := ih
    refine ⟨Fin 2 ×ₗ D, inferInstance, inferInstance, ?_, hD.double hT hd hE⟩
    have : Nat.card (Fin 2 ×ₗ D) = 2 * Nat.card D := by
      rw [Nat.card_congr (ofLex : Fin 2 ×ₗ D ≃ Fin 2 × D), Nat.card_prod, Nat.card_fin]
    omega

/-- If the words with one letter in each block are realized, then all words are realized. -/
theorem exists_reads (hu : BlocksRealized E d Unit) [Finite X] {q : ℕ} (w : Fin q → X) :
    ∃ a, Reads E a w fun l => d l := by
  obtain ⟨D, _, _, hD, h⟩ := exists_blocksRealized hT hd hE hu (Nat.card X)
  -- the letters of `w` are elements of `D`
  obtain ⟨ι⟩ : Nonempty (X ↪ D) := by
    have := Fintype.ofFinite X
    have := Fintype.ofFinite D
    exact Function.Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using hD.le)
  -- We take the `q`-fold repetition of the word with all letters of `D`, and we keep the letter
  -- number `l` of `w` in the repetition number `l`.
  obtain ⟨e, he⟩ := exists_nat_forall_lt_iff_lt
    fun x : Unit × Fin q × D => toLex (x.1, toLex (x.2.1, x.2.2))
  obtain ⟨a, ha⟩ := h Unit q e he
  refine IsRealized.of_reads hd (pos := id) (e := fun l => e ((), l, ι (w l))) (fun l l' => ?_)
    (ha.comp (fun l => ((), l, ι (w l))) (by simp)) Fin.val (by simp)
  simp only [he, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or, id]
  exact or_iff_left fun h => lt_irrefl _ (h.1 ▸ h.2)

/-- In a model of an NTP₂ theory, the words with one letter in each block cannot all be realized on
an indiscernible sequence. Otherwise all words are realized, and then there are arrays of all finite
sizes for the formula `E(x; x', v)` and the number `2`. -/
theorem not_blocksRealized_unit : ¬ BlocksRealized E d Unit := by
  intro hu
  -- the formula `E(x; x', v)`
  let E' : L.Formula (ξ ⊕ (ξ ⊕ ν)) := E.relabel (Equiv.sumAssoc ξ ξ ν)
  have key (x x' : ξ → M) (a : ν → M) :
      E'.Realize (Sum.elim x (Sum.elim x' a)) ↔ E.Realize (Sum.elim (Sum.elim x x') a) := by
    rw [Formula.realize_relabel]
    refine iff_of_eq (congrArg _ (funext fun y => ?_))
    rcases y with (y | y) | y <;> rfl
  obtain ⟨m, hm⟩ := hT.exists_forall_not_isArray E' 2
  -- We number the functions `f`. The tuple `a i` divides the elements `d (o f)` into classes
  -- according to the value `f i`.
  obtain ⟨q, ⟨o⟩⟩ := Finite.exists_equiv_fin (Fin m → Fin m)
  choose a ha using fun i : Fin m => exists_reads hT hd hE hu fun l : Fin q => o.symm l i
  refine hm M (fun i j => Sum.elim (d (o fun _ => j)) (a i))
    ⟨fun i s hs ⟨x, hx⟩ => ?_, fun f => ⟨d (o f), fun i => ?_⟩⟩
  · obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
    have := (ha i (o fun _ => j) (o fun _ => j')).1 ((hE _).trans
      ((hE _).symm ((key _ _ _).1 (hx j hj))) ((key _ _ _).1 (hx j' hj')))
    exact hne (by simpa using this)
  · exact (key _ _ _).2 ((ha i _ _).2 (by simp))

end NotRealized

/-- If all convex words are read on the initial segments of a sequence, then they are read on all
its finite parts, because we can extend a convex word on a finite part to a convex word on an
initial segment. The letters are again natural numbers that increase. -/
theorem exists_reads_of_monotone
    (h : ∀ (n : ℕ) (w : ℕ → ℕ), Monotone w → ∃ a, Reads E a (fun s : Fin n => w s) fun s => d s)
    [Finite J] (e w : J → ℕ) (hw : ∀ j j', e j ≤ e j' → w j ≤ w j') :
    ∃ a, Reads E a w (d ∘ e) := by
  classical
  have := Fintype.ofFinite J
  -- We extend the word to all places.
  let w' (x : ℕ) : ℕ := (Finset.univ.filter fun j => e j ≤ x).sup w
  have hw' (j : J) : w' (e j) = w j := le_antisymm
    (Finset.sup_le fun j' hj' => hw _ _ (Finset.mem_filter.1 hj').2)
    (Finset.le_sup (f := w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl⟩))
  obtain ⟨a, ha⟩ := h (Finset.univ.sup e + 1) w' fun x y hxy => Finset.sup_mono fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.trans hxy⟩
  exact ⟨a, ha.comp (fun j => ⟨e j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))⟩)
    (by simp [hw'])⟩

end Sequence

/-! ### The result -/

/-- **Compactness.** Suppose that for every `N ≥ 1` there are `N` tuples in a model of `T` on which
all convex words are read. Then there is an infinite sequence of tuples in a model of `T` such that
all convex words are read on its initial segments. -/
theorem exists_sequence_forall_reads {T : L.Theory} [Finite ν] {E : L.Formula ((ξ ⊕ ξ) ⊕ ν)}
    (h : ∀ N, 1 ≤ N → ∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ M ⊨ T ∧
      ∃ g : Fin N → ξ → M, ∀ w : Fin N → ℕ, IsConvexWord w → ∃ a, Reads E a w g) :
    ∃ (M : T.ModelType.{u, v, max u v u₁}) (d : ℕ → ξ → M), ∀ (n : ℕ) (w : ℕ → ℕ), Monotone w →
      ∃ a, Reads E a (fun s : Fin n => w s) fun s => d s := by
  classical
  obtain ⟨M, x, hx⟩ := Theory.exists_modelType_forall_realize_of_finset (T := T) (α := ℕ × ξ)
    (Set.range fun p : ℕ × {w : ℕ → ℕ // Monotone w} =>
      (readableFormula E fun s : Fin p.1 => p.2.1 s).relabel fun y => ((y.1 : ℕ), y.2))
    fun t ht => by
      obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ ht)
      obtain ⟨M, _, _, _, g, hg⟩ := h (t.sup Prod.fst + 1) (by omega)
      refine ⟨Theory.ModelType.of T M, fun y => g (Fin.ofNat _ y.1) y.2, fun χ hχ => ?_⟩
      obtain ⟨⟨n, w, hw⟩, hp, rfl⟩ := Finset.mem_image.1 hχ
      have hn (s : Fin n) : (s : ℕ) < t.sup Prod.fst + 1 :=
        Nat.lt_succ_of_le (s.2.le.trans (Finset.le_sup (f := Prod.fst) hp))
      obtain ⟨a, ha⟩ := hg (fun s => w s) (hw.comp Fin.val_strictMono.monotone).isConvexWord
      exact Formula.realize_relabel.2 (realize_readableFormula.2
        ⟨a, ha.comp (fun s : Fin n => Fin.ofNat _ s) (by simp [Nat.mod_eq_of_lt (hn _)])⟩)
  exact ⟨M, fun s y => x (s, y), fun n w hw =>
    realize_readableFormula.1 (Formula.realize_relabel.1 (hx _ ⟨(n, ⟨w, hw⟩), rfl⟩))⟩

/-- **Not all divisions into intervals.** Let `T` be an NTP₂ theory, and let `E(x, x'; v)` be a
formula that defines an equivalence relation for every choice of `v` in every model of `T`. (It is
enough to know this for the models in one universe.) Then there is a number `N ≥ 1` with the
following property. If `g₁, …, g_N` are tuples in a model of `T`, then there is a convex word that
no tuple `a` reads on them: the equivalence relation that is defined by `E(x, x'; a)` does not
divide the sequence `g₁, …, g_N` as this word says. -/
theorem exists_forall_exists_isConvexWord_not_reads {T : L.Theory} (hT : T.IsNTP2) [Finite ξ]
    [Finite ν] (E : L.Formula ((ξ ⊕ ξ) ⊕ ν))
    (hE : ∀ (M : Type (max u v u₁)) [L.Structure M] [Nonempty M] [M ⊨ T] (a : ν → M),
      Equivalence fun x x' : ξ → M => E.Realize (Sum.elim (Sum.elim x x') a)) :
    ∃ N, 1 ≤ N ∧ ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] (g : Fin N → ξ → M),
      ∃ w : Fin N → ℕ, IsConvexWord w ∧ ∀ a, ¬ Reads E a w g := by
  by_contra! h
  obtain ⟨M, d₀, hd₀⟩ := exists_sequence_forall_reads h
  -- We extract an indiscernible sequence with the same property in a monster model.
  obtain ⟨𝕄, _, ⟨e⟩, h𝕄⟩ := exists_isMonster.{u, v, max u v u₁, 0} (L := L) M ℵ₁
  have : Nonempty 𝕄 := Nonempty.map e inferInstance
  have : 𝕄 ⊨ T := e.elementarilyEquivalent.theory_model_iff.1 inferInstance
  have hκ : ℵ₀ < ℵ₁ := aleph0_lt_aleph_one
  obtain ⟨d, hd, -, hd'⟩ := h𝕄.isSaturated.exists_isIndiscernibleSeq' hκ.le
    e.elementarilyEquivalent d₀ (I := ℕ) (lift_mk_lt_of_countable hκ)
  refine not_blocksRealized_unit hT hd (hE 𝕄) (blocksRealized_unit fun _ _ =>
    exists_reads_of_monotone fun n w hw => ?_)
  exact realize_readableFormula.1 (hd' n (readableFormula E fun s : Fin n => w s)
    (fun f hf => realize_readableFormula.2 (exists_reads_of_monotone hd₀ f _ fun j j' hj =>
      hw (hf.le_iff_le.1 hj))) Fin.val Fin.val_strictMono)

end P0047
