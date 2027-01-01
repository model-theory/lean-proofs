module

public import Formalized.P0118.Defs
public import Formalized.P0118.Construction

/-!
# P0118: order-invariant first-order logic on graphs of bounded degree

Fix a number `d`, and consider finite simple graphs in which every vertex has at most `d`
neighbours. A first-order sentence that may also use a linear order of the vertices is
*order-invariant* if its truth in each of these graphs does not depend on the choice of the order.

*Is every order-invariant first-order sentence equivalent, on these graphs, to a first-order
sentence without the order?*

The question is asked in the introduction of F. Ghasemi and J. Grange, *Order-invariant cluster
first-order logic on graph classes of bounded degree*, 2026, arXiv:2604.27693. S. Weinstein, *Some
questions about invariant definability*, Dagstuhl Reports 7 (2018), Section 4.6, Question 1, asks it
for all finite relational structures of bounded degree, and J. Grange, *Order-invariance in the
two-variable fragment of first-order logic*, CSL 2023, Section 7, conjectures that the answer is
yes.

**The answer is yes.** This is a theorem of H. Y.-S. Hwang, *Order-invariant first-order logic
collapses on graphs of bounded degree*, 2026 (https://doi.org/10.13140/RG.2.2.32275.72486): Theorem
1 is about graphs whose vertices may have labels, and Corollary 20 is about relational structures.

## The notions in Lean

* `Language.graph` is the language with one relation symbol with two arguments, for adjacency, and
  `G.structure` is the structure for this language that belongs to the simple graph `G`.
* `L.sum Language.order` is the language `L` with one more symbol `≤`, for a linear order.
  `P0118.RealizeWithOrder M o φ` says that the sentence `φ` of this language is true in `(M, <)`,
  where `<` is the linear order `o` on `M`.
* `(G.neighborSet v).encard ≤ d` says that the vertex `v` has at most `d` neighbours.
* For a structure `M` with any relations, `P0118.gaifmanGraph L M` is its Gaifman graph: two
  different elements are adjacent if they occur together in a tuple of some relation. The Gaifman
  graph of a simple graph is the graph itself (`P0118.gaifmanGraph_simpleGraph`).
* `P0118.quantifierRank φ` is the largest number of nested quantifiers in the formula `φ`.

The universe of the vertices and elements is any universe of Lean. Graphs and structures may also be
empty.

## Main results

* `P0118.answer`: the answer to the question, for finite simple graphs.
* `P0118.collapse`: the same for every class `C` of finite structures with finitely many relations
  whose Gaifman graphs have degree at most `d`. The sentence has to be order-invariant on the
  structures in `C` only. This is Theorem 1 and Corollary 20 of the source.
* `P0118.exists_orders`: order lifting, Theorem 2 of the source. If two finite structures of degree
  at most `d` satisfy the same sentences up to a sufficiently high quantifier rank, then they have
  linear orders such that the structures with the orders satisfy the same sentences up to the
  quantifier rank `q`.

## The proof

All three theorems follow from `P0118.exists_orders_str`. It says the same as `exists_orders`, but
with the game of Ehrenfeucht and Fraïssé in the place of sentences: for every `k` there is an `m`
such that two structures on which Duplicator can go on for `m` rounds have linear orders with which
she can go on for `k` rounds. Let `R = 2 ^ k`.

1. **Labels** (`Labels`). The elements of both structures get finitely many colours such that
   different elements at distance at most `2 R + 1` have different colours. The *label* of an
   element consists of its distances to all colour classes, where the distances larger than `R` are
   replaced by `R + 1`. In the orders that will be constructed, elements with different labels are
   compared by their labels. So only the order of the elements with the same label has to be chosen.
2. **One colour** (`Split`). It is enough that Duplicator can go on for `k` rounds on the set of all
   elements at distance at most `R` from colour `p`, for every single colour `p`.
3. **Pieces** (`Pieces`). This set is the disjoint union of the balls of radius `R` around the
   elements of colour `p`, which we call pieces, and no relation holds between different pieces.
   What matters is only how the pieces are arranged by the order, along every label.
4. **Buffers** (`Sum`, `Power`, `Buffer`). For every finite set of types of pieces there is a finite
   arrangement `J` of such pieces with the following property. If any arrangement `M` of such pieces
   is put between two copies of `J`, then Duplicator can go on for `k` rounds on the result and on
   `J`. So `M` cannot be seen.
5. **Frequent types** (`Plant`). Before the structures are coloured, the types of their elements are
   divided into rare ones, which have few elements altogether, and frequent ones, each of which has
   many elements. For every colour there is a buffer for all pieces whose centres have frequent
   types. For the pieces of two copies of all these buffers one chooses elements of the types of
   their centres that are far from each other and from the elements of rare types. Then the colours
   near these elements are prescribed such that the balls around them become these pieces.
6. **Stages** (`Layout`, `Stage`). The elements are placed in the order, from the two ends inwards.
   First the elements of rare types are placed at the beginning. Then the colours are treated one
   after the other. At the stage for `p` all pieces for `p` that contain an element which has been
   placed are completed: their other elements are put at the beginning of what is left. Then one
   copy of the buffer for `p` is put at the beginning of what is left, and the other one at the end.
   All remaining elements will lie between these two copies. So later stages cannot change anything
   for `p`.
7. **The other structure** (`Copy`, `Construction`). Only finitely many elements have been placed in
   the first structure, and their number has a bound that does not depend on the structure. Since
   Duplicator can go on for many rounds, they can be copied to the second structure with their
   neighbourhoods and colours. The other elements of the second structure have frequent types, too.
   They are put into the middle, in any order.

## Differences from the source

The plan is that of the source: a colouring, labels (which are called sorts there), buffers from a
finite aperiodic monoid, and stages. The following is different.

* Step 2 has a direct proof by induction on the number of rounds: if there are `t` rounds left,
  Duplicator has a winning position on every ball of radius `2 ^ t` in the space of labels. The
  source proves a form of Gaifman's theorem on local formulas (Lemma 4 and Appendix A) and needs the
  neighbourhoods of sets of several colours (Lemmas 10, 11 and 13).
* Step 5 takes the place of Lemma 6 of the source, where both structures are coloured such that the
  coloured structures still satisfy the same sentences up to a high quantifier rank. This uses
  Hanf's theorem and a colouring with a maximal weight. Rare and frequent types, and colours that
  are prescribed near elements of frequent types, are also used in the article of Ghasemi and Grange
  (Appendix B.3), after B. Bednarczyk and J. Grange.
* So the buffer for a colour serves all pieces whose centre has a frequent type, and not only the
  types of coloured pieces that occur often.
* Relational structures are treated directly, and not by a translation into labelled graphs.
-/

@[expose] public section

namespace P0118

open FirstOrder Language Structure

universe u v w

/-- **Order lifting.** Let `L` be a language with finitely many relation symbols and no other
symbols. For all numbers `d` and `q` there is a number `f` with the following property. Let `A` and
`B` be finite `L`-structures such that every element has at most `d` neighbours in the Gaifman
graph. If `A` and `B` satisfy the same sentences of quantifier rank at most `f`, then there are
linear orders on `A` and `B` such that the structures with these orders satisfy the same sentences
of quantifier rank at most `q`. (H. Y.-S. Hwang, Theorem 2, for graphs with labels.) -/
theorem exists_orders (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (d q : ℕ) :
    ∃ f : ℕ, ∀ (A B : Type w) [L.Structure A] [L.Structure B] [Finite A] [Finite B],
      (∀ x, ((gaifmanGraph L A).neighborSet x).encard ≤ d) →
      (∀ y, ((gaifmanGraph L B).neighborSet y).encard ≤ d) →
      (∀ ψ : L.Sentence, quantifierRank ψ ≤ f → (A ⊨ ψ ↔ B ⊨ ψ)) →
      ∃ (oA : LinearOrder A) (oB : LinearOrder B), ∀ φ : (L.sum Language.order).Sentence,
        quantifierRank φ ≤ q → (RealizeWithOrder A oA φ ↔ RealizeWithOrder B oB φ) := by
  obtain ⟨m, hm⟩ := exists_orders_str.{w, v} L.Relations d q
  obtain ⟨ι, _, θ, hθ, h⟩ := exists_formulas.{u, v, w, w} L m 0
  refine ⟨m, fun A B _ _ _ _ hA hB hAB => ?_⟩
  have hgame : Game (FullIso (relStr L A) (relStr L B)) Set.univ Set.univ m ∅ :=
    (h A B default default fun i => hAB (θ i) (hθ i)).anti_fullIso (Set.empty_subset _)
  have hcard : ∀ {M : Type w} {G : SimpleGraph M} {x : M},
      (G.neighborSet x).encard ≤ d → (G.neighborSet x).ncard ≤ d := fun h =>
    ENat.toNat_le_of_le_natCast h
  obtain ⟨oA, oB, hAB⟩ := hm A B (relStr L A) (relStr L B) (fun x => hcard (hA x))
    (fun y => hcard (hB y)) hgame
  refine ⟨oA, oB, fun φ hφ => ?_⟩
  let : Language.order.Structure A := orderStructure A
  let : Language.order.Structure B := orderStructure B
  -- a position that preserves the relations and the order is a partial isomorphism for `L` and `≤`
  have hfull : ∀ S : Set (A × B), (FullIso (relStr L A) (relStr L B) S ∧
      ∀ ⦃x y⦄, (x, y) ∈ S → ∀ ⦃x' y'⦄, (x', y') ∈ S → (x ≤ x' ↔ y ≤ y')) →
      FullIso (relStr (L.sum Language.order) A) (relStr (L.sum Language.order) B) S := by
    rintro S ⟨hS, hle⟩
    refine ⟨⟨hS.1.eq_iff, ?_⟩, ?_⟩
    · rintro n (r | r) x y hxy
      · exact hS.1.rel_iff r hxy
      · cases r
        exact hle (hxy 0) (hxy 1)
    · rintro (r | r) x y
      · exact hS.2 r x y
      · cases r
  exact realize_iff_of_game (L := L.sum Language.order) φ hφ (fun i => i.elim0) (hAB.weaken hfull)

/-- **The collapse of order-invariant first-order logic.** Let `L` be a language with finitely many
relation symbols and no other symbols, and let `C` be a class of finite `L`-structures in which
every element has at most `d` neighbours in the Gaifman graph. Let `φ` be a first-order sentence
with the symbols of `L` and the symbol `≤` which is order-invariant on `C`: for the structures in
`C` its truth does not depend on the choice of the linear order. Then there is a first-order
sentence `ψ` with the symbols of `L` only which is equivalent to `φ` on `C`. (H. Y.-S. Hwang,
Corollary 20, and Theorem 1 for graphs with labels.) -/
theorem collapse (L : Language.{u, v}) [L.IsRelational] [Finite (Σ n, L.Relations n)] (d : ℕ)
    (C : ∀ M : Type w, L.Structure M → Prop)
    (hC : ∀ (M : Type w) [S : L.Structure M], C M S →
      Finite M ∧ ∀ x, ((gaifmanGraph L M).neighborSet x).encard ≤ d)
    (φ : (L.sum Language.order).Sentence)
    (hφ : ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o₁ o₂ : LinearOrder M, RealizeWithOrder M o₁ φ ↔ RealizeWithOrder M o₂ φ) :
    ∃ ψ : L.Sentence, ∀ (M : Type w) [S : L.Structure M], C M S →
      ∀ o : LinearOrder M, RealizeWithOrder M o φ ↔ M ⊨ ψ := by
  classical
  obtain ⟨f, hf⟩ := exists_orders.{u, v, w} L d (quantifierRank φ)
  obtain ⟨ι, _, θ, hθ, h⟩ := exists_formulas.{u, v, w, w} L f 0
  -- the truth of `φ` in a structure of `C` depends only on the truth of the sentences `θ i`
  have key : ∀ (M N : Type w) [S : L.Structure M] [S' : L.Structure N], C M S → C N S' →
      (∀ i, M ⊨ (θ i : L.Sentence) ↔ N ⊨ (θ i : L.Sentence)) →
      ∀ (o : LinearOrder M) (o' : LinearOrder N),
        (RealizeWithOrder M o φ ↔ RealizeWithOrder N o' φ) := by
    intro M N S S' hM hN hMN o o'
    have := (hC M hM).1
    have := (hC N hN).1
    obtain ⟨o₁, o₂, h12⟩ := hf M N (hC M hM).2 (hC N hN).2 fun ψ hψ =>
      realize_iff_of_game ψ hψ (fun i => i.elim0) (h M N default default hMN)
    exact (hφ M hM o o₁).trans ((h12 φ le_rfl).trans (hφ N hN o₂ o'))
  -- the sets of sentences `θ i` that are true in some structure of `C` in which `φ` is true
  let Good : Set ι → Prop := fun I => ∃ (M : Type w) (S : L.Structure M) (o : LinearOrder M),
    C M S ∧ (∀ i, i ∈ I ↔ M ⊨ (θ i : L.Sentence)) ∧ RealizeWithOrder M o φ
  refine ⟨BoundedFormula.iSup fun I : {I // Good I} =>
    BoundedFormula.iInf fun i => if i ∈ I.1 then θ i else (θ i).not, fun M S hM o => ?_⟩
  have hreal : ∀ I : Set ι, ((BoundedFormula.iInf fun i =>
      if i ∈ I then θ i else (θ i).not).Realize (default : Empty → M) default) ↔
        ∀ i, i ∈ I ↔ M ⊨ (θ i : L.Sentence) := by
    intro I
    rw [BoundedFormula.realize_iInf]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ I
    · simp only [hi, ite_true, true_iff]
      exact Iff.rfl
    · simp only [hi, ite_false, false_iff, BoundedFormula.realize_not]
      exact Iff.rfl
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_iSup]
  constructor
  · intro hMφ
    exact ⟨⟨{i | M ⊨ (θ i : L.Sentence)}, M, S, o, hM, fun i => Iff.rfl, hMφ⟩,
      (hreal _).2 fun i => Iff.rfl⟩
  · rintro ⟨⟨I, N, S', o', hN, hI, hNφ⟩, hM'⟩
    exact (key M N hM hN (fun i => ((hreal I).1 hM' i).symm.trans (hI i)) o o').2 hNφ

/-- **The answer to the question is yes.** Let `φ` be a first-order sentence about graphs with a
linear order of the vertices. Suppose that for every finite simple graph `G` in which every vertex
has at most `d` neighbours the truth of `φ` does not depend on the choice of the order. Then there
is a first-order sentence `ψ` about graphs, without the order, such that `φ` and `ψ` are equivalent
on all these graphs. (H. Y.-S. Hwang, Theorem 1.) -/
theorem answer (d : ℕ) (φ : (Language.graph.sum Language.order).Sentence)
    (hφ : ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
      letI := G.structure
      ∀ o₁ o₂ : LinearOrder V, RealizeWithOrder V o₁ φ ↔ RealizeWithOrder V o₂ φ) :
    ∃ ψ : Language.graph.Sentence,
      ∀ (V : Type w) [Finite V] (G : SimpleGraph V), (∀ v, (G.neighborSet v).encard ≤ d) →
        letI := G.structure
        ∀ o : LinearOrder V, RealizeWithOrder V o φ ↔ V ⊨ ψ := by
  have : Finite (Σ n, Language.graph.Relations n) :=
    Finite.of_surjective (fun _ : Unit => ⟨2, adj⟩) fun ⟨_, r⟩ => ⟨(), by cases r; rfl⟩
  obtain ⟨ψ, hψ⟩ := collapse.{0, 0, w} Language.graph d
    (fun V S => Finite V ∧ ∃ G : SimpleGraph V, S = G.structure ∧
      ∀ v, (G.neighborSet v).encard ≤ d)
    (by
      rintro V _ ⟨hV, G, rfl, hG⟩
      refine ⟨hV, fun x => ?_⟩
      rw [gaifmanGraph_simpleGraph]
      exact hG x) φ
    (by
      rintro V _ ⟨_, G, rfl, hG⟩ o₁ o₂
      exact hφ V G hG o₁ o₂)
  exact ⟨ψ, fun V _ G hG o => @hψ V G.structure ⟨inferInstance, G, rfl, hG⟩ o⟩

end P0118
