module

public import Formalized.P0050.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Sym.Sym2

/-!
# P0050: finite graphs of large degree without short cycles

For every number `d` we write down a finite graph `P0050.piece d` in which every vertex has `d`
neighbours, and in which no walk of length `1, …, d` that never turns back at once is closed. So
there are no cycles of length at most `d`. The counterexample is the disjoint union
`P0050.unionGraph` of these graphs. The existence of regular graphs of large degree without short
cycles goes back to H. Sachs and to P. Erdős and H. Sachs. The idea to use such graphs for a lower
bound on the number of types is also known; the references are in `Formalized.P0050`.

* **The construction.** Take `d + 1` sheets. The colours are the unordered pairs of sheets, and `W`
  is the set of all words of length at most `d` in the colours. Every colour `c` gives a permutation
  of `W` that removes the letter `c` from the front of a word or puts it there (`P0050.flipPerm`). A
  vertex of `piece d` is a pair of a sheet `u` and a permutation `σ` of `W`. For every other sheet
  `v` the vertex `(u, σ)` has one neighbour in `v`, namely `(v, f * σ)`, where `f` is the
  permutation for the colour `s(u, v)`. On a walk that never turns back at once two consecutive
  edges have different colours. So a word that is empty at the beginning of the walk grows by one
  letter in every step, as long as its length is at most `d` (`P0050.exists_length_eq`), and the
  walk does not return to its first vertex (`P0050.ne_of_walk`).
* **The traces.** Let `B` be the set of all vertices of `piece d` in the first three sheets. Every
  vertex of `piece d` has two neighbours in `B`. If `4 ≤ d`, then there are no cycles of length
  four, and so these two neighbours determine the vertex. Hence there are at least as many sets
  `N(x) ∩ B` as there are vertices in `piece d`, and this number is `(d + 1) / 3 * |B|`
  (`P0050.hasNoLinearBound_unionGraph`).

The result of this file is `P0050.exists_family`.
-/

@[expose] public section

namespace P0050

/-! ### Words -/

section Words

variable {C : Type*} {d : ℕ}

/-- The words of length at most `d` over the alphabet `C`. -/
abbrev Word (C : Type*) (d : ℕ) : Type _ := {w : List C // w.length ≤ d}

instance [Finite C] : Finite (Word C d) := (List.finite_length_le C d).to_subtype

variable [DecidableEq C] {c : C} {w : List C}

/-- Remove the letter `c` from the front of the word `w`, or put it there. If the result would be
too long, or if it would still begin with `c` after a letter `c` was removed, then `w` is not
changed. -/
def flipList (d : ℕ) (c : C) (w : List C) : List C :=
  if w.head? = some c then (if w.tail.head? = some c then w else w.tail)
  else if w.length < d then c :: w else w

theorem flipList_of_ne (h : w.head? ≠ some c) (hw : w.length < d) : flipList d c w = c :: w := by
  rw [flipList, ite_eq_right h, ite_eq_left hw]

theorem length_flipList_le (hw : w.length ≤ d) : (flipList d c w).length ≤ d := by
  unfold flipList
  split_ifs
  · exact hw
  · exact (List.length_tail (l := w)).trans_le ((Nat.sub_le _ _).trans hw)
  · assumption
  · exact hw

theorem flipList_flipList (hw : w.length ≤ d) : flipList d c (flipList d c w) = w := by
  rcases w with _ | ⟨a, w⟩
  · grind [flipList]
  · grind [flipList]

/-- The permutation of the words that removes the letter `c` from the front of a word or puts it
there. -/
def flipPerm (d : ℕ) (c : C) : Equiv.Perm (Word C d) :=
  Function.Involutive.toPerm (fun w => ⟨flipList d c w.1, length_flipList_le w.2⟩)
    fun w => Subtype.ext (flipList_flipList w.2)

theorem flipPerm_mul_self : flipPerm d c * flipPerm d c = 1 :=
  Equiv.ext (Function.Involutive.toPerm_involutive _)

theorem coe_flipPerm_apply (w : Word C d) : (flipPerm d c w : List C) = flipList d c w := rfl

end Words

/-! ### The finite graphs -/

/-- The colours: unordered pairs of sheets. -/
abbrev Colour (d : ℕ) : Type := Sym2 (Fin (d + 1))

/-- A vertex of the graph with the number `d` consists of one of `d + 1` sheets and of a permutation
of the words. -/
abbrev PieceVertex (d : ℕ) : Type := Fin (d + 1) × Equiv.Perm (Word (Colour d) d)

/-- The graph with the number `d`. The vertices in the sheets `u ≠ v` are matched with each other:
the permutations are multiplied from the left by the flip that belongs to the colour `s(u, v)`. -/
def piece (d : ℕ) : SimpleGraph (PieceVertex d) where
  Adj p q := p.1 ≠ q.1 ∧ q.2 = flipPerm d s(p.1, q.1) * p.2
  symm := ⟨fun p q h => ⟨h.1.symm, by
    rw [h.2, ← mul_assoc, Sym2.eq_swap, flipPerm_mul_self, one_mul]⟩⟩
  loopless := ⟨fun p h => h.1 rfl⟩

variable {d : ℕ}

/-- The neighbour of the vertex `p` in the sheet `v`. -/
def neighbour (p : PieceVertex d) (v : Fin (d + 1)) : PieceVertex d :=
  (v, flipPerm d s(p.1, v) * p.2)

theorem piece_adj_neighbour {p : PieceVertex d} {v : Fin (d + 1)} (h : p.1 ≠ v) :
    (piece d).Adj p (neighbour p v) := ⟨h, rfl⟩

/-- If two consecutive edges `q p` and `p r` have the same colour, then `r = q`. -/
theorem eq_of_colour_eq {p q r : PieceVertex d} (hqp : (piece d).Adj q p) (hpr : (piece d).Adj p r)
    (hc : s(q.1, p.1) = s(p.1, r.1)) : r = q := by
  have h₁ : r.1 = q.1 := by
    rcases Sym2.eq_iff.1 hc with h | h
    · exact (hqp.1 h.1).elim
    · exact h.1.symm
  refine Prod.ext h₁ ?_
  rw [hpr.2, ← hc, hqp.2, ← mul_assoc, flipPerm_mul_self, one_mul]

/-! ### The disjoint union -/

/-- The vertices of all the graphs `piece d` together. -/
abbrev Vertex : Type := Σ d, PieceVertex d

/-- Two vertices of the disjoint union are adjacent if they lie in the same piece and are adjacent
there. -/
inductive UnionAdj : Vertex → Vertex → Prop
  | mk {d : ℕ} {p q : PieceVertex d} (h : (piece d).Adj p q) : UnionAdj ⟨d, p⟩ ⟨d, q⟩

/-- The disjoint union of the graphs `piece d`. -/
def unionGraph : SimpleGraph Vertex where
  Adj := UnionAdj
  symm := ⟨fun _ _ ⟨h⟩ => ⟨h.symm⟩⟩
  loopless := ⟨by rintro ⟨d, p⟩ h; cases h with | mk h => exact h.1 rfl⟩

theorem unionGraph_adj_iff {p q : PieceVertex d} :
    unionGraph.Adj ⟨d, p⟩ ⟨d, q⟩ ↔ (piece d).Adj p q :=
  ⟨fun h => by cases h with | mk h => exact h, fun h => ⟨h⟩⟩

theorem exists_of_unionGraph_adj {p : PieceVertex d} {y : Vertex} (h : unionGraph.Adj ⟨d, p⟩ y) :
    ∃ q : PieceVertex d, y = ⟨d, q⟩ ∧ (piece d).Adj p q := by
  cases h with | mk h => exact ⟨_, rfl, h⟩

/-! ### Walks -/

/-- Along a walk that never turns back at once, the image of a word grows by one letter in every
step, as long as there is room. The word that is mapped to the empty word by the permutation of the
first vertex `x 0` is mapped to a word of length `i` by the permutation of the vertex `x i`. The
first letter of this word is the colour of the last edge. -/
theorem exists_length_eq {x : ℕ → Vertex} {l : ℕ} {p₀ : PieceVertex d} (h₀ : x 0 = ⟨d, p₀⟩)
    (hl : l ≤ d) (hadj : ∀ i < l, unionGraph.Adj (x i) (x (i + 1)))
    (hne : ∀ i, i + 2 ≤ l → x i ≠ x (i + 2)) {w₀ : Word (Colour d) d} (hw₀ : (p₀.2 w₀).1 = []) :
    ∀ i ≤ l, ∃ p : PieceVertex d, x i = ⟨d, p⟩ ∧ (p.2 w₀).1.length = i ∧
      ∀ j, i = j + 1 → ∃ q : PieceVertex d, x j = ⟨d, q⟩ ∧ (piece d).Adj q p ∧
        (p.2 w₀).1.head? = some s(q.1, p.1) := by
  intro i
  induction i with
  | zero => exact fun _ => ⟨p₀, h₀, by rw [hw₀]; rfl, fun j hj => by omega⟩
  | succ i ih =>
    intro hi
    obtain ⟨p, hp, hlen, hlast⟩ := ih (by omega)
    obtain ⟨r, hr, hpr⟩ := exists_of_unionGraph_adj (hp ▸ hadj i (by omega))
    have hhead : (p.2 w₀).1.head? ≠ some s(p.1, r.1) := by
      intro hc
      rcases i with _ | j
      · rw [List.length_eq_zero_iff.1 hlen] at hc
        exact nomatch hc
      · obtain ⟨q, hq, hqp, hq'⟩ := hlast j rfl
        have := eq_of_colour_eq hqp hpr (Option.some_injective _ (hq'.symm.trans hc))
        exact hne j (by omega) (by rw [hq, hr, this])
    have hword : (r.2 w₀).1 = s(p.1, r.1) :: (p.2 w₀).1 := by
      rw [hpr.2, Equiv.Perm.mul_apply, coe_flipPerm_apply, flipList_of_ne hhead (by omega)]
    refine ⟨r, hr, by rw [hword, List.length_cons, hlen], fun j hj => ?_⟩
    obtain rfl : i = j := by omega
    exact ⟨p, hp, hpr, by rw [hword]; rfl⟩

theorem ne_of_walk (x : ℕ → Vertex) (l : ℕ) (hl₁ : 1 ≤ l) (hl : l ≤ (x 0).1)
    (hadj : ∀ i < l, unionGraph.Adj (x i) (x (i + 1)))
    (hne : ∀ i, i + 2 ≤ l → x i ≠ x (i + 2)) : x l ≠ x 0 := by
  rcases h₀ : x 0 with ⟨d, p₀⟩
  rw [h₀] at hl
  let w₀ : Word (Colour d) d := p₀.2.symm ⟨[], Nat.zero_le _⟩
  have hw₀ : (p₀.2 w₀).1 = [] := by simp [w₀]
  obtain ⟨p, hp, hlen, -⟩ := exists_length_eq h₀ hl hadj hne hw₀ l le_rfl
  intro h
  obtain rfl : p = p₀ := sigma_mk_injective (hp.symm.trans h)
  rw [hw₀, List.length_nil] at hlen
  omega

theorem isFamily_unionGraph : IsFamily unionGraph Sigma.fst where
  idx_eq := by rintro _ _ ⟨h⟩; rfl
  finite_idx d := (Set.finite_range (Sigma.mk d)).subset (by rintro ⟨_, p⟩ rfl; exact ⟨p, rfl⟩)
  exists_idx d := ⟨⟨d, 0, 1⟩, rfl⟩
  exists_adj := by
    rintro ⟨d, p⟩ F hF
    by_contra! H
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.erase p.1) (t := F)
      (fun v => (⟨d, neighbour p v⟩ : Vertex))
      (fun v hv => H _ ⟨piece_adj_neighbour (Finset.ne_of_mem_erase hv).symm⟩)
      (fun v _ v' _ h => congrArg (fun q : PieceVertex d => q.1) (sigma_mk_injective h))
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
    exact absurd hF (by simpa using h)
  ne_of_walk := ne_of_walk

/-! ### The number of traces -/

/-- The graph `piece d` has no cycles of length four if `4 ≤ d`: two different vertices have at most
one common neighbour. -/
theorem eq_of_common_neighbours (hd : 4 ≤ d) {p p' b₁ b₂ : PieceVertex d} (hb : b₁ ≠ b₂)
    (h₁ : (piece d).Adj p b₁) (h₂ : (piece d).Adj p b₂) (h₁' : (piece d).Adj p' b₁)
    (h₂' : (piece d).Adj p' b₂) : p = p' := by
  by_contra hp
  let x : ℕ → Vertex := fun i => ⟨d, ![p, b₁, p', b₂, p] (Fin.ofNat 5 i)⟩
  refine ne_of_walk x 4 (by omega) hd (fun i hi => ?_) (fun i hi h => ?_) rfl
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact ⟨h₁⟩
    · exact ⟨h₁'.symm⟩
    · exact ⟨h₂'⟩
    · exact ⟨h₂.symm⟩
  · have h := sigma_mk_injective h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact hp h
    · exact hb h
    · exact hp h.symm

/-- Every vertex has two different neighbours in the first three sheets. -/
theorem exists_two_neighbours (hd : 2 ≤ d) (p : PieceVertex d) : ∃ b₁ b₂ : PieceVertex d,
    b₁ ≠ b₂ ∧ b₁.1.1 < 3 ∧ b₂.1.1 < 3 ∧ (piece d).Adj p b₁ ∧ (piece d).Adj p b₂ := by
  obtain ⟨u, v, huv, hu, hv, hpu, hpv⟩ : ∃ u v : Fin (d + 1), u ≠ v ∧ u.1 < 3 ∧ v.1 < 3 ∧
      p.1 ≠ u ∧ p.1 ≠ v := by
    let e : Fin 3 → Fin (d + 1) := Fin.castLE (by omega)
    have h : ∀ i, (e i).1 < 3 := fun i => i.2
    have he : Function.Injective e := Fin.castLE_injective _
    by_cases h₀ : p.1 = e 0
    · exact ⟨e 1, e 2, he.ne (by decide), h _, h _, h₀ ▸ he.ne (by decide), h₀ ▸ he.ne (by decide)⟩
    · by_cases h₁ : p.1 = e 1
      · exact ⟨e 0, e 2, he.ne (by decide), h _, h _, h₀, h₁ ▸ he.ne (by decide)⟩
      · exact ⟨e 0, e 1, he.ne (by decide), h _, h _, h₀, h₁⟩
  exact ⟨neighbour p u, neighbour p v, fun h => huv (congrArg Prod.fst h), hu, hv,
    piece_adj_neighbour hpu, piece_adj_neighbour hpv⟩

/-- Let `B` be the set of all vertices of `piece d` in the first three sheets, where
`d = 3 * K + 4`. Every vertex of `piece d` has two neighbours in `B`, and they determine the vertex.
So the number of traces on `B` is at least the number of all vertices of `piece d`, which is
`(d + 1) / 3 * |B|`. -/
theorem hasNoLinearBound_unionGraph : HasNoLinearBound unionGraph := by
  classical
  intro K
  let d := 3 * K + 4
  let Q := Equiv.Perm (Word (Colour d) d)
  let _ : Fintype Q := Fintype.ofFinite Q
  let f : Fin 3 × Q → Vertex := fun q => ⟨d, Fin.castLE (by omega) q.1, q.2⟩
  let B : Finset Vertex := Finset.univ.image f
  have hB : ∀ b : PieceVertex d, b.1.1 < 3 → (⟨d, b⟩ : Vertex) ∈ B := fun b hb =>
    Finset.mem_image.2 ⟨(⟨b.1.1, hb⟩, b.2), Finset.mem_univ _, rfl⟩
  have hBcard : B.card ≤ 3 * Fintype.card Q := by
    refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  let tr : Vertex → Set Vertex := fun x => {b | b ∈ B ∧ unionGraph.Adj x b}
  have htr : Function.Injective fun p : PieceVertex d => tr ⟨d, p⟩ := by
    intro p p' (h : tr ⟨d, p⟩ = tr ⟨d, p'⟩)
    obtain ⟨b₁, b₂, hb, hb₁, hb₂, h₁, h₂⟩ := exists_two_neighbours (by omega) p
    have h₁' : (⟨d, b₁⟩ : Vertex) ∈ tr ⟨d, p'⟩ := h ▸ ⟨hB b₁ hb₁, ⟨h₁⟩⟩
    have h₂' : (⟨d, b₂⟩ : Vertex) ∈ tr ⟨d, p'⟩ := h ▸ ⟨hB b₂ hb₂, ⟨h₂⟩⟩
    exact eq_of_common_neighbours (by omega) hb h₁ h₂ (unionGraph_adj_iff.1 h₁'.2)
      (unionGraph_adj_iff.1 h₂'.2)
  have hfin : (Set.range tr).Finite :=
    B.finite_toSet.powerset.subset (Set.range_subset_iff.2 fun _ _ hb => hb.1)
  have hcard : (d + 1) * Fintype.card Q ≤ (Set.range tr).ncard := by
    rw [← Fintype.card_fin (d + 1), ← Fintype.card_prod, ← Nat.card_eq_fintype_card,
      ← Set.ncard_range_of_injective htr]
    exact Set.ncard_le_ncard (Set.range_subset_iff.2 fun p => ⟨⟨d, p⟩, rfl⟩) hfin
  have hQ : 0 < Fintype.card Q := Fintype.card_pos
  refine ⟨B, ⟨_, hB (0, 1) (by simp)⟩, lt_of_lt_of_le ?_ hcard⟩
  calc K * B.card ≤ K * (3 * Fintype.card Q) := Nat.mul_le_mul_left K hBcard
    _ = 3 * K * Fintype.card Q := by ring
    _ < (d + 1) * Fintype.card Q := Nat.mul_lt_mul_of_pos_right (by omega) hQ

/-- There is a graph with the properties in `P0050.IsFamily` for which the number of the traces of
neighbourhoods on finite sets is not bounded linearly. -/
theorem exists_family :
    ∃ (M : Type) (G : SimpleGraph M) (idx : M → ℕ), IsFamily G idx ∧ HasNoLinearBound G :=
  ⟨Vertex, unionGraph, Sigma.fst, isFamily_unionGraph, hasNoLinearBound_unionGraph⟩

end P0050
