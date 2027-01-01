module

public import Formalized.P0081.Blowup
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.Logic.Equiv.Fintype

/-!
# P0081: the first upper bound, by colouring patterns

Let `2 ≤ k`, and let `G` be a graph with `n` vertices that contains no complete graph on `k`
vertices. We show that `G` has an EPPA witness of the same kind with
`n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1))` vertices
(`P0081.hasWitness_colour`). It depends only on `k` and on the set `V` of vertices of `G`.

* **Rows.** The construction starts from a graph `H₀` that is an EPPA witness for every graph with
  the set of vertices `V`, but contains complete graphs on `k` vertices if `k ≤ n`. It is due to
  Evans, Hubička, Konečný and Nešetřil (*EPPA for two-graphs and antipodal metric spaces*, Proc.
  Amer. Math. Soc. 148 (2020)); the simple form used here is that of Hubička, Konečný and Nešetřil
  (*All those EPPA classes*, Trans. Amer. Math. Soc. 375 (2022), Section 3). Its vertices
  (`Colour.Row`) are the pairs `(i, X)` of an element `i` of `V` and a set `X ⊆ V \ {i}`. Two
  vertices `(i, X)` and `(j, Y)` are adjacent (`Colour.rowGraph`) if `i ≠ j`, and `j ∈ X` if and
  only if `i ∈ Y`.
* **Patterns.** Let `(i, X i)` be pairwise adjacent vertices of `H₀`, where `i` runs through a set
  `S` with `k` elements. We only keep the set `S` and the set `T` of all pairs `{i, j}` of distinct
  elements of `S` such that `j ∈ X i`, or equivalently `i ∈ X j`. A pattern is such a pair `(S, T)`,
  and `Colour.Fits` says which vertices of `H₀` fit it. Every vertex fits the same number of
  patterns (`Colour.card_fits`).
* **Colours.** A vertex of the witness is a vertex of `H₀` with one of `k - 1` colours for every
  pattern that it fits. Two vertices are adjacent if they are adjacent in `H₀`, and if they have
  different colours for every pattern that both of them fit. So `k` pairwise adjacent vertices
  would have `k` different colours for their common pattern, but there are only `k - 1` colours. In
  Lean, the witness is `P0081.blowup` of `H₀`, with the patterns as blocks and the complete graph on
  `k - 1` colours.
* **Automorphisms.** A permutation `π` of `V` and a graph `Δ` on `V` give an automorphism of `H₀`:
  first `j` is put into `X` or taken out of `X`, for all `(i, X)` and all edges `i j` of `Δ`, and
  then `π` is applied (`Colour.moveRowIso`). It acts on the patterns as well (`Colour.movePattern`).
  Every isomorphism between two induced subgraphs of `G` is extended by such an automorphism
  (`Colour.exists_move`), and the colours can be permuted for every pattern separately.

The known construction (Bradley-Williams, Cameron, Hubička and Konečný, *EPPA numbers of graphs*, J.
Combin. Theory Ser. B 170 (2025), Section 4.4) uses a colour for every complete graph on `k`
vertices in `H₀`. It refines constructions of I. Hodkinson and M. Otto (*Finite conformal hypergraph
covers and Gaifman cliques in finite structures*, Bull. Symb. Log. 9 (2003), Section 2), of D. M.
Evans, J. Hubička and J. Nešetřil (*Ramsey properties and extending partial automorphisms for
classes of finite structures*, Fund. Math. 253 (2021), Section 4), and of Hubička, Konečný and
Nešetřil (*All those EPPA classes*, Section 7). Here all complete graphs with the same pattern share
their colours, and so, for fixed `k`, only `O(n ^ k)` classes of them have to be coloured.

In the paper on P0081, a row at `i` is a function `x` from `V \ {i}` to `{0, 1}`, and `(i, x)` and
`(j, y)` are adjacent if `x j ≠ y i`. Here `X` is the set of all `j` with `x j = 1`, after the value
`x j` has been changed for all `j < i` in some linear order. This is why the condition becomes
`x j = y i`, and why a pattern is given by a set of pairs, and not by an orientation of these pairs.
-/

@[expose] public section

namespace P0081

open SimpleGraph Finset
open scoped symmDiff

namespace Colour

variable {V : Type*} {k : ℕ}

/-! ### Rows -/

/-- The vertices of `H₀`: the pairs `(i, X)` of an element `i` of `V` and a finite subset `X` of `V`
that does not contain `i`. -/
abbrev Row (V : Type*) : Type _ := {v : V × Finset V // v.1 ∉ v.2}

/-- The graph `H₀`: two vertices `(i, X)` and `(j, Y)` are adjacent if `i ≠ j`, and `j ∈ X` if and
only if `i ∈ Y`. -/
def rowGraph (V : Type*) : SimpleGraph (Row V) where
  Adj v w := v.1.1 ≠ w.1.1 ∧ (w.1.1 ∈ v.1.2 ↔ v.1.1 ∈ w.1.2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If `V` has `n` elements, then `H₀` has `n * 2 ^ (n - 1)` vertices. -/
theorem card_row [Fintype V] :
    Nat.card (Row V) = Fintype.card V * 2 ^ (Fintype.card V - 1) := by
  classical
  have h (i : V) : Fintype.card {X : Finset V // i ∉ X} = 2 ^ (Fintype.card V - 1) := by
    rw [Fintype.card_subtype, show ({X | i ∉ X} : Finset (Finset V)) = (univ.erase i).powerset by
      ext X; simp [subset_erase], card_powerset, card_erase_of_mem (mem_univ i), card_univ]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (i : V) (X : Finset V) => i ∉ X),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [h]

/-! ### Patterns -/

section Patterns

variable [DecidableEq V]

/-- The set of all pairs of distinct elements of `S`. -/
def pairs (S : Finset V) : Finset (Sym2 V) := S.offDiag.image Sym2.mk.uncurry

theorem mk_mem_pairs {S : Finset V} {a b : V} : s(a, b) ∈ pairs S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp only [pairs, mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
  aesop

theorem mem_pairs_erase {S : Finset V} {i : V} {e : Sym2 V} :
    e ∈ pairs (S.erase i) ↔ e ∈ pairs S ∧ i ∉ e := by
  induction e with | _ a b
  simp only [mk_mem_pairs, mem_erase, Sym2.mem_iff, not_or, ne_comm (a := i)]
  tauto

theorem card_pairs (S : Finset V) : #(pairs S) = (#S).choose 2 := Sym2.card_image_offDiag S

/-- `Fits k (i, X) (S, T)` says that `(S, T)` is a pattern, that is, `S` is a set with `k` elements
and `T` is a set of pairs of distinct elements of `S`, and that the vertex `(i, X)` of `H₀` fits
this pattern: `i ∈ S`, and for every other element `j` of `S` the pair `{i, j}` belongs to `T` if
and only if `j ∈ X`. -/
def Fits (k : ℕ) (v : Row V) (τ : Finset V × Finset (Sym2 V)) : Prop :=
  #τ.1 = k ∧ v.1.1 ∈ τ.1 ∧ τ.2 ⊆ pairs τ.1 ∧
    ∀ j ∈ τ.1, j ≠ v.1.1 → (s(v.1.1, j) ∈ τ.2 ↔ j ∈ v.1.2)

/-- Two vertices of `H₀` over different elements of `V` are adjacent if they fit the same
pattern. -/
theorem adj_of_fits {v w : Row V} {τ : Finset V × Finset (Sym2 V)} (hv : Fits k v τ)
    (hw : Fits k w τ) (h : v.1.1 ≠ w.1.1) : (rowGraph V).Adj v w := by
  refine ⟨h, ?_⟩
  rw [← hv.2.2.2 _ hw.2.1 h.symm, ← hw.2.2.2 _ hv.2.1 h, Sym2.eq_swap]

/-- The vertices of a complete graph on `k` vertices in `H₀` fit a common pattern. -/
theorem exists_fits (g : Fin k → Row V) (hg : ∀ i j, i ≠ j → (rowGraph V).Adj (g i) (g j)) :
    ∃ τ, ∀ i, Fits k (g i) τ := by
  classical
  have inj : Function.Injective fun a => (g a).1.1 := fun a b h => by
    by_contra hab
    exact (hg a b hab).1 h
  let S : Finset V := univ.image fun a => (g a).1.1
  have hS (a : Fin k) : (g a).1.1 ∈ S := mem_image_of_mem _ (mem_univ a)
  refine ⟨(S, {e ∈ pairs S | ∃ a b, e = s((g a).1.1, (g b).1.1) ∧ (g b).1.1 ∈ (g a).1.2}),
    fun a => ⟨by simp [S, card_image_of_injective _ inj], hS a, filter_subset _ _, ?_⟩⟩
  intro j hj hja
  obtain ⟨b, -, rfl⟩ := mem_image.1 hj
  simp only [mem_filter, mk_mem_pairs]
  refine ⟨?_, fun h => ⟨⟨hS a, hS b, hja.symm⟩, a, b, rfl, h⟩⟩
  rintro ⟨-, a', b', h, h'⟩
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases inj h₁ <;> cases inj h₂
  · exact h'
  · exact (hg a b fun hab => hja (by rw [hab])).2.2 h'

/-- The number of patterns that a vertex `(i, X)` of `H₀` fits. Such a pattern `(S, T)` is given by
the `k - 1` elements of `S \ {i}` and by the set of those pairs in `T` that do not contain `i`. -/
theorem card_fits [Fintype V] (hk : 1 ≤ k) (v : Row V) :
    Nat.card {τ // Fits k v τ} = 2 ^ (k - 1).choose 2 * (Fintype.card V - 1).choose (k - 1) := by
  classical
  obtain ⟨⟨i, X⟩, hX⟩ := v
  let t : Finset (Σ _ : Finset V, Finset (Sym2 V)) :=
    ((univ.erase i).powersetCard (k - 1)).sigma fun S => (pairs S).powerset
  have ht : #t = 2 ^ (k - 1).choose 2 * (Fintype.card V - 1).choose (k - 1) := by
    rw [card_sigma, sum_congr rfl (g := fun _ => 2 ^ (k - 1).choose 2)]
    · simp [mul_comm]
    · intro S hS
      rw [card_powerset, card_pairs, (mem_powersetCard.1 hS).2]
  -- the pairs `{i, j}` with `j ∈ Y`
  let star (Y : Finset V) : Finset (Sym2 V) := Y.image fun j => s(i, j)
  have mem_star (Y : Finset V) (j : V) : s(i, j) ∈ star Y ↔ j ∈ Y :=
    Function.Injective.mem_finset_image fun _ _ h => Sym2.congr_right.1 h
  have of_mem_star {Y : Finset V} {e : Sym2 V} (he : e ∈ star Y) : ∃ j ∈ Y, e = s(i, j) := by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    exact ⟨j, hj, rfl⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ht]
  refine card_nbij' (fun τ => ⟨τ.1.erase i, {e ∈ τ.2 | i ∉ e}⟩)
    (fun τ => (insert i τ.1, τ.2 ∪ star (τ.1 ∩ X))) ?_ ?_ ?_ ?_
  · rintro ⟨S, T⟩ hτ
    obtain ⟨hS, hi, hT, -⟩ : Fits k ⟨(i, X), hX⟩ (S, T) := by simpa using hτ
    simp only [t, mem_coe, mem_sigma, mem_powersetCard, mem_powerset]
    exact ⟨⟨erase_subset_erase _ (subset_univ _), by rw [card_erase_of_mem hi, hS]⟩, fun e he =>
      mem_pairs_erase.2 ⟨hT (mem_filter.1 he).1, (mem_filter.1 he).2⟩⟩
  · rintro ⟨S, T⟩ hτ
    simp only [t, mem_coe, mem_sigma, mem_powersetCard, mem_powerset, subset_erase] at hτ
    obtain ⟨⟨⟨-, hi⟩, hS⟩, hT⟩ := hτ
    have hT' (e : Sym2 V) (he : e ∈ T) : e ∈ pairs (insert i S) ∧ i ∉ e :=
      mem_pairs_erase.1 (by rw [erase_insert hi]; exact hT he)
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨mem_univ _, by rw [card_insert_of_notMem hi, hS]; omega, mem_insert_self _ _,
      union_subset (fun e he => (hT' e he).1) fun e he => ?_, fun j hj hji => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := of_mem_star he
      have hj : j ∈ S := (mem_inter.1 hj).1
      exact mk_mem_pairs.2 ⟨mem_insert_self _ _, mem_insert_of_mem hj, fun h => hi (h ▸ hj)⟩
    · have hij : s(i, j) ∉ T := fun h => (hT' _ h).2 (Sym2.mem_mk_left i j)
      have hj : j ∈ S := (mem_insert.1 hj).resolve_left hji
      simp [mem_star, hij, hj]
  · rintro ⟨S, T⟩ hτ
    obtain ⟨hS, hi, hT, h⟩ : Fits k ⟨(i, X), hX⟩ (S, T) := by simpa using hτ
    refine Prod.ext (insert_erase hi) ?_
    ext e
    simp only [mem_union, mem_filter]
    by_cases hie : i ∈ e
    · obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hie
      simp only [hie, not_true_eq_false, and_false, false_or, mem_star, mem_inter, mem_erase]
      refine ⟨fun hj => (h j hj.1.2 hj.1.1).2 hj.2, fun he => ?_⟩
      obtain ⟨-, hj, hij⟩ := mk_mem_pairs.1 (hT he)
      exact ⟨⟨hij.symm, hj⟩, (h j hj hij.symm).1 he⟩
    · refine ⟨fun he => he.elim And.left fun he => ?_, fun he => .inl ⟨he, hie⟩⟩
      obtain ⟨j, -, rfl⟩ := of_mem_star he
      exact absurd (Sym2.mem_mk_left i j) hie
  · rintro ⟨S, T⟩ hτ
    simp only [t, mem_coe, mem_sigma, mem_powersetCard, mem_powerset, subset_erase] at hτ
    obtain ⟨⟨⟨-, hi⟩, hS⟩, hT⟩ := hτ
    refine Sigma.ext (erase_insert hi) (heq_of_eq ?_)
    ext e
    simp only [mem_union, mem_filter]
    refine ⟨fun he => he.1.resolve_right fun he' => ?_, fun he => ⟨.inl he, ?_⟩⟩
    · obtain ⟨j, -, rfl⟩ := of_mem_star he'
      exact he.2 (Sym2.mem_mk_left i j)
    · exact (mem_pairs_erase.1 (by rw [erase_insert hi]; exact hT he)).2

end Patterns

/-! ### Automorphisms -/

section Move

variable [DecidableEq V]

/-- The permutation of the unordered pairs that is given by a permutation of the elements. -/
def pairPerm (π : Equiv.Perm V) : Equiv.Perm (Sym2 V) where
  toFun := Sym2.map π
  invFun := Sym2.map π.symm
  left_inv e := by induction e with | _ a b; simp
  right_inv e := by induction e with | _ a b; simp

theorem pairs_map (π : Equiv.Perm V) (S : Finset V) :
    pairs (S.map π.toEmbedding) = (pairs S).map (pairPerm π).toEmbedding := by
  ext e
  induction e with | _ a b
  rw [mem_map_equiv, mk_mem_pairs, show (pairPerm π).symm s(a, b) = s(π.symm a, π.symm b) from rfl,
    mk_mem_pairs, mem_map_equiv, mem_map_equiv, π.symm.injective.ne_iff]

variable [Fintype V] (π : Equiv.Perm V) (Δ : SimpleGraph V) [DecidableRel Δ.Adj]

/-- The permutation of the vertices of `H₀` that is given by `π` and `Δ`: to get the image of
`(i, X)`, we take the symmetric difference of `X` and the set of all neighbours of `i` in `Δ`, and
then apply `π`. -/
def moveRow : Equiv.Perm (Row V) where
  toFun v := ⟨(π v.1.1, (v.1.2 ∆ Δ.neighborFinset v.1.1).map π.toEmbedding), by
    simp [mem_symmDiff, v.2]⟩
  invFun v := ⟨(π.symm v.1.1, v.1.2.map π.symm.toEmbedding ∆ Δ.neighborFinset (π.symm v.1.1)), by
    simp [mem_symmDiff, v.2]⟩
  left_inv v := by
    refine Subtype.ext (Prod.ext (π.symm_apply_apply _) ?_)
    ext j
    by_cases h : Δ.Adj v.1.1 j <;> simp [mem_symmDiff, h]
  right_inv v := by
    refine Subtype.ext (Prod.ext (π.apply_symm_apply _) ?_)
    ext j
    simp

theorem mem_moveRow (v : Row V) (j : V) :
    π j ∈ (moveRow π Δ v).1.2 ↔ (j ∈ v.1.2 ↔ ¬Δ.Adj v.1.1 j) := by
  by_cases h : Δ.Adj v.1.1 j <;> simp [moveRow, mem_symmDiff, h]

/-- The automorphism of `H₀` that is given by `π` and `Δ`. -/
def moveRowIso : rowGraph V ≃g rowGraph V where
  toEquiv := moveRow π Δ
  map_rel_iff' {v w} := by
    refine and_congr π.injective.ne_iff ?_
    change (π w.1.1 ∈ (moveRow π Δ v).1.2 ↔ π v.1.1 ∈ (moveRow π Δ w).1.2) ↔ _
    rw [mem_moveRow, mem_moveRow, Δ.adj_comm w.1.1]
    by_cases h : Δ.Adj v.1.1 w.1.1 <;> simp [h, not_iff_not]

/-- The permutation of the patterns that is compatible with `moveRow π Δ`: to get the image of
`(S, T)`, we take the symmetric difference of `T` and the set of all pairs in `S` that are edges of
`Δ`, and then apply `π`. -/
def movePattern : Equiv.Perm (Finset V × Finset (Sym2 V)) :=
  Equiv.prodShear (Equiv.finsetCongr π) fun S =>
    (symmDiff_left_involutive {e ∈ pairs S | e ∈ Δ.edgeSet}).toPerm.trans
      (Equiv.finsetCongr (pairPerm π))

theorem fits_move (v : Row V) (τ : Finset V × Finset (Sym2 V)) :
    Fits k (moveRow π Δ v) (movePattern π Δ τ) ↔ Fits k v τ := by
  obtain ⟨⟨i, X⟩, hX⟩ := v
  obtain ⟨S, T⟩ := τ
  let D : Finset (Sym2 V) := {e ∈ pairs S | e ∈ Δ.edgeSet}
  have hD : T ∆ D ⊆ pairs S ↔ T ⊆ pairs S := by
    refine forall_congr' fun e => ?_
    by_cases he : e ∈ pairs S <;> simp [D, mem_symmDiff, he]
  change #(S.map π.toEmbedding) = k ∧ π i ∈ S.map π.toEmbedding ∧
    (T ∆ D).map (pairPerm π).toEmbedding ⊆ pairs (S.map π.toEmbedding) ∧
    (∀ j ∈ S.map π.toEmbedding, j ≠ π i → (s(π i, j) ∈ (T ∆ D).map (pairPerm π).toEmbedding ↔
      j ∈ (moveRow π Δ ⟨(i, X), hX⟩).1.2)) ↔ _
  rw [card_map, pairs_map, map_subset_map, hD, mem_map_equiv, π.symm_apply_apply]
  refine and_congr_right fun _ => and_congr_right fun hi => and_congr_right fun _ => ?_
  rw [forall_mem_map]
  refine forall₂_congr fun j hj => imp_congr π.injective.ne_iff ?_
  have h₁ : s(π i, π j) ∈ (T ∆ D).map (pairPerm π).toEmbedding ↔ s(i, j) ∈ T ∆ D :=
    mem_map' (pairPerm π).toEmbedding (a := s(i, j))
  have h₂ : s(i, j) ∈ D ↔ Δ.Adj i j := by
    simp only [D, mem_filter, mk_mem_pairs, mem_edgeSet]
    exact ⟨fun h => h.2, fun h => ⟨⟨hi, hj, h.ne⟩, h⟩⟩
  refine (iff_congr h₁ (mem_moveRow π Δ _ j)).trans ?_
  change _ ↔ (s(i, j) ∈ T ↔ j ∈ X)
  rw [mem_symmDiff, h₂]
  by_cases h : Δ.Adj i j <;> simp [h, not_iff_not]

end Move

/-! ### The vertices of `G` in `H₀` -/

section Graph

variable [Fintype V] [LinearOrder V] {G : SimpleGraph V}

open Classical in
/-- The vertex of `H₀` to which the vertex `i` of `G` is mapped. Its set consists of all `j < i`
that are not adjacent to `i` in `G`. -/
noncomputable def toRow (G : SimpleGraph V) (i : V) : Row V :=
  ⟨(i, univ.filter fun j => j < i ∧ ¬G.Adj i j), by simp⟩

theorem mem_toRow {i j : V} : j ∈ (toRow G i).1.2 ↔ j < i ∧ ¬G.Adj i j := by
  simp [toRow]

theorem mem_toRow_comm {i j : V} (h : i ≠ j) :
    (j ∈ (toRow G i).1.2 ↔ i ∈ (toRow G j).1.2) ↔ G.Adj i j := by
  rw [mem_toRow, mem_toRow, G.adj_comm j i]
  rcases h.lt_or_gt with h | h <;> simp [h, h.not_gt]

theorem toRow_adj {i j : V} (h : i ≠ j) :
    (rowGraph V).Adj (toRow G i) (toRow G j) ↔ G.Adj i j :=
  (and_iff_right h).trans (mem_toRow_comm h)

/-- For every pattern, the vertices of `G` that fit it can be given different colours: they are
pairwise adjacent, and so there are at most `k - 1` of them. -/
theorem exists_colour (hk : 2 ≤ k) (hG : G.CliqueFree k) (τ : Finset V × Finset (Sym2 V)) :
    ∃ γ : V → Fin (k - 1), Set.InjOn γ {i | Fits k (toRow G i) τ} := by
  classical
  have : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  let I : Finset V := {i | Fits k (toRow G i) τ}
  have hI : #I ≤ k - 1 := by
    by_contra h
    refine hG.mono (show k ≤ #I by omega) I ⟨fun i hi j hj hij => ?_, rfl⟩
    exact (toRow_adj hij).1 (adj_of_fits (mem_filter.1 hi).2 (mem_filter.1 hj).2 hij)
  have hI' : (I : Set V).encard ≤ (Set.univ : Set (Fin (k - 1))).encard := by
    simpa only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, Nat.cast_le] using hI
  obtain ⟨γ, -, hγ⟩ := I.finite_toSet.exists_injOn_of_encard_le hI'
  exact ⟨γ, fun i hi j hj => hγ (by simpa [I] using hi) (by simpa [I] using hj)⟩

/-- Every isomorphism `p` between two induced subgraphs of `G` is extended by an automorphism `φ` of
`H₀` that acts on the patterns by a permutation `ρ`. -/
theorem exists_move {A A' : Set V} (p : G.induce A ≃g G.induce A') :
    ∃ (φ : rowGraph V ≃g rowGraph V) (ρ : Equiv.Perm (Finset V × Finset (Sym2 V))),
      (∀ v τ, Fits k (φ v) (ρ τ) ↔ Fits k v τ) ∧ ∀ a : A, φ (toRow G a) = toRow G (p a) := by
  classical
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (fun a : A => (a : V)) (fun a => (p a : V))
    Subtype.val_injective (Subtype.val_injective.comp p.injective)
  -- the condition on the edge `i j` of `Δ` that comes from `i ∈ A`
  let r (i j : V) : Prop := ¬(j ∈ (toRow G i).1.2 ↔ π j ∈ (toRow G (π i)).1.2)
  have hr {i j : V} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) : r j i ↔ r i j := by
    have h₁ := mem_toRow_comm (G := G) hij
    have h₂ := mem_toRow_comm (G := G) (π.injective.ne hij)
    have h₃ : G.Adj (π i) (π j) ↔ G.Adj i j := by
      rw [hπ ⟨i, hi⟩, hπ ⟨j, hj⟩]
      exact p.map_adj_iff (v := ⟨i, hi⟩) (w := ⟨j, hj⟩)
    rw [h₃, ← h₁] at h₂
    simp only [r]
    clear h₁ h₃
    tauto
  let Δ : SimpleGraph V :=
    { Adj := fun i j => i ≠ j ∧ (i ∈ A ∧ r i j ∨ j ∈ A ∧ r j i)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hΔ {i j : V} (hi : i ∈ A) (hij : i ≠ j) : Δ.Adj i j ↔ r i j :=
    ⟨fun h => h.2.elim And.right fun hj => (hr hi hj.1 hij).1 hj.2, fun h => ⟨hij, .inl ⟨hi, h⟩⟩⟩
  refine ⟨moveRowIso π Δ, movePattern π Δ, fits_move π Δ, fun a => ?_⟩
  refine Subtype.ext (Prod.ext (hπ a) ?_)
  ext j'
  obtain ⟨j, rfl⟩ := π.surjective j'
  rw [← hπ a]
  refine (mem_moveRow π Δ (toRow G a) j).trans ?_
  change (j ∈ (toRow G a).1.2 ↔ ¬Δ.Adj a j) ↔ _
  by_cases hj : (a : V) = j
  · subst hj
    have h₁ : (a : V) ∉ (toRow G a).1.2 := (toRow G a).2
    have h₂ : π a ∉ (toRow G (π a)).1.2 := (toRow G (π a)).2
    simp [h₁, h₂]
  · rw [hΔ a.2 hj, not_not]
    by_cases h : j ∈ (toRow G a).1.2 <;> simp [h]

end Graph

end Colour

open Colour in
/-- **The first upper bound.** Let `G` be a graph with `n` vertices that contains no complete graph
on `k` vertices, where `2 ≤ k`. Then `G` has an EPPA witness with
`n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1))` vertices that contains
no complete graph on `k` vertices either. -/
theorem hasWitness_colour {k n : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree k) :
    HasWitness k G
      (n * 2 ^ (n - 1) * (k - 1) ^ (2 ^ (k - 1).choose 2 * (n - 1).choose (k - 1))) := by
  choose γ hγ using exists_colour hk hG
  have h := hasWitness_blowup (G := G) (F := Fits k) (K := completeGraph (Fin (k - 1)))
    (cliqueFree_of_card_lt (by rw [Fintype.card_fin]; omega)) exists_fits (toRow G) γ
    (fun i j h => congrArg (fun v => v.1.1) h) ?_ ?_
  · rwa [card_blowup (card_fits (by omega)), card_row, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_fin] at h
  · exact fun i j hij => ⟨fun h => ⟨(toRow_adj hij).2 h, fun τ hi hj h' => hij (hγ τ hi hj h')⟩,
      fun h => (toRow_adj hij).1 h.1⟩
  · intro A A' p
    obtain ⟨φ, ρ, hφ, hp⟩ := exists_move (k := k) p
    refine ⟨φ, ρ, hφ, hp, fun τ => ?_⟩
    -- the colours of the vertices that fit `τ` are mapped to the colours of their images
    have hτ (a : A) (ha : Fits k (toRow G a) τ) : Fits k (toRow G (p a)) (ρ τ) :=
      hp a ▸ (hφ _ _).2 ha
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun a : {a : A // Fits k (toRow G a) τ} => γ τ a.1) (fun a => γ (ρ τ) (p a.1))
      (fun a b h => Subtype.ext (Subtype.ext (hγ τ a.2 b.2 h)))
      (fun a b h => Subtype.ext (p.injective
        (Subtype.ext (hγ (ρ τ) (hτ a.1 a.2) (hτ b.1 b.2) h))))
    exact ⟨Iso.completeGraph σ, fun a ha => hσ ⟨a, ha⟩⟩

end P0081
