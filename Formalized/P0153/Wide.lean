module

public import Formalized.P0153.Pattern
public import Formalized.P0153.Swap
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.ModelTheory.Graph

/-!
# P0153: graphs without short cycles form monadically dependent classes

This file contains a criterion for the monadic dependence of a class of graphs, and it shows that
graphs without short cycles satisfy its condition.

* `P0153.monadicallyDependent_range`, **the criterion**. Let a family of graphs be given. Suppose
  that for all `D` and `m` there is a number `N` such that, for every set `A` of at least `N`
  vertices of one of the graphs, we can delete one vertex of the graph such that `m` elements of `A`
  have pairwise distance greater than `D` in the new graph. Then the graphs form a monadically
  dependent class.
* `P0153.exists_wide`: for all `D` and `m` there are numbers `N` and `g` such that the condition for
  `D` and `m` is true with this `N` for all graphs without short cycles, where `g` says what "short"
  means. This is `P0153.NoShortDetour`: for every vertex `c`, two different neighbours of `c` have
  distance greater than `g` when we delete `c`.

The proof of the criterion is as follows. Suppose that a formula `θ` with colours defines all finite
graphs in graphs of the family. Then it defines the graph of `Formalized.P0153.Pattern`, whose
vertices are the numbers `t < N` and all sets of such numbers. The condition gives a vertex `s` such
that many of the vertices that belong to the numbers `t` have a large distance from each other after
we delete `s`. Four of them have the same code in the sense of `Formalized.P0153.Swap`, if the
labels say which colours a vertex has, whether it is `s`, and whether it is a neighbour of `s`.
There is a vertex `v` that is adjacent, in the graph that `θ` defines, to exactly two of these four
vertices. But `v` is near to at most one of them, and `θ` does not distinguish between the others.

The condition of the criterion is a special case of a known notion. A class of graphs is *uniformly
quasi-wide* if the condition is true when we may delete a number of vertices that depends only on
`D`. For classes that are closed under subgraphs this is equivalent to being nowhere dense
(J. Nešetřil and P. Ossona de Mendez), and nowhere dense classes are even monadically stable
(K.-P. Podewski and M. Ziegler; H. Adler and I. Adler). Here it is enough to delete one vertex.
-/

@[expose] public section

universe w

open FirstOrder FirstOrder.Language

namespace P0153

variable {V : Type*} {G : SimpleGraph V}

/-- For every vertex `c`, two different neighbours of `c` have distance greater than `g` in the
graph that arises when we delete `c`. This is true if the graph has no cycle of length at most
`g + 2`. -/
def NoShortDetour (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ c x y, G.Adj c x → G.Adj c y → x ≠ y → ¬ Within (G.deleteIncidenceSet c) g x y

theorem Within.of_le {G' : SimpleGraph V} (h : G' ≤ G) {r : ℕ} {x y : V} (hr : Within G' r x y) :
    Within G r x y :=
  let ⟨p, hp⟩ := hr
  ⟨p.mapLe h, by simpa using hp⟩

/-- A short walk between `a` and `c ≠ a` gives a neighbour of `c` from which there is a short walk
to `a` that does not meet `c`. -/
theorem exists_adj_within_deleteIncidenceSet {a c : V} (p : G.Walk a c) (hac : a ≠ c) :
    ∃ c', G.Adj c c' ∧ Within (G.deleteIncidenceSet c) (p.length - 1) c' a := by
  induction p with
  | nil => exact absurd rfl hac
  | @cons a a₂ c h p ih =>
    by_cases h2 : a₂ = c
    · subst h2
      exact ⟨a, h.symm, .refl _ _⟩
    · obtain ⟨c', hc', h3⟩ := ih h2
      have h4 : p.length ≠ 0 := fun h => h2 (p.eq_of_length_eq_zero h)
      refine ⟨c', hc', (h3.trans (.of_adj
        (SimpleGraph.deleteIncidenceSet_adj.2 ⟨h.symm, h2, hac⟩))).mono ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega

/-- Let `D`, `m` and `ρ` be given. If a ball of radius `ρ` in a graph without short cycles contains
many elements of a set `A`, then we can delete one vertex such that `m` elements of `A` have
pairwise distance greater than `D` in the new graph. The proof is by induction on `ρ`. If many
elements of `A` lie in a ball of radius `ρ - 1`, then we use the induction hypothesis. Otherwise the
walks from the centre `c` to the elements of `A` begin with many different edges, and we delete
`c`. -/
theorem exists_wide_of_ball (D m ρ : ℕ) : ∃ N, ∀ {V : Type*} [DecidableEq V] {G : SimpleGraph V},
    NoShortDetour G (2 * ρ + D) → ∀ (c : V) (A : Finset V), (∀ a ∈ A, Within G ρ a c) →
      N ≤ A.card → ∃ s, ∃ B ⊆ A, m ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Within (G.deleteIncidenceSet s) D x y := by
  induction ρ with
  | zero =>
    refine ⟨2, fun _ c A hA hN => absurd hN (not_le.2 (Nat.lt_succ_of_le ?_))⟩
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    have h {a} (ha : a ∈ A) : a = c := by
      obtain ⟨p, hp⟩ := hA a ha
      exact p.eq_of_length_eq_zero (Nat.le_zero.1 hp)
    rw [h ha, h hb]
  | succ ρ ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨m * N + 2, fun {V _ G} hG c A hA hAN => ?_⟩
    have h1 : ∀ a ∈ A.erase c, ∃ c', G.Adj c c' ∧ Within (G.deleteIncidenceSet c) ρ c' a := by
      intro a ha
      obtain ⟨p, hp⟩ := hA a (Finset.mem_of_mem_erase ha)
      obtain ⟨c', hc', h⟩ := exists_adj_within_deleteIncidenceSet p (Finset.ne_of_mem_erase ha)
      exact ⟨c', hc', h.mono (by omega)⟩
    choose! f hf hf' using h1
    have hcard : m * N + 1 ≤ (A.erase c).card := by
      have := Finset.pred_card_le_card_erase (s := A) (a := c)
      omega
    by_cases h : ∃ c' ∈ (A.erase c).image f, N ≤ ((A.erase c).filter fun a => f a = c').card
    · obtain ⟨c', -, hc'⟩ := h
      have h3 : ∀ a ∈ (A.erase c).filter fun a => f a = c', Within G ρ a c' := fun a ha => by
        obtain ⟨ha', rfl⟩ := Finset.mem_filter.1 ha
        exact (hf' a ha').symm.of_le (G.deleteIncidenceSet_le c)
      obtain ⟨s, B, hB, hm, h2⟩ := hN (G := G)
        (fun c x y hx hy hxy h => hG c x y hx hy hxy (h.mono (by omega))) c' _ h3 hc'
      exact ⟨s, B, hB.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hm, h2⟩
    · push Not at h
      obtain ⟨B, hBA, hB, hBf⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f)
        (A.erase c : Set V) ((A.erase c).image f)
        (by rw [Finset.coe_image]; exact Set.surjOn_image _ _)
      refine ⟨c, B, fun x hx => Finset.mem_of_mem_erase (hBA hx), ?_, fun x hx y hy hxy h2 => ?_⟩
      · rw [← Finset.card_image_of_injOn hB, hBf]
        by_contra! hlt
        have h3 := Finset.card_le_mul_card_image (f := f) (A.erase c) N fun c' hc' => (h c' hc').le
        have h4 : N * ((A.erase c).image f).card ≤ N * m := Nat.mul_le_mul_left N hlt.le
        rw [Nat.mul_comm N m] at h4
        omega
      · have hx' := hBA hx
        have hy' := hBA hy
        exact hG c (f x) (f y) (hf x hx') (hf y hy') (fun h => hxy (hB hx hy h))
          ((((hf' x hx').trans h2).trans (hf' y hy').symm).mono (by omega))

/-- Either a set `A` of vertices contains `m` elements with pairwise distance greater than `D`, or
it is covered by fewer than `m` balls of radius `D`. -/
theorem exists_far_or_cover (G : SimpleGraph V) (D m : ℕ) (A : Finset V) :
    (∃ B ⊆ A, B.card = m ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Within G D x y) ∨
      ∃ C : Finset V, C.card < m ∧ ∀ a ∈ A, ∃ c ∈ C, Within G D a c := by
  classical
  induction m with
  | zero => exact .inl ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ m ih =>
    rcases ih with ⟨B, hBA, hB, h⟩ | ⟨C, hC, h⟩
    · by_cases h1 : ∀ a ∈ A, ∃ c ∈ B, Within G D a c
      · exact .inr ⟨B, by omega, h1⟩
      · push Not at h1
        obtain ⟨a, ha, h1⟩ := h1
        have haB : a ∉ B := fun h => h1 a h (.refl _ _)
        refine .inl ⟨insert a B, Finset.insert_subset ha hBA, by
          rw [Finset.card_insert_of_notMem haB, hB], fun x hx y hy hxy => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx' <;>
          rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact h1 y hy'
        · exact fun h => h1 x hx' h.symm
        · exact h x hx' y hy' hxy
    · exact .inr ⟨C, by omega, h⟩

/-- **Deleting one vertex.** For all `D` and `m` there are `N` and `g` with the following property.
Let `G` be a graph without short cycles, in the sense of `P0153.NoShortDetour G g`, and let `A` be a
set of at least `N` vertices. Then we can delete a vertex of `G` such that `m` elements of `A` have
pairwise distance greater than `D` in the new graph. -/
theorem exists_wide (D m : ℕ) : ∃ N g, ∀ {V : Type*} {G : SimpleGraph V}, NoShortDetour G g →
    ∀ A : Finset V, N ≤ A.card → ∃ s, ∃ B ⊆ A, m ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Within (G.deleteIncidenceSet s) D x y := by
  classical
  obtain ⟨N, hN⟩ := exists_wide_of_ball D m D
  refine ⟨m * N + 1, 2 * D + D, fun {V G} hG A hA => ?_⟩
  rcases exists_far_or_cover G D m A with ⟨B, hBA, hB, h⟩ | ⟨C, hC, h⟩
  · obtain ⟨s, -⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le (Nat.succ_pos _) hA)
    exact ⟨s, B, hBA, hB.ge, fun x hx y hy hxy h1 =>
      h x hx y hy hxy (h1.of_le (G.deleteIncidenceSet_le s))⟩
  · choose! f hf hf' using h
    have h1 : C.card * N < A.card :=
      (Nat.mul_le_mul_right N hC.le).trans_lt (Nat.lt_of_succ_le hA)
    obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf h1
    have h2 : ∀ a ∈ A.filter fun a => f a = c, Within G D a c := fun a ha => by
      obtain ⟨ha', rfl⟩ := Finset.mem_filter.1 ha
      exact hf' a ha'
    obtain ⟨s, B, hB, hm, h3⟩ := hN hG c _ h2 hc.le
    exact ⟨s, B, hB.trans (Finset.filter_subset _ _), hm, h3⟩

/-! ### Monadic dependence -/

/-- Let `s` be a vertex of the graph `G`, and let `σ` be an interpretation of the colours. The edges
of `G` and the colours of a tuple are determined by the graph that arises when we delete `s`, and by
the following labels of the entries `x`: the colours of `x`, whether `x = s`, and whether `x` is a
neighbour of `s`. -/
theorem determined_deleteIncidenceSet {n : ℕ} (G : SimpleGraph V) (s : V) (σ : Fin n → Set V) :
    letI := G.structure
    letI := coloursStructure σ
    Determined (G.deleteIncidenceSet s)
      (fun x => (({c | x ∈ σ c}, x = s, G.Adj s x) : Set (Fin n) × Prop × Prop))
      (Language.graph.sum (colours (Fin n))) := by
  intro k A u w _ hadj hP
  have hP1 (i) : u i = s ↔ w i = s := iff_of_eq (congrArg (fun p => p.2.1) (hP i))
  have hP2 (i) : G.Adj s (u i) ↔ G.Adj s (w i) := iff_of_eq (congrArg (fun p => p.2.2) (hP i))
  rcases A with A | A
  · cases A with
    | adj =>
      have key (x y : V) : G.Adj x y ↔ (G.deleteIncidenceSet s).Adj x y ∨ (x = s ∧ G.Adj s y) ∨
          (y = s ∧ G.Adj s x) := by
        rw [SimpleGraph.deleteIncidenceSet_adj]
        constructor
        · intro h
          by_cases hx : x = s
          · exact .inr (.inl ⟨hx, hx ▸ h⟩)
          by_cases hy : y = s
          · exact .inr (.inr ⟨hy, hy ▸ h.symm⟩)
          · exact .inl ⟨h, hx, hy⟩
        · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
          exacts [h.1, h, h.symm]
      show G.Adj (u 0) (u 1) ↔ G.Adj (w 0) (w 1)
      rw [key, key (w 0), hadj, hP1, hP1, hP2, hP2]
  · cases A with
    | colour c => exact iff_of_eq (congrArg (fun p => c ∈ p.1) (hP 0))

/-- **A criterion for monadic dependence.** Let `G i` be a family of graphs. Suppose that for all
`D` and `m` there is a number `N` such that, for every set `A` of at least `N` vertices of a graph
`G i`, we can delete a vertex of `G i` such that `m` elements of `A` have pairwise distance greater
than `D` in the new graph. Then the graphs `G i` form a monadically dependent class. -/
theorem monadicallyDependent_range {ι : Type*} {V : ι → Type w} (G : ∀ i, SimpleGraph (V i))
    (h : ∀ D m, ∃ N, ∀ i, ∀ A : Finset (V i), N ≤ A.card → ∃ s, ∃ B ⊆ A, m ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ Within ((G i).deleteIncidenceSet s) D x y) :
    MonadicallyDependent (Set.range fun i =>
      (⟨V i, (G i).structure⟩ : CategoryTheory.Bundled.{w} Language.graph.Structure)) := by
  classical
  intro hC
  obtain ⟨n, θ, hθ⟩ := hC.exists_pattern
  let q := θ.foRank
  let _ : Fintype (Code (Set (Fin n) × Prop × Prop) (2 ^ q) q 1) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ := h (2 * 2 ^ q + 1)
    (Fintype.card (Code (Set (Fin n) × Prop × Prop) (2 ^ q) q 1) * 3 + 1)
  -- The vertices `a t` for `t < N` and `b I` for `I ⊆ {0, …, N - 1}` form the pattern of size `N`.
  obtain ⟨_, ⟨i, rfl⟩, σ, a, b, ha, -, hab⟩ := hθ N
  obtain ⟨s, B, hBA, hB, hfar⟩ := hN i (Finset.univ.image a)
    (by rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin])
  let := (G i).structure
  let := coloursStructure σ
  let P : V i → Set (Fin n) × Prop × Prop := fun x => ({c | x ∈ σ c}, x = s, (G i).Adj s x)
  -- Four of the vertices `a t` have the same code.
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := B)
    (t := Finset.univ) (f := fun x => code ((G i).deleteIncidenceSet s) P (2 ^ q) x q ![x])
    (n := 3) (fun _ _ => Finset.mem_univ _) (by rw [Finset.card_univ]; exact hB)
  obtain ⟨e⟩ : Nonempty (Fin 4 ↪ {x // x ∈ B.filter fun x =>
      code ((G i).deleteIncidenceSet s) P (2 ^ q) x q ![x] = c}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using Nat.succ_le_of_lt hc)
  have heB (j) : (e j : V i) ∈ B := (Finset.mem_filter.1 (e j).2).1
  have hec (j) : code ((G i).deleteIncidenceSet s) P (2 ^ q) (e j) q ![(e j : V i)] = c :=
    (Finset.mem_filter.1 (e j).2).2
  have hene {j j'} (hj : j ≠ j') : (e j : V i) ≠ e j' := fun h => hj (e.injective (Subtype.ext h))
  choose t ht using fun j => Finset.mem_image.1 (hBA (heB j))
  have htne {j j'} (hj : j ≠ j') : t j ≠ t j' := fun h =>
    hene hj (by rw [← (ht j).2, ← (ht j').2, h])
  -- The set `I` contains the first two of them, but not the other two.
  let v := b {t 0, t 1}
  have key (j j') (hj : j = 0 ∨ j = 1) (hj' : j' = 2 ∨ j' = 3) :
      Within ((G i).deleteIncidenceSet s) (2 ^ q) (e j) v ∨
        Within ((G i).deleteIncidenceSet s) (2 ^ q) (e j') v := by
    by_contra! hv
    have h1 := realize_iff_of_code_eq (P := P) (determined_deleteIncidenceSet (G i) s σ) θ
      le_rfl (hfar _ (heB j) _ (heB j') (hene (by rintro rfl; omega)))
      ((hec j).trans (hec j').symm) hv.1 hv.2
    have h2 : t j ∈ ({t 0, t 1} : Set (Fin N)) ↔ t j' ∈ ({t 0, t 1} : Set (Fin N)) := by
      rw [← hab, ← hab, (ht j).2, (ht j').2]
      exact or_congr h1.1 h1.2
    refine absurd (h2.1 (by rcases hj with rfl | rfl <;> simp)) ?_
    rintro (h3 | h3) <;> exact htne (by rintro rfl; omega) h3
  have uniq (j j') (hj : j ≠ j') (h1 : Within ((G i).deleteIncidenceSet s) (2 ^ q) (e j) v)
      (h2 : Within ((G i).deleteIncidenceSet s) (2 ^ q) (e j') v) : False :=
    hfar _ (heB j) _ (heB j') (hene hj) ((h1.trans h2.symm).mono (by omega))
  rcases key 0 2 (.inl rfl) (.inl rfl) with h1 | h1 <;>
    rcases key 1 3 (.inr rfl) (.inr rfl) with h2 | h2 <;>
      exact uniq _ _ (by decide) h1 h2

end P0153
