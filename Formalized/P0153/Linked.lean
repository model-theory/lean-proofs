module

public import Formalized.P0153.Growth
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Dense graphs code all small graphs

The result of this file is `P0153.exists_linked`. Let `G` be a graph with a large number `n` of
vertices and at least `n ^ (1 + η)` edges, and let `F` be any graph on `m` vertices. Then there are
`m` vertices `φ i` of `G` and a set `E` of edges of `G` such that `F` can be read off from `E`: the
vertices `i` and `j` are adjacent in `F` if and only if `φ i` and `φ j` are joined by a walk of `ℓ`
steps in `E` that does not meet any other `φ k`. The number `ℓ` depends only on `η`. It is important
that it depends neither on `m` nor on `F`.

In other words, `G` contains a subdivision of `F` whose paths have bounded length. That dense graphs
contain such subdivisions is a theorem of T. Jiang, *Compact topological minors in graphs*,
J. Graph Theory 67 (2011), 139–152: if `n` is large, depending on `m` and `ε`, then every graph with
`n` vertices and at least `n ^ (1 + ε)` edges contains a subdivision of the complete graph `K_m` in
which every edge is subdivided less than `10 / ε` times. Before that, A. Kostochka and L. Pyber,
*Small topological complete subgraphs of "dense" graphs*, Combinatorica 8 (1988), 83–86, had proved
such a theorem with a bound that depends on `m`. The proof in this file does not follow these
papers, and it does not aim at good bounds.

For P0153 it is essential that `ℓ` is fixed. Then one first-order formula says that two vertices are
joined by `ℓ` steps in `E` without meeting any other `φ k`, if the vertices `φ k` and the edges in
`E` are marked by colours. Edges can be marked if every edge is given by an element of the
structure, as in the file `Sparse`. So in a monadically dependent class, graphs that a fixed formula
defines in this way cannot have so many edges. Without this condition they can: the formula `x ≠ y`
defines complete graphs.

The proof has three steps.

* `P0153.exists_linkable` (file `Growth`): the graph of the linkable pairs in a large set `S` has no
  independent set of `M + 1` elements, where `M` is small compared with the size of `S`.
* `P0153.exists_common`: such a graph contains `m` vertices of which any two have many common
  neighbours. So any two of these `m` vertices are linkable themselves.
* `P0153.exists_linked_of_linkable`: choose the walks for the edges of `F` one after another, and
  avoid all walks that have been chosen before.
-/

@[expose] public section

open Finset

universe w

namespace P0153

variable {V : Type*}

/-! ### Graphs without large independent sets -/

/-- `edges Γ S` is the sum of the degrees in `S`. -/
theorem edges_eq_sum (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V) :
    edges Γ S = ∑ x ∈ S, #{y ∈ S | Γ.Adj x y} := by
  simp only [edges_eq, card_filter, sum_product]

/-- If a vertex `y` is removed from `S`, then twice its degree is lost. -/
theorem edges_erase_add_le [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {S : Finset V}
    {y : V} (hy : y ∈ S) : edges Γ (S.erase y) + 2 * #{x ∈ S | Γ.Adj y x} ≤ edges Γ S := by
  set N : Finset V := {x ∈ S | Γ.Adj y x} with hN
  have hyN : ∀ x ∈ N, x ≠ y ∧ x ∈ S ∧ Γ.Adj y x := fun x hx => by
    rw [hN, mem_filter] at hx
    exact ⟨hx.2.ne', hx⟩
  have h1 : Disjoint ({y} ×ˢ N) (N ×ˢ {y}) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [mem_product, mem_singleton] at h h'
    exact (hyN b h.2).1 h'.2
  have h2 : Disjoint ({p ∈ S.erase y ×ˢ S.erase y | Γ.Adj p.1 p.2}) ({y} ×ˢ N ∪ N ×ˢ {y}) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ h h'
    simp only [mem_filter, mem_product, mem_erase, mem_union, mem_singleton] at h h'
    rcases h' with h' | h'
    · exact h.1.1.1 h'.1
    · exact h.1.2.1 h'.2
  have h3 : ({p ∈ S.erase y ×ˢ S.erase y | Γ.Adj p.1 p.2}) ∪ ({y} ×ˢ N ∪ N ×ˢ {y}) ⊆
      {p ∈ S ×ˢ S | Γ.Adj p.1 p.2} := by
    rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product, mem_erase, mem_union, mem_singleton] at h ⊢
    rcases h with h | ⟨rfl, h⟩ | ⟨h, rfl⟩
    · exact ⟨⟨h.1.1.2, h.1.2.2⟩, h.2⟩
    · exact ⟨⟨hy, (hyN b h).2.1⟩, (hyN b h).2.2⟩
    · exact ⟨⟨(hyN a h).2.1, hy⟩, (hyN a h).2.2.symm⟩
  have h4 := card_le_card h3
  rw [card_union_of_disjoint h2, card_union_of_disjoint h1, card_product, card_product,
    card_singleton, ← edges_eq, ← edges_eq] at h4
  omega

/-- **A weak form of Turán's theorem.** If any `k + 1` elements of `S` contain two adjacent
vertices, then there are many edges in `S`. -/
theorem card_sq_le (Γ : SimpleGraph V) (k : ℕ) (S : Finset V)
    (h : ∀ X ⊆ S, k < X.card → ∃ x ∈ X, ∃ y ∈ X, Γ.Adj x y) :
    S.card ^ 2 ≤ k * (edges Γ S + 2 * S.card) := by
  have := Classical.decRel Γ.Adj
  have := Classical.decEq V
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp
    -- a largest independent set `I`
    obtain ⟨I, hI, hmax⟩ := exists_max_image
      ({I ∈ S.powerset | ∀ x ∈ I, ∀ y ∈ I, ¬ Γ.Adj x y}) card ⟨∅, by simp⟩
    rw [mem_filter, mem_powerset] at hI
    obtain ⟨hIS, hind⟩ := hI
    have hIk : #I ≤ k := by
      by_contra! hk
      obtain ⟨x, hx, y, hy, hxy⟩ := h I hIS hk
      exact hind x hx y hy hxy
    have hnb : ∀ v ∈ S \ I, ∃ y ∈ I, Γ.Adj y v := by
      intro v hv
      rw [mem_sdiff] at hv
      by_contra! hno
      have h1 := hmax (insert v I) (by
        rw [mem_filter, mem_powerset, insert_subset_iff]
        refine ⟨⟨hv.1, hIS⟩, fun x hx y hy hxy => ?_⟩
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact hxy.ne rfl
        · exact hno y hy hxy.symm
        · exact hno x hx hxy
        · exact hind x hx y hy hxy)
      rw [card_insert_of_notMem hv.2] at h1
      omega
    have hIne : I.Nonempty := by
      by_cases hv : v₀ ∈ I
      · exact ⟨v₀, hv⟩
      · obtain ⟨y, hy, -⟩ := hnb v₀ (mem_sdiff.2 ⟨hv₀, hv⟩)
        exact ⟨y, hy⟩
    -- an element `y` of `I` of the largest degree
    obtain ⟨y, hy, hymax⟩ := exists_max_image I (fun y => #{x ∈ S | Γ.Adj y x}) hIne
    set e := #{x ∈ S | Γ.Adj y x}
    have h1 : #(S \ I) ≤ #I * e := by
      refine (card_le_card (t := I.biUnion fun y => {x ∈ S | Γ.Adj y x}) fun v hv => ?_).trans
        (card_biUnion_le_card_mul _ _ _ hymax)
      obtain ⟨z, hz, hzv⟩ := hnb v hv
      exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨(mem_sdiff.1 hv).1, hzv⟩⟩
    have h2 : #S ≤ k + k * e := by
      have h3 := card_sdiff_add_card_eq_card hIS
      have h4 := Nat.mul_le_mul_right e hIk
      omega
    have h5 := ih (S.erase y) (erase_ssubset (hIS hy)) fun X hX =>
      h X (hX.trans (erase_subset _ _))
    have h6 := edges_erase_add_le Γ (hIS hy)
    have h7 := card_erase_add_one (hIS hy)
    set a := #(S.erase y)
    have h8 := Nat.mul_le_mul_left k h6
    rw [← h7] at h2 ⊢
    nlinarith

/-- **Vertices with many common neighbours.** If any `M + 1` elements of the large set `S` contain
two adjacent vertices, then there are `m` vertices in `S` of which any two have at least `K` common
neighbours in `S`. (This is a simple form of dependent random choice: the `m` vertices are chosen
among the neighbours of one vertex.) -/
theorem exists_common (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (S : Finset V)
    (m M K : ℕ) (h : ∀ X ⊆ S, M < X.card → ∃ x ∈ X, ∃ y ∈ X, Γ.Adj x y)
    (hn : 4 * m * (K + 2) * M ^ 2 + 4 * M < S.card) :
    ∃ φ : Fin m ↪ V, (∀ i, φ i ∈ S) ∧
      ∀ i j, i ≠ j → K ≤ (S.filter fun z => Γ.Adj z (φ i) ∧ Γ.Adj z (φ j)).card := by
  classical
  by_contra! hcon
  set n := #S with hn'
  let N : V → Finset V := fun z => {x ∈ S | Γ.Adj z x}
  -- the graph of the pairs with few common neighbours
  let H : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ #{z ∈ S | Γ.Adj z x ∧ Γ.Adj z y} < K
      symm := ⟨fun x y hxy => ⟨hxy.1.symm, by simpa only [and_comm] using hxy.2⟩⟩
      loopless := ⟨fun x hx => hx.1 rfl⟩ }
  have h1 : ∀ z ∈ S, #(N z) ^ 2 ≤ m * (edges H (N z) + 2 * #(N z)) := by
    intro z _
    refine card_sq_le H m (N z) fun X hX hmX => ?_
    by_contra! hno
    obtain ⟨X', hX', hcard⟩ := exists_subset_card_eq hmX.le
    let φ : Fin m ↪ V :=
      (X'.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hφ : ∀ i, φ i ∈ X := fun i => hX' ((X'.equivFinOfCardEq hcard).symm i).2
    obtain ⟨i, j, hij, hlt⟩ := hcon φ fun i => (mem_filter.1 (hX (hφ i))).1
    exact hno _ (hφ i) _ (hφ j) ⟨φ.injective.ne hij, hlt⟩
  have h2 : ∑ z ∈ S, edges H (N z) ≤ K * n ^ 2 := by
    have h3 : ∀ z ∈ S, edges H (N z) =
        #{p ∈ S ×ˢ S | H.Adj p.1 p.2 ∧ Γ.Adj z p.1 ∧ Γ.Adj z p.2} := by
      intro z _
      rw [edges_eq]
      congr 1
      ext p
      simp only [N, mem_filter, mem_product]
      tauto
    rw [sum_congr rfl h3]
    simp only [card_filter]
    rw [sum_comm, mul_comm, sq, hn', ← card_product, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p _ => ?_
    rw [← card_filter]
    by_cases hp : H.Adj p.1 p.2
    · simpa [hp] using hp.2.le
    · simp [hp]
  have h3 : ∑ z ∈ S, #(N z) = edges Γ S := (edges_eq_sum Γ S).symm
  have h4 : (edges Γ S) ^ 2 ≤ n * ∑ z ∈ S, #(N z) ^ 2 := by
    rw [← h3]
    exact sq_sum_le_card_mul_sum_sq
  have h5 : ∑ z ∈ S, #(N z) ^ 2 ≤ m * (K * n ^ 2 + 2 * edges Γ S) := by
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, h3]
    gcongr
  have h6 : edges Γ S ≤ n * n := edges_le_mul_self Γ S
  have h7 := card_sq_le Γ M S h
  rw [← hn'] at h7
  set D := edges Γ S
  have h8 : n ^ 2 ≤ 2 * M * D := by
    have : 4 * M * n ≤ n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h9 : D ^ 2 ≤ n * (m * ((K + 2) * n ^ 2)) := by
    refine h4.trans (Nat.mul_le_mul_left _ (h5.trans (Nat.mul_le_mul_left _ ?_)))
    nlinarith
  have hn0 : 0 < n := by omega
  have h10 : n ^ 3 * n ≤ n ^ 3 * (4 * m * (K + 2) * M ^ 2) := by
    calc n ^ 3 * n = (n ^ 2) ^ 2 := by ring
      _ ≤ (2 * M * D) ^ 2 := by gcongr
      _ = 4 * M ^ 2 * D ^ 2 := by ring
      _ ≤ 4 * M ^ 2 * (n * (m * ((K + 2) * n ^ 2))) := by gcongr
      _ = n ^ 3 * (4 * m * (K + 2) * M ^ 2) := by ring
  have h11 := Nat.le_of_mul_le_mul_left h10 (by positivity)
  omega

/-! ### Linkable vertices code every graph -/

/-- `x` and `y` are joined by `ℓ` steps. Every step is a pause or a step of `E`, and no element of
`R` other than `x` and `y` lies on the way. -/
def Linked {V : Type*} (R : Set V) (E : V → V → Prop) (ℓ : ℕ) (x y : V) : Prop :=
  ∃ z : ℕ → V, z 0 = x ∧ z ℓ = y ∧ (∀ t < ℓ, z t = z (t + 1) ∨ E (z t) (z (t + 1))) ∧
    ∀ t ≤ ℓ, z t ∈ R → z t = x ∨ z t = y

/-- `w` is a walk of `ℓ` steps in `S` from `φ p.1` to `φ p.2` that does not meet any other `φ k`. -/
structure IsWalk (G : SimpleGraph V) (S : Finset V) (ℓ : ℕ) {m : ℕ} (φ : Fin m ↪ V)
    (p : Fin m × Fin m) (w : ℕ → V) : Prop where
  /-- The walk begins in `φ p.1`. -/
  zero : w 0 = φ p.1
  /-- The walk ends in `φ p.2`. -/
  last : w ℓ = φ p.2
  /-- Every step is a pause or an edge of `G`. -/
  step : ∀ s < ℓ, w s = w (s + 1) ∨ G.Adj (w s) (w (s + 1))
  /-- The walk stays in `S`. -/
  mem : ∀ s ≤ ℓ, w s ∈ S
  /-- The walk does not meet any other `φ k`. -/
  eq_or_eq : ∀ s ≤ ℓ, ∀ k, w s = φ k → k = p.1 ∨ k = p.2

/-- If the vertices `φ i` are pairwise linkable, then we can choose walks between them, for any set
`P` of pairs, that meet only in the vertices `φ i`. -/
theorem exists_walks (G : SimpleGraph V) (S : Finset V) {t ℓ m : ℕ} (φ : Fin m ↪ V)
    (h : ∀ i j, i ≠ j → Linkable G S t ℓ (φ i) (φ j)) (ht : m + m ^ 2 * (ℓ + 1) ≤ t)
    (P : Finset (Fin m × Fin m)) (hP : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ w : Fin m × Fin m → ℕ → V, (∀ p ∈ P, IsWalk G S ℓ φ p (w p)) ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ s ≤ ℓ, ∀ s' ≤ ℓ, w p s = w q s' → w p s ∈ Set.range φ := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun p _ => φ p.1, by simp, by simp⟩
  | insert p P hpP ih =>
    obtain ⟨w, hw, hdis⟩ := ih fun q hq => hP q (mem_insert_of_mem hq)
    -- the vertices that the new walk has to avoid
    set Z₀ : Finset V := univ.image φ ∪ (P ×ˢ range (ℓ + 1)).image fun a => w a.1 a.2
    have hZ : #(Z₀ \ {φ p.1, φ p.2}) ≤ t := by
      refine (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (le_trans ?_ ht))
      refine add_le_add (card_image_le.trans_eq (card_fin m)) (card_image_le.trans ?_)
      rw [card_product, card_range]
      gcongr
      refine (card_le_univ P).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_fin, sq]
    obtain ⟨u, hu0, huℓ, hus, huZ⟩ :=
      h p.1 p.2 (hP p (mem_insert_self _ _)) _ hZ (by simp) (by simp)
    have hu : ∀ s ≤ ℓ, u s ∈ Z₀ → u s = φ p.1 ∨ u s = φ p.2 := by
      intro s hs hsZ
      by_contra hne
      refine (huZ s hs).2 ?_
      rw [mem_coe, mem_sdiff, mem_insert, mem_singleton]
      exact ⟨hsZ, hne⟩
    have hφZ : ∀ k, φ k ∈ Z₀ := fun k => mem_union_left _ (mem_image_of_mem _ (mem_univ k))
    have hwZ : ∀ q ∈ P, ∀ s ≤ ℓ, w q s ∈ Z₀ := fun q hq s hs =>
      mem_union_right _ (mem_image.2 ⟨(q, s), mem_product.2 ⟨hq, mem_range.2 (by omega)⟩, rfl⟩)
    have hran : ∀ s ≤ ℓ, u s ∈ Z₀ → u s ∈ Set.range φ := fun s hs hsZ =>
      (hu s hs hsZ).elim (fun h => ⟨_, h.symm⟩) fun h => ⟨_, h.symm⟩
    have hne : ∀ q ∈ P, q ≠ p := fun q hq hqp => hpP (hqp ▸ hq)
    have huw : IsWalk G S ℓ φ p u :=
      { zero := hu0
        last := huℓ
        step := hus
        mem := fun s hs => (huZ s hs).1
        eq_or_eq := fun s hs k hk => by
          have h1 := hu s hs (hk ▸ hφZ k)
          rw [hk] at h1
          exact h1.imp (fun h => φ.injective h) fun h => φ.injective h }
    refine ⟨Function.update w p u, fun q hq => ?_, fun q hq q' hq' hqq' s hs s' hs' hss' => ?_⟩
    · rcases mem_insert.1 hq with rfl | hq
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (hne q hq)]
        exact hw q hq
    · rcases mem_insert.1 hq with h1 | h1 <;> rcases mem_insert.1 hq' with h2 | h2
      · exact absurd (h1.trans h2.symm) hqq'
      · rw [h1, Function.update_self, Function.update_of_ne (hne q' h2)] at hss'
        rw [h1, Function.update_self]
        exact hran s hs (hss' ▸ hwZ q' h2 s' hs')
      · rw [h2, Function.update_self, Function.update_of_ne (hne q h1)] at hss'
        rw [Function.update_of_ne (hne q h1), hss']
        exact hran s' hs' (hss' ▸ hwZ q h1 s hs)
      · rw [Function.update_of_ne (hne q h1), Function.update_of_ne (hne q' h2)] at hss'
        rw [Function.update_of_ne (hne q h1)]
        exact hdis q h1 q' h2 hqq' s hs s' hs' hss'

/-- **Linkable vertices code every graph.** If any two of the vertices `φ i` are linkable, then
every graph `F` on the indices `i` can be read off from a suitable set `E` of edges. -/
theorem exists_linked_of_linkable (G : SimpleGraph V) (S : Finset V) {t ℓ m : ℕ} (φ : Fin m ↪ V)
    (h : ∀ i j, i ≠ j → Linkable G S t ℓ (φ i) (φ j)) (ht : m + m ^ 2 * (ℓ + 1) ≤ t)
    (F : SimpleGraph (Fin m)) :
    ∃ E : V → V → Prop, (∀ u v, E u v → G.Adj u v ∧ u ∈ S ∧ v ∈ S) ∧ (∀ u v, E u v → E v u) ∧
      ∀ i j, i ≠ j → (F.Adj i j ↔ Linked (Set.range φ) E ℓ (φ i) (φ j)) := by
  classical
  obtain ⟨w, hw, hdis⟩ := exists_walks G S φ h ht {p | p.1 < p.2 ∧ F.Adj p.1 p.2}
    fun p hp => (mem_filter.1 hp).2.1.ne
  simp only [mem_filter, mem_univ, true_and] at hw hdis
  -- `P p` says that `p` is one of the pairs of indices for which we use the walk `w p`
  set P : Fin m × Fin m → Prop := fun p => p.1 < p.2 ∧ F.Adj p.1 p.2
  let E : V → V → Prop := fun u v => G.Adj u v ∧ ∃ p, P p ∧ ∃ s < ℓ,
    u = w p s ∧ v = w p (s + 1) ∨ v = w p s ∧ u = w p (s + 1)
  have hE : ∀ u v, E u v → G.Adj u v ∧ ∃ p, P p ∧ (∃ s ≤ ℓ, u = w p s) ∧ ∃ s ≤ ℓ, v = w p s := by
    rintro u v ⟨huv, p, hp, s, hs, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨huv, p, hp, ⟨s, hs.le, hu⟩, s + 1, hs, hv⟩
    · exact ⟨huv, p, hp, ⟨s + 1, hs, hu⟩, s, hs.le, hv⟩
  have hsymm : ∀ u v, E u v → E v u := by
    rintro u v ⟨huv, p, hp, s, hs, h⟩
    exact ⟨huv.symm, p, hp, s, hs, h.symm⟩
  -- the walk that belongs to an edge of `F`
  have hlink : ∀ p, P p → Linked (Set.range φ) E ℓ (φ p.1) (φ p.2) := by
    intro p hp
    refine ⟨w p, (hw p hp).zero, (hw p hp).last, fun s hs => ?_, ?_⟩
    · exact ((hw p hp).step s hs).imp id fun h => ⟨h, p, hp, s, hs, Or.inl ⟨rfl, rfl⟩⟩
    · rintro s hs ⟨k, hk⟩
      rw [← hk]
      exact ((hw p hp).eq_or_eq s hs k hk.symm).imp (congrArg φ) (congrArg φ)
  have hlinksymm : ∀ x y, Linked (Set.range φ) E ℓ x y → Linked (Set.range φ) E ℓ y x := by
    rintro x y ⟨z, h0, hℓ, hs, hz⟩
    refine ⟨fun s => z (ℓ - s), by simpa using hℓ, by simpa using h0, fun s hsℓ => ?_,
      fun s _ hs => (hz _ (Nat.sub_le _ _) hs).symm⟩
    have h1 := hs (ℓ - (s + 1)) (by omega)
    rw [show ℓ - (s + 1) + 1 = ℓ - s by omega] at h1
    exact h1.imp Eq.symm (hsymm _ _)
  refine ⟨E, fun u v huv => ?_, hsymm, fun i j hij => ⟨fun hF => ?_, ?_⟩⟩
  · obtain ⟨huv, p, hp, ⟨s, hs, rfl⟩, s', hs', rfl⟩ := hE u v huv
    exact ⟨huv, (hw p hp).mem s hs, (hw p hp).mem s' hs'⟩
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hlink (i, j) ⟨hlt, hF⟩
    · exact hlinksymm _ _ (hlink (j, i) ⟨hlt, hF.symm⟩)
  · rintro ⟨z, h0, hℓ, hs, hz⟩
    by_contra hF
    -- the walk `z` cannot leave the interior of the walks that begin or end in `φ i`
    have key : ∀ s ≤ ℓ, z s = φ i ∨
        z s ∉ Set.range φ ∧ ∃ p, P p ∧ (∃ s' ≤ ℓ, z s = w p s') ∧ (i = p.1 ∨ i = p.2) := by
      intro s
      induction s with
      | zero => exact fun _ => Or.inl h0
      | succ s ih =>
        intro hsℓ
        have ih := ih (by omega)
        rcases hs s (by omega) with heq | hE'
        · rwa [← heq]
        · obtain ⟨-, q, hq, ⟨a, ha, hza⟩, b, hb, hzb⟩ := hE _ _ hE'
          -- `i` is an end of the walk `q`
          have hiq : i = q.1 ∨ i = q.2 := by
            rcases ih with hi | ⟨hran, p, hp, ⟨a', ha', hza'⟩, hip⟩
            · exact (hw q hq).eq_or_eq a ha i (hza ▸ hi)
            · obtain rfl : p = q := by
                by_contra hpq
                exact hran (hza' ▸ hdis p hp q hq hpq a' ha' a ha (hza' ▸ hza))
              exact hip
          by_cases hran : z (s + 1) ∈ Set.range φ
          · refine (hz (s + 1) hsℓ hran).imp id fun hj => ?_
            have hjq := (hw q hq).eq_or_eq b hb j (hzb ▸ hj)
            refine absurd ?_ hF
            rcases hiq with rfl | rfl <;> rcases hjq with rfl | rfl
            · exact absurd rfl hij
            · exact hq.2
            · exact hq.2.symm
            · exact absurd rfl hij
          · exact Or.inr ⟨hran, q, hq, ⟨b, hb, hzb⟩, hiq⟩
    rcases key ℓ le_rfl with h1 | ⟨h1, -⟩
    · exact hij (φ.injective (h1.symm.trans hℓ))
    · exact h1 ⟨j, hℓ.symm⟩

/-! ### The main result -/

/-- **Dense graphs code all small graphs.** For every `η > 0` there is a number `ℓ` such that the
following is true for all `m`. Let `G` be a graph and `S` a finite set of vertices that is large
enough and in which `G` has at least `#S ^ (1 + η)` edges. Then for every graph `F` on `m` vertices
there are `m` vertices `φ i` of `G` and a symmetric set `E` of edges of `G` in `S` such that `i` and
`j` are adjacent in `F` if and only if `φ i` and `φ j` are joined by `ℓ` steps in `E` that do not
meet any other `φ k`. -/
theorem exists_linked (η : ℝ) (hη : 0 < η) : ∃ ℓ : ℕ, ∀ m : ℕ, ∃ N : ℕ, ∀ {V : Type w}
    (G : SimpleGraph V) (S : Finset V), N ≤ S.card → (S.card : ℝ) ^ (1 + η) ≤ edges G S →
    ∀ F : SimpleGraph (Fin m), ∃ (φ : Fin m ↪ V) (E : V → V → Prop),
      (∀ u v, E u v → G.Adj u v ∧ u ∈ S ∧ v ∈ S) ∧ (∀ u v, E u v → E v u) ∧
      ∀ i j, i ≠ j → (F.Adj i j ↔ Linked (Set.range φ) E ℓ (φ i) (φ j)) := by
  classical
  obtain ⟨r, hr⟩ := exists_linkable.{w} hη
  refine ⟨2 * r + 2 * r, fun m => ?_⟩
  set ℓ := 2 * r + 2 * r
  set t := m + m ^ 2 * (ℓ + 1)
  obtain ⟨N, hN⟩ := hr t (4 * m * (t + 1 + 2) + 4)
  refine ⟨N, fun {V} G S₀ hNS hE F => ?_⟩
  obtain ⟨S, hSS₀, M, hM, hS⟩ := hN G S₀ hNS hE
  -- the graph of the linkable pairs
  let Γ : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ Linkable G S t (2 * r) x y
      symm := ⟨fun x y hxy => ⟨hxy.1.symm, fun Z hZ hy hx => (hxy.2 Z hZ hx hy).symm⟩⟩
      loopless := ⟨fun x hx => hx.1 rfl⟩ }
  have hM' : 4 * m * (t + 1 + 2) * M ^ 2 + 4 * M < #S := by
    refine lt_of_lt_of_le ?_ hM
    rw [add_mul]
    exact add_lt_add_of_le_of_lt (by gcongr; omega) (by nlinarith)
  obtain ⟨φ, hφS, hφ⟩ := exists_common Γ S m M (t + 1) hS hM'
  have hlink : ∀ i j, i ≠ j → Linkable G S t ℓ (φ i) (φ j) := by
    intro i j hij Z hZ hi hj
    -- one of the many common neighbours has not been removed
    obtain ⟨z, hz, hzZ⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt hZ (Nat.lt_of_succ_le (hφ i j hij)))
    rw [mem_filter] at hz
    exact (hz.2.1.2 Z hZ hzZ hi).symm.trans (hz.2.2.2 Z hZ hzZ hj)
  obtain ⟨E, hEG, hEs, hEF⟩ := exists_linked_of_linkable G S φ hlink le_rfl F
  exact ⟨φ, E, fun u v huv => ⟨(hEG u v huv).1, hSS₀ (hEG u v huv).2.1, hSS₀ (hEG u v huv).2.2⟩,
    hEs, hEF⟩

end P0153
