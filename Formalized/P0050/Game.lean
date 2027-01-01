module

public import Formalized.P0050.Potential
public import TauCeti.ModelTheory.Complexity

/-!
# P0050: a back-and-forth argument

Let `G` be a graph with the properties `P0050.IsFamily`. This file compares tuples of vertices of
`G` by a finite Ehrenfeucht–Fraïssé game in which both boards are the graph `G`. The result is that
two tuples satisfy the same formulas of quantifier rank at most `k` if they correspond to each other
in a position of the game that is strong enough and not too large.

* `P0050.Good G idx D r S`: the finite set `S` of pairs of vertices is a position of the game. It is
  an isomorphism between two finite induced subgraphs of `G` that fixes all vertices of index less
  than `D`, and its domain and its range are `r`-strong in the sense of `P0050.Strong`.
* `P0050.Good.forth`, `P0050.Good.back`: a position of strength `2 * s + 1` can be extended to any
  given vertex on one of the two boards. The new position has strength `s`, and it has at most
  `s + 1` pairs more.
* `P0050.Good.realize_iff`: corresponding tuples in a position of strength `2 ^ k - 1` satisfy the
  same formulas of quantifier rank at most `k`.

In these statements, `K` is the set of all vertices of index less than `D`. Every position contains
the pairs `(x, x)` for `x` in `K`. So the condition `S.card + t ≤ K.card + D` says that the position
`S` has at most `D - t` other pairs. It guarantees that a vertex of index at least `D`, which has at
least `D` neighbours, still has a neighbour that does not occur in the position.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0050

open scoped Classical

variable {M : Type*} {G : SimpleGraph M} {idx : M → ℕ} {C K : Finset M} {S : Finset (M × M)}
  {x x' y y' : M} {D r s t : ℕ}

/-! ### Positions -/

/-- A position of the game. A pair `p` in `S` means that the vertex `p.1` of the left board
corresponds to the vertex `p.2` of the right board. The pairs form an isomorphism between two finite
induced subgraphs of `G` that fixes all vertices of index less than `D`, and the domain and the
range are `r`-strong. -/
structure Good (G : SimpleGraph M) (idx : M → ℕ) (D r : ℕ) (S : Finset (M × M)) : Prop where
  /-- The pairs form an injective partial map. -/
  eq_iff : ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 ↔ p.2 = q.2)
  /-- The partial map preserves edges and non-edges. -/
  adj_iff : ∀ p ∈ S, ∀ q ∈ S, (G.Adj p.1 q.1 ↔ G.Adj p.2 q.2)
  /-- The vertices of index less than `D` are fixed. -/
  diag : ∀ x, idx x < D → (x, x) ∈ S
  /-- The domain is strong. -/
  strong_fst : Strong G r (S.image Prod.fst)
  /-- The range is strong. -/
  strong_snd : Strong G r (S.image Prod.snd)

/-- A position of strength `r` is also a position of every smaller strength. -/
theorem Good.mono (hS : Good G idx D r S) (hs : s ≤ r) : Good G idx D s S :=
  ⟨hS.eq_iff, hS.adj_iff, hS.diag, hS.strong_fst.mono hs, hS.strong_snd.mono hs⟩

/-- The two boards can be exchanged. -/
theorem Good.swap (hS : Good G idx D r S) : Good G idx D r (S.image Prod.swap) where
  eq_iff := by
    simp only [Finset.forall_mem_image]
    exact fun p hp q hq => (hS.eq_iff p hp q hq).symm
  adj_iff := by
    simp only [Finset.forall_mem_image]
    exact fun p hp q hq => (hS.adj_iff p hp q hq).symm
  diag x hx := Finset.mem_image.2 ⟨_, hS.diag x hx, rfl⟩
  strong_fst := by
    rw [Finset.image_image]
    exact hS.strong_snd
  strong_snd := by
    rw [Finset.image_image]
    exact hS.strong_fst

/-- A position has at least as many pairs as there are vertices of index less than `D`. -/
theorem Good.card_le (hS : Good G idx D r S) (hK : ∀ x, x ∈ K ↔ idx x < D) : K.card ≤ S.card :=
  Finset.card_le_card_of_injOn (fun x => (x, x)) (fun x hx => hS.diag x ((hK x).1 hx))
    fun _ _ _ _ h => congrArg Prod.fst h

/-- The vertices of index less than `D` correspond only to themselves. So one of two corresponding
vertices has index less than `D` if and only if the other one has. -/
theorem Good.idx_lt_iff (hS : Good G idx D r S) (hx : (x, x') ∈ S) : idx x < D ↔ idx x' < D := by
  constructor
  · intro h
    have h₁ : x' = x := (hS.eq_iff _ hx _ (hS.diag x h)).1 rfl
    rwa [h₁]
  · intro h
    have h₁ : x = x' := (hS.eq_iff _ hx _ (hS.diag x' h)).2 rfl
    rwa [h₁]

/-- Adding a pair of new vertices with corresponding neighbours to a position. -/
protected theorem Good.insert (hS : Good G idx D s S) (hx : x ∉ S.image Prod.fst)
    (hx' : x' ∉ S.image Prod.snd) (hadj : ∀ p ∈ S, (G.Adj p.1 x ↔ G.Adj p.2 x'))
    (h₁ : Strong G r (insert x (S.image Prod.fst)))
    (h₂ : Strong G r (insert x' (S.image Prod.snd))) : Good G idx D r (insert (x, x') S) where
  eq_iff := by
    have h₃ (p) (hp : p ∈ S) : p.1 ≠ x := fun h => hx (Finset.mem_image.2 ⟨p, hp, h⟩)
    have h₄ (p) (hp : p ∈ S) : p.2 ≠ x' := fun h => hx' (Finset.mem_image.2 ⟨p, hp, h⟩)
    refine (Finset.forall_mem_insert _ _ _).2 ⟨(Finset.forall_mem_insert _ _ _).2 ⟨?_, ?_⟩,
      fun p hp => (Finset.forall_mem_insert _ _ _).2 ⟨?_, hS.eq_iff p hp⟩⟩
    · exact iff_of_true rfl rfl
    · exact fun q hq => iff_of_false (h₃ q hq).symm (h₄ q hq).symm
    · exact iff_of_false (h₃ p hp) (h₄ p hp)
  adj_iff := by
    refine (Finset.forall_mem_insert _ _ _).2 ⟨(Finset.forall_mem_insert _ _ _).2 ⟨?_, ?_⟩,
      fun p hp => (Finset.forall_mem_insert _ _ _).2 ⟨hadj p hp, hS.adj_iff p hp⟩⟩
    · exact iff_of_false G.irrefl G.irrefl
    · exact fun q hq => by rw [G.adj_comm, hadj q hq, G.adj_comm]
  diag y hy := Finset.mem_insert_of_mem (hS.diag y hy)
  strong_fst := by rwa [Finset.image_insert]
  strong_snd := by rwa [Finset.image_insert]

/-- Let `y` and `y'` be corresponding vertices, and let `x` and `x'` be new neighbours of `y` and of
`y'`. Then `(x, x')` can be added to the position, because `y` is the only neighbour of `x` in the
domain, and `y'` is the only neighbour of `x'` in the range. This costs one degree of strength. -/
theorem Good.attach (hS : Good G idx D (r + 1) S) (hy : (y, y') ∈ S) (hx : x ∉ S.image Prod.fst)
    (hx' : x' ∉ S.image Prod.snd) (hyx : G.Adj y x) (hyx' : G.Adj y' x') :
    Good G idx D r (insert (x, x') S) := by
  obtain ⟨h₁, h₂⟩ := hS.strong_fst.attach hx (Finset.mem_image_of_mem Prod.fst hy) hyx
  obtain ⟨h₃, h₄⟩ := hS.strong_snd.attach hx' (Finset.mem_image_of_mem Prod.snd hy) hyx'
  refine hS.insert hx hx' (fun p hp => ⟨fun h => ?_, fun h => ?_⟩) h₂ h₄
  · have h₅ : p.2 = y' := (hS.eq_iff p hp _ hy).1 (h₁ _ (Finset.mem_image_of_mem _ hp) h)
    rwa [h₅]
  · have h₅ : p.1 = y := (hS.eq_iff p hp _ hy).2 (h₃ _ (Finset.mem_image_of_mem _ hp) h)
    rwa [h₅]

/-! ### Forth and back -/

/-- As long as the position is small, a vertex of index at least `D` has a neighbour that does not
occur in the position. -/
theorem Good.exists_new (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hS : Good G idx D r S) (hD : D ≤ idx y') (hc : S.card < K.card + D) :
    ∃ x', G.Adj y' x' ∧ x' ∉ S.image Prod.snd := by
  have hKS : K ⊆ S.image Prod.snd := fun x hx =>
    Finset.mem_image.2 ⟨_, hS.diag x ((hK x).1 hx), rfl⟩
  have h₁ := Finset.card_sdiff_add_card_eq_card hKS
  have h₂ : (S.image Prod.snd).card ≤ S.card := Finset.card_image_le
  obtain ⟨x', hx', h₃⟩ := h.exists_adj y' (S.image Prod.snd \ K) (by omega)
  refine ⟨x', hx', fun h₄ => h₃ (Finset.mem_sdiff.2 ⟨h₄, fun h₅ => ?_⟩)⟩
  have h₆ := (hK x').1 h₅
  have h₇ := h.idx_eq hx'
  omega

/-- A path of `t` new vertices that starts in the domain is copied to the other board. This costs
`t` degrees of strength. -/
theorem Good.follow (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D) (hy : (y, y') ∈ S)
    (hr : Reach G (S.image Prod.fst) y t x C) :
    ∀ r, Good G idx D (r + t) S → S.card + t ≤ K.card + D →
      ∃ S' x', S ⊆ S' ∧ (x, x') ∈ S' ∧ Good G idx D r S' ∧ S'.image Prod.fst = C ∧
        S'.card ≤ S.card + t := by
  induction hr with
  | zero => exact fun r hS _ => ⟨S, y', subset_rfl, hy, hS, rfl, le_rfl⟩
  | @succ t x x₁ C _ hadj hx₁ ih =>
    intro r hS hc
    obtain ⟨S', x', h₁, h₂, h₃, h₄, h₅⟩ := ih (r + 1) (hS.mono (by omega)) (by omega)
    have h₆ : x₁ ∉ S'.image Prod.fst := h₄ ▸ hx₁
    have h₇ : ¬ idx x₁ < D := fun h' => h₆ (Finset.mem_image.2 ⟨_, h₃.diag x₁ h', rfl⟩)
    have h₈ : ¬ idx x' < D := fun h' =>
      h₇ ((h.idx_eq hadj).symm.trans_lt ((h₃.idx_lt_iff h₂).2 h'))
    obtain ⟨x₁', h₉, h₁₀⟩ := Good.exists_new h hK h₃ (not_lt.1 h₈) (by omega)
    refine ⟨insert (x₁, x₁') S', x₁', h₁.trans (Finset.subset_insert _ _),
      Finset.mem_insert_self _ _, h₃.attach h₂ h₆ h₁₀ hadj h₉, by rw [Finset.image_insert, h₄], ?_⟩
    have := Finset.card_insert_le (x₁, x₁') S'
    omega

/-- **Forth.** For every vertex `x` of the left board, a position can be extended to a position that
contains `x` in its domain. There are three cases. If `x` already belongs to the domain, there is
nothing to do. If `x` is reached from the domain by a path of at most `s + 1` new vertices, we copy
this path. Otherwise `x` is free, and we choose for `x'` a vertex whose index is larger than all
indices that occur in the range. -/
theorem Good.forth (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hS : Good G idx D (2 * s + 1) S) (hc : S.card + (s + 1) ≤ K.card + D) (x : M) :
    ∃ S' x', S ⊆ S' ∧ (x, x') ∈ S' ∧ Good G idx D s S' ∧ S'.card ≤ S.card + (s + 1) := by
  have hsD : s + 1 ≤ D := by
    have := hS.card_le hK
    omega
  have hS' : Good G idx D s S := hS.mono (by omega)
  by_cases hx : x ∈ S.image Prod.fst
  · obtain ⟨⟨_, x'⟩, hp, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨S, x', subset_rfl, hp, hS', by omega⟩
  by_cases hr : ∃ y ∈ S.image Prod.fst, ∃ t ≤ s + 1, ∃ C, Reach G (S.image Prod.fst) y t x C
  · obtain ⟨y, hy, t, ht, C, hr⟩ := hr
    obtain ⟨⟨_, y'⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨S', x', h₁, h₂, h₃, -, h₄⟩ :=
      Good.follow h hK hp hr s (hS.mono (by omega)) (by omega)
    exact ⟨S', x', h₁, h₂, h₃, by omega⟩
  push Not at hr
  obtain ⟨x', hx'⟩ := h.exists_idx ((S.image Prod.snd).sup idx + 1)
  have h₀ (z) (hz : z ∈ S.image Prod.snd) : idx z < idx x' := by
    have := Finset.le_sup (f := idx) hz
    omega
  have hx₀ : x' ∉ S.image Prod.snd := fun h' => (h₀ x' h').false
  obtain ⟨h₁, h₂⟩ := h.free hS'.strong_fst
    (fun z hz => Finset.mem_image.2 ⟨_, hS.diag z hz, rfl⟩) hsD hx hr
  obtain ⟨h₃, h₄⟩ := h.free hS'.strong_snd
    (fun z hz => Finset.mem_image.2 ⟨_, hS.diag z hz, rfl⟩) hsD hx₀
    fun y hy t _ C hC => (h₀ y hy).ne' (h.idx_eq_of_reach hC)
  refine ⟨insert (x, x') S, x', Finset.subset_insert _ _, Finset.mem_insert_self _ _,
    hS'.insert hx hx₀ (fun p hp => iff_of_false (h₁ _ (Finset.mem_image_of_mem _ hp))
      (h₃ _ (Finset.mem_image_of_mem _ hp))) h₂ h₄, ?_⟩
  have := Finset.card_insert_le (x, x') S
  omega

/-- **Back.** For every vertex `x'` of the right board, a position can be extended to a position
that contains `x'` in its range. This is `P0050.Good.forth` with the boards exchanged. -/
theorem Good.back (h : IsFamily G idx) (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hS : Good G idx D (2 * s + 1) S) (hc : S.card + (s + 1) ≤ K.card + D) (x' : M) :
    ∃ S' x, S ⊆ S' ∧ (x, x') ∈ S' ∧ Good G idx D s S' ∧ S'.card ≤ S.card + (s + 1) := by
  have hcard (S : Finset (M × M)) : (S.image Prod.swap).card = S.card :=
    Finset.card_image_of_injective S Prod.swap_injective
  obtain ⟨S', x, h₁, h₂, h₃, h₄⟩ := Good.forth h hK hS.swap (by rwa [hcard]) x'
  refine ⟨S'.image Prod.swap, x, fun p hp => Finset.mem_image.2
    ⟨p.swap, h₁ (Finset.mem_image_of_mem _ hp), p.swap_swap⟩,
    Finset.mem_image.2 ⟨_, h₂, rfl⟩, h₃.swap, ?_⟩
  rwa [hcard, ← hcard S]

/-! ### Formulas -/

/-- **Corresponding tuples in a position satisfy the same formulas of quantifier rank at most `k`**,
if the position has strength `2 ^ k - 1` and there is room for `2 ^ k - 1` further pairs. For a
quantifier we extend the position by one of the two theorems above; this takes `2 ^ (k - 1)` of the
further pairs and leaves a position of strength `2 ^ (k - 1) - 1`. -/
theorem Good.realize_iff [Language.graph.Structure M] (h : IsFamily G idx)
    (hK : ∀ x, x ∈ K ↔ idx x < D)
    (hG : ∀ xs : Fin 2 → M, Structure.RelMap adj xs ↔ G.Adj (xs 0) (xs 1)) {α : Type*} {n : ℕ}
    (φ : Language.graph.BoundedFormula α n) :
    ∀ {k : ℕ}, φ.foRank ≤ k → ∀ {S : Finset (M × M)}, Good G idx D (2 ^ k - 1) S →
      S.card + (2 ^ k - 1) ≤ K.card + D → ∀ {v v' : α → M} {xs xs' : Fin n → M},
        (∀ a, (v a, v' a) ∈ S) → (∀ i, (xs i, xs' i) ∈ S) →
          (φ.Realize v xs ↔ φ.Realize v' xs') := by
  -- The only terms are the variables.
  have mem {S : Finset (M × M)} {n : ℕ} {v v' : α → M} {xs xs' : Fin n → M}
      (hv : ∀ a, (v a, v' a) ∈ S) (hx : ∀ i, (xs i, xs' i) ∈ S)
      (τ : Language.graph.Term (α ⊕ Fin n)) :
      (τ.realize (Sum.elim v xs), τ.realize (Sum.elim v' xs')) ∈ S := by
    cases τ with
    | var s => exact s.rec hv hx
    | func f => exact f.elim
  induction φ with
  | falsum =>
    intros
    rfl
  | equal τ₁ τ₂ =>
    intro k _ S hS _ v v' xs xs' hv hx
    exact hS.eq_iff _ (mem hv hx τ₁) _ (mem hv hx τ₂)
  | rel ρ τ =>
    intro k _ S hS _ v v' xs xs' hv hx
    cases ρ with
    | adj =>
      exact (hG fun i => (τ i).realize (Sum.elim v xs)).trans
        ((hS.adj_iff _ (mem hv hx (τ 0)) _ (mem hv hx (τ 1))).trans
          (hG fun i => (τ i).realize (Sum.elim v' xs')).symm)
  | imp φ ψ ih₁ ih₂ =>
    intro k hk S hS hc v v' xs xs' hv hx
    rw [BoundedFormula.foRank_imp] at hk
    exact imp_congr (ih₁ ((le_max_left _ _).trans hk) hS hc hv hx)
      (ih₂ ((le_max_right _ _).trans hk) hS hc hv hx)
  | all φ ih =>
    intro k hk S hS hc v v' xs xs' hv hx
    rw [BoundedFormula.foRank_all] at hk
    obtain _ | k := k
    · omega
    have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
    have hS' : Good G idx D (2 * (2 ^ k - 1) + 1) S := hS.mono (by omega)
    have key {S' : Finset (M × M)} {x x' : M} (h₁ : S ⊆ S') (h₂ : (x, x') ∈ S')
        (h₃ : Good G idx D (2 ^ k - 1) S') (h₄ : S'.card ≤ S.card + (2 ^ k - 1 + 1)) :
        φ.Realize v (Fin.snoc xs x) ↔ φ.Realize v' (Fin.snoc xs' x') := by
      refine ih (by omega) h₃ (by omega) (fun a => h₁ (hv a)) (Fin.lastCases ?_ fun i => ?_)
      · simpa using h₂
      · simpa using h₁ (hx i)
    simp only [BoundedFormula.realize_all]
    refine ⟨fun H x' => ?_, fun H x => ?_⟩
    · obtain ⟨S', x, h₁, h₂, h₃, h₄⟩ := Good.back h hK hS' (by omega) x'
      exact (key h₁ h₂ h₃ h₄).1 (H x)
    · obtain ⟨S', x', h₁, h₂, h₃, h₄⟩ := Good.forth h hK hS' (by omega) x
      exact (key h₁ h₂ h₃ h₄).2 (H x')

end P0050
