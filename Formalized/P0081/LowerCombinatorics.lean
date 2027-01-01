module

public import Formalized.P0081.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring

/-!
# P0081: the combinatorial part of the lower bound

Let `G` be a triangle-free graph with an independent set `A`, and let `H` be a triangle-free EPPA
witness for `G`. Every permutation of `A` extends to an automorphism of `H`. So the number `w_j` of
the vertices of `H` whose neighbours in `A` form a given set with `j` elements depends only on `j`.
If `G` has further vertices with a common neighbourhood `S` in `A`, then `w_j` is at least a certain
multiple of `w_{j + d}` for `j ≤ #A - #S`. Iterating this gives a lower bound for `w_0`, and hence
for the number of vertices of `H`.

The use of permutations of an independent set for lower bounds is due to E. Hrushovski (*Extending
partial isomorphisms of graphs*, Combinatorica 12 (1992), 411–416); see also Lemma 3.2 of D.
Bradley-Williams, P. J. Cameron, J. Hubička and M. Konečný, *EPPA numbers of graphs*, J. Combin.
Theory Ser. B 170 (2025), 203–224.

For `K_k`-free graphs, the graph `G` gets `k - 3` additional vertices, which are adjacent to each
other and to all other vertices, and only those vertices of `H` are counted that are adjacent to all
of these `k - 3` vertices.

* `P0081.Lower.graph`: the graph.
* `P0081.Lower.card_nbr_eq`: the numbers `w_j` are well defined.
* `P0081.Lower.step`: the inequality between `w_j` and `w_{j + d}`.
* `P0081.Lower.exists_weights`, `P0081.Lower.exists_recursion`: the result, stated without the
  vertices of the witness. Only the second one is used for the estimates in the file `Lower`.
-/

@[expose] public section

namespace P0081.Lower

open Finset

/-! ### Witnesses and embeddings -/

/-- The form in which witnesses are used: two families of vertices of `G` with the same adjacencies
are mapped to each other by an automorphism of `H`. -/
theorem exists_aut {V W ι : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {f : G ↪g H}
    (hf : IsWitness G H f) {u v : ι → V} (hu : Function.Injective u) (hv : Function.Injective v)
    (h : ∀ a b, G.Adj (u a) (u b) ↔ G.Adj (v a) (v b)) :
    ∃ θ : H ≃g H, ∀ a, θ (f (u a)) = f (v a) := by
  let e : Set.range u ≃ Set.range v :=
    (Equiv.ofInjective u hu).symm.trans (Equiv.ofInjective v hv)
  have he : ∀ a, e ⟨u a, a, rfl⟩ = ⟨v a, a, rfl⟩ := fun a => by
    have h₁ : (Equiv.ofInjective u hu).symm ⟨u a, a, rfl⟩ = a := Equiv.ofInjective_symm_apply hu a
    simp only [e, Equiv.trans_apply, h₁]
    rfl
  obtain ⟨θ, hθ⟩ := hf (Set.range u) (Set.range v) ⟨e, by
    rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
    rw [he, he]
    exact (h a b).symm⟩
  exact ⟨θ, fun a => by simpa [he] using hθ ⟨u a, a, rfl⟩⟩

/-- A witness for a graph is also a witness for every graph that embeds into it. -/
theorem hasWitness_of_embedding {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {k M : ℕ}
    (e : G ↪g G') (h : HasWitness k G' M) : HasWitness k G M := by
  obtain ⟨H, f, hH, hf⟩ := h
  refine ⟨H, f.comp e, hH, fun A B p => ?_⟩
  refine exists_aut hf (u := fun a : A => e a) (v := fun a : A => e (p a))
    (e.injective.comp Subtype.val_injective)
    (e.injective.comp (Subtype.val_injective.comp p.injective)) fun a b => ?_
  rw [e.map_adj_iff, e.map_adj_iff]
  exact (p.map_adj_iff (v := a) (w := b)).symm

/-! ### The graph -/

section Graph

variable {α β : Type*}

/-- The graph for the lower bound. Its vertices are the elements of an independent set `α`, of a
second independent set `β`, and of a clique with `q` elements. The vertex `b` of `β` is adjacent to
the elements of the set `T b` in `α`, and the vertices of the clique are adjacent to all others. -/
def graph (T : β → Finset α) (q : ℕ) : SimpleGraph (α ⊕ β ⊕ Fin q) where
  Adj
    | .inl _, .inl _ => False
    | .inl a, .inr (.inl b) => a ∈ T b
    | .inl _, .inr (.inr _) => True
    | .inr (.inl b), .inl a => a ∈ T b
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inl _ => True
    | .inr (.inr _), .inr (.inl _) => True
    | .inr (.inr c), .inr (.inr c') => c ≠ c'
  symm := ⟨by rintro (a | b | c) (a' | b' | c') h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (a | b | c) h <;> first | exact h | exact h rfl⟩

/-- The graph has a colouring with `q + 2` colours, and so it is `K_{q + 3}`-free. -/
theorem graph_cliqueFree (T : β → Finset α) (q : ℕ) : (graph T q).CliqueFree (q + 3) := by
  let C : (graph T q).Coloring (Option (Option (Fin q))) := SimpleGraph.Coloring.mk
    (Sum.elim (fun _ => none) (Sum.elim (fun _ => some none) fun c => some (some c))) (by
      rintro (a | b | c) (a' | b' | c') h <;> simp_all [graph])
  exact C.colorable.cliqueFree (by simp)

variable {T : β → Finset α} {q : ℕ} {W : Type*} {H : SimpleGraph W} {f : graph T q ↪g H}

/-- If `H` is `K_{q + 3}`-free, then it has no triangle whose vertices are adjacent to the clique of
`graph T q`. -/
theorem not_adj_of_cliqueFree (hH : H.CliqueFree (q + 3)) {x y z : W}
    (hx : ∀ c, H.Adj x (f (.inr (.inr c)))) (hy : ∀ c, H.Adj y (f (.inr (.inr c))))
    (hz : ∀ c, H.Adj z (f (.inr (.inr c)))) (hxy : H.Adj x y) (hxz : H.Adj x z) :
    ¬ H.Adj y z := by
  classical
  intro hyz
  let C : Finset W := univ.image fun c => f (.inr (.inr c))
  have hC : H.IsNClique q C := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [C, coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨c', rfl⟩ := hb
      rw [f.map_adj_iff]
      intro h
      exact hab (by rw [h])
    · rw [card_image_of_injective _ fun c c' h => by simpa using h, card_univ, Fintype.card_fin]
  refine hH _ (((hC.insert (a := z) ?_).insert (a := y) ?_).insert (a := x) ?_)
  · simpa [C] using hz
  · simpa [C, hyz] using hy
  · simpa [C, hxy, hxz] using hx

variable [Fintype α] [Fintype W]

open Classical in
/-- The set of the vertices of `H` that are adjacent to all vertices of the clique, and whose
neighbours in `α` are the elements of `Y`. -/
noncomputable def nbr (f : graph T q ↪g H) (Y : Finset α) : Finset W :=
  {x | (∀ c, H.Adj x (f (.inr (.inr c)))) ∧ ∀ a, H.Adj x (f (.inl a)) ↔ a ∈ Y}

theorem mem_nbr {Y : Finset α} {x : W} : x ∈ nbr f Y ↔
    (∀ c, H.Adj x (f (.inr (.inr c)))) ∧ ∀ a, H.Adj x (f (.inl a)) ↔ a ∈ Y := by
  simp [nbr]

/-- One half of `card_nbr_eq`. -/
theorem card_nbr_le (hf : IsWitness (graph T q) H f) {Y Y' : Finset α} (h : #Y = #Y') :
    #(nbr f Y) ≤ #(nbr f Y') := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h
  obtain ⟨θ, hθ⟩ := exists_aut hf (ι := α ⊕ Fin q)
    (u := Sum.elim .inl fun c => .inr (.inr c))
    (v := Sum.elim (fun a => .inl (σ a)) fun c => .inr (.inr c))
    (by rintro (a | c) (a' | c') h <;> simp_all)
    (by rintro (a | c) (a' | c') h <;> simp_all)
    (by rintro (a | c) (a' | c') <;> exact Iff.rfl)
  have hθ₁ : ∀ a, θ (f (.inl a)) = f (.inl (σ a)) := fun a => hθ (.inl a)
  have hθ₂ : ∀ c, θ (f (.inr (.inr c))) = f (.inr (.inr c)) := fun c => hθ (.inr c)
  refine card_le_card_of_injOn θ (fun x hx => ?_) θ.injective.injOn
  rw [mem_coe, mem_nbr] at hx ⊢
  refine ⟨fun c => ?_, fun a => ?_⟩
  · rw [← hθ₂, θ.map_adj_iff]
    exact hx.1 c
  · obtain ⟨a, rfl⟩ := σ.surjective a
    rw [← hθ₁, θ.map_adj_iff, hx.2 a, ← hσ]
    simp

/-- The number of the vertices of `H` that are adjacent to the clique and whose neighbours in `α`
form a given set depends only on the number of elements of this set. This corresponds to Lemma 3.1
of the paper on P0081. -/
theorem card_nbr_eq (hf : IsWitness (graph T q) H f) {Y Y' : Finset α} (h : #Y = #Y') :
    #(nbr f Y) = #(nbr f Y') :=
  (card_nbr_le hf h).antisymm (card_nbr_le hf h.symm)

/-- Suppose that `s` elements of `β` have the same neighbourhood `S` in `α`, and that `S` has `t`
elements, where `s ≤ t`. Let `w_j` be the number of elements of `nbr f J` for the sets `J` with `j`
elements. Then `(binom t d - binom (t - s) d) * w_{j + d} ≤ w_j` for `j ≤ #α - t`. This corresponds
to Lemma 3.2 of the paper on P0081, for a single `d`. Here `s` is given as the number of elements of
a set `S' ⊆ S`. -/
theorem step (hf : IsWitness (graph T q) H f) (hH : H.CliqueFree (q + 3)) {S S' J Y : Finset α}
    {d : ℕ} (hS' : S' ⊆ S) (b : S' → β) (hb : Function.Injective b) (hbT : ∀ a, T (b a) = S)
    (hJ : Disjoint J S) (hY : #Y = #J + d) :
    ((#S).choose d - (#S - #S').choose d) * #(nbr f Y) ≤ #(nbr f J) := by
  classical
  -- an automorphism that maps `S'` onto the given elements of `β` and fixes the rest of `α`
  obtain ⟨θ, hθ⟩ := exists_aut hf (ι := {a // a ∉ S} ⊕ S' ⊕ Fin q)
    (u := Sum.elim (fun a => .inl a.1) (Sum.elim (fun a => .inl a.1) fun c => .inr (.inr c)))
    (v := Sum.elim (fun a => .inl a.1) (Sum.elim (fun a => .inr (.inl (b a)))
      fun c => .inr (.inr c)))
    ((Sum.inl_injective.comp Subtype.val_injective).sumElim
      ((Sum.inl_injective.comp Subtype.val_injective).sumElim
        (Sum.inr_injective.comp Sum.inr_injective) fun _ _ => Sum.inl_ne_inr) (by
      rintro a (a' | c) h
      · exact a.2 (hS' ((Sum.inl_injective h : a.1 = a'.1) ▸ a'.2))
      · cases h))
    ((Sum.inl_injective.comp Subtype.val_injective).sumElim
      ((Sum.inr_injective.comp (Sum.inl_injective.comp hb)).sumElim
        (Sum.inr_injective.comp Sum.inr_injective) fun _ _ h =>
          Sum.inl_ne_inr (Sum.inr_injective h)) (by
      rintro a (a' | c) h <;> cases h))
    (by
      rintro (a | a | c) (a' | a' | c')
      · exact Iff.rfl
      · exact iff_of_false id fun h : a.1 ∈ T (b a') => a.2 (hbT a' ▸ h)
      · exact Iff.rfl
      · exact iff_of_false id fun h : a'.1 ∈ T (b a) => a'.2 (hbT a ▸ h)
      all_goals exact Iff.rfl)
  -- the subsets of `S` with `d` elements that meet `S'`
  let D : Finset (Finset α) := S.powersetCard d \ (S \ S').powersetCard d
  have hD : #D = (#S).choose d - (#S - #S').choose d := by
    rw [card_sdiff_of_subset (powersetCard_mono sdiff_subset), card_powersetCard,
      card_powersetCard, card_sdiff_of_subset hS']
  have hDS : ∀ X ∈ D, X ⊆ S ∧ #X = d ∧ ∃ a ∈ X, a ∈ S' := by
    intro X hX
    obtain ⟨h₁, h₂⟩ := mem_sdiff.1 hX
    obtain ⟨h₃, h₄⟩ := mem_powersetCard.1 h₁
    refine ⟨h₃, h₄, ?_⟩
    by_contra! h
    exact h₂ (mem_powersetCard.2 ⟨fun a ha => mem_sdiff.2 ⟨h₃ ha, h a ha⟩, h₄⟩)
  have hcard : ∀ X ∈ D, #(nbr f (J ∪ X)) = #(nbr f Y) := by
    intro X hX
    obtain ⟨h₁, h₂, -⟩ := hDS X hX
    refine card_nbr_eq hf ?_
    rw [card_union_of_disjoint (hJ.mono_right h₁), h₂, hY]
  have hdisj : (D : Set (Finset α)).PairwiseDisjoint fun X => nbr f (J ∪ X) := by
    intro X hX X' hX' hne
    refine disjoint_left.2 fun x hx hx' => hne ?_
    have h₁ := hJ.mono_right (hDS X hX).1
    have h₂ := hJ.mono_right (hDS X' hX').1
    have h₃ : J ∪ X = J ∪ X' := by
      ext a
      rw [← (mem_nbr.1 hx).2, ← (mem_nbr.1 hx').2]
    rw [← union_sdiff_cancel_left h₁, h₃, union_sdiff_cancel_left h₂]
  calc ((#S).choose d - (#S - #S').choose d) * #(nbr f Y)
      = ∑ X ∈ D, #(nbr f (J ∪ X)) := by rw [sum_congr rfl hcard, sum_const, hD, smul_eq_mul]
    _ = #(D.biUnion fun X => nbr f (J ∪ X)) := (card_biUnion hdisj).symm
    _ ≤ #(nbr f J) := by
      refine card_le_card_of_injOn θ (fun x hx => ?_) θ.injective.injOn
      obtain ⟨X, hX, hx⟩ := mem_biUnion.1 (mem_coe.1 hx)
      obtain ⟨hx₁, hx₂⟩ := mem_nbr.1 hx
      obtain ⟨hXS, -, l, hlX, hlS⟩ := hDS X hX
      have h₁ : ∀ c, H.Adj (θ x) (f (.inr (.inr c))) := fun c =>
        hθ (.inr (.inr c)) ▸ θ.map_adj_iff.2 (hx₁ c)
      refine mem_coe.2 (mem_nbr.2 ⟨h₁, fun a => ?_⟩)
      by_cases ha : a ∈ S
      · -- `θ x` has the neighbour `b l`, and so it is not adjacent to `a`
        refine iff_of_false ?_ fun h => disjoint_left.1 hJ h ha
        have h₂ : H.Adj (θ x) (f (.inr (.inl (b ⟨l, hlS⟩)))) :=
          hθ (.inr (.inl ⟨l, hlS⟩)) ▸ θ.map_adj_iff.2 ((hx₂ l).2 (mem_union_right _ hlX))
        have h₃ : H.Adj (f (.inr (.inl (b ⟨l, hlS⟩)))) (f (.inl a)) :=
          f.map_adj_iff.2 (show a ∈ T (b ⟨l, hlS⟩) from (hbT _).symm ▸ ha)
        exact fun h => not_adj_of_cliqueFree (y := f (.inr (.inl (b ⟨l, hlS⟩))))
          (z := f (.inl a)) hH h₁ (fun c => f.map_adj_iff.2 trivial)
          (fun c => f.map_adj_iff.2 trivial) h₂ h h₃
      · have h₂ : θ (f (.inl a)) = f (.inl a) := hθ (.inl ⟨a, ha⟩)
        rw [← h₂, θ.map_adj_iff, hx₂ a, mem_union]
        exact or_iff_left fun h => ha (hXS h)

end Graph

/-! ### The result without the vertices of the witness -/

/-- At least the proportion `s / t` of the subsets with `d ≥ 1` elements of a set with `t` elements
meets a given subset with `s` elements. -/
theorem mul_choose_le {s t d : ℕ} (hst : s ≤ t) (hd : 1 ≤ d) :
    s * t.choose d ≤ t * (t.choose d - (t - s).choose d) := by
  have key : t * (t - s).choose d ≤ (t - s) * t.choose d := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
    obtain ⟨u, hu⟩ : ∃ u, t - s = u := ⟨_, rfl⟩
    have hut : u ≤ t := hu ▸ Nat.sub_le t s
    rw [hu]
    rcases u with - | u
    · simp
    obtain ⟨w, rfl⟩ : ∃ w, t = w + 1 := ⟨t - 1, by omega⟩
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.add_one_pos d)
    calc (w + 1) * (u + 1).choose (d + 1) * (d + 1)
        = (w + 1) * ((u + 1) * u.choose d) := by rw [Nat.add_one_mul_choose_eq, mul_assoc]
      _ ≤ (w + 1) * ((u + 1) * w.choose d) := by gcongr; omega
      _ = (u + 1) * (w + 1).choose (d + 1) * (d + 1) := by
        rw [mul_assoc (u + 1), ← Nat.add_one_mul_choose_eq]; ring
  rw [Nat.mul_sub]
  refine Nat.le_sub_of_add_le ?_
  calc s * t.choose d + t * (t - s).choose d
      ≤ s * t.choose d + (t - s) * t.choose d := by gcongr
    _ = t * t.choose d := by rw [← add_mul, Nat.add_sub_cancel' hst]

theorem card_filter_le_val {m h : ℕ} : #{a : Fin m | h ≤ (a : ℕ)} = m - h := by
  have h₁ := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun a => (a : ℕ) < h)
  simp only [not_lt, Fin.card_filter_val_lt, card_univ, Fintype.card_fin] at h₁
  omega

/-- Let `k ≥ 3`, let `1 ≤ s i ≤ t i ≤ m` for all `i`, let `t 0 = m`, and let `n` be at least the sum
of `m`, of the numbers `s i` with `i < r`, and of `k - 3`. Then there is a `K_k`-free graph with `n`
vertices that has the following property. If it has a `K_k`-free EPPA witness with `M` vertices,
then there are numbers `v 0, …, v m` such that `v 0 ≥ 1`, `v m ≤ M`, and `v h` is at least a certain
multiple of `v (h - d)` whenever `t i ≤ h` for some `i < r`.

In the graph, the `i`-th set of `s i` vertices is adjacent to the first `t i` elements of an
independent set with `m` elements. In the notation of the paper on P0081, `v h` is `w_{m - h}`. -/
theorem exists_weights {k n m r : ℕ} (hk : 3 ≤ k) (hr : 0 < r) {s t : ℕ → ℕ} (hs : ∀ i, 1 ≤ s i)
    (hst : ∀ i, s i ≤ t i) (htm : ∀ i, t i ≤ m) (ht₀ : t 0 = m)
    (hn : m + ∑ i ∈ range r, s i + (k - 3) ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ ∀ M, HasWitness k G M →
      ∃ v : ℕ → ℕ, 1 ≤ v 0 ∧ v m ≤ M ∧ ∀ i < r, ∀ h d, t i ≤ h → h ≤ m → d ≤ h →
        ((t i).choose d - (t i - s i).choose d) * v (h - d) ≤ v h := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at hn
  let T : (Σ i : Fin r, Fin (s i)) → Finset (Fin m) := fun b => {a | (a : ℕ) < t b.1}
  have : Nonempty (Fin m ⊕ (Σ i : Fin r, Fin (s i)) ⊕ Fin q) :=
    ⟨.inl ⟨0, ht₀ ▸ (hs 0).trans (hst 0)⟩⟩
  obtain ⟨g⟩ : Nonempty (Fin m ⊕ (Σ i : Fin r, Fin (s i)) ⊕ Fin q ↪ Fin n) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Finset.sum_range] at hn
    simpa [add_assoc] using hn
  -- the vertices outside the image of `g` are isolated
  refine ⟨(graph T q).map g, SimpleGraph.cliqueFree_map_iff.2 (graph_cliqueFree T q),
    fun M hM => ?_⟩
  obtain ⟨H, f, hH, hf⟩ := hasWitness_of_embedding (SimpleGraph.Embedding.map g _) hM
  refine ⟨fun h => #(nbr f {a | h ≤ (a : ℕ)}), ?_, ?_, fun i hi h d hth hhm hdh => ?_⟩
  · refine card_pos.2 ⟨f (.inr (.inl ⟨⟨0, hr⟩, ⟨0, hs 0⟩⟩)), mem_nbr.2 ⟨fun c => ?_, fun a => ?_⟩⟩
    · exact f.map_adj_iff.2 trivial
    · refine f.map_adj_iff.trans (iff_of_true ?_ (by simp))
      change a ∈ T _
      simp [T, ht₀]
  · exact (card_le_univ _).trans_eq (Fintype.card_fin M)
  · have hS : #{a : Fin m | (a : ℕ) < t i} = t i := by
      rw [Fin.card_filter_val_lt, min_eq_right (htm i)]
    have hS' : #{a : Fin m | (a : ℕ) < s i} = s i := by
      rw [Fin.card_filter_val_lt, min_eq_right ((hst i).trans (htm i))]
    have key := step hf hH (S := {a : Fin m | (a : ℕ) < t i}) (S' := {a : Fin m | (a : ℕ) < s i})
      (J := {a : Fin m | h ≤ (a : ℕ)}) (Y := {a : Fin m | h - d ≤ (a : ℕ)}) (d := d)
      (fun a ha => by simp only [mem_filter, mem_univ, true_and] at ha ⊢; have := hst i; omega)
      (fun a => ⟨⟨i, hi⟩, ⟨a.1, (mem_filter.1 a.2).2⟩⟩)
      (fun a a' h => by
        simp only [Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h
        exact Subtype.ext (Fin.ext h))
      (fun a => rfl)
      (disjoint_left.2 fun a ha ha' => by
        simp only [mem_filter, mem_univ, true_and] at ha ha'; omega)
      (by rw [card_filter_le_val, card_filter_le_val]; omega)
    rwa [hS, hS'] at key

/-- The form of `exists_weights` that is used for the estimates. The `i`-th set of new vertices has
`t i / L + 1` elements (the quotient is rounded down). So it contains at least one vertex for every
`L` elements of its neighbourhood, and the inequality between `v h` and `v (h - d)` has the factor
`L` instead of a difference of binomial coefficients. -/
theorem exists_recursion {k n m r L : ℕ} (hk : 3 ≤ k) (hr : 0 < r) (hL : 2 ≤ L) {t : ℕ → ℕ}
    (ht : ∀ i, 1 ≤ t i) (htm : ∀ i, t i ≤ m) (ht₀ : t 0 = m)
    (hn : m + ∑ i ∈ range r, (t i / L + 1) + (k - 3) ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ ∀ M, HasWitness k G M →
      ∃ v : ℕ → ℕ, 1 ≤ v 0 ∧ v m ≤ M ∧ ∀ i < r, ∀ h d, t i ≤ h → h ≤ m → 1 ≤ d →
        (t i).choose d * v (h - d) ≤ L * v h := by
  have hst : ∀ i, t i / L + 1 ≤ t i := fun i => Nat.div_lt_self (ht i) hL
  obtain ⟨G, hG, h⟩ := exists_weights hk hr (fun i => Nat.le_add_left 1 _) hst htm ht₀ hn
  refine ⟨G, hG, fun M hM => ?_⟩
  obtain ⟨v, hv₀, hvm, hv⟩ := h M hM
  refine ⟨v, hv₀, hvm, fun i hi h d hth hhm hd => ?_⟩
  rcases lt_or_ge h d with hhd | hdh
  · rw [Nat.choose_eq_zero_of_lt (hth.trans_lt hhd), zero_mul]
    exact Nat.zero_le _
  have h₁ := hv i hi h d hth hhm hdh
  have h₂ := mul_choose_le (hst i) hd
  have h₃ : t i ≤ L * (t i / L + 1) := (Nat.lt_mul_div_succ (t i) (by omega)).le
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.add_one_pos (t i / L))
  calc (t i / L + 1) * ((t i).choose d * v (h - d))
      = (t i / L + 1) * (t i).choose d * v (h - d) := (mul_assoc _ _ _).symm
    _ ≤ t i * ((t i).choose d - (t i - (t i / L + 1)).choose d) * v (h - d) := by gcongr
    _ = t i * (((t i).choose d - (t i - (t i / L + 1)).choose d) * v (h - d)) := mul_assoc _ _ _
    _ ≤ L * (t i / L + 1) * v h := by gcongr
    _ = (t i / L + 1) * (L * v h) := by ring

end P0081.Lower
