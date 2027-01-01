module

public import Formalized.P0153.Wide
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.ExtremalGraphTheory.RegularGirth

/-!
# P0153: the number `ε` cannot be omitted

Let `C` be a monadically dependent class of structures in a finite relational language. By
`P0153.answer`, for all `k` and `q` and every `ε > 0` there is a constant `c` such that at most
`c * |A| ^ (k + ε)` types over `A` of quantifier rank `q` are realized by `k`-tuples in `M`, for all
`M ∈ C` and all finite nonempty sets `A ⊆ M`. This file shows that the number `ε` cannot be omitted:

* `P0153.exists_class_without_bound`: there is a monadically dependent class of finite graphs for
  which this is false with `ε = 0`, for all `k ≥ 1` and all `q`.

This is well known; compare J. Dreier, N. Mählmann, R. McCarty, M. Pilipczuk and S. Toruńczyk,
*Neighborhood complexity and radius-1 merge-width in monadically dependent graph classes*, preprint,
2026, arXiv:2607.10941v1, footnote 1. The example is also described in the introduction of the
paper *Monadically dependent classes have few types over finite sets*.

## The example

For every number `d` we take a finite regular graph of degree `d + 2` that has no cycle of length
less than `d + 3`. It exists by a theorem of P. Erdős and H. Sachs, which is proved in PaperLib
(`SimpleGraph.exists_erdos_sachs`). We subdivide every edge of this graph once
(`P0153.subdivision`). The new graphs form the class `C`.

* *There are many types.* Let `A` be the set of the old vertices. The new vertices have different
  neighbours in `A`, and their number is `(d + 2) / 2 * |A|`. So there are at least
  `((d + 2) / 2 * |A|) ^ k` types of `k`-tuples over `A`
  (`P0153.card_edgeSet_pow_le_ncard_types`).
* *The class is monadically dependent.* The subdivided graphs have no short cycles if `d` is large
  (`P0153.noShortDetour_subdivision`), and we can use `Formalized.P0153.Wide`. For small `d` there
  are only finitely many graphs, and they are finite.

The paper takes all finite graphs whose maximum degree is at most their girth instead of one graph
for every `d`, and it uses that these graphs form a nowhere dense class and that nowhere dense
classes are monadically dependent.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace P0153

variable {V E : Type*}

/-! ### Subdivision of all edges -/

/-- The graph that arises from `G` if we subdivide every edge once. Its vertices are the vertices
and the edges of `G`, and a vertex is adjacent to the edges that contain it. -/
def subdivision (G : SimpleGraph V) : SimpleGraph (V ⊕ G.edgeSet) where
  Adj
    | .inl v, .inr e => v ∈ e.1
    | .inr e, .inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨by rintro (v | e) (w | f) h <;> exact h⟩
  loopless := ⟨by rintro (v | e) h <;> exact h⟩

/-- In a graph without cycles of length at most `n + 1`, the two ends of an edge have distance
greater than `n` when we delete this edge. -/
theorem not_within_deleteEdges {G : SimpleGraph V} {n : ℕ} (hG : (n + 1 : ℕ) < G.egirth) {x y : V}
    (h : G.Adj x y) : ¬ Within (G.deleteEdges {s(x, y)}) n x y := by
  classical
  rintro ⟨p, hp⟩
  have hle : G.deleteEdges {s(x, y)} ≤ G := G.deleteEdges_le _
  have hq : (SimpleGraph.Walk.cons h.symm (p.bypass.mapLe hle)).IsCycle := by
    refine (SimpleGraph.Walk.cons_isCycle_iff _ _).2
      ⟨(SimpleGraph.Walk.isPath_mapLe hle).2 p.bypass_isPath, fun h1 => ?_⟩
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at h1
    have h2 := p.bypass.edges_subset_edgeSet h1
    simp [Sym2.eq_swap] at h2
  have h1 := hq.egirth_le_length
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe] at h1
  have h2 := p.length_bypass_le_length
  have h3 : ((n + 1 : ℕ) : ℕ∞) < (p.bypass.length + 1 : ℕ) := hG.trans_le h1
  have h4 := Nat.cast_lt.1 h3
  omega

/-- A walk between two old vertices in a graph like the subdivision gives a walk in the old graph
that is not longer. -/
theorem within_of_walk {S : SimpleGraph (V ⊕ E)} {G : SimpleGraph V}
    (h0 : ∀ x y, ¬ S.Adj (.inl x) (.inl y)) (h1 : ∀ e f, ¬ S.Adj (.inr e) (.inr f))
    (h : ∀ x y e, x ≠ y → S.Adj (.inl x) (.inr e) → S.Adj (.inr e) (.inl y) → G.Adj x y) {y : V} :
    ∀ {x : V} (p : S.Walk (.inl x) (.inl y)), Within G p.length x y
  | _, .nil => .refl _ _
  | _, .cons (v := .inl _) h2 _ => absurd h2 (h0 _ _)
  | _, .cons (v := .inr _) _ (.cons (v := .inr _) h3 _) => absurd h3 (h1 _ _)
  | x, .cons (v := .inr e) h2 (.cons (v := .inl z) h3 p) => by
    have ih := within_of_walk h0 h1 h p
    simp only [SimpleGraph.Walk.length_cons]
    by_cases hz : x = z
    · subst hz
      exact ih.mono (by omega)
    · exact ((Within.of_adj (h _ _ _ hz h2 h3)).trans ih).mono (by omega)

/-- If `G` has no cycle of length at most `g + 4`, then the subdivision of `G` has no short cycles
in the sense of `P0153.NoShortDetour`. -/
theorem noShortDetour_subdivision {G : SimpleGraph V} {g : ℕ} (hG : (g + 4 : ℕ) < G.egirth) :
    NoShortDetour (subdivision G) g := by
  -- the two ends of an edge of the subdivision that are old vertices
  have key {x y : V} {e : G.edgeSet} (hxy : x ≠ y) (hx : x ∈ e.1) (hy : y ∈ e.1) :
      e.1 = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩
  rintro (v | e) (x | e₁) (y | e₂) hx hy hxy hw
  · exact hx
  · exact hx
  · exact hy
  · -- We delete the old vertex `v`. The two neighbours are edges that contain `v`.
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.1 (show v ∈ e₁.1 from hx)
    obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 (show v ∈ e₂.1 from hy)
    have hva : G.Adj v a := G.mem_edgeSet.1 (ha ▸ e₁.2)
    have hvb : G.Adj v b := G.mem_edgeSet.1 (hb ▸ e₂.2)
    have hab : a ≠ b := fun h => hxy (congrArg _ (Subtype.ext (by rw [ha, hb, h])))
    have h1 : ((subdivision G).deleteIncidenceSet (.inl v)).Adj (.inl a) (.inr e₁) :=
      SimpleGraph.deleteIncidenceSet_adj.2
        ⟨show a ∈ e₁.1 by simp [ha], by simpa using hva.ne', by simp⟩
    have h2 : ((subdivision G).deleteIncidenceSet (.inl v)).Adj (.inr e₂) (.inl b) :=
      SimpleGraph.deleteIncidenceSet_adj.2
        ⟨show b ∈ e₂.1 by simp [hb], by simp, by simpa using hvb.ne'⟩
    obtain ⟨p, hp⟩ := ((Within.of_adj h1).trans hw).trans (.of_adj h2)
    have h3 : Within (G.deleteEdges {s(v, b)}) p.length a b := by
      refine within_of_walk (fun x y h => ?_) (fun e f h => ?_) (fun x y e hne hx hy => ?_) p
      · exact (SimpleGraph.deleteIncidenceSet_adj.1 h).1
      · exact (SimpleGraph.deleteIncidenceSet_adj.1 h).1
      · obtain ⟨hx, hxv, -⟩ := SimpleGraph.deleteIncidenceSet_adj.1 hx
        obtain ⟨hy, -, hyv⟩ := SimpleGraph.deleteIncidenceSet_adj.1 hy
        have h4 := key hne hx hy
        refine SimpleGraph.deleteEdges_adj.2 ⟨G.mem_edgeSet.1 (h4 ▸ e.2), fun h5 => ?_⟩
        have h6 : v ∈ s(x, y) := by rw [Set.mem_singleton_iff.1 h5]; simp
        rcases Sym2.mem_iff.1 h6 with rfl | rfl
        exacts [hxv rfl, hyv rfl]
    have h4 : (G.deleteEdges {s(v, b)}).Adj v a :=
      SimpleGraph.deleteEdges_adj.2 ⟨hva, by simpa [hvb.ne] using hab⟩
    exact not_within_deleteEdges (n := g + 3) hG hvb
      (((Within.of_adj h4).trans h3).mono (by omega))
  · -- We delete the edge `e`. The two neighbours are the ends of `e`.
    have hxy' : x ≠ y := fun h => hxy (congrArg _ h)
    have he := key hxy' hx hy
    have hadj : G.Adj x y := G.mem_edgeSet.1 (he ▸ e.2)
    obtain ⟨p, hp⟩ := hw
    have h3 : Within (G.deleteEdges {s(x, y)}) p.length x y := by
      refine within_of_walk (fun x y h => ?_) (fun e f h => ?_) (fun x' y' e' hne hx hy => ?_) p
      · exact (SimpleGraph.deleteIncidenceSet_adj.1 h).1
      · exact (SimpleGraph.deleteIncidenceSet_adj.1 h).1
      · obtain ⟨hx, -, hex⟩ := SimpleGraph.deleteIncidenceSet_adj.1 hx
        obtain ⟨hy, -, -⟩ := SimpleGraph.deleteIncidenceSet_adj.1 hy
        have h4 := key hne hx hy
        refine SimpleGraph.deleteEdges_adj.2 ⟨G.mem_edgeSet.1 (h4 ▸ e'.2), fun h5 => ?_⟩
        exact hex (congrArg _ (Subtype.ext (h4.trans ((Set.mem_singleton_iff.1 h5).trans he.symm))))
    exact not_within_deleteEdges (n := g) (lt_of_le_of_lt (by exact_mod_cast (by omega)) hG) hadj
      (h3.mono hp)
  · exact hy
  · exact hx
  · exact hx

/-! ### The number of types -/

/-- Let `A` be the set of the old vertices in the subdivision of the finite graph `G`. The new
vertices have different neighbours in `A`. So there are at least `e ^ k` types of `k`-tuples over
`A`, where `e` is the number of edges of `G`. -/
theorem card_edgeSet_pow_le_ncard_types [Fintype V] (G : SimpleGraph V) (k q : ℕ) :
    letI := (subdivision G).structure
    Nat.card G.edgeSet ^ k ≤ (Set.range (typeOver (L := Language.graph) q
      (Finset.univ.map .inl : Finset (V ⊕ G.edgeSet)) : (Fin k → V ⊕ G.edgeSet) → _)).ncard := by
  let := (subdivision G).structure
  let A : Finset (V ⊕ G.edgeSet) := Finset.univ.map .inl
  let F : (Fin k → G.edgeSet) → Set (Language.graph.Formula (A ⊕ Fin k)) :=
    fun e => typeOver q A fun i => .inr (e i)
  have key {e e' : Fin k → G.edgeSet} (h : F e = F e') (i : Fin k) (v : V) (hv : v ∈ (e i).1) :
      v ∈ (e' i).1 := by
    let χ : Language.graph.Formula (A ⊕ Fin k) :=
      Relations.formula₂ adj (.var (.inr i)) (.var (.inl ⟨.inl v, by simp [A]⟩))
    have hχ : χ ∈ F e := ⟨(BoundedFormula.foRank_rel _ _).trans_le (Nat.zero_le q),
      Formula.realize_rel₂.2 hv⟩
    rw [h] at hχ
    exact Formula.realize_rel₂.1 hχ.2
  have hF : Function.Injective F := fun e e' h => funext fun i =>
    Subtype.ext (Sym2.ext fun v => ⟨key h i v, key h.symm i v⟩)
  have hrange : Set.range F ⊆ Set.range (typeOver (L := Language.graph) q A) := by
    rintro _ ⟨e, rfl⟩
    exact ⟨_, rfl⟩
  calc Nat.card G.edgeSet ^ k = (Set.range F).ncard := by
        rw [Set.ncard_range_of_injective hF, Nat.card_fun, Nat.card_fin]
    _ ≤ _ := Set.ncard_le_ncard hrange (Set.finite_range _)

/-- **The number `ε` cannot be omitted.** There is a monadically dependent class `C` of finite
graphs with the following property. For all `k ≥ 1` and all `q` there is no constant `c` such that,
for all `M ∈ C` and all finite nonempty sets `A ⊆ M`, at most `c * |A| ^ k` types over `A` of
quantifier rank `q` are realized by `k`-tuples in `M`. -/
theorem exists_class_without_bound :
    ∃ C : Set (CategoryTheory.Bundled.{0} Language.graph.Structure),
      (∀ M ∈ C, Finite M ∧ M ⊨ Theory.simpleGraph) ∧ MonadicallyDependent C ∧
      ∀ k q : ℕ, 1 ≤ k → ¬ ∃ c : ℝ, ∀ M ∈ C, ∀ A : Finset M, A.Nonempty →
        ((Set.range (typeOver (L := Language.graph) q A : (Fin k → M) → _)).ncard : ℝ) ≤
          c * (A.card : ℝ) ^ k := by
  classical
  -- `G d` is a regular graph of degree `d + 2` without cycles of length less than `d + 3`
  choose m hm _ G _ hreg hgirth using fun d : ℕ =>
    SimpleGraph.exists_erdos_sachs (k := d + 2) (ℓ := d + 3) (by omega) (by omega)
  refine ⟨Set.range fun d => ⟨Fin (m d) ⊕ (G d).edgeSet, (subdivision (G d)).structure⟩, ?_, ?_,
    ?_⟩
  · rintro _ ⟨d, rfl⟩
    exact ⟨inferInstanceAs (Finite (Fin (m d) ⊕ (G d).edgeSet)), Language.simpleGraph_model _⟩
  · refine monadicallyDependent_range (fun d => subdivision (G d)) fun D r => ?_
    obtain ⟨N, g, hN⟩ := exists_wide D r
    refine ⟨N + ∑ d ∈ Finset.range (g + 2), (Fintype.card (Fin (m d) ⊕ (G d).edgeSet) + 1),
      fun d A hA => ?_⟩
    by_cases hd : d < g + 2
    · have h1 := Finset.single_le_sum (f := fun d => Fintype.card (Fin (m d) ⊕ (G d).edgeSet) + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hd)
      have h2 := Finset.card_le_univ A
      omega
    · refine hN (noShortDetour_subdivision (lt_of_lt_of_le ?_ (hgirth d))) A (by omega)
      exact_mod_cast (by omega : g + 4 < d + 3)
  · rintro k q hk ⟨c, hc⟩
    obtain ⟨d, hd⟩ := exists_nat_gt (2 * c)
    have hm0 : (0 : ℝ) < m d := by exact_mod_cast hm d
    have h1 := hc _ ⟨d, rfl⟩ (Finset.univ.map .inl : Finset (Fin (m d) ⊕ (G d).edgeSet))
      ⟨.inl ⟨0, hm d⟩, by simp⟩
    have h2 : ((Nat.card (G d).edgeSet : ℝ)) ^ k ≤ c * (m d : ℝ) ^ k := by
      refine le_trans ?_ (h1.trans_eq (by simp))
      exact_mod_cast card_edgeSet_pow_le_ncard_types (G d) k q
    have h3 : (Nat.card (G d).edgeSet : ℝ) = ((d : ℝ) + 2) / 2 * m d := by
      have h4 := (G d).sum_degrees_eq_twice_card_edges
      simp only [(hreg d).degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, Nat.card_fin] at h4
      have h5 : (m d : ℝ) * (d + 2) = 2 * Nat.card (G d).edgeSet := by exact_mod_cast h4
      linarith
    rw [h3, mul_pow] at h2
    have h4 := le_of_mul_le_mul_right h2 (pow_pos hm0 k)
    have h5 : ((d : ℝ) + 2) / 2 ≤ (((d : ℝ) + 2) / 2) ^ k :=
      le_self_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) (by omega)
    linarith

end P0153
