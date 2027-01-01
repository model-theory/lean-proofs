module

public import Formalized.P0056.Shattering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cliques and independent sets in graphs of bounded VC-dimension

There is a number `c > 0` such that every finite graph with `n` vertices and VC-dimension at most
`k` has a clique or an independent set with at least `n ^ (c / max 1 k)` vertices
(`P0056.exists_forall_rpow_le_max_cliqueNum_indepNum`). This is Theorem 7 in S. Hanneke and
A. Shaeiri, *Shattering, Stars, and Thresholds*, arXiv:2612.37345. For every `k` it gives Theorem
1.2 in T. Nguyen, A. Scott and P. Seymour, *Induced subgraph density. VI. Bounded VC-dimension*,
arXiv:2312.15572.

## The proof

Suppose that no set of more than `d ≥ 1` vertices is shattered by the neighbourhoods.

A finite set `Y` of vertices is called *good* if every subset `Y'` of `Y` contains a clique `S` and
an independent set `T` with `#Y' ≤ #S * #T` (`P0056.IsGood`). Sets with one element are good. If
`Y₁` and `Y₂` are disjoint good sets, and all pairs of vertices from `Y₁` and `Y₂` are adjacent, or
none of them, then `Y₁ ∪ Y₂` is good.

In `P0056.exists_isGood` we construct good sets with at least `(4 / 3) ^ ℓ` elements by induction on
`ℓ`. There is a weight `w` on the vertices. The construction takes place in a set `A` of vertices
whose number of elements is at least `K ^ ℓ` times the square of the weighted count of the shattered
sets, and it gives a good set `Y ⊆ A` such that few vertices, measured with `w`, are adjacent to
some but not to all elements of `Y`. We divide `A` into two halves. In the first one we find `Y₁`.
Then we add to `w` a weight that is distributed uniformly on `Y₁`, and with the new weight we find
`Y₂` in the other half. So for at least three quarters of the vertices `x` in `Y₁`, all elements of
`Y₂` are adjacent to `x`, or none of them. One of the two cases occurs for at least a third of all
`x` in `Y₁`. These vertices form, together with `Y₂`, the new good set. The lemmas in
`Formalized.P0056.Shattering` say that a change of the weight costs only a factor that depends on
`d`, and that we can always pass to subsets of small diameter.
-/

@[expose] public section

open Finset

namespace P0056

universe u

variable {V : Type u} {G : SimpleGraph V}

/-! ### Good sets of vertices -/

/-- A finite set `Y` of vertices is **good** if every subset `Y'` of `Y` contains a clique `S` and
an independent set `T` such that the product of their numbers of elements is at least the number of
elements of `Y'`. -/
def IsGood (G : SimpleGraph V) (Y : Finset V) : Prop :=
  ∀ Y' ⊆ Y, ∃ S ⊆ Y', ∃ T ⊆ Y', G.IsClique (S : Set V) ∧ G.IsIndepSet (T : Set V) ∧
    #Y' ≤ #S * #T

namespace IsGood

variable {Y Y₁ Y₂ : Finset V}

theorem mono (h : IsGood G Y) (h' : Y₁ ⊆ Y) : IsGood G Y₁ := fun Y' hY' => h Y' (hY'.trans h')

theorem singleton (G : SimpleGraph V) (x : V) : IsGood G {x} := fun Y' hY' => by
  have h : (Y' : Set V).Subsingleton := by
    intro y hy y' hy'
    rw [mem_singleton.1 (hY' hy), mem_singleton.1 (hY' hy')]
  exact ⟨Y', subset_rfl, Y', subset_rfl, h.pairwise _, h.pairwise _, Nat.le_mul_self _⟩

theorem compl (h : IsGood G Y) : IsGood Gᶜ Y := fun Y' hY' =>
  let ⟨S, hS, T, hT, hc, hi, hn⟩ := h Y' hY'
  ⟨T, hT, S, hS, by simpa using hi, by simpa using hc, by rwa [mul_comm]⟩

/-- If all pairs of vertices from `Y₁` and `Y₂` are adjacent and both sets are good, then their
union is good: we take the union of the two cliques and the larger one of the independent sets. -/
theorem union_of_adj [DecidableEq V] (h₁ : IsGood G Y₁) (h₂ : IsGood G Y₂)
    (h : ∀ x ∈ Y₁, ∀ y ∈ Y₂, G.Adj x y) : IsGood G (Y₁ ∪ Y₂) := by
  intro Y' hY'
  obtain ⟨S₁, hS₁, T₁, hT₁, hc₁, hi₁, hn₁⟩ := h₁ (Y' ∩ Y₁) inter_subset_right
  obtain ⟨S₂, hS₂, T₂, hT₂, hc₂, hi₂, hn₂⟩ := h₂ (Y' ∩ Y₂) inter_subset_right
  have hadj {x y : V} (hx : x ∈ S₁) (hy : y ∈ S₂) : G.Adj x y :=
    h x (mem_inter.1 (hS₁ hx)).2 y (mem_inter.1 (hS₂ hy)).2
  have hdisj : Disjoint S₁ S₂ := disjoint_left.2 fun x hx hx' => G.irrefl (hadj hx hx')
  have hcard : #Y' ≤ #(Y' ∩ Y₁) + #(Y' ∩ Y₂) := by
    refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
    rw [← inter_union_distrib_left]
    exact mem_inter.2 ⟨hx, hY' hx⟩
  have hS : G.IsClique ((S₁ ∪ S₂ : Finset V) : Set V) := by
    intro x hx y hy hxy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    exacts [hc₁ hx hy hxy, hadj hx hy, (hadj hy hx).symm, hc₂ hx hy hxy]
  have hSY : S₁ ∪ S₂ ⊆ Y' :=
    union_subset (hS₁.trans inter_subset_left) (hS₂.trans inter_subset_left)
  rcases le_total #T₁ #T₂ with hT | hT
  · refine ⟨S₁ ∪ S₂, hSY, T₂, hT₂.trans inter_subset_left, hS, hi₂, ?_⟩
    rw [card_union_of_disjoint hdisj, add_mul]
    linarith [Nat.mul_le_mul_left #S₁ hT]
  · refine ⟨S₁ ∪ S₂, hSY, T₁, hT₁.trans inter_subset_left, hS, hi₁, ?_⟩
    rw [card_union_of_disjoint hdisj, add_mul]
    linarith [Nat.mul_le_mul_left #S₂ hT]

/-- If no vertex from `Y₁` is adjacent to a vertex from `Y₂` and both sets are good, then their
union is good. -/
theorem union_of_not_adj [DecidableEq V] (h₁ : IsGood G Y₁) (h₂ : IsGood G Y₂)
    (hd : Disjoint Y₁ Y₂) (h : ∀ x ∈ Y₁, ∀ y ∈ Y₂, ¬ G.Adj x y) : IsGood G (Y₁ ∪ Y₂) := by
  have := (h₁.compl.union_of_adj h₂.compl fun x hx y hy =>
    (G.compl_adj x y).2 ⟨fun hxy => disjoint_left.1 hd hx (hxy ▸ hy), h x hx y hy⟩).compl
  rwa [compl_compl] at this

end IsGood

/-! ### Vertices that are mixed on a set -/

variable [Fintype V]

open Classical in
/-- The set of all vertices that are adjacent to some vertices in `Y`, but not to all. -/
noncomputable def mixed (G : SimpleGraph V) (Y : Finset V) : Finset V :=
  {x | (∃ y ∈ Y, G.Adj y x) ∧ ∃ y ∈ Y, ¬ G.Adj y x}

theorem mem_mixed {Y : Finset V} {x : V} :
    x ∈ mixed G Y ↔ (∃ y ∈ Y, G.Adj y x) ∧ ∃ y ∈ Y, ¬ G.Adj y x := by
  simp [mixed]

/-- If `x` is not mixed on `Y`, then it has the same adjacency to all vertices in `Y`. -/
theorem adj_iff_of_notMem_mixed {Y : Finset V} {x y z : V} (hx : x ∉ mixed G Y) (hy : y ∈ Y)
    (hz : z ∈ Y) : G.Adj y x ↔ G.Adj z x := by
  rw [mem_mixed, not_and] at hx
  constructor <;> intro h <;> by_contra h'
  exacts [hx ⟨y, hy, h⟩ ⟨z, hz, h'⟩, hx ⟨z, hz, h⟩ ⟨y, hy, h'⟩]

theorem mixed_singleton (G : SimpleGraph V) (y : V) : mixed G {y} = ∅ := by
  ext x
  simp [mem_mixed]

/-- A vertex that is mixed on `P ∪ Y₂` with `P ⊆ Y₁` is mixed on `Y₁` or on `Y₂`, or it
distinguishes a given element of `P` from a given element of `Y₂`. So we can bound the weight of the
set of all these vertices. -/
theorem sum_mixed_union_le [DecidableEq V] {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {P Y₁ Y₂ : Finset V}
    (hP : P ⊆ Y₁) {z₁ z₂ : V} (hz₁ : z₁ ∈ P) (hz₂ : z₂ ∈ Y₂) :
    ∑ x ∈ mixed G (P ∪ Y₂), w x ≤
      ∑ x ∈ mixed G Y₁, w x + ∑ x ∈ mixed G Y₂, w x + dist G.Adj w z₁ z₂ := by
  classical
  have hunion (A B : Finset V) : ∑ x ∈ A ∪ B, w x ≤ ∑ x ∈ A, w x + ∑ x ∈ B, w x := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => hw x)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := mixed G Y₁ ∪ mixed G Y₂ ∪
    ({x | ¬ (G.Adj z₁ x ↔ G.Adj z₂ x)} : Finset V)) (fun x hx => ?_) fun x _ _ => hw x)
    ((hunion _ _).trans (add_le_add_left (hunion _ _) _))
  by_contra hx'
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hx'
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx'
  have key (y : V) (hy : y ∈ P ∪ Y₂) : G.Adj y x ↔ G.Adj z₂ x := by
    rcases mem_union.1 hy with hy | hy
    · rw [adj_iff_of_notMem_mixed h₁ (hP hy) (hP hz₁), h₃]
    · exact adj_iff_of_notMem_mixed h₂ hy hz₂
  obtain ⟨⟨y, hy, hyx⟩, y', hy', hyx'⟩ := mem_mixed.1 hx
  exact hyx' ((key y' hy').2 ((key y hy).1 hyx))

/-! ### The construction of large good sets -/

/-- **Large good sets.** Suppose that no set of more than `d ≥ 1` vertices is shattered by the
neighbourhoods. Let `A` be a nonempty set of vertices with diameter at most `8 * d` for a weight
`w`, such that the number of elements of `A` is at least `(221184 ^ d) ^ ℓ` times the square of the
weighted count of the shattered sets. Then `A` contains a good set `Y` with at least `(4 / 3) ^ ℓ`
elements, and the weight of the set of all vertices that are mixed on `Y` is at most `16 * d`. -/
theorem exists_isGood {d : ℕ} (hd1 : 1 ≤ d) (hd : ∀ S, Shatters G.Adj univ S → #S ≤ d) (ℓ : ℕ) :
    ∀ w : V → ℝ, (∀ x, 0 ≤ w x) → ∀ A : Finset V, A.Nonempty →
      (∀ y ∈ A, ∀ y' ∈ A, dist G.Adj w y y' ≤ 8 * d) →
      ((221184 : ℝ) ^ d) ^ ℓ * shatterSum G.Adj w A ^ 2 ≤ #A →
      ∃ Y ⊆ A, Y.Nonempty ∧ IsGood G Y ∧ (4 / 3 : ℝ) ^ ℓ ≤ #Y ∧
        ∑ x ∈ mixed G Y, w x ≤ 16 * d := by
  classical
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdA (A : Finset V) (S : Finset V) (hS : Shatters G.Adj A S) : #S ≤ d :=
    hd S (hS.mono (subset_univ A) subset_rfl)
  induction ℓ with
  | zero =>
    intro w _ A ⟨y, hy⟩ _ _
    exact ⟨{y}, singleton_subset_iff.2 hy, singleton_nonempty y, IsGood.singleton G y, by simp,
      by rw [mixed_singleton, sum_empty]; positivity⟩
  | succ ℓ ih =>
    intro w hw A hA hdiam hcard
    set K : ℝ := 221184 ^ d with hK
    have hK1 : 6 * (192 ^ d : ℝ) ^ 2 ≤ K := by
      calc 6 * (192 ^ d : ℝ) ^ 2 ≤ 6 ^ d * (192 ^ d : ℝ) ^ 2 := by
            gcongr
            exact le_self_pow₀ (by norm_num) (by omega)
        _ = K := by rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow, hK]; norm_num
    have hK6 : 6 ≤ K := by
      have : (1 : ℝ) ≤ (192 ^ d) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      linarith
    have hZ := one_le_shatterSum (r := G.Adj) hw hA
    have hA6 : 6 ≤ #A := by
      have h1 : 6 ≤ K ^ (ℓ + 1) * shatterSum G.Adj w A ^ 2 :=
        calc (6 : ℝ) ≤ K * 1 := by linarith
          _ ≤ K ^ (ℓ + 1) * shatterSum G.Adj w A ^ 2 := by
            gcongr
            · exact le_self_pow₀ (by linarith) (by omega)
            · exact one_le_pow₀ hZ
      exact_mod_cast h1.trans hcard
    -- the sets that the induction hypothesis gives in large subsets of `A`
    have cand (A' : Finset V) (hA' : A' ⊆ A) (hcA' : #A ≤ 3 * #A') (v : V → ℝ)
        (hv : ∀ x, 0 ≤ v x) (hvd : ∑ x, v x ≤ d) :
        ∃ Y ⊆ A', Y.Nonempty ∧ IsGood G Y ∧ (4 / 3 : ℝ) ^ ℓ ≤ #Y ∧
          ∑ x ∈ mixed G Y, w x ≤ d / 4 ∧ ∑ x ∈ mixed G Y, v x ≤ d / 4 := by
      have hu (x : V) : 0 ≤ 64 * (w x + v x) := by linarith [hw x, hv x]
      have h1 : shatterSum G.Adj (fun x => 64 * (w x + v x)) A' ≤
          192 ^ d * shatterSum G.Adj w A :=
        calc _ ≤ (3 * 64) ^ d * shatterSum G.Adj w A' :=
              shatterSum_le hw hv (hdA A') hvd (by norm_num)
          _ ≤ (3 * 64) ^ d * shatterSum G.Adj w A := by
            gcongr
            exact shatterSum_mono hw hA'
          _ = _ := by norm_num
      have h2 : 2 * K ^ ℓ * shatterSum G.Adj (fun x => 64 * (w x + v x)) A' ^ 2 ≤ #A' := by
        have h3 : (#A : ℝ) ≤ 3 * #A' := by exact_mod_cast hcA'
        have h4 : 2 * K ^ ℓ * shatterSum G.Adj (fun x => 64 * (w x + v x)) A' ^ 2 * 3 ≤ #A :=
          calc _ ≤ 2 * K ^ ℓ * (192 ^ d * shatterSum G.Adj w A) ^ 2 * 3 := by
                gcongr
                exact shatterSum_nonneg hu A'
            _ = 6 * (192 ^ d) ^ 2 * (K ^ ℓ * shatterSum G.Adj w A ^ 2) := by ring
            _ ≤ K * (K ^ ℓ * shatterSum G.Adj w A ^ 2) := by gcongr
            _ = K ^ (ℓ + 1) * shatterSum G.Adj w A ^ 2 := by ring
            _ ≤ #A := hcard
        linarith
      obtain ⟨B, hBA, hB, hBc, hBd⟩ := exists_subset_dist_le hu hd1
        (card_pos.1 (by omega)) (hdA A') (by positivity) h2
      obtain ⟨Y, hYB, hY, hgood, hYc, hmix⟩ := ih _ hu B hB hBd hBc
      refine ⟨Y, hYB.trans hBA, hY, hgood, hYc, ?_⟩
      rw [← mul_sum, sum_add_distrib] at hmix
      have h5 : 0 ≤ ∑ x ∈ mixed G Y, w x := sum_nonneg fun x _ => hw x
      have h6 : 0 ≤ ∑ x ∈ mixed G Y, v x := sum_nonneg fun x _ => hv x
      constructor <;> linarith
    -- two disjoint halves of `A`
    obtain ⟨A₁, hA₁, hcA₁⟩ := exists_subset_card_eq (Nat.div_le_self #A 2)
    have hcA₂ : #(A \ A₁) = #A - #A / 2 := by rw [card_sdiff_of_subset hA₁, hcA₁]
    obtain ⟨Y₁, hY₁A, hY₁, hg₁, hc₁, hm₁, -⟩ := cand A₁ hA₁ (by omega) (fun _ => 0)
      (fun _ => le_rfl) (by simp)
    have hc₁' : (0 : ℝ) < #Y₁ := by exact_mod_cast hY₁.card_pos
    obtain ⟨Y₂, hY₂A, hY₂, hg₂, hc₂, hm₂, hv₂⟩ := cand (A \ A₁) sdiff_subset (by omega)
      (fun x => if x ∈ Y₁ then d / #Y₁ else 0)
      (fun x => by split_ifs <;> positivity)
      (by rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc₁'.ne'])
    have hdisj : Disjoint Y₁ Y₂ :=
      disjoint_of_subset_left hY₁A (disjoint_of_subset_right hY₂A disjoint_sdiff)
    -- it is sufficient to find a part of `Y₁` that is homogeneous to `Y₂`
    obtain ⟨z₂, hz₂⟩ := hY₂
    suffices h : ∃ P ⊆ Y₁, #Y₁ ≤ 3 * #P ∧
        ((∀ x ∈ P, ∀ y ∈ Y₂, G.Adj x y) ∨ ∀ x ∈ P, ∀ y ∈ Y₂, ¬ G.Adj x y) by
      obtain ⟨P, hP, hcP, hhom⟩ := h
      have hPY : Disjoint P Y₂ := disjoint_of_subset_left hP hdisj
      obtain ⟨z₁, hz₁⟩ : P.Nonempty := card_pos.1 (by have := hY₁.card_pos; omega)
      refine ⟨P ∪ Y₂, union_subset ((hP.trans hY₁A).trans hA₁) (hY₂A.trans sdiff_subset),
        ⟨z₁, mem_union_left _ hz₁⟩, ?_, ?_, ?_⟩
      · exact hhom.elim (fun h => (hg₁.mono hP).union_of_adj hg₂ h)
          fun h => (hg₁.mono hP).union_of_not_adj hg₂ hPY h
      · rw [card_union_of_disjoint hPY, pow_succ]
        push_cast
        have : (#Y₁ : ℝ) ≤ 3 * #P := by exact_mod_cast hcP
        linarith
      · have h1 := sum_mixed_union_le (G := G) hw hP hz₁ hz₂
        have h2 := hdiam z₁ (hA₁ (hY₁A (hP hz₁))) z₂ (sdiff_subset (hY₂A hz₂))
        linarith
    -- few elements of `Y₁` are mixed on `Y₂`
    have hfew : 4 * #{x ∈ Y₁ | x ∈ mixed G Y₂} ≤ #Y₁ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, inter_comm,
        ← filter_mem_eq_inter] at hv₂
      have h1 : (#{x ∈ Y₁ | x ∈ mixed G Y₂} : ℝ) * 4 * (d / #Y₁) ≤ #Y₁ * (d / #Y₁) := by
        rw [mul_div_cancel₀ _ hc₁'.ne']
        linarith
      have h2 := le_of_mul_le_mul_right h1 (by positivity)
      rw [mul_comm]
      exact_mod_cast h2
    have h1 := card_filter_add_card_filter_not (s := Y₁) fun x => x ∈ mixed G Y₂
    set P := {x ∈ Y₁ | x ∉ mixed G Y₂} with hP
    have h2 := card_filter_add_card_filter_not (s := P) fun x => G.Adj z₂ x
    have h3 {x y : V} (hx : x ∈ P) (hy : y ∈ Y₂) : G.Adj x y ↔ G.Adj z₂ x := by
      rw [G.adj_comm x y]
      exact adj_iff_of_notMem_mixed (mem_filter.1 hx).2 hy hz₂
    have hPY : P ⊆ Y₁ := filter_subset _ _
    rcases le_total #{x ∈ P | G.Adj z₂ x} #{x ∈ P | ¬ G.Adj z₂ x} with h | h
    · refine ⟨{x ∈ P | ¬ G.Adj z₂ x}, (filter_subset _ _).trans hPY, by omega,
        Or.inr fun x hx y hy => ?_⟩
      rw [h3 (mem_filter.1 hx).1 hy]
      exact (mem_filter.1 hx).2
    · refine ⟨{x ∈ P | G.Adj z₂ x}, (filter_subset _ _).trans hPY, by omega,
        Or.inl fun x hx y hy => ?_⟩
      rw [h3 (mem_filter.1 hx).1 hy]
      exact (mem_filter.1 hx).2

/-- Suppose that no set of more than `d ≥ 1` vertices is shattered by the neighbourhoods. If the
graph has at least `(221184 ^ d) ^ ℓ` vertices, then the product of its clique number and its
independence number is at least `(4 / 3) ^ ℓ`. -/
theorem pow_le_cliqueNum_mul_indepNum [Nonempty V] {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ S, Shatters G.Adj univ S → #S ≤ d) {ℓ : ℕ}
    (h : (221184 ^ d) ^ ℓ ≤ Fintype.card V) :
    (4 / 3 : ℝ) ^ ℓ ≤ G.cliqueNum * G.indepNum := by
  classical
  have h1 : shatterSum G.Adj (fun _ => 0) univ ≤ 1 := by
    have h2 (S : Finset V) : ∏ _x ∈ S, (0 : ℝ) = if S = ∅ then 1 else 0 := by
      split_ifs with hS
      · simp [hS]
      · exact prod_eq_zero (ne_empty_iff_nonempty.1 hS).choose_spec rfl
    rw [shatterSum, sum_congr rfl fun S _ => h2 S, sum_ite_eq']
    split_ifs <;> norm_num
  obtain ⟨Y, -, -, hgood, hY, -⟩ := exists_isGood hd1 hd ℓ (fun _ => 0) (fun _ => le_rfl) univ
    univ_nonempty (fun y _ y' _ => by simp [dist]) (by
      have h2 := one_le_shatterSum (r := G.Adj) (w := fun _ => 0) (fun _ => le_rfl)
        (univ_nonempty (α := V))
      rw [le_antisymm h1 h2, one_pow, mul_one, card_univ]
      exact_mod_cast h)
  obtain ⟨S, -, T, -, hS, hT, hST⟩ := hgood Y subset_rfl
  refine hY.trans ?_
  exact_mod_cast hST.trans (Nat.mul_le_mul hS.card_le_cliqueNum hT.card_le_indepNum)

/-! ### The theorem on graphs of bounded VC-dimension -/

open Classical in
/-- The **VC-dimension** of a finite graph: the largest number of elements of a set `S` of vertices
that is shattered by the neighbourhoods `N(v)` of the vertices `v`. This means that every subset of
`S` is of the form `S ∩ N(v)` for some vertex `v`. Here `N(v)` is the set of all vertices that are
adjacent to `v`. -/
noncomputable def vcDim (G : SimpleGraph V) : ℕ := (univ.image fun v => G.neighborFinset v).vcDim

/-- The VC-dimension of `G` is at most `k` if and only if every set of vertices that is shattered by
the neighbourhoods has at most `k` elements. -/
theorem vcDim_le_iff {k : ℕ} : vcDim G ≤ k ↔ ∀ S, Shatters G.Adj univ S → #S ≤ k := by
  classical
  have h (S : Finset V) :
      (univ.image fun v => G.neighborFinset v).Shatters S ↔ Shatters G.Adj univ S := by
    refine forall₂_congr fun T hT => ?_
    simp only [mem_image, mem_univ, true_and, exists_exists_eq_and]
    refine exists_congr fun y => ⟨fun h x hx => ?_, fun h => ?_⟩
    · rw [← h, mem_inter, SimpleGraph.mem_neighborFinset, and_iff_right hx]
    · ext x
      rw [mem_inter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h' => (h x h'.1).1 h'.2, fun h' => ⟨hT h', (h x (hT h')).2 h'⟩⟩
  simp only [vcDim, Finset.vcDim, Finset.sup_le_iff, mem_shatterer, h]

/-- A graph of VC-dimension `k` has at least `2 ^ k` vertices, because every subset of a set that is
shattered belongs to another vertex. -/
theorem two_pow_vcDim_le [Nonempty V] (G : SimpleGraph V) : 2 ^ vcDim G ≤ Fintype.card V := by
  by_contra! h
  refine absurd (vcDim_le_iff.2 fun S hS => ?_) (not_le.2 (Nat.log_lt_of_lt_pow (by simp) h))
  choose! y _ hy using hS
  refine Nat.le_log_of_pow_le one_lt_two ?_
  rw [← card_powerset, ← card_univ]
  refine card_le_card_of_injOn y (fun _ _ => mem_univ _) fun T hT T' hT' h => ?_
  have hT := mem_powerset.1 hT
  have hT' := mem_powerset.1 hT'
  ext x
  by_cases hx : x ∈ S
  · rw [← hy T hT x hx, h, hy T' hT' x hx]
  · exact iff_of_false (fun h => hx (hT h)) fun h => hx (hT' h)

/-- A graph without edges has VC-dimension `0`. -/
@[simp]
theorem vcDim_bot : vcDim (⊥ : SimpleGraph V) = 0 := by
  rw [← nonpos_iff_eq_zero, vcDim_le_iff]
  intro S hS
  rw [nonpos_iff_eq_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, -, hy⟩ := hS S subset_rfl
  simpa using (hy x hx).2 hx

/-- **Graphs of bounded VC-dimension have the Erdős–Hajnal property, with an exponent of order
`1 / k`.** There is a number `c > 0` such that every finite graph `G` of VC-dimension at most `k`
has a clique or an independent set with at least `|V| ^ (c / max 1 k)` vertices, where `|V|` is the
number of vertices of `G`. -/
theorem exists_forall_rpow_le_max_cliqueNum_indepNum :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k : ℕ), vcDim G ≤ k →
      (Fintype.card V : ℝ) ^ (c / max 1 k) ≤ max G.cliqueNum G.indepNum := by
  have hlog : 0 < Real.log 221184 := Real.log_pos (by norm_num)
  have hlog' : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  refine ⟨Real.log (4 / 3) / (4 * Real.log 221184), by positivity, fun V _ G k hk => ?_⟩
  have hD : 1 ≤ max 1 k := le_max_left _ _
  have hd (S : Finset V) (hS : Shatters G.Adj univ S) : #S ≤ max 1 k :=
    (vcDim_le_iff.1 hk S hS).trans (le_max_right _ _)
  set D := max 1 k
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Fintype.card_eq_zero, Nat.cast_zero, Real.zero_rpow (by positivity)]
    exact Nat.cast_nonneg _
  rcases subsingleton_or_nontrivial V with hV' | hV'
  · rw [le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hV') Fintype.card_pos, Nat.cast_one,
      Real.one_rpow]
    exact_mod_cast (Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite).trans_le (le_max_left _ _)
  set m := max G.cliqueNum G.indepNum with hm
  -- two vertices form a clique or an independent set
  have hm2 : 2 ≤ m := by
    classical
    obtain ⟨x, y, hxy⟩ := exists_pair_ne V
    by_cases h : G.Adj x y
    · refine le_trans ?_ (le_max_left _ _)
      have : G.IsClique (({x, y} : Finset V) : Set V) := by
        simpa [SimpleGraph.isClique_pair] using fun _ => h
      simpa [card_pair hxy] using this.card_le_cliqueNum
    · refine le_trans ?_ (le_max_right _ _)
      have : G.IsIndepSet (({x, y} : Finset V) : Set V) := by
        rw [coe_pair, SimpleGraph.IsIndepSet, Set.pairwise_pair]
        exact fun _ => ⟨h, fun h' => h h'.symm⟩
      simpa [card_pair hxy] using this.card_le_indepNum
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  -- the number of steps of the construction
  set ℓ := Nat.log (221184 ^ D) (Fintype.card V)
  have h1 : (4 / 3 : ℝ) ^ ℓ ≤ G.cliqueNum * G.indepNum :=
    pow_le_cliqueNum_mul_indepNum hD hd (Nat.pow_log_le_self _ Fintype.card_ne_zero)
  have h2 : (Fintype.card V : ℝ) ≤ (221184 ^ D) ^ (ℓ + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (Nat.one_lt_pow (by omega) (by norm_num)) _).le
  have h3 : (4 / 3 : ℝ) ^ (ℓ + 1) ≤ (m : ℝ) ^ 4 :=
    calc (4 / 3 : ℝ) ^ (ℓ + 1) = (4 / 3) ^ ℓ * (4 / 3) := pow_succ _ _
      _ ≤ (m * m) * (m * m) := by
        refine mul_le_mul (h1.trans ?_) (by nlinarith) (by norm_num) (by positivity)
        exact_mod_cast Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
      _ = (m : ℝ) ^ 4 := by ring
  have h4 := Real.log_le_log (by positivity) h3
  have h5 := Real.log_le_log (by exact_mod_cast Fintype.card_pos) h2
  rw [Real.log_pow, Real.log_pow] at h4
  rw [Real.log_pow, Real.log_pow] at h5
  push_cast at h4 h5
  rw [Real.rpow_def_of_pos (by exact_mod_cast Fintype.card_pos),
    ← Real.le_log_iff_exp_le (by positivity), div_div, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc Real.log (Fintype.card V) * Real.log (4 / 3)
      ≤ (ℓ + 1) * (D * Real.log 221184) * Real.log (4 / 3) := by gcongr
    _ = (ℓ + 1) * Real.log (4 / 3) * (D * Real.log 221184) := by ring
    _ ≤ 4 * Real.log m * (D * Real.log 221184) := by gcongr
    _ = _ := by ring

end P0056
