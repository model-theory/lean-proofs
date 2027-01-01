module

public import Formalized.P0056.Graph
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

/-!
# The order `1 / k` of the exponent is best possible

If every graph with `n` vertices and VC-dimension at most `k` has a clique or an independent set
with at least `n ^ δ` vertices, then `δ ≤ 12 / k` (`P0056.le_div_of_forall_rpow_le`). This follows
from Theorem 1.6 in J. Fox, J. Pach and A. Suk, *Erdős–Hajnal conjecture for graphs with bounded
VC-dimension*, Discrete Comput. Geom. 61 (2019), 809–829, arXiv:1710.03745, which gives the better
bound `δ ≤ 4 / k` for `k ≥ 5`.

As there, the proof uses a random graph. Let `t ≥ 1`. A graph without `t` vertices that are all
adjacent to `t` other vertices has VC-dimension less than `2 * t`, and every clique in it has less
than `2 * t` vertices. We take `2 ^ t ^ 2` vertices and join every pair with the probability
`2 ^ (-(2 * t + 1))`. With a positive probability, the graph does not contain such vertices, and its
independent sets have at most `2 ^ (2 * t + 2) * (t ^ 2 + 1)` elements
(`P0056.exists_not_hasBiclique`). This number is at most `2 ^ (6 * t)`. So `δ * t ^ 2 ≤ 6 * t`.
-/

@[expose] public section

open Finset

namespace P0056

/-! ### Bicliques -/

section Biclique

variable {V : Type*} {G : SimpleGraph V} {t : ℕ}

/-- The graph `G` contains `t` different vertices `x i` and `t` different vertices `y j` such that
every `x i` is adjacent to every `y j`. -/
def HasBiclique (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ x y : Fin t → V, Function.Injective x ∧ Function.Injective y ∧ ∀ i j, G.Adj (x i) (y j)

/-- In a set with at least `2 * t` elements there are two disjoint sequences of `t` different
elements. -/
theorem exists_injective_pair {S : Finset V} (h : 2 * t ≤ #S) :
    ∃ x y : Fin t → V, Function.Injective x ∧ Function.Injective y ∧ (∀ i, x i ∈ S) ∧
      (∀ j, y j ∈ S) ∧ ∀ i j, x i ≠ y j := by
  obtain ⟨e⟩ : Nonempty (Fin (t + t) ↪ S) :=
    Function.Embedding.nonempty_of_card_le (by simpa [two_mul] using h)
  refine ⟨fun i => e (Fin.castAdd t i), fun j => e (Fin.natAdd t j), fun i j hij => ?_,
    fun i j hij => ?_, fun i => (e _).2, fun j => (e _).2, fun i j hij => ?_⟩
  · simpa using e.injective (Subtype.ext hij)
  · simpa using e.injective (Subtype.ext hij)
  · have := congrArg Fin.val (e.injective (Subtype.ext hij))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega

/-- A clique with `2 * t` vertices contains a biclique. -/
theorem hasBiclique_of_isClique {S : Finset V} (hS : G.IsClique (S : Set V)) (h : 2 * t ≤ #S) :
    HasBiclique G t := by
  obtain ⟨x, y, hx, hy, hxS, hyS, hxy⟩ := exists_injective_pair h
  exact ⟨x, y, hx, hy, fun i j => hS (hxS i) (hyS j) (hxy i j)⟩

/-- If the neighbourhoods shatter a set with `2 * t` vertices, then the graph contains a biclique.
Let `x i` and `z j` be different elements of the set, for `i, j < t`. For every `j` we take a vertex
`y j` which is adjacent to all `x i` and to `z j`, but to no other element of the set. -/
theorem hasBiclique_of_shatters [Fintype V] {S : Finset V} (hS : Shatters G.Adj univ S)
    (h : 2 * t ≤ #S) : HasBiclique G t := by
  classical
  obtain ⟨x, z, hx, hz, hxS, hzS, hxz⟩ := exists_injective_pair h
  have hy (j : Fin t) : ∃ y, ∀ v ∈ S, G.Adj y v ↔ v ∈ insert (z j) (univ.image x) := by
    obtain ⟨y, -, hy⟩ := hS (insert (z j) (univ.image x))
      (insert_subset (hzS j) (image_subset_iff.2 fun i _ => hxS i))
    exact ⟨y, hy⟩
  choose y hy using hy
  refine ⟨x, y, hx, fun j j' hjj' => ?_, fun i j => ((hy j _ (hxS i)).2 ?_).symm⟩
  · have h1 := (hy j _ (hzS j)).2 (mem_insert_self _ _)
    rw [hjj', hy j' _ (hzS j), mem_insert, mem_image] at h1
    rcases h1 with h1 | ⟨i, -, h1⟩
    · exact hz h1
    · exact absurd h1 (hxz i j)
  · exact mem_insert_of_mem (mem_image_of_mem x (mem_univ i))

end Biclique

/-! ### A random graph -/

/-- The number of functions whose values on a set `D` belong to the set `A`. -/
theorem card_filter_forall_mem {E κ : Type*} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    [Nonempty κ] (D : Finset E) (A : Finset κ) :
    (#{f : E → κ | ∀ e ∈ D, f e ∈ A} : ℝ) =
      (#A / Fintype.card κ : ℝ) ^ #D * Fintype.card (E → κ) := by
  have h1 : ({f : E → κ | ∀ e ∈ D, f e ∈ A} : Finset (E → κ)) =
      Fintype.piFinset fun e => if e ∈ D then A else univ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    split_ifs with he <;> simp [he]
  have h2 : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : (Fintype.card (E → κ) : ℝ) = Fintype.card κ ^ #D * Fintype.card κ ^ #Dᶜ := by
    rw [← pow_add, card_add_card_compl, Fintype.card_fun, Nat.cast_pow]
  rw [h1, Fintype.card_piFinset, h3, div_pow]
  simp only [apply_ite Finset.card, prod_ite, prod_const, card_univ]
  rw [show ({e | e ∈ D} : Finset E) = D by ext; simp, show ({e | e ∉ D} : Finset E) = Dᶜ by
    ext; simp]
  push_cast
  field_simp

/-- **A graph without large bicliques and without large independent sets.** For every `t ≥ 1` there
is a graph with `2 ^ t ^ 2` vertices that does not contain `t` vertices that are adjacent to `t`
other vertices, and every independent set has at most `2 ^ (2 * t + 2) * (t ^ 2 + 1)` vertices. We
count the functions that assign one of `2 ^ (2 * t + 1)` colours to every pair of vertices, and we
join the pairs with a fixed colour. -/
theorem exists_not_hasBiclique {t : ℕ} (ht : 1 ≤ t) :
    ∃ G : SimpleGraph (Fin (2 ^ t ^ 2)), ¬ HasBiclique G t ∧
      ∀ S : Finset (Fin (2 ^ t ^ 2)), G.IsIndepSet (S : Set (Fin (2 ^ t ^ 2))) →
        #S ≤ 2 ^ (2 * t + 2) * (t ^ 2 + 1) := by
  classical
  by_contra! h
  set n := 2 ^ t ^ 2 with hn
  set q := 2 ^ (2 * t + 1) with hq
  set s := 2 * (q * (t ^ 2 + 1)) + 1 with hs
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  -- the functions for which the graph contains a given biclique
  let P : Finset ((Fin t → Fin n) × (Fin t → Fin n)) :=
    {p | Function.Injective p.1 ∧ Function.Injective p.2 ∧ ∀ i j, p.1 i ≠ p.2 j}
  let D₁ (p : (Fin t → Fin n) × (Fin t → Fin n)) : Finset (Sym2 (Fin n)) :=
    univ.image fun ij : Fin t × Fin t => s(p.1 ij.1, p.2 ij.2)
  let B₁ (p : (Fin t → Fin n) × (Fin t → Fin n)) : Finset (Sym2 (Fin n) → Fin q) :=
    {f | ∀ e ∈ D₁ p, f e ∈ ({0} : Finset (Fin q))}
  -- the functions for which a given set is independent
  let D₂ (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := S.offDiag.image Sym2.mk.uncurry
  let B₂ (S : Finset (Fin n)) : Finset (Sym2 (Fin n) → Fin q) :=
    {f | ∀ e ∈ D₂ S, f e ∈ ({0}ᶜ : Finset (Fin q))}
  have hcover : (univ : Finset (Sym2 (Fin n) → Fin q)) ⊆
      P.biUnion B₁ ∪ (powersetCard s univ).biUnion B₂ := by
    intro f _
    rw [mem_union, mem_biUnion, mem_biUnion]
    by_cases hG : HasBiclique (SimpleGraph.fromEdgeSet {e | f e = 0}) t
    · obtain ⟨x, y, hx, hy, hxy⟩ := hG
      refine Or.inl ⟨(x, y), mem_filter.2 ⟨mem_univ _, hx, hy, fun i j => (hxy i j).ne⟩,
        mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩⟩
      obtain ⟨ij, -, rfl⟩ := mem_image.1 he
      exact mem_singleton.2 ((SimpleGraph.fromEdgeSet_adj _).1 (hxy ij.1 ij.2)).1
    · obtain ⟨S, hS, hcard⟩ := h _ hG
      obtain ⟨S', hS', hcS'⟩ := exists_subset_card_eq (show s ≤ #S by
        have : 2 * (q * (t ^ 2 + 1)) = 2 ^ (2 * t + 2) * (t ^ 2 + 1) := by rw [hq]; ring
        omega)
      refine Or.inr ⟨S', mem_powersetCard.2 ⟨subset_univ _, hcS'⟩,
        mem_filter.2 ⟨mem_univ _, fun e he => ?_⟩⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
      obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
      rw [mem_compl, mem_singleton]
      exact fun h0 => hS (hS' ha) (hS' hb) hne ((SimpleGraph.fromEdgeSet_adj _).2 ⟨h0, hne⟩)
  have hB₁ (p) (hp : p ∈ P) : (#(B₁ p) : ℝ) =
      (1 / q) ^ (t ^ 2) * Fintype.card (Sym2 (Fin n) → Fin q) := by
    obtain ⟨-, hx, hy, hxy⟩ := mem_filter.1 hp
    have hD : #(D₁ p) = t ^ 2 := by
      rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      rintro ⟨i, j⟩ ⟨i', j'⟩ h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Prod.ext (hx h1) (hy h2)
      · exact absurd h1 (hxy i j')
    rw [card_filter_forall_mem, hD, card_singleton, Fintype.card_fin, Nat.cast_one]
  have hB₂ (S) (hS : S ∈ powersetCard s (univ : Finset (Fin n))) : (#(B₂ S) : ℝ) =
      (1 - 1 / q) ^ (q * (s * (t ^ 2 + 1))) * Fintype.card (Sym2 (Fin n) → Fin q) := by
    have hD : #(D₂ S) = q * (s * (t ^ 2 + 1)) := by
      rw [Sym2.card_image_offDiag, (mem_powersetCard.1 hS).2, Nat.choose_two_right, hs,
        Nat.add_sub_cancel, ← hs]
      exact Nat.div_eq_of_eq_mul_right two_pos (by ring)
    rw [card_filter_forall_mem, hD, card_compl, card_singleton, Fintype.card_fin,
      Nat.cast_sub hq1, sub_div, div_self hq0.ne', Nat.cast_one]
  have h1 : (#P : ℝ) * (1 / q) ^ (t ^ 2) ≤ 1 / 2 := by
    have hP : #P ≤ 2 ^ (t ^ 2 * (2 * t)) := by
      refine (card_le_univ P).trans_eq ?_
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hn, ← pow_mul,
        ← pow_add]
      congr 1
      ring
    calc (#P : ℝ) * (1 / q) ^ (t ^ 2) ≤ 2 ^ (t ^ 2 * (2 * t)) * (1 / q) ^ (t ^ 2) := by
          gcongr
          exact_mod_cast hP
      _ = (1 / 2) ^ (t ^ 2) := by
          rw [hq]
          push_cast
          rw [one_div_pow, one_div_pow, ← pow_mul, mul_one_div, div_eq_div_iff (by positivity)
            (by positivity), ← pow_add, one_mul]
          congr 1
          ring
      _ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_pow _ _ ht)
      _ = 1 / 2 := pow_one _
  have h2 : (#(powersetCard s (univ : Finset (Fin n))) : ℝ) *
      (1 - 1 / q) ^ (q * (s * (t ^ 2 + 1))) ≤ 1 / 4 := by
    have hexp : (1 - 1 / q : ℝ) ^ q ≤ 1 / 2 := by
      refine (Real.one_sub_div_pow_le_exp_neg (by exact_mod_cast hq1)).trans ?_
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp 1])
    have hq' : (0 : ℝ) ≤ 1 - 1 / q := by
      rw [sub_nonneg, div_le_one hq0]
      exact_mod_cast hq1
    have hc : #(powersetCard s (univ : Finset (Fin n))) ≤ 2 ^ (t ^ 2 * s) := by
      rw [card_powersetCard, card_univ, Fintype.card_fin, pow_mul]
      exact Nat.choose_le_pow _ _
    calc _ ≤ (2 : ℝ) ^ (t ^ 2 * s) * (1 / 2) ^ (s * (t ^ 2 + 1)) := by
          rw [pow_mul (1 - 1 / (q : ℝ))]
          gcongr
          exact_mod_cast hc
      _ = (1 / 2) ^ s := by
          rw [show s * (t ^ 2 + 1) = t ^ 2 * s + s by ring, pow_add, ← mul_assoc, ← mul_pow]
          norm_num
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
          have : 0 < q * (t ^ 2 + 1) := by positivity
          omega)
      _ = 1 / 4 := by norm_num
  have hN : (0 : ℝ) < Fintype.card (Sym2 (Fin n) → Fin q) := by
    exact_mod_cast Fintype.card_pos
  have h3 : (Fintype.card (Sym2 (Fin n) → Fin q) : ℝ) ≤
      ∑ p ∈ P, (#(B₁ p) : ℝ) + ∑ S ∈ powersetCard s univ, (#(B₂ S) : ℝ) := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_biUnion_le card_biUnion_le))
    rw [card_univ] at this
    exact_mod_cast this
  rw [sum_congr rfl hB₁, sum_congr rfl hB₂, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    ← mul_assoc, ← mul_assoc] at h3
  nlinarith

/-! ### The bound for the exponent -/

/-- **The order `1 / k` of the exponent is best possible.** Let `k ≥ 1`. If every graph of
VC-dimension at most `k` on a finite set of `n` vertices has a clique or an independent set with at
least `n ^ δ` vertices, then `δ ≤ 12 / k`. -/
theorem le_div_of_forall_rpow_le {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (h : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), vcDim G ≤ k →
      (n : ℝ) ^ δ ≤ max G.cliqueNum G.indepNum) : δ ≤ 12 / k := by
  obtain ⟨t, ht, htk, hkt⟩ : ∃ t, 1 ≤ t ∧ 2 * t ≤ k + 1 ∧ k ≤ 2 * t :=
    ⟨(k + 1) / 2, by omega, by omega, by omega⟩
  obtain ⟨G, hG, hα⟩ := exists_not_hasBiclique ht
  have h1 := h _ G (vcDim_le_iff.2 fun S hS => by
    by_contra hlt
    exact hG (hasBiclique_of_shatters hS (by omega)))
  have h2 : max G.cliqueNum G.indepNum ≤ 2 ^ (6 * t) := by
    refine max_le ?_ ?_
    · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
      have h3 : G.cliqueNum < 2 * t := by
        by_contra hlt
        exact hG (hasBiclique_of_isClique hS.isClique (by rw [hS.card_eq]; omega))
      calc G.cliqueNum ≤ 6 * t := by omega
        _ ≤ 2 ^ (6 * t) := Nat.lt_two_pow_self.le
    · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      have h3 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
      calc G.indepNum = #S := hS.card_eq.symm
        _ ≤ 2 ^ (2 * t + 2) * (t ^ 2 + 1) := hα S hS.isIndepSet
        _ ≤ 2 ^ (2 * t + 2) * (2 ^ t * 2 ^ t) := by
          refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.mul_le_mul h3 h3))
          nlinarith
        _ = 2 ^ (4 * t + 2) := by ring
        _ ≤ 2 ^ (6 * t) := Nat.pow_le_pow_right two_pos (by omega)
  have h3 : (2 : ℝ) ^ ((t : ℝ) ^ 2 * δ) ≤ 2 ^ ((6 * t : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_mul two_pos.le]
    refine le_trans ?_ (h1.trans (by exact_mod_cast h2))
    rw [← Nat.cast_pow, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h3
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hkt' : (k : ℝ) ≤ 2 * t := by exact_mod_cast hkt
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at h3
  rw [le_div_iff₀ (by linarith)]
  rcases le_total δ 0 with hδ | hδ
  · nlinarith
  have h4 : t * δ ≤ 6 := by nlinarith
  nlinarith

end P0056
