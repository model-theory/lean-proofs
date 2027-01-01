module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# P0092: finite combinatorics

The lemmas on finite sets that are used in the construction of the model. They do not mention the
parameter `n`, and all estimates are explicit.

Let `G` be a set of pairs `(x, z)` with `x < N` and `z ∈ Z`, and let `g x z` be natural numbers. An
*inversion* consists of `z` and two numbers `x < x'` with `(x, z), (x', z) ∈ G` and
`g x' z ≤ g x z`. The main result says that, if `G` is dense and there are few inversions, then
there are three consecutive intervals such that `g x₃ z < g x₁ z + T` for many triples
`x₁ < x₂ < x₃` of points of these intervals; here `T` is much smaller than the bound for `g`.

* `P0092.exists_threshold`: the inversions between two sets are removed by one threshold.
* `P0092.exists_block`: few inversions give a block on which the values of `g` lie close together.
* `P0092.exists_cut`, `P0092.exists_cut_three`: an interval is cut into two or three long parts such
  that many pairs or triples of points with the same `z` lie in different parts.
* `P0092.exists_three_blocks`: the main result.
* `P0092.exists_interpolant`: if `σ a b ≤ τ b c` on a set `G` of triples, then there is a function
  `μ` of `b` only with `σ a b ≤ μ b ≤ τ b c` on a dense subset of `G`.
* `P0092.exists_card_le_mul_card_fiber`: the pigeonhole principle.
* `P0092.div_eq_div_of_parity`, `P0092.mod_add_of_parity`: numbers at a distance less than `W` whose
  quotients by `W` have the same parity.
-/

@[expose] public section

namespace P0092

open Finset

/-! ### Removing inversions -/

/-- Let `I` be the number of the pairs `(x, y) ∈ L × R` with `g y ≤ g x`. There is a threshold `θ`
such that at most `√I` elements of `L` have a value at least `θ`, and at most `√I` elements of `R`
have a value less than `θ`. -/
theorem exists_threshold {α : Type*} (L R : Finset α) (g : α → ℕ) :
    ∃ θ : ℕ, #{x ∈ L | θ ≤ g x} ^ 2 ≤ #{p ∈ L ×ˢ R | g p.2 ≤ g p.1} ∧
      #{x ∈ R | g x < θ} ^ 2 ≤ #{p ∈ L ×ˢ R | g p.2 ≤ g p.1} := by
  classical
  set I := #{p ∈ L ×ˢ R | g p.2 ≤ g p.1} with hI
  have hex : ∃ θ : ℕ, #{x ∈ L | θ ≤ g x} ^ 2 ≤ I := by
    refine ⟨L.sup g + 1, ?_⟩
    have : ({x ∈ L | L.sup g + 1 ≤ g x} : Finset α) = ∅ := by
      refine filter_eq_empty_iff.2 fun x hx => ?_
      have := Finset.le_sup (f := g) hx
      omega
    rw [this]
    simp
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hθ : Nat.find hex with _ | θ
  · simp
  · have hlt : I < #{x ∈ L | θ ≤ g x} ^ 2 := by
      have := Nat.find_min hex (m := θ) (by omega)
      omega
    have hprod : #{x ∈ L | θ ≤ g x} * #{x ∈ R | g x < θ + 1} ≤ I := by
      rw [← card_product]
      refine card_le_card fun p hp => ?_
      simp only [mem_product, mem_filter] at hp ⊢
      refine ⟨⟨hp.1.1, hp.2.1⟩, by omega⟩
    set a := #{x ∈ L | θ ≤ g x}
    set b := #{x ∈ R | g x < θ + 1}
    have hba : b < a := by
      by_contra hba
      have : a * a ≤ a * b := Nat.mul_le_mul_left a (not_lt.1 hba)
      nlinarith
    nlinarith

/-- Two different numbers below `2 ^ h` lie in the two halves of a dyadic interval. -/
theorem exists_dyadic_separation {h u v : ℕ} (huv : u < v) (hv : v < 2 ^ h) :
    ∃ i < h, ∃ a < 2 ^ (h - 1 - i), u / 2 ^ i = 2 * a ∧ v / 2 ^ i = 2 * a + 1 := by
  classical
  have hex : ∃ j, u / 2 ^ j = v / 2 ^ j :=
    ⟨h, by rw [Nat.div_eq_of_lt (huv.trans hv), Nat.div_eq_of_lt hv]⟩
  have hle : Nat.find hex ≤ h :=
    Nat.find_min' hex (by rw [Nat.div_eq_of_lt (huv.trans hv), Nat.div_eq_of_lt hv])
  have hspec := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  rcases hj : Nat.find hex with _ | i
  · rw [hj] at hspec
    simp only [pow_zero, Nat.div_one] at hspec
    omega
  rw [hj] at hspec hmin hle
  have hne := hmin i (by omega)
  have hmono : u / 2 ^ i ≤ v / 2 ^ i := Nat.div_le_div_right huv.le
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hspec
  refine ⟨i, by omega, v / 2 ^ i / 2, ?_, by omega, by omega⟩
  rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  have : h - 1 - i + (i + 1) = h := by omega
  rwa [this]

/-- The number of elements of a set of pairs is the sum of the numbers of elements of its rows. -/
theorem card_eq_sum_rows {α ζ : Type*} (G : Finset (α × ζ)) (Z : Finset ζ) (A : ζ → Finset α)
    (h : ∀ x z, (x, z) ∈ G ↔ z ∈ Z ∧ x ∈ A z) : #G = ∑ z ∈ Z, #(A z) := by
  simp only [card_eq_sum_ones]
  exact sum_finset_product_right G Z A fun p => h p.1 p.2

variable {ζ : Type*} [DecidableEq ζ]

theorem card_eq_sum_row {α : Type*} [DecidableEq α] {G : Finset (α × ζ)} {X : Finset α}
    {Z : Finset ζ} (hG : G ⊆ X ×ˢ Z) : #G = ∑ z ∈ Z, #{x ∈ X | (x, z) ∈ G} :=
  card_eq_sum_rows _ _ _ fun x z => by
    simp only [mem_filter]
    exact ⟨fun h => ⟨(mem_product.1 (hG h)).2, (mem_product.1 (hG h)).1, h⟩, fun h => h.2.2⟩

/-- The inversions of `g` between the intervals `[2am, (2a+1)m)` and `[(2a+1)m, (2a+2)m)`. -/
def inversions (G : Finset (ℕ × ζ)) (Z : Finset ζ) (g : ℕ → ζ → ℕ) (m a : ℕ) :
    Finset ((ℕ × ℕ) × ζ) :=
  {p ∈ (Ico (2 * a * m) ((2 * a + 1) * m) ×ˢ Ico ((2 * a + 1) * m) ((2 * a + 2) * m)) ×ˢ Z |
    (p.1.1, p.2) ∈ G ∧ (p.1.2, p.2) ∈ G ∧ g p.1.2 p.2 ≤ g p.1.1 p.2}

/-- The points that have to be removed so that there are no inversions between two neighbouring
blocks, if the thresholds `θ z` are used. -/
def badPoints (G : Finset (ℕ × ζ)) (Z : Finset ζ) (g : ℕ → ζ → ℕ) (m a : ℕ) (θ : ζ → ℕ) :
    Finset (ℕ × ζ) :=
  {p ∈ G | p.2 ∈ Z ∧ (p.1 ∈ Ico (2 * a * m) ((2 * a + 1) * m) ∧ θ p.2 ≤ g p.1 p.2 ∨
    p.1 ∈ Ico ((2 * a + 1) * m) ((2 * a + 2) * m) ∧ g p.1 p.2 < θ p.2)}

/-- One pair of neighbouring blocks: with suitable thresholds only few points are removed. -/
theorem exists_threshold_block (G : Finset (ℕ × ζ)) (Z : Finset ζ) (g : ℕ → ζ → ℕ) (m a : ℕ)
    {t : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hinv : (#(inversions G Z g m a) : ℝ) ≤ t ^ 2 * m ^ 2 * #Z) :
    ∃ θ : ζ → ℕ, (#(badPoints G Z g m a θ) : ℝ) ≤ 2 * t * m * #Z := by
  classical
  let L : ζ → Finset ℕ := fun z => {x ∈ Ico (2 * a * m) ((2 * a + 1) * m) | (x, z) ∈ G}
  let R : ζ → Finset ℕ := fun z => {x ∈ Ico ((2 * a + 1) * m) ((2 * a + 2) * m) | (x, z) ∈ G}
  let I : ζ → ℕ := fun z => #{p ∈ L z ×ˢ R z | g p.2 z ≤ g p.1 z}
  choose θ hθL hθR using fun z => exists_threshold (L z) (R z) fun x => g x z
  refine ⟨θ, ?_⟩
  have hI : #(inversions G Z g m a) = ∑ z ∈ Z, I z :=
    card_eq_sum_rows _ _ (fun z => {p ∈ L z ×ˢ R z | g p.2 z ≤ g p.1 z}) fun p z => by
      simp only [inversions, L, R, mem_filter, mem_product]
      tauto
  have hBc : #(badPoints G Z g m a θ) ≤
      ∑ z ∈ Z, (#{x ∈ L z | θ z ≤ g x z} + #{x ∈ R z | g x z < θ z}) := by
    rw [card_eq_sum_rows (badPoints G Z g m a θ) Z
      (fun z => {x ∈ L z | θ z ≤ g x z} ∪ {x ∈ R z | g x z < θ z}) fun x z => by
        simp only [badPoints, L, R, mem_filter, mem_union]
        tauto]
    exact sum_le_sum fun z _ => card_union_le _ _
  have htm : 0 < t * m := by positivity
  have hAG : ∀ c J : ℕ, c ^ 2 ≤ J → 2 * (c : ℝ) ≤ t * m + J / (t * m) := by
    intro c J hc
    have hc' : (c : ℝ) ^ 2 ≤ J := by exact_mod_cast hc
    rw [← sub_nonneg]
    have : t * m + J / (t * m) - 2 * c = ((t * m) ^ 2 + J - 2 * c * (t * m)) / (t * m) := by
      field_simp
    rw [this]
    refine div_nonneg ?_ htm.le
    nlinarith [sq_nonneg (t * m - c)]
  have hB' : (#(badPoints G Z g m a θ) : ℝ) ≤ ∑ z ∈ Z, (t * m + I z / (t * m)) := by
    refine (Nat.cast_le.2 hBc).trans ?_
    push_cast
    refine sum_le_sum fun z _ => ?_
    have h₂ := hAG _ _ (hθL z)
    have h₃ := hAG _ _ (hθR z)
    linarith
  refine hB'.trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div]
  have hI' : (∑ z ∈ Z, (I z : ℝ)) ≤ t ^ 2 * m ^ 2 * #Z := by
    refine le_trans (le_of_eq ?_) hinv
    rw [hI]
    push_cast
    rfl
  have h₄ : (∑ z ∈ Z, (I z : ℝ)) / (t * m) ≤ t * m * #Z := by
    rw [div_le_iff₀ htm]
    refine hI'.trans (le_of_eq ?_)
    ring
  linarith

theorem div_mul_eq_iff_mem_Ico {x m b : ℕ} (hm : 0 < m) :
    x / m = b ↔ x ∈ Ico (b * m) ((b + 1) * m) := by
  rw [mem_Ico, Nat.div_eq_iff hm, add_mul, one_mul]
  omega

/-- After removing few points, the values of `g` in different blocks of length `q` are ordered like
the blocks. -/
theorem exists_sorted {G : Finset (ℕ × ζ)} {Z : Finset ζ} {g : ℕ → ζ → ℕ} {h q : ℕ}
    (hq : 0 < q) (hG : G ⊆ range (2 ^ h * q) ×ˢ Z) {t : ℝ} (ht : 0 < t)
    (hinv : ∀ i < h, ∀ a < 2 ^ (h - 1 - i),
      (#(inversions G Z g (2 ^ i * q) a) : ℝ) ≤ t ^ 2 * (2 ^ i * q) ^ 2 * #Z) :
    ∃ G₁ ⊆ G, (#G : ℝ) - h * t * (2 ^ h * q) * #Z ≤ #G₁ ∧
      ∀ x x' z, (x, z) ∈ G₁ → (x', z) ∈ G₁ → x / q < x' / q → g x z < g x' z := by
  classical
  have key : ∀ i a, ∃ θ : ζ → ℕ, i < h → a < 2 ^ (h - 1 - i) →
      (#(badPoints G Z g (2 ^ i * q) a θ) : ℝ) ≤ 2 * t * (2 ^ i * q) * #Z := by
    intro i a
    by_cases hi : i < h ∧ a < 2 ^ (h - 1 - i)
    · obtain ⟨θ, hθ⟩ := exists_threshold_block G Z g (2 ^ i * q) a ht (by positivity)
        (by have := hinv i hi.1 a hi.2; push_cast; exact this)
      exact ⟨θ, fun _ _ => by push_cast at hθ; exact hθ⟩
    · exact ⟨fun _ => 0, fun h₁ h₂ => (hi ⟨h₁, h₂⟩).elim⟩
  choose θ hθ using key
  let Bad : ℕ → ℕ → Finset (ℕ × ζ) := fun i a => badPoints G Z g (2 ^ i * q) a (θ i a)
  let U : Finset (ℕ × ζ) := (range h).biUnion fun i => (range (2 ^ (h - 1 - i))).biUnion (Bad i)
  refine ⟨G \ U, sdiff_subset, ?_, ?_⟩
  · have hU : (#U : ℝ) ≤ h * t * (2 ^ h * q) * #Z := by
      have h₁ : #U ≤ ∑ i ∈ range h, ∑ a ∈ range (2 ^ (h - 1 - i)), #(Bad i a) :=
        card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le)
      have h₂ : (#U : ℝ) ≤ ∑ i ∈ range h, ∑ a ∈ range (2 ^ (h - 1 - i)), (#(Bad i a) : ℝ) := by
        exact_mod_cast h₁
      refine h₂.trans ?_
      have h₃ : ∀ i ∈ range h, ∑ a ∈ range (2 ^ (h - 1 - i)), (#(Bad i a) : ℝ) ≤
          t * (2 ^ h * q) * #Z := by
        intro i hi
        rw [mem_range] at hi
        calc ∑ a ∈ range (2 ^ (h - 1 - i)), (#(Bad i a) : ℝ)
            ≤ ∑ a ∈ range (2 ^ (h - 1 - i)), 2 * t * (2 ^ i * q) * #Z :=
              sum_le_sum fun a ha => hθ i a hi (mem_range.1 ha)
          _ = t * (2 ^ h * q) * #Z := by
              rw [sum_const, card_range, nsmul_eq_mul]
              have : (2 : ℝ) ^ h = 2 ^ (h - 1 - i) * 2 ^ i * 2 := by
                rw [← pow_add, ← pow_succ]
                congr 1
                omega
              rw [this]
              push_cast
              ring
      calc ∑ i ∈ range h, ∑ a ∈ range (2 ^ (h - 1 - i)), (#(Bad i a) : ℝ)
          ≤ ∑ i ∈ range h, t * (2 ^ h * q) * #Z := sum_le_sum h₃
        _ = h * t * (2 ^ h * q) * #Z := by
            rw [sum_const, card_range, nsmul_eq_mul]; ring
    have h₄ : #G ≤ #(G \ U) + #U := by
      have := le_card_sdiff U G
      omega
    have h₅ : (#G : ℝ) ≤ #(G \ U) + #U := by exact_mod_cast h₄
    linarith
  · intro x x' z hx hx' hlt
    rw [mem_sdiff] at hx hx'
    have hxr := mem_product.1 (hG hx.1)
    have hxr' := mem_product.1 (hG hx'.1)
    simp only [mem_range] at hxr hxr'
    have hv : x' / q < 2 ^ h := (Nat.div_lt_iff_lt_mul hq).2 hxr'.1
    obtain ⟨i, hi, a, ha, h₁, h₂⟩ := exists_dyadic_separation hlt hv
    rw [Nat.div_div_eq_div_mul, mul_comm q, div_mul_eq_iff_mem_Ico (by positivity)] at h₁ h₂
    have hnot : ∀ p ∉ U, p ∉ Bad i a := by
      intro p hp hpb
      refine hp ?_
      simp only [U, mem_biUnion, mem_range]
      exact ⟨i, hi, a, ha, hpb⟩
    have h₃ := hnot _ hx.2
    have h₄ := hnot _ hx'.2
    simp only [Bad, badPoints, mem_filter, hx.1, hx'.1, hxr.2, h₁, true_and, not_or, not_and,
      not_lt, not_le] at h₃ h₄
    have h₅ := h₄.2 h₂
    exact lt_of_lt_of_le h₃.1 h₅

/-- If the values of `g` are less than `W` and ordered like the blocks, then on most
blocks they lie close together. -/
theorem exists_narrow {G : Finset (ℕ × ζ)} {Z : Finset ζ} {g : ℕ → ζ → ℕ} {K q W T : ℕ}
    (hq : 0 < q) (hG : G ⊆ range (K * q) ×ˢ Z) (hW : ∀ p ∈ G, g p.1 p.2 < W)
    (hs : ∀ x x' z, (x, z) ∈ G → (x', z) ∈ G → x / q < x' / q → g x z < g x' z)
    {s : ℝ} (hT : (W : ℝ) ≤ s * K * (T + 1)) :
    ∃ G₁ ⊆ G, (#G : ℝ) - s * (K * q) * #Z ≤ #G₁ ∧
      ∀ x x' z, (x, z) ∈ G₁ → (x', z) ∈ G₁ → x / q = x' / q → g x' z < g x z + T := by
  classical
  -- the convex hull of the values on the block `u`
  let J : ℕ → ζ → Finset ℕ := fun u z => {y ∈ range W | ∃ x x', (x, z) ∈ G ∧ (x', z) ∈ G ∧
    x / q = u ∧ x' / q = u ∧ g x z ≤ y ∧ y ≤ g x' z}
  have hdisj : ∀ z, ((range K : Finset ℕ) : Set ℕ).PairwiseDisjoint fun u => J u z := by
    have h : ∀ z u u', u < u' → Disjoint (J u z) (J u' z) := by
      intro z u u' huu'
      rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [J, mem_filter] at hy hy'
      obtain ⟨-, x₁, x₂, -, h₂, -, h₂', -, h₃⟩ := hy
      obtain ⟨-, x₃, x₄, h₄, -, h₄', -, h₅, -⟩ := hy'
      have := hs x₂ x₃ z h₂ h₄ (by omega)
      omega
    intro z u _ u' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h z u u' hlt
    · exact (h z u' u hlt).symm
  have hJ : ∀ z, ∑ u ∈ range K, #(J u z) ≤ W := by
    intro z
    rw [← card_biUnion (hdisj z)]
    calc #((range K).biUnion fun u => J u z) ≤ #(range W) :=
          card_le_card (biUnion_subset.2 fun u _ => filter_subset _ _)
      _ = W := card_range W
  -- the blocks with a long hull
  let Bad : ζ → Finset ℕ := fun z => {u ∈ range K | T < #(J u z)}
  have hBad : ∀ z, (#(Bad z) : ℝ) ≤ s * K := by
    intro z
    have h₁ : #(Bad z) * (T + 1) ≤ W := by
      calc #(Bad z) * (T + 1) = ∑ u ∈ Bad z, (T + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ Bad z, #(J u z) := sum_le_sum fun u hu => (mem_filter.1 hu).2
        _ ≤ ∑ u ∈ range K, #(J u z) := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ W := hJ z
    have h₂ : (#(Bad z) : ℝ) * (T + 1) ≤ W := by exact_mod_cast h₁
    exact le_of_mul_le_mul_right (h₂.trans hT) (by positivity)
  refine ⟨{p ∈ G | #(J (p.1 / q) p.2) ≤ T}, filter_subset _ _, ?_, ?_⟩
  · set N : Finset (ℕ × ζ) := {p ∈ G | ¬ #(J (p.1 / q) p.2) ≤ T} with hN
    have h₁ : #N ≤ ∑ z ∈ Z, #(Bad z) * q := by
      rw [card_eq_sum_row ((filter_subset _ _).trans hG)]
      refine sum_le_sum fun z _ => ?_
      calc #{x ∈ range (K * q) | (x, z) ∈ N} ≤ #(Bad z ×ˢ range q) := by
            refine card_le_card_of_injOn (fun x => (x / q, x % q)) ?_ ?_
            · intro x hx
              simp only [hN, coe_filter, mem_filter, mem_range, Set.mem_ofPred_eq] at hx
              simp only [Bad, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range]
              exact ⟨⟨(Nat.div_lt_iff_lt_mul hq).2 hx.1, not_le.1 hx.2.2⟩, Nat.mod_lt _ hq⟩
            · intro x _ x' _ h
              simp only [Prod.mk.injEq] at h
              rw [← Nat.div_add_mod x q, ← Nat.div_add_mod x' q, h.1, h.2]
        _ = #(Bad z) * q := by rw [card_product, card_range]
    have h₂ : (#N : ℝ) ≤ s * (K * q) * #Z := by
      calc (#N : ℝ) ≤ ∑ z ∈ Z, (#(Bad z) : ℝ) * q := by exact_mod_cast h₁
        _ ≤ ∑ z ∈ Z, s * K * q := sum_le_sum fun z _ => by gcongr; exact hBad z
        _ = s * (K * q) * #Z := by rw [sum_const, nsmul_eq_mul]; ring
    have h₃ : #{p ∈ G | #(J (p.1 / q) p.2) ≤ T} + #N = #G := card_filter_add_card_filter_not _
    have h₄ : (#{p ∈ G | #(J (p.1 / q) p.2) ≤ T} : ℝ) + #N = #G := by exact_mod_cast h₃
    linarith
  · intro x x' z hx hx' hxx'
    simp only [mem_filter] at hx hx'
    by_contra hcon
    rw [not_lt] at hcon
    have h₁ : Icc (g x z) (g x' z) ⊆ J (x / q) z := by
      intro y hy
      rw [mem_Icc] at hy
      simp only [J, mem_filter, mem_range]
      exact ⟨hy.2.trans_lt (hW _ hx'.1), x, x', hx.1, hx'.1, rfl, hxx'.symm, hy.1, hy.2⟩
    have h₂ := (card_le_card h₁).trans hx.2
    rw [Nat.card_Icc] at h₂
    omega

omit [DecidableEq ζ] in
/-- Averaging over the blocks of length `q`. -/
theorem exists_dense_block {G : Finset (ℕ × ζ)} {Z : Finset ζ} {K q : ℕ} (hK : 0 < K) (hq : 0 < q)
    (hG : G ⊆ range (K * q) ×ˢ Z) {c : ℝ} (hc : c * (K * q) * #Z ≤ #G) :
    ∃ u < K, c * q * #Z ≤ #{p ∈ G | p.1 / q = u} := by
  by_contra hcon
  push Not at hcon
  have h₁ : #G = ∑ u ∈ range K, #{p ∈ G | p.1 / q = u} :=
    card_eq_sum_card_fiberwise fun p hp => by
      have := (mem_product.1 (hG hp)).1
      rw [mem_range] at this
      simpa using (Nat.div_lt_iff_lt_mul hq).2 this
  have h₂ : ∑ u ∈ range K, (#{p ∈ G | p.1 / q = u} : ℝ) < ∑ u ∈ range K, c * q * #Z :=
    sum_lt_sum_of_nonempty ⟨0, by simpa using hK⟩ fun u hu => hcon u (by simpa using hu)
  rw [sum_const, card_range, nsmul_eq_mul] at h₂
  have h₃ : (#G : ℝ) = ∑ u ∈ range K, (#{p ∈ G | p.1 / q = u} : ℝ) := by exact_mod_cast h₁
  have h₄ : (K : ℝ) * (c * q * #Z) = c * (K * q) * #Z := by ring
  linarith

/-- If there are few inversions, then there is a block of length `q` with a dense set of points on
which the values of `g` lie close together. -/
theorem exists_block {G : Finset (ℕ × ζ)} {Z : Finset ζ} {g : ℕ → ζ → ℕ} {h q W T : ℕ}
    (hq : 0 < q) (hG : G ⊆ range (2 ^ h * q) ×ˢ Z) (hW : ∀ p ∈ G, g p.1 p.2 < W)
    {t s d : ℝ} (ht : 0 < t)
    (hinv : ∀ i < h, ∀ a < 2 ^ (h - 1 - i),
      (#(inversions G Z g (2 ^ i * q) a) : ℝ) ≤ t ^ 2 * (2 ^ i * q) ^ 2 * #Z)
    (hT : (W : ℝ) ≤ s * 2 ^ h * (T + 1)) (hd : d * (2 ^ h * q) * #Z ≤ #G) :
    ∃ u < 2 ^ h, ∃ G₂ ⊆ G, (∀ p ∈ G₂, p.1 / q = u) ∧ (d - h * t - s) * q * #Z ≤ #G₂ ∧
      ∀ x x' z, (x, z) ∈ G₂ → (x', z) ∈ G₂ → g x' z < g x z + T := by
  obtain ⟨G₁, hG₁, hc₁, hs₁⟩ := exists_sorted hq hG ht hinv
  obtain ⟨G₂, hG₂, hc₂, hs₂⟩ := exists_narrow (K := 2 ^ h) (T := T) hq (hG₁.trans hG)
    (fun p hp => hW p (hG₁ hp)) hs₁ (s := s) (by push_cast; exact hT)
  obtain ⟨u, hu, hc₃⟩ := exists_dense_block (K := 2 ^ h) (c := d - h * t - s) (by positivity) hq
    (hG₂.trans (hG₁.trans hG)) (by push_cast at hc₂ ⊢; linarith)
  refine ⟨u, hu, {p ∈ G₂ | p.1 / q = u}, (filter_subset _ _).trans (hG₂.trans hG₁),
    fun p hp => (mem_filter.1 hp).2, hc₃, fun x x' z hx hx' => ?_⟩
  rw [mem_filter] at hx hx'
  exact hs₂ x x' z hx.1 hx'.1 (hx.2.trans hx'.2.symm)

/-! ### Cutting an interval -/

/-- The sum over all cuts `s ∈ A` of the number of pairs of elements of `A` that `s` separates. -/
theorem sum_card_lt_mul_card_le (A : Finset ℕ) :
    2 * ∑ s ∈ A, #{x ∈ A | x < s} + #A = #A ^ 2 ∧
      6 * ∑ s ∈ A, #{x ∈ A | x < s} * #{x ∈ A | s ≤ x} + #A = #A ^ 3 := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert m A hm ih =>
    have hmA : m ∉ A := fun h => lt_irrefl _ (hm m h)
    have h₁ : #{x ∈ insert m A | x < m} = #A := by
      rw [filter_insert, ite_eq_right (lt_irrefl m), filter_true_of_mem hm]
    have h₂ : #{x ∈ insert m A | m ≤ x} = 1 := by
      rw [filter_insert, ite_eq_left le_rfl, filter_false_of_mem fun x hx => not_le.2 (hm x hx)]
      simp
    have h₃ : ∀ s ∈ A, #{x ∈ insert m A | x < s} = #{x ∈ A | x < s} := fun s hs => by
      rw [filter_insert, ite_eq_right (not_lt.2 (hm s hs).le)]
    have h₄ : ∀ s ∈ A, #{x ∈ insert m A | s ≤ x} = #{x ∈ A | s ≤ x} + 1 := fun s hs => by
      rw [filter_insert, ite_eq_left (hm s hs).le, card_insert_of_notMem (by simp [hmA])]
    have h₅ : ∑ s ∈ A, #{x ∈ insert m A | x < s} = ∑ s ∈ A, #{x ∈ A | x < s} := sum_congr rfl h₃
    have h₆ : ∑ s ∈ A, #{x ∈ insert m A | x < s} * #{x ∈ insert m A | s ≤ x} =
        ∑ s ∈ A, #{x ∈ A | x < s} * #{x ∈ A | s ≤ x} + ∑ s ∈ A, #{x ∈ A | x < s} := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s hs => by rw [h₃ s hs, h₄ s hs]; ring
    rw [sum_insert hmA, sum_insert hmA, h₁, h₂, h₅, h₆, card_insert_of_notMem hmA]
    obtain ⟨ih₁, ih₂⟩ := ih
    constructor
    · linear_combination ih₁
    · linear_combination ih₂ + 3 * ih₁

/-- An interval of length `q` can be cut into two long parts such that many pairs of points of `G`
with the same second entry are separated by the cut. -/
theorem exists_cut {G : Finset (ℕ × ζ)} {Z : Finset ζ} {q : ℕ} (hG : G ⊆ range q ×ˢ Z) {d : ℝ}
    (hd0 : 0 < d) (hd : d * q * #Z ≤ #G) (hq : 2 ≤ d * q) (hZ : Z.Nonempty) :
    ∃ s < q, d ^ 3 / 8 * q ≤ s ∧ d ^ 3 / 8 * q ≤ q - s ∧
      d ^ 3 / 8 * (s * (q - s)) * #Z ≤
        #{p ∈ (range q ×ˢ range q) ×ˢ Z |
          p.1.1 < s ∧ s ≤ p.1.2 ∧ (p.1.1, p.2) ∈ G ∧ (p.1.2, p.2) ∈ G} := by
  classical
  set N : ℕ → ℕ := fun s => #{p ∈ (range q ×ˢ range q) ×ˢ Z |
          p.1.1 < s ∧ s ≤ p.1.2 ∧ (p.1.1, p.2) ∈ G ∧ (p.1.2, p.2) ∈ G} with hN
  let A : ζ → Finset ℕ := fun z => {x ∈ range q | (x, z) ∈ G}
  have hq0 : (0 : ℝ) < q := by
    by_contra hcon
    nlinarith [not_lt.1 hcon]
  have hz0 : (0 : ℝ) < #Z := by exact_mod_cast hZ.card_pos
  -- the number `N s` as a sum over `Z`
  have hNs : ∀ s, N s = ∑ z ∈ Z, #{x ∈ A z | x < s} * #{x ∈ A z | s ≤ x} := by
    intro s
    simp only [← card_product]
    exact card_eq_sum_rows _ _ _ fun p z => by
      simp only [A, mem_filter, mem_product]
      tauto
  -- the upper bound for `N s`
  have hNle : ∀ s < q, (N s : ℝ) ≤ s * (q - s) * #Z := by
    intro s hs
    have h₁ : N s ≤ ∑ z ∈ Z, s * (q - s) := by
      rw [hNs]
      refine sum_le_sum fun z _ => Nat.mul_le_mul ?_ ?_
      · calc #{x ∈ A z | x < s} ≤ #(range s) :=
              card_le_card fun x hx => by simpa using (mem_filter.1 hx).2
          _ = s := card_range s
      · calc #{x ∈ A z | s ≤ x} ≤ #(Ico s q) := card_le_card fun x hx => by
              simp only [A, mem_filter, mem_range] at hx
              simp [hx.2, hx.1.1]
          _ = q - s := by simp
    have h₂ : (N s : ℝ) ≤ ((∑ z ∈ Z, s * (q - s) : ℕ) : ℝ) := by exact_mod_cast h₁
    refine h₂.trans (le_of_eq ?_)
    rw [sum_const, smul_eq_mul]
    push_cast [Nat.cast_sub hs.le]
    ring
  -- the lower bound for the sum
  have hsum : ∑ z ∈ Z, (#(A z) : ℝ) = #G := by
    rw [card_eq_sum_row hG]
    push_cast
    rfl
  have hS : (∑ z ∈ Z, (#(A z) : ℝ) ^ 3) ≤ 6 * ∑ s ∈ range q, (N s : ℝ) + #G := by
    have h₁ : ∑ z ∈ Z, #(A z) ^ 3 ≤ 6 * ∑ s ∈ range q, N s + ∑ z ∈ Z, #(A z) := by
      have h₂ : ∑ s ∈ range q, N s =
          ∑ z ∈ Z, ∑ s ∈ range q, #{x ∈ A z | x < s} * #{x ∈ A z | s ≤ x} := by
        rw [sum_comm]
        exact sum_congr rfl fun s _ => hNs s
      rw [h₂, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      rw [← (sum_card_lt_mul_card_le (A z)).2]
      gcongr
      exact filter_subset _ _
    rw [← hsum]
    exact_mod_cast h₁
  have hcube : (#G : ℝ) ^ 3 ≤ (#Z : ℝ) ^ 2 * ∑ z ∈ Z, (#(A z) : ℝ) ^ 3 := by
    rw [← hsum]
    exact pow_sum_le_card_mul_sum_pow (fun z _ => Nat.cast_nonneg _) 2
  set D : ℝ := ((#G : ℕ) : ℝ)
  set S : ℝ := ∑ s ∈ range q, (N s : ℝ)
  set z₀ : ℝ := ((#Z : ℕ) : ℝ)
  have hD2 : 2 * z₀ ≤ D := le_trans (by gcongr) hd
  have hDpos : 0 < D := by linarith
  have hSlow : d ^ 3 * q ^ 3 * z₀ / 8 ≤ S := by
    have h₁ : (d * q * z₀) ^ 3 ≤ D ^ 3 := by gcongr
    have h₂ : D ^ 3 ≤ z₀ ^ 2 * (6 * S + D) := hcube.trans (by gcongr)
    have h₃ : z₀ ^ 2 * D * 4 ≤ D ^ 3 := by
      have h : (2 * z₀) ^ 2 ≤ D ^ 2 := by gcongr
      linarith [mul_le_mul_of_nonneg_left h hDpos.le]
    have h₄ : z₀ ^ 2 * (d ^ 3 * q ^ 3 * z₀ / 8) ≤ z₀ ^ 2 * S := by
      have h : (d * q * z₀) ^ 3 = z₀ ^ 2 * (d ^ 3 * q ^ 3 * z₀) := by ring
      linarith
    exact le_of_mul_le_mul_left h₄ (by positivity)
  -- choose the cut
  obtain ⟨s, hs, hsN⟩ : ∃ s ∈ range q, d ^ 3 * q ^ 2 * z₀ / 8 ≤ N s := by
    by_contra hcon
    push Not at hcon
    have hne : (range q).Nonempty := by
      have : 0 < q := by exact_mod_cast hq0
      exact ⟨0, by simpa using this⟩
    have h₁ := sum_lt_sum_of_nonempty hne hcon
    rw [sum_const, card_range, nsmul_eq_mul] at h₁
    have h₂ : (q : ℝ) * (d ^ 3 * q ^ 2 * z₀ / 8) = d ^ 3 * q ^ 3 * z₀ / 8 := by ring
    linarith
  rw [mem_range] at hs
  have hsq : (s : ℝ) < q := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hle := hsN.trans (hNle s hs)
  have hle' : d ^ 3 * q ^ 2 / 8 ≤ s * (q - s) := by
    refine le_of_mul_le_mul_right ?_ hz0
    linarith
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hq0
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hq0
    nlinarith
  · refine le_trans ?_ hsN
    have h₁ : (s : ℝ) * (q - s) ≤ q ^ 2 := by nlinarith
    calc d ^ 3 / 8 * (s * (q - s)) * z₀ ≤ d ^ 3 / 8 * q ^ 2 * z₀ := by gcongr
      _ = d ^ 3 * q ^ 2 * z₀ / 8 := by ring

/-- The density that remains when an interval is cut into three parts. -/
noncomputable def cutDensity (d : ℝ) : ℝ := (d ^ 3 / 8) ^ 4 / 8

/-- An interval of length `q` can be cut into three long parts such that there are many triples of
points of `G` with the same second entry, one in each part. -/
theorem exists_cut_three {G : Finset (ℕ × ζ)} {Z : Finset ζ} {q : ℕ} (hG : G ⊆ range q ×ˢ Z) {d : ℝ}
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hd : d * q * #Z ≤ #G) (hq : 2 ≤ cutDensity d * q)
    (hZ : Z.Nonempty) :
    ∃ s₁ s₂ : ℕ, cutDensity d * q ≤ s₁ ∧ (s₁ : ℝ) + cutDensity d * q ≤ s₂ ∧
      (s₂ : ℝ) + cutDensity d * q ≤ q ∧
      cutDensity d * (s₁ * (s₂ - s₁) * (q - s₂)) * #Z ≤
        #{p ∈ (range s₁ ×ˢ Ico s₁ s₂ ×ˢ Ico s₂ q) ×ˢ Z |
          (p.1.1, p.2) ∈ G ∧ (p.1.2.1, p.2) ∈ G ∧ (p.1.2.2, p.2) ∈ G} := by
  classical
  -- the constants
  set e : ℝ := d ^ 3 / 8 with he
  have hcd : cutDensity d = e ^ 3 / 8 * e := by rw [cutDensity]; ring
  have he0 : 0 < e := by positivity
  have hd3 : d ^ 3 ≤ d := pow_le_of_le_one hd0.le hd1 (by norm_num)
  have hed : e ≤ d := by linarith
  have he1 : e ≤ 1 := hed.trans hd1
  have he31 : e ^ 3 / 8 ≤ 1 := by
    have : e ^ 3 ≤ 1 := pow_le_one₀ he0.le he1
    linarith
  have hce : cutDensity d ≤ e := by
    rw [hcd]
    exact mul_le_of_le_one_left he0.le he31
  have hce3 : cutDensity d ≤ e ^ 3 / 8 := by
    rw [hcd]
    exact mul_le_of_le_one_right (by positivity) he1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- the first cut
  have hq₁ : 2 ≤ d * q := hq.trans (by gcongr; exact hce.trans hed)
  obtain ⟨s₁, hs₁, h₁, h₂, h₃⟩ := exists_cut hG hd0 hd hq₁ hZ
  rw [← he] at h₁ h₂ h₃
  have hqs : ((q - s₁ : ℕ) : ℝ) = q - s₁ := Nat.cast_sub hs₁.le
  have hs₁0 : 0 < s₁ := by
    have : (0 : ℝ) < s₁ := by
      have : cutDensity d * q ≤ e * q := by gcongr
      linarith
    exact_mod_cast this
  -- the set for the second cut
  let G' : Finset (ℕ × (ℕ × ζ)) := {p ∈ range (q - s₁) ×ˢ (range s₁ ×ˢ Z) |
    (p.2.1, p.2.2) ∈ G ∧ (s₁ + p.1, p.2.2) ∈ G}
  have hG'c : #{p ∈ (range q ×ˢ range q) ×ˢ Z |
      p.1.1 < s₁ ∧ s₁ ≤ p.1.2 ∧ (p.1.1, p.2) ∈ G ∧ (p.1.2, p.2) ∈ G} ≤ #G' := by
    refine card_le_card_of_injOn (fun p => (p.1.2 - s₁, (p.1.1, p.2))) ?_ ?_
    · rintro ⟨⟨x, x'⟩, z⟩ hp
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp
      obtain ⟨⟨⟨_, hx'⟩, hz⟩, hxs, hsx, hx, hy⟩ := hp
      simp only [G', coe_filter, mem_product, mem_range, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, hxs, hz⟩, hx, ?_⟩
      rwa [Nat.add_sub_cancel' hsx]
    · rintro ⟨⟨x₁, x₁'⟩, z₁⟩ hp₁ ⟨⟨x₂, x₂'⟩, z₂⟩ hp₂ h
      simp only [coe_filter, Set.mem_ofPred_eq] at hp₁ hp₂
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨⟨h.2.1, by omega⟩, h.2.2⟩
  have hd' : e * ((q - s₁ : ℕ) : ℝ) * #(range s₁ ×ˢ Z) ≤ #G' := by
    have h₄ : (#{p ∈ (range q ×ˢ range q) ×ˢ Z |
      p.1.1 < s₁ ∧ s₁ ≤ p.1.2 ∧ (p.1.1, p.2) ∈ G ∧ (p.1.2, p.2) ∈ G} : ℝ) ≤ #G' := by
      exact_mod_cast hG'c
    refine le_trans (le_of_eq ?_) (h₃.trans h₄)
    rw [card_product, card_range, hqs]
    push_cast
    ring
  have hq₂ : 2 ≤ e * ((q - s₁ : ℕ) : ℝ) := by
    rw [hqs]
    calc (2 : ℝ) ≤ cutDensity d * q := hq
      _ = e ^ 3 / 8 * (e * q) := by rw [hcd]; ring
      _ ≤ e * (q - s₁) := by
          refine mul_le_mul ?_ h₂ (by positivity) he0.le
          have : e ^ 3 ≤ e := pow_le_of_le_one he0.le he1 (by norm_num)
          linarith
  -- the second cut
  obtain ⟨s₂, hs₂, k₁, k₂, k₃⟩ := exists_cut (filter_subset _ _ : G' ⊆ _) he0 hd' hq₂
    (by simpa using ⟨hs₁0.ne', hZ⟩)
  rw [hqs] at k₁ k₂ k₃
  have hle : cutDensity d * q ≤ e ^ 3 / 8 * (q - s₁) := by
    rw [hcd, mul_assoc]
    gcongr
  refine ⟨s₁, s₁ + s₂, le_trans (by gcongr) h₁, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · have hcard : #{p ∈ (range (q - s₁) ×ˢ range (q - s₁)) ×ˢ (range s₁ ×ˢ Z) |
        p.1.1 < s₂ ∧ s₂ ≤ p.1.2 ∧ (p.1.1, p.2) ∈ G' ∧ (p.1.2, p.2) ∈ G'} ≤
        #{p ∈ (range s₁ ×ˢ Ico s₁ (s₁ + s₂) ×ˢ Ico (s₁ + s₂) q) ×ˢ Z |
          (p.1.1, p.2) ∈ G ∧ (p.1.2.1, p.2) ∈ G ∧ (p.1.2.2, p.2) ∈ G} := by
      refine card_le_card_of_injOn (fun p => ((p.2.1, s₁ + p.1.1, s₁ + p.1.2), p.2.2)) ?_ ?_
      · rintro ⟨⟨y, y'⟩, x, z⟩ hp
        simp only [G', coe_filter, mem_filter, mem_product, mem_range, Set.mem_ofPred_eq] at hp
        simp only [coe_filter, mem_product, mem_range, mem_Ico, Set.mem_ofPred_eq]
        obtain ⟨⟨⟨hy, hy'⟩, hx, hz⟩, hys, hsy, ⟨-, hG₁, hG₂⟩, -, -, hG₃⟩ := hp
        exact ⟨⟨⟨hx, by omega, by omega⟩, hz⟩, hG₁, hG₂, hG₃⟩
      · rintro ⟨⟨y₁, y₁'⟩, x₁, z₁⟩ _ ⟨⟨y₂, y₂'⟩, x₂, z₂⟩ _ h
        simp only [Prod.mk.injEq] at h ⊢
        exact ⟨⟨by omega, by omega⟩, h.1.1, h.2⟩
    refine le_trans ?_ (k₃.trans (by exact_mod_cast hcard))
    rw [card_product, card_range]
    push_cast
    have hs₂0 : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg _
    have hr : (0 : ℝ) ≤ q - s₁ - s₂ := le_trans (by
      have : (0 : ℝ) ≤ q - s₁ := by rw [← hqs]; exact Nat.cast_nonneg _
      positivity) k₂
    calc cutDensity d * (s₁ * (s₁ + s₂ - s₁) * (q - (s₁ + s₂))) * #Z
        = cutDensity d * (s₂ * (q - s₁ - s₂)) * (s₁ * #Z) := by ring
      _ ≤ e ^ 3 / 8 * (s₂ * (q - s₁ - s₂)) * (s₁ * #Z) := by gcongr

/-- If there are few inversions, then there are three consecutive intervals and
many triples of points in them for which the values of `g` differ by less than `T`. -/
theorem exists_three_blocks {G : Finset (ℕ × ζ)} {Z : Finset ζ} {g : ℕ → ζ → ℕ} {h q W T : ℕ}
    (hG : G ⊆ range (2 ^ h * q) ×ˢ Z) (hW : ∀ p ∈ G, g p.1 p.2 < W)
    {t s d : ℝ} (ht : 0 < t)
    (hinv : ∀ i < h, ∀ a < 2 ^ (h - 1 - i),
      (#(inversions G Z g (2 ^ i * q) a) : ℝ) ≤ t ^ 2 * (2 ^ i * q) ^ 2 * #Z)
    (hT : (W : ℝ) ≤ s * 2 ^ h * (T + 1)) (hd : 2 * d * (2 ^ h * q) * #Z ≤ #G)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hts : h * t + s ≤ d) (hq : 2 ≤ cutDensity d * q)
    (hZ : Z.Nonempty) :
    0 < T ∧ ∃ (v : Fin 4 → ℕ) (Q : Finset ((Fin 3 → ℕ) × ζ)),
      (∀ j : Fin 3, (v j.castSucc : ℝ) + cutDensity d * q ≤ v j.succ ∧ v j.succ ≤ 2 ^ h * q) ∧
      (∀ p ∈ Q, p.2 ∈ Z ∧ (∀ j, p.1 j ∈ Ico (v j.castSucc) (v j.succ) ∧ (p.1 j, p.2) ∈ G) ∧
        g (p.1 2) p.2 < g (p.1 0) p.2 + T) ∧
      cutDensity d * (∏ j : Fin 3, ((v j.succ : ℝ) - v j.castSucc)) * #Z ≤ #Q := by
  classical
  have hcd0 : 0 < cutDensity d := by unfold cutDensity; positivity
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp at hq
      linarith
    · exact hq0
  obtain ⟨u, hu, G₂, hG₂, hdiv, hc₂, hs₂⟩ := exists_block hq0 hG hW ht hinv hT hd
  have hc₂' : d * q * #Z ≤ #G₂ := le_trans (by gcongr; linarith) hc₂
  have hz0 : (0 : ℝ) < #Z := by exact_mod_cast hZ.card_pos
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) < #G₂ := lt_of_lt_of_le (by positivity) hc₂'
    obtain ⟨⟨x, z⟩, hx⟩ := card_pos.1 (by exact_mod_cast this : 0 < #G₂)
    have := hs₂ x x z hx hx
    omega
  -- move the block to the origin
  let G₃ : Finset (ℕ × ζ) := {p ∈ range q ×ˢ Z | (u * q + p.1, p.2) ∈ G₂}
  have hG₃ : #G₂ ≤ #G₃ := by
    refine card_le_card_of_injOn (fun p => (p.1 % q, p.2)) ?_ ?_
    · rintro ⟨x, z⟩ hp
      rw [mem_coe] at hp
      have hx : u * q + x % q = x := by
        rw [← hdiv _ hp, mul_comm]
        exact Nat.div_add_mod x q
      simp only [G₃, coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, hx]
      exact ⟨⟨Nat.mod_lt _ hq0, (mem_product.1 (hG (hG₂ hp))).2⟩, hp⟩
    · rintro ⟨x, z⟩ hp ⟨x', z'⟩ hp' hxx'
      rw [mem_coe] at hp hp'
      simp only [Prod.mk.injEq] at hxx' ⊢
      refine ⟨?_, hxx'.2⟩
      rw [← Nat.div_add_mod x q, ← Nat.div_add_mod x' q, hxx'.1]
      have h₁ := hdiv _ hp
      have h₂ := hdiv _ hp'
      simp only at h₁ h₂
      rw [h₁, h₂]
  obtain ⟨s₁, s₂, h₁, h₂, h₃, h₄⟩ := exists_cut_three (filter_subset _ _ : G₃ ⊆ _) hd0 hd1
    (hc₂'.trans (by exact_mod_cast hG₃)) hq hZ
  let P : Finset ((ℕ × ℕ × ℕ) × ζ) := {p ∈ (range s₁ ×ˢ Ico s₁ s₂ ×ˢ Ico s₂ q) ×ˢ Z |
          (p.1.1, p.2) ∈ G₃ ∧ (p.1.2.1, p.2) ∈ G₃ ∧ (p.1.2.2, p.2) ∈ G₃}
  let ι : (ℕ × ℕ × ℕ) × ζ → (Fin 3 → ℕ) × ζ :=
    fun p => (![u * q + p.1.1, u * q + p.1.2.1, u * q + p.1.2.2], p.2)
  have hι : Function.Injective ι := by
    rintro ⟨⟨x₁, x₂, x₃⟩, z⟩ ⟨⟨y₁, y₂, y₃⟩, z'⟩ h
    simp only [ι, Prod.mk.injEq, Matrix.vecCons_inj] at h ⊢
    exact ⟨⟨by omega, by omega, by omega⟩, h.2⟩
  have hle : u * q + q ≤ 2 ^ h * q := by
    calc u * q + q = (u + 1) * q := by ring
      _ ≤ 2 ^ h * q := Nat.mul_le_mul_right q hu
  have hpos : 0 < cutDensity d * q := by linarith
  have h₂' : s₁ ≤ s₂ := by exact_mod_cast (by linarith : (s₁ : ℝ) ≤ s₂)
  have h₃' : s₂ ≤ q := by exact_mod_cast (by linarith : (s₂ : ℝ) ≤ q)
  refine ⟨![u * q, u * q + s₁, u * q + s₂, u * q + q], P.image ι, ?_, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    exact ⟨⟨by linarith, by omega⟩, ⟨by simpa [add_assoc] using h₂, by simpa using by omega⟩,
      ⟨by simpa [add_assoc] using h₃, by simpa using hle⟩, trivial⟩
  · intro p hp
    obtain ⟨⟨⟨x₁, x₂, x₃⟩, z⟩, hx, rfl⟩ := mem_image.1 hp
    simp only [P, G₃, mem_filter, mem_product, mem_range, mem_Ico] at hx
    obtain ⟨⟨⟨hx₁, hx₂, hx₃⟩, hz⟩, ⟨-, hy₁⟩, ⟨-, hy₂⟩, -, hy₃⟩ := hx
    refine ⟨hz, ?_, hs₂ _ _ _ hy₁ hy₃⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, mem_Ico]
    refine ⟨⟨by simp [ι, hx₁], hG₂ hy₁⟩, ⟨by simpa [ι] using hx₂, hG₂ hy₂⟩,
      ⟨by simpa [ι] using hx₃, hG₂ hy₃⟩, trivial⟩
  · rw [card_image_of_injective _ hι, Fin.prod_univ_three]
    refine le_trans (le_of_eq ?_) h₄
    simp

/-! ### Interpolation -/

/-- One fibre of `P0092.exists_interpolant`: some `a'` is above many points of `G`. -/
theorem exists_interpolant_fiber {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (u : Finset α) (y : Finset γ) (G : Finset (α × γ)) (hG : G ⊆ u ×ˢ y) (hne : u.Nonempty)
    (s : α → ℕ) :
    ∃ a' ∈ u, #G ^ 2 ≤ 2 * (#u * #y) * #{p ∈ G | (a', p.2) ∈ G ∧ s p.1 ≤ s a'} := by
  -- the row of `c`, and the set of all `((a, c), a')` with `s a ≤ s a'`
  let A : γ → Finset α := fun c => {a ∈ u | (a, c) ∈ G}
  let P : Finset ((α × γ) × α) := {p ∈ G ×ˢ u | (p.2, p.1.2) ∈ G ∧ s p.1.1 ≤ s p.2}
  have hP : #P = ∑ a' ∈ u, #{p ∈ G | (a', p.2) ∈ G ∧ s p.1 ≤ s a'} :=
    card_eq_sum_rows _ _ _ fun p a' => by
      simp only [P, mem_filter, mem_product]
      tauto
  have hrow : ∑ c ∈ y, #{q ∈ A c ×ˢ A c | s q.1 ≤ s q.2} ≤ #P := by
    rw [← card_sigma]
    refine card_le_card_of_injOn (fun q => ((q.2.1, q.1), q.2.2)) ?_ ?_
    · rintro ⟨c, a, a'⟩ hq
      simp only [A, coe_sigma, Set.mem_sigma_iff, coe_filter, mem_product, mem_filter,
        Set.mem_ofPred_eq] at hq
      simp only [P, coe_filter, mem_product, Set.mem_ofPred_eq]
      tauto
    · rintro ⟨c, a, a'⟩ _ ⟨d, b, b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl
  have hsymm : ∀ c, #(A c) ^ 2 ≤ 2 * #{q ∈ A c ×ˢ A c | s q.1 ≤ s q.2} := by
    intro c
    have h₂ : #{q ∈ A c ×ˢ A c | s q.2 ≤ s q.1} ≤ #{q ∈ A c ×ˢ A c | s q.1 ≤ s q.2} := by
      refine card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn
      rintro ⟨a, a'⟩ hq
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, Prod.swap] at hq ⊢
      tauto
    have h₃ : #(A c ×ˢ A c) ≤
        #{q ∈ A c ×ˢ A c | s q.1 ≤ s q.2} + #{q ∈ A c ×ˢ A c | s q.2 ≤ s q.1} := by
      rw [← card_union_add_card_inter, ← filter_or]
      exact le_add_right (card_le_card fun q hq => mem_filter.2 ⟨hq, le_total _ _⟩)
    rw [card_product] at h₃
    nlinarith
  have hle : #G ^ 2 ≤ 2 * #y * #P := by
    calc #G ^ 2 = (∑ c ∈ y, #(A c)) ^ 2 := by rw [card_eq_sum_row hG]
      _ ≤ #y * ∑ c ∈ y, #(A c) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ #y * ∑ c ∈ y, 2 * #{q ∈ A c ×ˢ A c | s q.1 ≤ s q.2} := by gcongr; exact hsymm _
      _ ≤ #y * (2 * #P) := by rw [← mul_sum]; gcongr
      _ = 2 * #y * #P := by ring
  obtain ⟨a', ha', hmax⟩ :=
    exists_max_image u (fun a' => #{p ∈ G | (a', p.2) ∈ G ∧ s p.1 ≤ s a'}) hne
  refine ⟨a', ha', hle.trans ?_⟩
  calc 2 * #y * #P ≤ 2 * #y * (#u * #{p ∈ G | (a', p.2) ∈ G ∧ s p.1 ≤ s a'}) := by
        rw [hP, ← smul_eq_mul (#u)]
        gcongr
        exact sum_le_card_nsmul _ _ _ hmax
    _ = _ := by ring

/-- Let `σ a b ≤ τ b c` for all triples `(a, b, c)` in a set `G`. Then there are a function `μ` of
`b` and a dense subset `G'` of `G` such that `σ a b ≤ μ b ≤ τ b c` on `G'`. -/
theorem exists_interpolant {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (u : Finset α) (v : Finset β) (y : Finset γ) (G : Finset (α × β × γ)) (hG : G ⊆ u ×ˢ v ×ˢ y)
    (σ : α → β → ℕ) (τ : β → γ → ℕ) (h : ∀ a b c, (a, b, c) ∈ G → σ a b ≤ τ b c) :
    ∃ (μ : β → ℕ) (G' : Finset (α × β × γ)), G' ⊆ G ∧ #G ^ 2 ≤ 2 * (#u * #v * #y) * #G' ∧
      ∀ a b c, (a, b, c) ∈ G' → σ a b ≤ μ b ∧ μ b ≤ τ b c := by
  rcases u.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 0, ∅, empty_subset _, ?_, by simp⟩
    have : G = ∅ := by simpa using hG
    simp [this]
  -- the fibre over `b`
  let F : β → Finset (α × γ) := fun b => {p ∈ u ×ˢ y | (p.1, b, p.2) ∈ G}
  have hmem : ∀ {a b c}, (a, b, c) ∈ G ↔ b ∈ v ∧ (a, c) ∈ F b := by
    intro a b c
    simp only [F, mem_filter, mem_product]
    refine ⟨fun h => ?_, fun h => h.2.2⟩
    have := hG h
    simp only [mem_product] at this
    tauto
  choose a' _ ha' using fun b =>
    exists_interpolant_fiber u y (F b) (filter_subset _ _) hne (fun a => σ a b)
  let G' : Finset (α × β × γ) :=
    {p ∈ G | (a' p.2.1, p.2.1, p.2.2) ∈ G ∧ σ p.1 p.2.1 ≤ σ (a' p.2.1) p.2.1}
  refine ⟨fun b => σ (a' b) b, G', filter_subset _ _, ?_, fun a b c hp => ?_⟩
  · -- the number of the elements of a set of triples is the sum over its fibres
    have hcard : ∀ (K : Finset (α × β × γ)) (A : β → Finset (α × γ)),
        (∀ a b c, (a, b, c) ∈ K ↔ b ∈ v ∧ (a, c) ∈ A b) → #K = ∑ b ∈ v, #(A b) := by
      intro K A hK
      rw [← card_sigma]
      refine card_nbij' (fun p => ⟨p.2.1, p.1, p.2.2⟩) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b, c⟩ hp
        simpa using (hK a b c).1 hp
      · rintro ⟨b, a, c⟩ hp
        exact (hK a b c).2 (by simpa using hp)
      · rintro ⟨a, b, c⟩ _
        rfl
      · rintro ⟨b, a, c⟩ _
        rfl
    have h₁ : #G = ∑ b ∈ v, #(F b) := hcard _ _ fun a b c => hmem
    have h₂ : #G' = ∑ b ∈ v, #{p ∈ F b | (a' b, p.2) ∈ F b ∧ σ p.1 b ≤ σ (a' b) b} :=
      hcard _ _ fun a b c => by
        simp only [G', mem_filter, hmem]
        tauto
    calc #G ^ 2 ≤ #v * ∑ b ∈ v, #(F b) ^ 2 := by rw [h₁]; exact sq_sum_le_card_mul_sum_sq
      _ ≤ #v * ∑ b ∈ v,
          2 * (#u * #y) * #{p ∈ F b | (a' b, p.2) ∈ F b ∧ σ p.1 b ≤ σ (a' b) b} := by
          gcongr with b
          exact ha' b
      _ = 2 * (#u * #v * #y) * #G' := by rw [← mul_sum, ← h₂]; ring
  · simp only [G', mem_filter] at hp
    exact ⟨hp.2.2, h _ _ _ hp.2.1⟩

/-! ### Pigeonhole principle and parity -/

/-- If `c` takes at most `N` values on `G`, then one of them is taken on at least the `N`-th part of
`G`. -/
theorem exists_card_le_mul_card_fiber {α : Type*} (G : Finset α) (c : α → ℕ) (N : ℕ) (hN : 0 < N)
    (hc : ∀ x ∈ G, c x < N) : ∃ k, #G ≤ N * #{x ∈ G | c x = k} := by
  by_contra hcon
  push Not at hcon
  have h₁ : #G = ∑ k ∈ range N, #{x ∈ G | c x = k} :=
    card_eq_sum_card_fiberwise fun x hx => by simpa using hc x hx
  have h₂ : ∑ k ∈ range N, N * #{x ∈ G | c x = k} < ∑ k ∈ range N, #G :=
    sum_lt_sum_of_nonempty ⟨0, by simpa using hN⟩ fun k _ => hcon k
  rw [← mul_sum, ← h₁, sum_const, card_range, smul_eq_mul] at h₂
  exact lt_irrefl _ h₂

/-- If two numbers have a distance less than `W` and their quotients by `W` have the same parity,
then these quotients are equal. -/
theorem div_eq_div_of_parity {a b W : ℕ} (hab : a ≤ b) (hb : b < a + W)
    (h : a / W % 2 = b / W % 2) : a / W = b / W := by
  have hW : 0 < W := by omega
  have h₁ : a / W ≤ b / W := Nat.div_le_div_right hab
  have h₂ : b / W ≤ a / W + 1 := by
    rw [← Nat.add_div_right a hW]
    exact Nat.div_le_div_right hb.le
  omega

/-- If two numbers have a distance less than `W` and their quotients by `W` have the same parity,
then their difference is equal to the difference of their remainders. -/
theorem mod_add_of_parity {a b W : ℕ} (hab : a ≤ b) (hb : b < a + W)
    (h : a / W % 2 = b / W % 2) : b % W + a = a % W + b := by
  have h₀ := div_eq_div_of_parity hab hb h
  have h₁ := Nat.div_add_mod a W
  have h₂ := Nat.div_add_mod b W
  rw [h₀] at h₁
  omega

end P0092
