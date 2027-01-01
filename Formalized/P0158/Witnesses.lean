module

public import Formalized.P0158.Monomials
public import Formalized.P0158.Degenerate
public import Formalized.Common.FiniteMinimax

/-!
# Witnesses that no test can distinguish

Let `R` be a relation between `V` and a finite set `W`, and let `G` be a set of pairs `(x, y)`
with `x < y` such that `{x, y}` belongs to `P0158.basic R S`. Then for every pair in `G` there are
four elements of `W` that give the four truth values of `(R x w, R y w)`. We call such a family of
four elements *witnesses* for the pair.

A *test* is an element `τ` of a finite set with an answer `ans τ w` for every `w`. We choose
witnesses for all pairs in `G` such that for every test it is unlikely, for a random pair with a
given distribution `q`, that two of the four witnesses give different answers. The choice is
random: it is a probability distribution on finitely many choice functions
(`P0158.exists_strategies`).

This is the finite part of the lemma on witnesses of the paper. Two properties are assumed: for
every distribution on the tests there are boundedly many tests that nearly determine all answers
(`hnet`; this follows from the theorem of Vapnik and Chervonenkis), and sets of pairs of bounded
degree have small probability for `q` (`hη`; see `Formalized.P0158.PairBad`).
-/

@[expose] public section

open Finset

namespace P0158

variable {V W Tst : Type*} [LinearOrder V] [Fintype W] [Fintype Tst]

/-- The four elements `z (s, t)` are witnesses for the pair `g = (x, y)`: `R x (z (s, t))` is true
exactly for `s = true`, and `R y (z (s, t))` is true exactly for `t = true`. -/
def IsWitness (R : V → W → Prop) (g : V × V) (z : Bool × Bool → W) : Prop :=
  ∀ st : Bool × Bool, (R g.1 (z st) ↔ st.1 = true) ∧ (R g.2 (z st) ↔ st.2 = true)

open Classical in
/-- The probability, for a random pair with the distribution `q`, that two of the witnesses
`Z g` give different answers to the test `τ`. -/
noncomputable def failProb (ans : Tst → W → Prop) {G : Finset (V × V)} (q : G → ℝ)
    (Z : G → Bool × Bool → W) (τ : Tst) : ℝ :=
  ∑ g, q g * if ∃ st st', ¬ (ans τ (Z g st) ↔ ans τ (Z g st')) then 1 else 0

variable {R : V → W → Prop} {ans : Tst → W → Prop} {S : Finset V} {G : Finset (V × V)}

omit [Fintype W] in
/-- A pair in `basic R S` has witnesses; if all four traces on the pair occur inside a set `T`,
then there are witnesses in `T`. -/
theorem exists_isWitness {x y : V} (hxy : x ≠ y) (T : Set W)
    (h : ∀ D ⊆ ({x, y} : Finset V), ∃ w ∈ T, ∀ a ∈ ({x, y} : Finset V), R a w ↔ a ∈ D) :
    ∃ z : Bool × Bool → W, IsWitness R (x, y) z ∧ ∀ st, z st ∈ T := by
  classical
  have key : ∀ st : Bool × Bool, ∃ w ∈ T, (R x w ↔ st.1 = true) ∧ (R y w ↔ st.2 = true) := by
    intro st
    obtain ⟨w, hwT, hw⟩ := h (({x, y} : Finset V).filter fun a =>
      (a = x ∧ st.1 = true) ∨ (a = y ∧ st.2 = true)) (filter_subset _ _)
    refine ⟨w, hwT, ?_, ?_⟩
    · rw [hw x (by simp), mem_filter]
      simp [hxy]
    · rw [hw y (by simp), mem_filter]
      simp [hxy.symm]
  choose z hzT hz using key
  exact ⟨z, hz, hzT⟩

open Classical in
/-- **A choice of witnesses against a given distribution on the tests.** -/
theorem exists_witnesses_of_distribution {ε η : ℝ} {n₀ : ℕ} (hε : 0 ≤ ε)
    (hG : ∀ g ∈ G, g.1 < g.2 ∧ ({g.1, g.2} : Finset V) ∈ basic R S)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (hη : ∀ E₁ E₂ : Finset G, (∀ x, (E₁.filter fun g => g.1.1 = x).card ≤ 4 * 2 ^ n₀) →
      (∀ y, (E₂.filter fun g => g.1.2 = y).card ≤ 4 * 2 ^ n₀) → ∑ g ∈ E₁ ∪ E₂, q g ≤ η)
    {β : Tst → ℝ} (hβ : β ∈ FiniteMinimax.simplex Tst) (N : Finset Tst) (hN : N.card ≤ n₀)
    (hnet : ∀ w w', (∀ τ ∈ N, ans τ w ↔ ans τ w') →
      ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) ≤ ε) :
    ∃ Z : G → Bool × Bool → W, (∀ g, IsWitness R g.1 (Z g)) ∧
      ∑ τ, β τ * failProb ans q Z τ ≤ 16 * ε + η := by
  classical
  -- the parts of `W` that are given by the answers to the tests in `N`
  let n := Fintype.card (N → Bool)
  let e : (N → Bool) ≃ Fin n := Fintype.equivFin _
  let T : Fin n → Set W := fun i => {w | ∀ τ : N, ans τ.1 w ↔ e.symm i τ = true}
  have hT : ∀ w, ∃ i, w ∈ T i := fun w => ⟨e fun τ => decide (ans τ.1 w), fun τ => by simp⟩
  have hn : n ≤ 2 ^ n₀ := by
    have : n = 2 ^ N.card := by simp [n]
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) hN
  have hTagree : ∀ i w w', w ∈ T i → w' ∈ T i → ∀ τ ∈ N, (ans τ w ↔ ans τ w') :=
    fun i w w' hw hw' τ hτ => (hw ⟨τ, hτ⟩).trans (hw' ⟨τ, hτ⟩).symm
  -- the pairs that are not shattered inside one part
  let bad : Finset (Finset V) := (basic R S).filter fun B => B.card = 2 ∧
    ¬ ∃ i, ∀ D ⊆ B, ∃ w ∈ T i, ∀ a ∈ B, R a w ↔ a ∈ D
  have hbad2 : ∀ B ∈ bad, B.card = 2 := fun B hB => (mem_filter.1 hB).2.1
  have hsparse : ∀ A ⊆ S, (bad.filter fun B => B ⊆ A).card ≤ 2 * n * A.card := by
    intro A _
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have : (bad.filter fun B => B ⊆ (∅ : Finset V)) = ∅ := by
        refine filter_eq_empty_iff.2 fun B hB hsub => ?_
        have := hbad2 B hB
        rw [subset_empty.1 hsub, card_empty] at this
        exact absurd this (by norm_num)
      rw [this, card_empty]
      exact Nat.zero_le _
    · have h1 := card_bad_le (R := R) (S := S) T hT A (bad.filter fun B => B ⊆ A) fun B hB => by
        obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
        obtain ⟨hB3, hB4, hB5⟩ := mem_filter.1 hB1
        exact ⟨hB3, hB2, hB4, hB5⟩
      have h2 : 1 ≤ A.card := hA.card_pos
      calc (bad.filter fun B => B ⊆ A).card ≤ n * (A.card + 1) := h1
        _ ≤ n * (A.card + A.card) := Nat.mul_le_mul_left n (by omega)
        _ = 2 * n * A.card := by ring
  obtain ⟨r, -, hr⟩ := exists_rank (2 * n) bad hbad2 S hsparse
  have hk : 2 * (2 * n) ≤ 4 * 2 ^ n₀ := by omega
  have hS : ∀ g : G, g.1.1 ∈ S ∧ g.1.2 ∈ S ∧ g.1.1 ≠ g.1.2 := fun g => by
    obtain ⟨hlt, hmem⟩ := hG g.1 g.2
    have hsub := (mem_basic.1 hmem).1
    exact ⟨hsub (by simp), hsub (by simp), hlt.ne⟩
  let E₁ : Finset G := univ.filter fun g =>
    ({g.1.1, g.1.2} : Finset V) ∈ bad ∧ r g.1.1 ≤ r g.1.2
  let E₂ : Finset G := univ.filter fun g =>
    ({g.1.1, g.1.2} : Finset V) ∈ bad ∧ r g.1.2 ≤ r g.1.1
  have hpairsub : ∀ g : G, ({g.1.1, g.1.2} : Finset V) ⊆ S := fun g x hx => by
    rcases mem_insert.1 hx with rfl | hx
    · exact (hS g).1
    · exact (mem_singleton.1 hx) ▸ (hS g).2.1
  have hE₁ : ∀ x, (E₁.filter fun g => g.1.1 = x).card ≤ 4 * 2 ^ n₀ := by
    intro x
    by_cases hx : x ∈ S
    · refine (card_le_card_of_injOn (fun g : G => ({g.1.1, g.1.2} : Finset V))
        (t := bad.filter fun B => B ⊆ S ∧ x ∈ B ∧ ∀ b ∈ B, r x ≤ r b) (fun g hg => ?_)
        fun g hg g' hg' h => ?_).trans ((hr x hx).trans hk)
      · obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
        obtain ⟨-, hg3, hg4⟩ := mem_filter.1 hg1
        refine mem_coe.2 (mem_filter.2 ⟨hg3, hpairsub g, by simp [hg2], fun b hb => ?_⟩)
        rcases mem_insert.1 hb with rfl | hb
        · rw [hg2]
        · rw [mem_singleton.1 hb, ← hg2]
          exact hg4
      · have h1 : g.1.1 = x := (mem_filter.1 hg).2
        have h2 : g'.1.1 = x := (mem_filter.1 hg').2
        have h3 : g.1.2 ∈ ({g'.1.1, g'.1.2} : Finset V) := by
          have : g.1.2 ∈ ({g.1.1, g.1.2} : Finset V) := by simp
          exact (show ({g.1.1, g.1.2} : Finset V) = {g'.1.1, g'.1.2} from h) ▸ this
        have h4 : g.1.2 = g'.1.2 := by
          rcases mem_insert.1 h3 with h3 | h3
          · exact absurd (h3.trans (h2.trans h1.symm)) (hS g).2.2.symm
          · exact mem_singleton.1 h3
        exact Subtype.ext (Prod.ext (h1.trans h2.symm) h4)
    · have : (E₁.filter fun g => g.1.1 = x) = ∅ :=
        filter_eq_empty_iff.2 fun g _ hgx => hx (hgx ▸ (hS g).1)
      rw [this, card_empty]
      exact Nat.zero_le _
  have hE₂ : ∀ y, (E₂.filter fun g => g.1.2 = y).card ≤ 4 * 2 ^ n₀ := by
    intro y
    by_cases hy : y ∈ S
    · refine (card_le_card_of_injOn (fun g : G => ({g.1.1, g.1.2} : Finset V))
        (t := bad.filter fun B => B ⊆ S ∧ y ∈ B ∧ ∀ b ∈ B, r y ≤ r b) (fun g hg => ?_)
        fun g hg g' hg' h => ?_).trans ((hr y hy).trans hk)
      · obtain ⟨hg1, hg2⟩ := mem_filter.1 hg
        obtain ⟨-, hg3, hg4⟩ := mem_filter.1 hg1
        refine mem_coe.2 (mem_filter.2 ⟨hg3, hpairsub g, by simp [hg2], fun b hb => ?_⟩)
        rcases mem_insert.1 hb with rfl | hb
        · rw [← hg2]
          exact hg4
        · rw [mem_singleton.1 hb, hg2]
      · have h1 : g.1.2 = y := (mem_filter.1 hg).2
        have h2 : g'.1.2 = y := (mem_filter.1 hg').2
        have h3 : g.1.1 ∈ ({g'.1.1, g'.1.2} : Finset V) := by
          have : g.1.1 ∈ ({g.1.1, g.1.2} : Finset V) := by simp
          exact (show ({g.1.1, g.1.2} : Finset V) = {g'.1.1, g'.1.2} from h) ▸ this
        have h4 : g.1.1 = g'.1.1 := by
          rcases mem_insert.1 h3 with h3 | h3
          · exact h3
          · exact absurd ((mem_singleton.1 h3).trans (h2.trans h1.symm)) (hS g).2.2
        exact Subtype.ext (Prod.ext h4 (h1.trans h2.symm))
    · have : (E₂.filter fun g => g.1.2 = y) = ∅ :=
        filter_eq_empty_iff.2 fun g _ hgy => hy (hgy ▸ (hS g).2.1)
      rw [this, card_empty]
      exact Nat.zero_le _
  have hηE := hη E₁ E₂ hE₁ hE₂
  -- the choice of the witnesses
  have hex : ∀ g : G, ∃ z : Bool × Bool → W, IsWitness R g.1 z ∧
      (g ∉ E₁ ∪ E₂ → ∀ st st' τ, τ ∈ N → (ans τ (z st) ↔ ans τ (z st'))) := by
    intro g
    obtain ⟨hlt, hmem⟩ := hG g.1 g.2
    by_cases hb : ({g.1.1, g.1.2} : Finset V) ∈ bad
    · obtain ⟨z, hz, -⟩ := exists_isWitness (R := R) hlt.ne Set.univ fun D hD => by
        obtain ⟨w, hw⟩ := exists_trace_eq hmem hD
        exact ⟨w, trivial, hw⟩
      refine ⟨z, hz, fun hg => absurd ?_ hg⟩
      rcases le_total (r g.1.1) (r g.1.2) with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ g, hb, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ g, hb, h⟩)
    · have : ∃ i, ∀ D ⊆ ({g.1.1, g.1.2} : Finset V), ∃ w ∈ T i,
          ∀ a ∈ ({g.1.1, g.1.2} : Finset V), R a w ↔ a ∈ D := by
        by_contra h
        exact hb (mem_filter.2 ⟨hmem, card_pair hlt.ne, h⟩)
      obtain ⟨i, hi⟩ := this
      obtain ⟨z, hz, hzT⟩ := exists_isWitness hlt.ne (T i) hi
      exact ⟨z, hz, fun _ st st' τ hτ => hTagree i _ _ (hzT st) (hzT st') τ hτ⟩
  choose Z hZ hZN using hex
  refine ⟨Z, hZ, ?_⟩
  -- the mean failure probability
  let ind : G → Tst → ℝ := fun g τ =>
    if ∃ st st', ¬ (ans τ (Z g st) ↔ ans τ (Z g st')) then 1 else 0
  have hind1 : ∀ g τ, ind g τ ≤ 1 := fun g τ => by
    simp only [ind]
    split_ifs <;> norm_num
  have hswap : ∑ τ, β τ * failProb ans q Z τ = ∑ g, q g * ∑ τ, β τ * ind g τ := by
    simp only [failProb, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun τ _ => by ring
  have hall : ∀ g, ∑ τ, β τ * ind g τ ≤ 1 := fun g => by
    calc ∑ τ, β τ * ind g τ ≤ ∑ τ, β τ * 1 :=
          sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hind1 g τ) (hβ.1 τ)
      _ = 1 := by simp only [mul_one, hβ.2]
  have hgood : ∀ g, g ∉ E₁ ∪ E₂ → ∑ τ, β τ * ind g τ ≤ 16 * ε := by
    intro g hg
    have h1 : ∀ τ, β τ * ind g τ ≤ ∑ p : (Bool × Bool) × (Bool × Bool),
        if (ans τ (Z g p.1) ↔ ans τ (Z g p.2)) then 0 else β τ := by
      intro τ
      by_cases h : ∃ st st', ¬ (ans τ (Z g st) ↔ ans τ (Z g st'))
      · obtain ⟨st, st', hne⟩ := h
        have h2 : β τ * ind g τ = β τ := by
          simp only [ind]
          rw [ite_eq_left ⟨st, st', hne⟩, mul_one]
        rw [h2]
        refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => ?_) (mem_univ (st, st')))
        · simp only
          rw [ite_eq_right hne]
        · split_ifs
          · exact le_rfl
          · exact hβ.1 τ
      · have h2 : β τ * ind g τ = 0 := by
          simp only [ind]
          rw [ite_eq_right h, mul_zero]
        rw [h2]
        exact sum_nonneg fun p _ => by
          split_ifs
          · exact le_rfl
          · exact hβ.1 τ
    calc ∑ τ, β τ * ind g τ
        ≤ ∑ τ, ∑ p : (Bool × Bool) × (Bool × Bool),
            if (ans τ (Z g p.1) ↔ ans τ (Z g p.2)) then 0 else β τ := sum_le_sum fun τ _ => h1 τ
      _ = ∑ p : (Bool × Bool) × (Bool × Bool), ∑ τ,
            if (ans τ (Z g p.1) ↔ ans τ (Z g p.2)) then 0 else β τ := sum_comm
      _ ≤ ∑ _p : (Bool × Bool) × (Bool × Bool), ε :=
          sum_le_sum fun p _ => hnet _ _ fun τ hτ => hZN g hg p.1 p.2 τ hτ
      _ = 16 * ε := by simp
  have hterm : ∀ g, q g * ∑ τ, β τ * ind g τ ≤
      q g * (16 * ε) + if g ∈ E₁ ∪ E₂ then q g else 0 := by
    intro g
    by_cases hg : g ∈ E₁ ∪ E₂
    · rw [ite_eq_left hg]
      have h1 := mul_le_mul_of_nonneg_left (hall g) (hq g)
      have h2 : 0 ≤ q g * (16 * ε) := mul_nonneg (hq g) (by linarith)
      linarith
    · rw [ite_eq_right hg, add_zero]
      exact mul_le_mul_of_nonneg_left (hgood g hg) (hq g)
  rw [hswap]
  calc ∑ g, q g * ∑ τ, β τ * ind g τ
      ≤ ∑ g, (q g * (16 * ε) + if g ∈ E₁ ∪ E₂ then q g else 0) := sum_le_sum fun g _ => hterm g
    _ = 16 * ε + ∑ g ∈ E₁ ∪ E₂, q g := by
        rw [sum_add_distrib, ← sum_mul, hq1, one_mul, sum_ite_mem, univ_inter]
    _ ≤ 16 * ε + η := by linarith

open Classical in
/-- **Witnesses that no test can distinguish.** There are finitely many choices `Z` of witnesses
for all pairs in `G`, with probabilities `π Z`, such that for every test `τ` the probability that
two of the four witnesses of a random pair give different answers to `τ` is at most
`16 * ε + η`. -/
theorem exists_strategies [Nonempty Tst] {ε η : ℝ} {n₀ : ℕ} (hε : 0 ≤ ε)
    (hG : ∀ g ∈ G, g.1 < g.2 ∧ ({g.1, g.2} : Finset V) ∈ basic R S)
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) (hq1 : ∑ g, q g = 1)
    (hη : ∀ E₁ E₂ : Finset G, (∀ x, (E₁.filter fun g => g.1.1 = x).card ≤ 4 * 2 ^ n₀) →
      (∀ y, (E₂.filter fun g => g.1.2 = y).card ≤ 4 * 2 ^ n₀) → ∑ g ∈ E₁ ∪ E₂, q g ≤ η)
    (hnet : ∀ β ∈ FiniteMinimax.simplex Tst, ∃ N : Finset Tst, N.card ≤ n₀ ∧
      ∀ w w', (∀ τ ∈ N, ans τ w ↔ ans τ w') →
        ∑ τ, (if (ans τ w ↔ ans τ w') then 0 else β τ) ≤ ε) :
    ∃ (Zs : Finset (G → Bool × Bool → W)) (π : (G → Bool × Bool → W) → ℝ),
      (∀ Z ∈ Zs, 0 ≤ π Z) ∧ ∑ Z ∈ Zs, π Z = 1 ∧ (∀ Z ∈ Zs, ∀ g, IsWitness R g.1 (Z g)) ∧
      ∀ τ, ∑ Z ∈ Zs, π Z * failProb ans q Z τ ≤ 16 * ε + η := by
  let Zs : Finset (G → Bool × Bool → W) := univ.filter fun Z => ∀ g, IsWitness R g.1 (Z g)
  have hstep : ∀ β ∈ FiniteMinimax.simplex Tst, ∃ Z : Zs,
      ∑ τ, β τ * failProb ans q Z.1 τ ≤ 16 * ε + η := by
    intro β hβ
    obtain ⟨N, hN, hnet'⟩ := hnet β hβ
    obtain ⟨Z, hZ, hcost⟩ := exists_witnesses_of_distribution hε hG hq hq1 hη hβ N hN hnet'
    exact ⟨⟨Z, mem_filter.2 ⟨mem_univ Z, hZ⟩⟩, hcost⟩
  obtain ⟨τ₀⟩ := ‹Nonempty Tst›
  have : Nonempty Zs := by
    obtain ⟨Z, -⟩ := hstep _ (FiniteMinimax.single_mem_simplex τ₀)
    exact ⟨Z⟩
  have : Nonempty Tst := ⟨τ₀⟩
  obtain ⟨π', hπ', hcost⟩ := FiniteMinimax.exists_mixed_strategy
    (fun (Z : Zs) τ => failProb ans q Z.1 τ) (16 * ε + η) hstep
  refine ⟨Zs, fun Z => if h : Z ∈ Zs then π' ⟨Z, h⟩ else 0, fun Z hZ => ?_, ?_,
    fun Z hZ => (mem_filter.1 hZ).2, fun τ => ?_⟩
  · simp only [hZ, ↓reduceDIte]
    exact hπ'.1 _
  · rw [← hπ'.2, ← sum_attach, univ_eq_attach]
    exact sum_congr rfl fun Z _ => by rw [dite_eq_left Z.2]
  · rw [← sum_attach]
    refine le_trans (le_of_eq ?_) (hcost τ)
    rw [univ_eq_attach]
    exact sum_congr rfl fun Z _ => by simp only [Z.2, ↓reduceDIte]

end P0158
