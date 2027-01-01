module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.BooleanSubalgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Separated sets for finitely additive measures

Let `μ` be a finitely additive probability measure on a Boolean algebra `𝓑` of subsets of a set `Γ`
(`IsFinAddProb`). The distance of two sets is the measure of their symmetric difference. If many
sets have pairwise distance greater than `ε`, then the family of these sets is complicated: for
every `d` and every `ε > 0` there is a number `N`, which depends neither on `Γ` nor on `μ`, such
that `N` sets with pairwise distance greater than `ε` shatter a set of `d` points. This means that
every set of these points is the trace of one of the `N` sets
(`IsFinAddProb.exists_forall_exists_shattered`).

The proof takes a random sample. A point of `Γ` matters only through the set of the indices `i` such
that it belongs to the `i`-th set. So there are finitely many kinds of points, and each of them has
a weight. The weight of all samples of size `k` that do not separate two given sets is less than
`(1 - ε)^k`. So some sample of size `k` separates all pairs, if `N² (1 - ε)^k < 1`. Then the sets
have `N` different traces on the sample, and the lemma of Sauer and Shelah gives `d` points that are
shattered, because `N` is larger than a polynomial in `k`.
-/

@[expose] public section

open Filter Finset

open scoped symmDiff Topology

universe w

/-- The function `μ` is a **finitely additive probability measure** on the Boolean algebra `𝓑` of
sets. Nothing is said about its values for other sets. -/
structure IsFinAddProb {Γ : Type w} (𝓑 : BooleanSubalgebra (Set Γ)) (μ : Set Γ → ℝ) : Prop where
  eq_one : μ Set.univ = 1
  nonneg : ∀ S ∈ 𝓑, 0 ≤ μ S
  union : ∀ S ∈ 𝓑, ∀ S' ∈ 𝓑, Disjoint S S' → μ (S ∪ S') = μ S + μ S'

namespace IsFinAddProb

variable {Γ : Type w} {𝓑 : BooleanSubalgebra (Set Γ)} {μ : Set Γ → ℝ} {S S' : Set Γ}

theorem eq_zero (h : IsFinAddProb 𝓑 μ) : μ ∅ = 0 := by
  simpa using h.union ∅ 𝓑.bot_mem ∅ 𝓑.bot_mem (by simp)

theorem mono (h : IsFinAddProb 𝓑 μ) (hS : S ∈ 𝓑) (hS' : S' ∈ 𝓑) (hSS' : S ⊆ S') :
    μ S ≤ μ S' := by
  have h₁ := h.union S hS (S' \ S) (𝓑.sdiff_mem hS' hS) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel hSS'] at h₁
  linarith [h.nonneg _ (𝓑.sdiff_mem hS' hS)]

theorem union_le (h : IsFinAddProb 𝓑 μ) (hS : S ∈ 𝓑) (hS' : S' ∈ 𝓑) :
    μ (S ∪ S') ≤ μ S + μ S' := by
  have h₁ := h.union S hS (S' \ S) (𝓑.sdiff_mem hS' hS) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_self] at h₁
  linarith [h.mono (𝓑.sdiff_mem hS' hS) hS' Set.sdiff_subset]

/-- The measure of the union of finitely many sets is at most the sum of their measures. -/
theorem biUnion_le (h : IsFinAddProb 𝓑 μ) {ι : Type*} (s : Finset ι) {A : ι → Set Γ}
    (hA : ∀ i ∈ s, A i ∈ 𝓑) : (⋃ i ∈ s, A i) ∈ 𝓑 ∧ μ (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨𝓑.bot_mem, h.eq_zero.le⟩
  | insert i s hi ih =>
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hA j (mem_insert_of_mem hj)
    have h₃ := hA i (mem_insert_self i s)
    rw [Finset.set_biUnion_insert, sum_insert hi]
    exact ⟨𝓑.sup_mem h₃ h₁, (h.union_le h₃ h₁).trans (by linarith)⟩

/-- The measure of a finite union of disjoint sets. -/
theorem biUnion (h : IsFinAddProb 𝓑 μ) {ι : Type*} (s : Finset ι) {A : ι → Set Γ}
    (hA : ∀ i, A i ∈ 𝓑) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    μ (⋃ i ∈ s, A i) = ∑ i ∈ s, μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.eq_zero
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert, sum_insert hi, ← ih]
    refine h.union _ (hA i) _ (h.biUnion_le s fun j _ => hA j).1 ?_
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hd fun hij => hi (hij ▸ hj)

/-- If more than `d (k + 1)ᵈ` sets have different traces on `k` points, then they shatter `d`
points. This is the lemma of Sauer and Shelah with a simple bound. -/
theorem exists_shattered {d k N : ℕ} (hN : d * (k + 1) ^ d < N) (x : Fin k → Γ)
    (C : Fin N → Set Γ) (hC : ∀ i j, i ≠ j → ∃ t, ¬ (x t ∈ C i ↔ x t ∈ C j)) :
    ∃ y : Fin d → Γ, ∀ I : Set (Fin d), ∃ i, ∀ t, y t ∈ C i ↔ t ∈ I := by
  classical
  let trace (i : Fin N) : Finset (Fin k) := univ.filter fun t => x t ∈ C i
  have htrace : Function.Injective trace := fun i j hij => by
    by_contra hne
    obtain ⟨t, ht⟩ := hC i j hne
    have := congrArg (t ∈ ·) hij
    simp only [trace, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    exact ht this
  let 𝒜 := univ.image trace
  have h𝒜 : #𝒜 = N := by rw [card_image_of_injective _ htrace, card_univ, Fintype.card_fin]
  -- some set of `d` points is shattered
  obtain ⟨T, hT, hTd⟩ : ∃ T, 𝒜.Shatters T ∧ d ≤ #T := by
    by_contra! hlt
    have h₁ : 𝒜.shatterer ⊆ (range d).biUnion fun j => powersetCard j univ := fun T hT =>
      mem_biUnion.2 ⟨#T, mem_range.2 (hlt T (mem_shatterer.1 hT)), mem_powersetCard_univ.2 rfl⟩
    have h₂ : #𝒜.shatterer ≤ ∑ j ∈ range d, (k + 1) ^ d := by
      refine (card_le_card h₁).trans (card_biUnion_le.trans (sum_le_sum fun j hj => ?_))
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow k j).trans ((Nat.pow_le_pow_left k.le_succ j).trans
        (Nat.pow_le_pow_right k.succ_pos (mem_range.1 hj).le))
    rw [sum_const, card_range, smul_eq_mul] at h₂
    exact absurd ((h𝒜 ▸ 𝒜.card_le_card_shatterer).trans h₂) hN.not_ge
  obtain ⟨T', hT', hT'd⟩ := exists_subset_card_eq hTd
  have hsh := hT.mono_right hT'
  let e : Fin d ≃ T' := (T'.equivFinOfCardEq hT'd).symm
  refine ⟨fun t => x (e t), fun I => ?_⟩
  obtain ⟨u, hu, hu'⟩ := hsh (t := (univ.filter (· ∈ I)).image fun t => (e t : Fin k))
    fun t ht => by
      obtain ⟨t', -, rfl⟩ := mem_image.1 ht
      exact (e t').2
  obtain ⟨i, -, rfl⟩ := mem_image.1 hu
  refine ⟨i, fun t => ?_⟩
  have h₁ := congrArg ((e t : Fin k) ∈ ·) hu'
  simp only [mem_inter, (e t).2, true_and, mem_filter, mem_univ, trace, mem_image, eq_iff_iff] at h₁
  rw [h₁]
  constructor
  · rintro ⟨t', ht', h⟩
    rwa [← e.injective (Subtype.ext h)]
  · exact fun ht => ⟨t, ht, rfl⟩

/-- Let `N` sets with pairwise distance at least `δ` be given, and let `N² (1 - δ)ᵏ < 1`. Then some
`k` points separate any two of them. -/
theorem exists_sample (h : IsFinAddProb 𝓑 μ) {k N : ℕ} {δ : ℝ} (hδ : δ ≤ 1)
    (hk : (N : ℝ) ^ 2 * (1 - δ) ^ k < 1) {C : Fin N → Set Γ} (hC : ∀ i, C i ∈ 𝓑)
    (hsep : ∀ i j, i ≠ j → δ ≤ μ (C i ∆ C j)) :
    ∃ x : Fin k → Γ, ∀ i j, i ≠ j → ∃ t, ¬ (x t ∈ C i ↔ x t ∈ C j) := by
  classical
  -- The set of the points of the kind `s`, and its weight.
  let A (s : Fin N → Bool) : Set Γ := {x | ∀ i, decide (x ∈ C i) = s i}
  have hA (s : Fin N → Bool) : A s ∈ 𝓑 := by
    have h₁ (i : Fin N) : {x | decide (x ∈ C i) = s i} ∈ 𝓑 := by
      cases hs : s i
      · simpa [Set.compl_def] using (show (C i)ᶜ ∈ 𝓑 from 𝓑.compl_mem (hC i))
      · simpa using hC i
    have h₂ : (A s)ᶜ = ⋃ i ∈ (univ : Finset (Fin N)), {x | decide (x ∈ C i) = s i}ᶜ := by
      ext x
      simp [A]
    refine 𝓑.compl_mem_iff.1 ?_
    rw [h₂]
    exact (h.biUnion_le univ fun i _ => 𝓑.compl_mem (h₁ i)).1
  have hd : Pairwise fun s s' => Disjoint (A s) (A s') := fun s s' hss' =>
    Set.disjoint_left.2 fun x hx hx' => hss' (funext fun i => (hx i).symm.trans (hx' i))
  have hsum (P : (Fin N → Bool) → Prop) [DecidablePred P] :
      ∑ s with P s, μ (A s) = μ {x | P fun i => decide (x ∈ C i)} := by
    rw [← h.biUnion _ hA hd]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq, A]
    constructor
    · rintro ⟨s, hs, hx⟩
      rwa [show (fun i => decide (x ∈ C i)) = s from funext hx]
    · exact fun hx => ⟨_, hx, fun _ => rfl⟩
  have hone : ∑ s, μ (A s) = 1 := by
    have := hsum fun _ => True
    simpa [h.eq_one] using this
  have hpair (i j : Fin N) (hij : i ≠ j) : ∑ s, (if s i = s j then μ (A s) else 0) ≤ 1 - δ := by
    rw [← sum_filter]
    have h₁ := sum_filter_add_sum_filter_not univ (fun s : Fin N → Bool => s i = s j)
      fun s => μ (A s)
    have h₂ : μ (C i ∆ C j) = ∑ s with ¬ s i = s j, μ (A s) := by
      rw [hsum fun s => ¬ s i = s j]
      congr 1
      ext x
      by_cases hi : x ∈ C i <;> by_cases hj : x ∈ C j <;> simp [Set.mem_symmDiff, hi, hj]
    linarith [hsep i j hij]
  -- Some sample of positive weight separates all pairs.
  obtain ⟨f, hf, hf'⟩ : ∃ f : Fin k → Fin N → Bool, (∀ t, μ (A (f t)) ≠ 0) ∧
      ∀ i j, i ≠ j → ∃ t, f t i ≠ f t j := by
    by_contra! hcon
    have h₁ : (1 : ℝ) ≤ ∑ p ∈ univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2,
        (∑ s, if s p.1 = s p.2 then μ (A s) else 0) ^ k := by
      calc (1 : ℝ) = (∑ s, μ (A s)) ^ k := by rw [hone, one_pow]
        _ = ∑ f : Fin k → Fin N → Bool, ∏ t, μ (A (f t)) := Fintype.sum_pow _ _
        _ ≤ ∑ f : Fin k → Fin N → Bool, ∑ p ∈ univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2,
              ∏ t, if f t p.1 = f t p.2 then μ (A (f t)) else 0 := by
          refine sum_le_sum fun f _ => ?_
          have h0 (p : Fin N × Fin N) :
              0 ≤ ∏ t, if f t p.1 = f t p.2 then μ (A (f t)) else 0 :=
            prod_nonneg fun t _ => by split_ifs <;> simp [h.nonneg _ (hA _)]
          by_cases hf : ∀ t, μ (A (f t)) ≠ 0
          · obtain ⟨i, j, hij, hf'⟩ := hcon f hf
            refine le_trans (le_of_eq ?_) (single_le_sum (fun p _ => h0 p)
              (mem_filter.2 ⟨mem_univ (i, j), hij⟩))
            exact prod_congr rfl fun t _ => (ite_eq_left (hf' t)).symm
          · obtain ⟨t, ht⟩ := not_forall_not.1 hf
            rw [prod_eq_zero (mem_univ t) ht]
            exact sum_nonneg fun p _ => h0 p
        _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ => (Fintype.sum_pow
            (fun s : Fin N → Bool => if s p.1 = s p.2 then μ (A s) else 0) k).symm
    have h₂ : ∑ p ∈ univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2,
        (∑ s, if s p.1 = s p.2 then μ (A s) else 0) ^ k ≤ (N : ℝ) ^ 2 * (1 - δ) ^ k := by
      have h₃ : ((univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).card : ℝ) ≤ (N : ℝ) ^ 2 := by
        refine (Nat.cast_le.2 (card_filter_le _ _)).trans (le_of_eq ?_)
        simp [sq]
      refine (sum_le_card_nsmul _ _ ((1 - δ) ^ k) fun p hp => ?_).trans ?_
      · refine pow_le_pow_left₀ (sum_nonneg fun s _ => ?_)
          (hpair p.1 p.2 (mem_filter.1 hp).2) k
        split_ifs
        exacts [h.nonneg _ (hA _), le_rfl]
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right h₃ (pow_nonneg (by linarith) k)
    linarith
  have hne (t : Fin k) : (A (f t)).Nonempty := by
    by_contra hemp
    exact hf t (by rw [Set.not_nonempty_iff_eq_empty.1 hemp, h.eq_zero])
  choose x hx using hne
  refine ⟨x, fun i j hij => ?_⟩
  obtain ⟨t, ht⟩ := hf' i j hij
  refine ⟨t, fun hiff => ht ?_⟩
  rw [← hx t i, ← hx t j]
  simp [hiff]

/-- **Many separated sets shatter many points.** For every `d` and every `ε > 0` there is a number
`N` such that the following is true for every finitely additive probability measure. If `N` sets
have pairwise distance greater than `ε`, then there are `d` points such that every set of these
points is the trace of one of the `N` sets. -/
theorem exists_forall_exists_shattered (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (Γ : Type w) (𝓑 : BooleanSubalgebra (Set Γ)) (μ : Set Γ → ℝ), IsFinAddProb 𝓑 μ →
      ∀ C : Fin N → Set Γ, (∀ i, C i ∈ 𝓑) → (∀ i j, i ≠ j → ε < μ (C i ∆ C j)) →
        ∃ y : Fin d → Γ, ∀ I : Set (Fin d), ∃ i, ∀ t, y t ∈ C i ↔ t ∈ I := by
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ' : δ ≤ 1 / 2 := min_le_right _ _
  -- a polynomial in `k` times `(1 - δ)ᵏ` tends to zero
  have hlim : Tendsto (fun k : ℕ => ((d * (k + 1) ^ d + 1 : ℕ) : ℝ) ^ 2 * (1 - δ) ^ k) atTop
      (𝓝 0) := by
    have h₁ : Tendsto (fun k : ℕ => ((d : ℝ) + 1) ^ 2 * (2 ^ d) ^ 2 *
        ((k : ℝ) ^ (d * 2) * (1 - δ) ^ k)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2) (r := 1 - δ) (by linarith)
        (by linarith)).const_mul (((d : ℝ) + 1) ^ 2 * (2 ^ d) ^ 2)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun k => by
      have : 0 ≤ 1 - δ := by linarith
      positivity) ((eventually_ge_atTop 1).mono fun k hk => ?_) h₁
    have h₂ : ((d * (k + 1) ^ d + 1 : ℕ) : ℝ) ≤ (d + 1) * (2 ^ d * k ^ d) := by
      have h₃ : (k + 1) ^ d ≤ 2 ^ d * k ^ d := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (by omega) d
      have h₄ : 1 ≤ 2 ^ d * k ^ d := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h₅ : d * (k + 1) ^ d + 1 ≤ (d + 1) * (2 ^ d * k ^ d) := by
        rw [add_mul, one_mul]
        exact add_le_add (Nat.mul_le_mul_left d h₃) h₄
      exact_mod_cast h₅
    have h₆ : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
    calc ((d * (k + 1) ^ d + 1 : ℕ) : ℝ) ^ 2 * (1 - δ) ^ k
        ≤ ((d + 1) * (2 ^ d * k ^ d)) ^ 2 * (1 - δ) ^ k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ 2) h₆
      _ = _ := by ring
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  refine ⟨d * (k + 1) ^ d + 1, fun Γ 𝓑 μ hμ C hC hsep => ?_⟩
  obtain ⟨x, hx⟩ := hμ.exists_sample (by linarith) hk hC
    fun i j hij => (min_le_left _ _).trans (hsep i j hij).le
  exact exists_shattered (Nat.lt_succ_self _) x C hx

end IsFinAddProb
