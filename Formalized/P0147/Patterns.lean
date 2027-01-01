module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# The patterns of one round

This file contains the counting argument behind the bound for the VC-dimension (S. Hanneke and
A. Shaeiri, *Proper sample compression requires exponential size*, arXiv:2612.44200, Lemma 6). It is
a statement on finite sets, and it does not depend on the other files.

Let `ι` be a set with `12 μ` elements. In the application, a word `a i` belongs to every element `i`
of `ι`, and a concept consists of a word `z` and of an old concept, which is rejected by some names.
Every concept gives a subset `B` of `ι`, its *pattern*, which is determined by `z` and by these
names at least at all `i` with `a i ≠ z` (`P0147.IsPattern`). The theorem `P0147.exists_word` says
that there is one word `w` such that all concepts with other words than `w` give only few patterns,
in comparison with the `2 ^ (12 μ)` subsets of `ι`.

Let `B` be a pattern of a concept with the word `z`.

* Suppose that for some place `s`, there are at least `μ` elements `i ∈ B` with `a i s ≠ z s`. Then
  one and the same name is responsible for all these `i`. It follows that `B` is known on a set with
  at least `μ` elements as soon as we know one of few data (`P0147.cyls`,
  `P0147.IsPattern.mem_cyls`).
* Otherwise, for every `s`, almost all `i ∈ B` satisfy `a i s = z s`. If there are a place `s` and
  two letters, each of which is the letter `a i s` for at least `3 μ` elements `i`, then one of the
  two is different from `z s`, and `B` has fewer than `μ` elements among those `i` that belong to
  this letter. If there are no such `s` and letters, then let `w s` be the letter that occurs at
  least `3 μ` times, if there is one. For `z ≠ w` it follows that `B` has fewer than `4 μ`
  elements. In all these cases `B` contains at most one third of a fixed set with at least `3 μ`
  elements, and there are few such sets `B` (`P0147.card_few_le`).
-/

@[expose] public section

open Finset

namespace P0147

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Two families of subsets -/

/-- Few subsets `B` of `ι` contain at most one third of a given set `J`: for `3 a` elements, the
fraction is at most `(27 / 32) ^ a`. The proof compares the number of the subsets `A` of `J` with at
most `a` elements with the sum of the numbers `2 ^ (#J - #A)` over all `A`, which is `3 ^ #J`. -/
theorem card_few_le {J : Finset ι} {a : ℕ} (hJ : J.card = 3 * a) :
    #{B : Finset ι | #(B ∩ J) ≤ a} * 4 ^ a ≤ 2 ^ (Fintype.card ι - 3 * a) * 27 ^ a := by
  have h1 : #{B : Finset ι | #(B ∩ J) ≤ a} ≤
      #{A ∈ J.powerset | #A ≤ a} * 2 ^ (Fintype.card ι - 3 * a) := by
    have : 2 ^ (Fintype.card ι - 3 * a) = #(Jᶜ.powerset) := by
      rw [card_powerset, card_compl, hJ]
    rw [this, ← card_product]
    refine card_le_card_of_injOn (fun B => (B ∩ J, B \ J)) (fun B hB => ?_) ?_
    · have hB' : #(B ∩ J) ≤ a := by simpa using hB
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset]
      exact ⟨⟨inter_subset_right, hB'⟩, fun i hi => by simpa using (mem_sdiff.1 hi).2⟩
    · intro B _ B' _ h
      simp only [Prod.mk.injEq] at h
      rw [← sdiff_union_inter B J, h.1, h.2, sdiff_union_inter]
  have h2 : #{A ∈ J.powerset | #A ≤ a} * 4 ^ a ≤ 27 ^ a := by
    calc #{A ∈ J.powerset | #A ≤ a} * 4 ^ a
        = ∑ A ∈ J.powerset with #A ≤ a, 4 ^ a := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ A ∈ J.powerset with #A ≤ a, 1 ^ #A * 2 ^ (#J - #A) := by
          refine sum_le_sum fun A hA => ?_
          have := (mem_filter.1 hA).2
          rw [one_pow, one_mul, hJ, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ ∑ A ∈ J.powerset, 1 ^ #A * 2 ^ (#J - #A) :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 27 ^ a := by
          rw [sum_pow_mul_eq_add_pow, hJ, pow_mul]; norm_num
  calc _ ≤ #{A ∈ J.powerset | #A ≤ a} * 2 ^ (Fintype.card ι - 3 * a) * 4 ^ a := by gcongr
    _ = 2 ^ (Fintype.card ι - 3 * a) * (#{A ∈ J.powerset | #A ≤ a} * 4 ^ a) := by ring
    _ ≤ _ := by gcongr

/-- The subsets `B` of `ι` that agree with `v` on `G`, if `G` has at least `μ` elements. -/
def cyl (μ : ℕ) (G v : Finset ι) : Finset (Finset ι) := {B | μ ≤ #G ∧ B ∩ G = v ∩ G}

theorem card_cyl_le (μ : ℕ) (G v : Finset ι) : #(cyl μ G v) ≤ 2 ^ (Fintype.card ι - μ) := by
  by_cases hG : μ ≤ #G
  · calc #(cyl μ G v) ≤ #(Gᶜ.powerset) := by
          refine card_le_card_of_injOn (fun B => B \ G) (fun B _ => ?_) ?_
          · simp only [mem_coe, mem_powerset]
            exact fun i hi => by simpa using (mem_sdiff.1 hi).2
          · intro B hB B' hB' h
            simp only [cyl, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB hB' h
            rw [← sdiff_union_inter B G, h, hB.2, ← hB'.2, sdiff_union_inter]
      _ = 2 ^ (Fintype.card ι - #G) := by rw [card_powerset, card_compl]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · simp [cyl, hG]

/-! ### The patterns of one round -/

variable {𝒮 Q N : Type*}

/-- The data of one round. There are finitely many words `a i`, whose letters are indexed by `𝒮`,
and every index `s` has a finite set `nset s` of names. For every name `f`, a set `b f` of indices
`i` is given.

A concept is given by a word `z` and by the set of the names that reject it, a predicate `ρ`. The
set `B` is a *pattern* of this concept if at most one name in each of the sets `nset s` rejects it
and if, for all `i` with `a i ≠ z`, we have `i ∈ B` if and only if `i ∈ b f` for a name `f` that
rejects the concept and that belongs to `nset s` for all `s` at which `a i` and `z` differ. -/
structure IsPattern (a : ι → 𝒮 → Q) (nset : 𝒮 → Finset N) (b : N → Finset ι)
    (z : 𝒮 → Q) (ρ : N → Prop) (B : Finset ι) : Prop where
  unique : ∀ s, ∀ f ∈ nset s, ∀ f' ∈ nset s, ρ f → ρ f' → f = f'
  mem_iff : ∀ i, a i ≠ z → (i ∈ B ↔ ∃ f, ρ f ∧ (∀ s, a i s ≠ z s → f ∈ nset s) ∧ i ∈ b f)

variable {a : ι → 𝒮 → Q} {nset : 𝒮 → Finset N} {b : N → Finset ι} {z : 𝒮 → Q} {ρ : N → Prop}
  {B : Finset ι}

open Classical in
/-- The sets that are known on at least `μ` elements by one of few data. The first part consists of
the sets that agree with one of the sets `b f` on the set of all `i` with `a i = a i₀`, for some
`i₀`. For the second part, a place is chosen for every pair `(i₀, i₁)` at which the words `a i₀` and
`a i₁` differ, if they are different. The second part consists of the sets that agree with `b f` for
one of the names `f` that belong to this place, on the set of all `i` such that `a i` is equal to
`a i₀` at all places to which `f` does not belong; here one word `a j` may be left out. -/
noncomputable def cyls (μ : ℕ) (a : ι → 𝒮 → Q) (nset : 𝒮 → Finset N) (b : N → Finset ι) :
    Finset (Finset ι) :=
  ((univ : Finset ι) ×ˢ (Set.toFinite (Set.range b)).toFinset).biUnion
      (fun q => cyl μ {i | a i = a q.1} q.2) ∪
    (univ : Finset (ι × ι)).biUnion fun q =>
      (if h : ∃ s, a q.1 s ≠ a q.2 s then nset h.choose else ∅).biUnion fun f =>
        (univ : Finset (Option ι)).biUnion fun o =>
          cyl μ {i | (∀ j ∈ o, a i ≠ a j) ∧ ∀ s, f ∉ nset s → a i s = a q.1 s} (b f)

theorem card_cyls_le {μ k V : ℕ} (hk : ∀ s, #(nset s) ≤ k) (hV : (Set.range b).ncard ≤ V) :
    #(cyls μ a nset b) ≤ (Fintype.card ι * V + Fintype.card ι * Fintype.card ι *
      (k * (Fintype.card ι + 1))) * 2 ^ (Fintype.card ι - μ) := by
  classical
  refine (card_union_le _ _).trans ?_
  rw [add_mul]
  refine Nat.add_le_add ?_ ?_
  · refine (card_biUnion_le_card_mul _ _ _ fun q _ => card_cyl_le μ _ _).trans ?_
    rw [card_product, card_univ, ← Set.ncard_eq_toFinset_card]
    gcongr
  · refine (card_biUnion_le_card_mul _ _ (k * ((Fintype.card ι + 1) *
      2 ^ (Fintype.card ι - μ))) fun q _ => ?_).trans ?_
    · refine (card_biUnion_le_card_mul _ _ ((Fintype.card ι + 1) * 2 ^ (Fintype.card ι - μ))
        fun f _ => ?_).trans ?_
      · refine (card_biUnion_le_card_mul _ _ _ fun o _ => card_cyl_le μ _ _).trans ?_
        rw [card_univ, Fintype.card_option]
      · gcongr
        split_ifs with h
        · exact hk _
        · simp
    · rw [card_univ, Fintype.card_prod]
      exact le_of_eq (by ring)

open Classical in
/-- If `a i` and `z` differ at the same place `s` for at least `μ` elements `i` of a pattern of a
concept with the word `z`, then the pattern belongs to the family `cyls`. -/
theorem IsPattern.mem_cyls {μ : ℕ} (hμ : 0 < μ) (h : IsPattern a nset b z ρ B) (s : 𝒮)
    (hs : μ ≤ #{i ∈ B | a i s ≠ z s}) : B ∈ cyls μ a nset b := by
  classical
  -- the same name `f` is responsible for all these `i`
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (hμ.trans_le hs)
  have hz : ∀ {i}, a i s ≠ z s → a i ≠ z := fun h h' => h (congrFun h' s)
  obtain ⟨hi₀B, hi₀s⟩ := mem_filter.1 hi₀
  obtain ⟨f, hρ, hf, -⟩ := (h.mem_iff i₀ (hz hi₀s)).1 hi₀B
  let G : Finset ι := {i | a i ≠ z ∧ ∀ t, a i t ≠ z t → f ∈ nset t}
  have hG : μ ≤ #G := hs.trans (card_le_card fun i hi => by
    obtain ⟨hiB, his⟩ := mem_filter.1 hi
    obtain ⟨f', hρ', hf', -⟩ := (h.mem_iff i (hz his)).1 hiB
    obtain rfl := h.unique s f (hf s hi₀s) f' (hf' s his) hρ hρ'
    exact mem_filter.2 ⟨mem_univ _, hz his, hf'⟩)
  have hB : B ∩ G = b f ∩ G := by
    ext i
    simp only [mem_inter, and_congr_left_iff]
    intro hi
    obtain ⟨-, hi1, hi2⟩ := mem_filter.1 hi
    rw [h.mem_iff i hi1]
    refine ⟨fun ⟨f', hρ', hf', hb⟩ => ?_, fun hb => ⟨f, hρ, hi2, hb⟩⟩
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hi1
    rwa [h.unique t f (hi2 t ht) f' (hf' t ht) hρ hρ']
  have hi₀G : i₀ ∈ G := mem_filter.2 ⟨mem_univ _, hz hi₀s, hf⟩
  refine mem_union.2 ?_
  by_cases hα : ∀ i ∈ G, a i = a i₀
  · -- all words `a i` with `i ∈ G` are equal
    left
    refine mem_biUnion.2 ⟨(i₀, b f), by simp, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : ({i | a i = a i₀} : Finset ι) = G := by
      ext i
      refine ⟨fun hi => ?_, fun hi => mem_filter.2 ⟨mem_univ _, hα i hi⟩⟩
      have hi' : a i = a i₀ := (mem_filter.1 hi).2
      simpa only [G, mem_filter, hi', mem_univ, true_and] using hi₀G
    dsimp only
    rw [this]
    exact ⟨hG, hB⟩
  · -- two of these words are different, and `f` belongs to the place where they differ
    right
    push Not at hα
    obtain ⟨i₁, hi₁G, hi₁⟩ := hα
    have hne : ∃ t, a i₀ t ≠ a i₁ t := Function.ne_iff.1 (Ne.symm hi₁)
    have hf' : f ∈ nset hne.choose := by
      have := hne.choose_spec
      by_cases h0 : a i₀ hne.choose = z hne.choose
      · exact (mem_filter.1 hi₁G).2.2 _ (by rw [← h0]; exact this.symm)
      · exact hf _ h0
    let o : Option ι := if h : ∃ j, a j = z then some h.choose else none
    refine mem_biUnion.2 ⟨(i₀, i₁), mem_univ _, mem_biUnion.2 ⟨f, by simpa [hne] using hf',
      mem_biUnion.2 ⟨o, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩⟩⟩
    have : ({i | (∀ j ∈ o, a i ≠ a j) ∧ ∀ t, f ∉ nset t → a i t = a i₀ t} : Finset ι) = G := by
      ext i
      have h1 : (∀ j ∈ o, a i ≠ a j) ↔ a i ≠ z := by
        by_cases h : ∃ j, a j = z
        · simp only [o, h, ↓reduceDIte, Option.mem_def, Option.some.injEq, forall_eq']
          rw [h.choose_spec]
        · have : a i ≠ z := fun h' => h ⟨i, h'⟩
          simp [o, h, this]
      have h2 : (∀ t, f ∉ nset t → a i t = a i₀ t) ↔ ∀ t, a i t ≠ z t → f ∈ nset t := by
        refine forall_congr' fun t => ?_
        by_cases ht : f ∈ nset t
        · simp [ht]
        · have : a i₀ t = z t := by_contra fun h => ht (hf t h)
          simp [ht, this]
      simp only [G, mem_filter, mem_univ, true_and, h1, h2]
    dsimp only
    rw [this]
    exact ⟨hG, hB⟩

/-- The case `#J = 3 μ` of `card_few_le`. -/
theorem few_le {μ : ℕ} (hι : Fintype.card ι = 12 * μ) {J : Finset ι} (hJ : #J = 3 * μ) :
    #{B : Finset ι | #(B ∩ J) ≤ μ} ≤ 3456 ^ μ := by
  have h := card_few_le hJ
  rw [hι, show 12 * μ - 3 * μ = 9 * μ by omega, pow_mul, ← mul_pow] at h
  refine Nat.le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) (pow_pos (by norm_num : 0 < 4) μ)
  rw [← mul_pow]; norm_num

/-- The case `J = ι` of `card_few_le`, with the same bound. -/
theorem few_univ_le {μ : ℕ} (hι : Fintype.card ι = 12 * μ) :
    #{B : Finset ι | #B ≤ 4 * μ} ≤ 3456 ^ μ := by
  have h := card_few_le (J := (univ : Finset ι)) (a := 4 * μ) (by rw [card_univ, hι]; ring)
  rw [hι, show 12 * μ - 3 * (4 * μ) = 0 by omega, pow_zero, one_mul, pow_mul, pow_mul] at h
  simp only [inter_univ] at h
  refine Nat.le_of_mul_le_mul_right (h.trans ?_) (pow_pos (by norm_num : 0 < 4 ^ 4) μ)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by norm_num) μ

/-- **The patterns of one round.** There is one word `w` such that all patterns of concepts with
another word belong to a family of few subsets of `ι`. Here `ι` has `12 μ` elements, the sets of
names have at most `k` elements, and there are at most `V` different sets `b f`. -/
theorem exists_word {μ k V : ℕ} (hμ : 0 < μ) (hι : Fintype.card ι = 12 * μ) (a : ι → 𝒮 → Q)
    (nset : 𝒮 → Finset N) (b : N → Finset ι) (hk : ∀ s, #(nset s) ≤ k)
    (hV : (Set.range b).ncard ≤ V) :
    ∃ (w : 𝒮 → Q) (P : Finset (Finset ι)),
      #P ≤ (Fintype.card ι * V + Fintype.card ι * Fintype.card ι * (k * (Fintype.card ι + 1))) *
        2 ^ (Fintype.card ι - μ) + 2 * 3456 ^ μ ∧
      ∀ z ρ B, z ≠ w → IsPattern a nset b z ρ B → B ∈ P := by
  classical
  have hpos : 0 < Fintype.card ι := by omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hpos
  have hcyl := card_cyls_le (μ := μ) (a := a) hk hV
  by_cases hI : ∃ s x y, x ≠ y ∧ 3 * μ ≤ #{i | a i s = x} ∧ 3 * μ ≤ #{i | a i s = y}
  · -- two different letters occur often at the same place `s`
    obtain ⟨s, x, y, hxy, hx, hy⟩ := hI
    obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hx
    obtain ⟨J', hJ', hJc'⟩ := exists_subset_card_eq hy
    refine ⟨a i₀, cyls μ a nset b ∪ (({B | #(B ∩ J) ≤ μ} : Finset (Finset ι)) ∪
      ({B | #(B ∩ J') ≤ μ} : Finset (Finset ι))), ?_, fun z ρ B _ hB => ?_⟩
    · have h1 := few_le hι hJc
      have h2 := few_le hι hJc'
      have h3 := card_union_le (cyls μ a nset b) (({B | #(B ∩ J) ≤ μ} : Finset (Finset ι)) ∪
        ({B | #(B ∩ J') ≤ μ} : Finset (Finset ι)))
      have h4 := card_union_le ({B | #(B ∩ J) ≤ μ} : Finset (Finset ι))
        ({B | #(B ∩ J') ≤ μ} : Finset (Finset ι))
      omega
    · by_cases hs : μ ≤ #{i ∈ B | a i s ≠ z s}
      · exact mem_union_left _ (hB.mem_cyls hμ s hs)
      · refine mem_union_right _ ?_
        have key : ∀ {u : Q} {K : Finset ι}, K ⊆ univ.filter (fun i => a i s = u) → u ≠ z s →
            #(B ∩ K) ≤ μ :=
          fun hK hu => (card_le_card fun i hi => by
            obtain ⟨h1, h2⟩ := mem_inter.1 hi
            refine mem_filter.2 ⟨h1, ?_⟩
            rwa [(mem_filter.1 (hK h2)).2]).trans (not_le.1 hs).le
        by_cases hxz : x = z s
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, key hJ' (hxz ▸ hxy.symm)⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, key hJ hxz⟩)
  · -- at every place, at most one letter occurs often
    push Not at hI
    refine ⟨fun s => if h : ∃ x, 3 * μ ≤ #{i | a i s = x} then h.choose else a i₀ s,
      cyls μ a nset b ∪ ({B | #B ≤ 4 * μ} : Finset (Finset ι)), ?_, fun z ρ B hz hB => ?_⟩
    · have h1 := few_univ_le hι
      have h3 := card_union_le (cyls μ a nset b) ({B | #B ≤ 4 * μ} : Finset (Finset ι))
      omega
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 hz
      have h1 : #{i | a i s = z s} < 3 * μ := by
        by_contra h
        push Not at h
        have h' : ∃ x, 3 * μ ≤ #{i | a i s = x} := ⟨_, h⟩
        rw [dite_eq_left h'] at hs
        exact absurd (hI s _ _ hs h) (not_lt.2 h'.choose_spec)
      by_cases hs' : μ ≤ #{i ∈ B | a i s ≠ z s}
      · exact mem_union_left _ (hB.mem_cyls hμ s hs')
      · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        have h2 := card_filter_add_card_filter_not (s := B) fun i => a i s = z s
        have h3 : #{i ∈ B | a i s = z s} ≤ #{i | a i s = z s} :=
          card_le_card (filter_subset_filter _ (subset_univ _))
        simp only [ne_eq] at hs'
        omega

end P0147
