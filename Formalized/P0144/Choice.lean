module

public import Formalized.P0144.Predict
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Ring

/-!
# Choosing both sides at once

Let `σ` be a node. Suppose that there is a chain of colour `true` whose columns lie above one child
of `σ`, and a chain of colour `false` whose columns lie above the other child. If the rows of each
chain have the right colour with the columns of the other one, then both chains together form a
mixed ladder (`P0144.MixedLadderBound.add_le`). So the two chains have to be chosen at the same
time.

* `P0144.exists_rel_and_rel` is the covering lemma. It is a statement on two relations between two
  finite sets.
* `P0144.Robust` says that, for every small set of nodes, we find a chain of a given length that
  fits these nodes.
* `P0144.exists_cross` is the simultaneous choice: if there are robust chains on both sides, then
  there are two chains that fit each other.
-/

@[expose] public section

namespace P0144

/-! ### Lemmas on finite sets -/

section FiniteSets

variable {α β : Type*}

/-- The subsets of `A` with at most `m` elements. -/
def small [DecidableEq α] (A : Finset α) (m : ℕ) : Finset (Finset α) :=
  A.powerset.filter fun D => D.card ≤ m

theorem mem_small [DecidableEq α] {A D : Finset α} {m : ℕ} :
    D ∈ small A m ↔ D ⊆ A ∧ D.card ≤ m := by
  simp [small]

/-- A set `A` has at most `(|A| + 1) ^ m` subsets with at most `m` elements. -/
theorem card_small_le [DecidableEq α] (A : Finset α) : ∀ m, (small A m).card ≤ (A.card + 1) ^ m
  | 0 => by
    have : small A 0 ⊆ {∅} := fun D hD => by
      simpa using (mem_small.1 hD).2
    simpa using Finset.card_le_card this
  | m + 1 => by
    have h : small A (m + 1) ⊆
        small A m ∪ (A ×ˢ small A m).image fun x => insert x.1 x.2 := fun D hD => by
      obtain ⟨h1, h2⟩ := mem_small.1 hD
      by_cases h3 : D.card ≤ m
      · exact Finset.mem_union_left _ (mem_small.2 ⟨h1, h3⟩)
      · obtain ⟨a, ha⟩ : D.Nonempty := Finset.card_pos.1 (by omega)
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(a, D.erase a), ?_, ?_⟩)
        · refine Finset.mem_product.2 ⟨h1 ha, mem_small.2 ⟨(Finset.erase_subset _ _).trans h1, ?_⟩⟩
          rw [Finset.card_erase_of_mem ha]
          omega
        · exact Finset.insert_erase ha
    calc (small A (m + 1)).card ≤ (small A m).card + A.card * (small A m).card :=
          (Finset.card_le_card h).trans <| (Finset.card_union_le _ _).trans <|
            Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_product _ _).le) _
      _ = (A.card + 1) * (small A m).card := by ring
      _ ≤ (A.card + 1) * (A.card + 1) ^ m := Nat.mul_le_mul_left _ (card_small_le A m)
      _ = (A.card + 1) ^ (m + 1) := by ring

/-- Let `E` be a relation between `I` and `J`, where `I` has less than `2 ^ n` elements. If no
element of `I` is related to more than one half of the elements of `J`, then there are at most `n`
elements of `J` that have no common neighbour in `I`. -/
theorem exists_no_common [DecidableEq β] {E : α → β → Prop} [∀ i j, Decidable (E i j)]
    {J : Finset β} : ∀ (n : ℕ) (I : Finset α),
      (∀ i ∈ I, 2 * (J.filter fun j => E i j).card ≤ J.card) → I.card < 2 ^ n → J.Nonempty →
        ∃ J' ⊆ J, J'.card ≤ n ∧ ∀ i ∈ I, ∃ j ∈ J', ¬ E i j
  | 0, I, _, hI, _ => ⟨∅, Finset.empty_subset _, le_rfl, fun i hi => by
      have : I = ∅ := Finset.card_eq_zero.1 (by simpa using hI)
      simp [this] at hi⟩
  | n + 1, I, h, hI, hJ => by
    -- some `j ∈ J` is related to at most one half of `I`
    obtain ⟨j, hj, hj'⟩ : ∃ j ∈ J, 2 * (I.filter fun i => E i j).card ≤ I.card := by
      by_contra hne
      push Not at hne
      have h1 : ∑ i ∈ I, (J.filter fun j => E i j).card = ∑ j ∈ J, (I.filter fun i => E i j).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E
      have h2 : ∑ i ∈ I, 2 * (J.filter fun j => E i j).card ≤ I.card * J.card :=
        Finset.sum_le_card_nsmul _ _ _ h
      have h3 : ∑ j ∈ J, I.card < ∑ j ∈ J, 2 * (I.filter fun i => E i j).card :=
        Finset.sum_lt_sum_of_nonempty hJ hne
      rw [← Finset.mul_sum, h1] at h2
      rw [← Finset.mul_sum, Finset.sum_const_nat fun _ _ => rfl, Nat.mul_comm J.card] at h3
      omega
    obtain ⟨J', h1, h2, h3⟩ := exists_no_common n (I.filter fun i => E i j)
      (fun i hi => h i (Finset.mem_filter.1 hi).1) (by rw [pow_succ] at hI; omega) hJ
    refine ⟨insert j J', Finset.insert_subset hj h1, (Finset.card_insert_le _ _).trans (by omega),
      fun i hi => ?_⟩
    by_cases hij : E i j
    · obtain ⟨j', hj', h4⟩ := h3 i (Finset.mem_filter.2 ⟨hi, hij⟩)
      exact ⟨j', Finset.mem_insert_of_mem hj', h4⟩
    · exact ⟨j, Finset.mem_insert_self _ _, hij⟩

/-- **Covering lemma.** Let `I` and `J` be finite sets with less than `2 ^ t` elements, and let `E`
and `F` be relations between them. Suppose that any `t` elements of `J` have a common `E`-neighbour
in `I`, and any `t` elements of `I` have a common `F`-neighbour in `J`. Then there are `i ∈ I` and
`j ∈ J` that are related by both `E` and `F`. -/
theorem exists_rel_and_rel {I : Finset α} {J : Finset β} {E F : α → β → Prop} {t : ℕ}
    (hI : I.card < 2 ^ t) (hJ : J.card < 2 ^ t)
    (hE : ∀ J' ⊆ J, J'.card ≤ t → ∃ i ∈ I, ∀ j ∈ J', E i j)
    (hF : ∀ I' ⊆ I, I'.card ≤ t → ∃ j ∈ J, ∀ i ∈ I', F i j) :
    ∃ i ∈ I, ∃ j ∈ J, E i j ∧ F i j := by
  classical
  -- a small subset of `I` covers all of `J`
  have cover : ∀ (n : ℕ) (J₀ : Finset β), J₀ ⊆ J → J₀.card < 2 ^ n →
      ∃ I' ⊆ I, I'.card ≤ n ∧ ∀ j ∈ J₀, ∃ i ∈ I', E i j := by
    intro n
    induction n with
    | zero =>
      intro J₀ _ h
      have : J₀ = ∅ := Finset.card_eq_zero.1 (by simpa using h)
      exact ⟨∅, Finset.empty_subset _, le_rfl, by simp [this]⟩
    | succ n ih =>
      intro J₀ h₀ h
      rcases J₀.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩
      obtain ⟨i, hi, hi'⟩ : ∃ i ∈ I, J₀.card < 2 * (J₀.filter fun j => E i j).card := by
        by_contra hne'
        push Not at hne'
        obtain ⟨J', h1, h2, h3⟩ := exists_no_common t I hne' hI hne
        obtain ⟨i, hi, h4⟩ := hE J' (h1.trans h₀) h2
        obtain ⟨j, hj, h5⟩ := h3 i hi
        exact h5 (h4 j hj)
      have h1 := Finset.card_filter_add_card_filter_not (s := J₀) fun j => E i j
      obtain ⟨I', h2, h3, h4⟩ := ih (J₀.filter fun j => ¬ E i j)
        ((Finset.filter_subset _ _).trans h₀) (by rw [pow_succ] at h; omega)
      refine ⟨insert i I', Finset.insert_subset hi h2, (Finset.card_insert_le _ _).trans (by omega),
        fun j hj => ?_⟩
      by_cases hij : E i j
      · exact ⟨i, Finset.mem_insert_self _ _, hij⟩
      · obtain ⟨i', hi', h5⟩ := h4 j (Finset.mem_filter.2 ⟨hj, hij⟩)
        exact ⟨i', Finset.mem_insert_of_mem hi', h5⟩
  obtain ⟨I', h1, h2, h3⟩ := cover t J subset_rfl hJ
  obtain ⟨j, hj, h4⟩ := hF I' h1 h2
  obtain ⟨i, hi, h5⟩ := h3 j hj
  exact ⟨i, h1 hi, j, hj, h5, h4 i hi⟩

end FiniteSets

/-! ### Two chains that fit together -/

variable {c : Node → Node → Bool} {e : Bool} {S S' L L' : Set Node} {z u : Node} {M p H K : ℕ}

/-- A *test set* is a set `D` of at most `M` nodes on the path to `z` that have the colour `!e` with
`u`. `Robust c e S L z M u p` says that for every test set `D` there is a chain of colour `e` and
length `p` with rows in `S` and columns in `L`, such that the first column is `u` and all columns
have the colour `!e` with the nodes in `D`. Up to the choice of the test sets, the largest numbers
`p` with this property are the numbers `α(u, z)` and `β(u, z)` of the paper on P0144, for `e = true`
and `e = false`. -/
def Robust (c : Node → Node → Bool) (e : Bool) (S L : Set Node) (z : Node) (M : ℕ) (u : Node)
    (p : ℕ) : Prop :=
  ∀ D : Finset Node, (∀ r ∈ D, r <:+ z ∧ c r u = !e) → D.card ≤ M →
    ∃ s v : ℕ → Node, v 0 = u ∧ (∀ i < p, s i ∈ S) ∧
      (∀ j ≤ p, v j ∈ L ∧ ∀ r ∈ D, c r (v j) = !e) ∧ IsChain c e p s v

theorem Robust.mono (h : Robust c e S L z M u p) (hS : S ⊆ S') (hL : L ⊆ L') :
    Robust c e S' L' z M u p := fun D hD hM => by
  obtain ⟨s, v, h1, h2, h3, h4⟩ := h D hD hM
  exact ⟨s, v, h1, fun i hi => hS (h2 i hi), fun j hj => ⟨hL (h3 j hj).1, (h3 j hj).2⟩, h4⟩

/-- The leaf `u` alone is a chain of length `0`, and it fits every test set. -/
theorem robust_zero (hu : u ∈ L) : Robust c e S L z M u 0 := fun _ hD _ =>
  ⟨fun _ => u, fun _ => u, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
    fun _ _ => ⟨hu, fun r hr => (hD r hr).2⟩, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- **Simultaneous choice.** Let `u true` and `u false` be two leaves, and suppose that there are
robust chains of colour `e` and length `p e` from `u e`, for both colours `e`, such that the rows
for the colour `e` have the colour `e` with the other leaf `u (!e)`. Then we can choose two such
chains such that the rows for the colour `e` have the colour `e` with *all* columns of the other
chain. -/
theorem exists_cross {S L : Bool → Set Node} {u : Bool → Node} {p : Bool → ℕ} {t : ℕ}
    (hR : ∀ e, Robust c e (S e) (L e) (u (!e)) M (u e) (p e))
    (hS : ∀ e, ∀ r ∈ S e, c r (u (!e)) = e) (hp : ∀ e, p e ≤ K) (hu : ∀ e, (u e).length = H)
    (ht : (H + 2) ^ K < 2 ^ t) (hM : t * K ≤ M) :
    ∃ s v : Bool → ℕ → Node, ∀ e, (∀ j ≤ p e, v e j ∈ L e) ∧ IsChain c e (p e) (s e) (v e) ∧
      ∀ i < p e, ∀ j ≤ p (!e), c (s e i) (v (!e) j) = e := by
  classical
  let rows : Bool → Finset Node := fun e => (u e).tails.toFinset.filter fun r => r ∈ S e
  have hrows : ∀ {e r}, r ∈ rows e ↔ r <:+ u e ∧ r ∈ S e := by simp [rows]
  have hcard : ∀ e, (small (rows e) K).card < 2 ^ t := fun e => by
    refine lt_of_le_of_lt ((card_small_le _ K).trans (Nat.pow_le_pow_left ?_ K)) ht
    refine Nat.succ_le_succ ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_))
    rw [List.length_tails, hu]
  -- the relation between the rows of a chain and the set of nodes that has to be respected
  let Rel : Bool → Finset Node → Finset Node → Prop := fun e I₀ J₀ => ∃ s v : ℕ → Node,
    (∀ i < p e, s i ∈ I₀) ∧ (∀ j ≤ p e, v j ∈ L e ∧ ∀ r ∈ J₀, c r (v j) = !e) ∧
      IsChain c e (p e) s v
  have cond : ∀ e, ∀ J' ⊆ small (rows (!e)) K, J'.card ≤ t →
      ∃ I₀ ∈ small (rows e) K, ∀ J₀ ∈ J', Rel e I₀ J₀ := by
    intro e J' hJ' hJt
    obtain ⟨s, v, h0, h1, h2, h3⟩ := hR e (J'.biUnion id) (fun r hr => by
        obtain ⟨J₀, h1, h2⟩ := Finset.mem_biUnion.1 hr
        obtain ⟨h3, h4⟩ := hrows.1 ((mem_small.1 (hJ' h1)).1 h2)
        exact ⟨h3, by simpa using hS (!e) r h4⟩)
      ((Finset.card_biUnion_le_card_mul _ _ K fun J₀ h => (mem_small.1 (hJ' h)).2).trans
        ((Nat.mul_le_mul_right K hJt).trans hM))
    refine ⟨(Finset.range (p e)).image s, mem_small.2 ⟨fun r hr => ?_, ?_⟩, fun J₀ hJ₀ =>
      ⟨s, v, fun i hi => Finset.mem_image_of_mem _ (Finset.mem_range.2 hi), fun j hj =>
        ⟨(h2 j hj).1, fun r hr => (h2 j hj).2 r (Finset.mem_biUnion.2 ⟨J₀, hJ₀, hr⟩)⟩, h3⟩⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
      have hi' := Finset.mem_range.1 hi
      exact hrows.2 ⟨(List.suffix_cons _ _).trans (h0 ▸ (h3 i hi').1 0 (Nat.zero_le i)), h1 i hi'⟩
    · exact Finset.card_image_le.trans ((Finset.card_range _).trans_le (hp e))
  obtain ⟨I₀, _, J₀, _, ⟨s₁, v₁, h1, h2, h3⟩, ⟨s₀, v₀, h4, h5, h6⟩⟩ :=
    exists_rel_and_rel (E := Rel true) (F := fun I₀ J₀ => Rel false J₀ I₀) (hcard true)
      (hcard false) (cond true) (cond false)
  refine ⟨fun e => bif e then s₁ else s₀, fun e => bif e then v₁ else v₀, ?_⟩
  rintro (_ | _)
  · exact ⟨fun j hj => (h5 j hj).1, h6, fun i hi j hj => (h2 j hj).2 _ (h4 i hi)⟩
  · exact ⟨fun j hj => (h2 j hj).1, h3, fun i hi j hj => (h5 j hj).2 _ (h1 i hi)⟩

/-! ### Mixed ladders -/

/-- **Two chains form a mixed ladder.** Suppose that we have a chain of colour `true` and a chain of
colour `false` such that the rows of each chain have the right colour with the columns of the other
one. Then we get a mixed ladder whose length is the sum of the lengths. If, moreover, the columns of
the chain of colour `true` lie above the child `false :: σ` of a node `σ`, and those of the other
chain above `true :: σ`, then we can also use `σ` as a row (this is the case `x = 1`). -/
theorem MixedLadderBound.add_le (hK : MixedLadderBound c H K) (hcomp : IsColouring c H)
    {s v : Bool → ℕ → Node} {p : Bool → ℕ} (hv : ∀ e, ∀ j ≤ p e, (v e j).length = H)
    (hc : ∀ e, IsChain c e (p e) (s e) (v e))
    (hcr : ∀ e, ∀ i < p e, ∀ j ≤ p (!e), c (s e i) (v (!e) j) = e) {x : ℕ} (hx : x ≤ 1) {σ : Node}
    (hσ : x = 1 → ∀ e, ∀ j ≤ p e, (!e) :: σ <:+ v e j) : p true + p false + x ≤ K := by
  set m := p true + p false + x with hm
  refine hK m (fun i => if i < p true then s true i else if i < p true + x then σ else
    s false (m - 1 - i)) (fun j => if j ≤ p true then v true j else v false (m - j))
    (fun j hj => ?_) fun i hi => ?_
  · by_cases h1 : j ≤ p true
    · simp only [h1, ite_true, hv true j h1]
    · simp only [h1, ite_false, hv false (m - j) (by omega)]
  · by_cases h1 : i < p true
    · refine Or.inl ⟨fun j hj => ?_, fun j hj hij => ?_⟩
      · have h2 : j ≤ p true := by omega
        simpa only [h1, h2, ite_true, Bool.not_true] using (hc true i h1).1 j hj
      · by_cases h2 : j ≤ p true
        · simpa only [h1, h2, ite_true] using (hc true i h1).2 j h2 hij
        · simpa only [h1, h2, ite_true, ite_false, Bool.not_true] using
            hcr true i h1 (m - j) (show m - j ≤ p false by omega)
    · by_cases h2 : i < p true + x
      · refine Or.inl ⟨fun j hj => ?_, fun j hj hij => ?_⟩
        · have h3 : j ≤ p true := by omega
          simpa only [h1, h2, h3, ite_true, ite_false, Bool.not_true] using
            hσ (by omega) true j h3
        · have h3 : ¬ j ≤ p true := by omega
          have h4 : m - j ≤ p false := by omega
          simpa only [h1, h2, h3, ite_true, ite_false] using
            hcomp σ _ true (hv false _ h4) (hσ (by omega) false _ h4)
      · have h3 : m - 1 - i < p false := by omega
        refine Or.inr ⟨fun j hj => ?_, fun j hj hij => ?_⟩
        · by_cases h4 : j ≤ p true
          · simpa only [h1, h2, h4, ite_true, ite_false, Bool.not_false] using
              hcr false _ h3 j h4
          · simpa only [h1, h2, h4, ite_false] using
              (hc false _ h3).2 (m - j) (by omega) (by omega)
        · have h4 : ¬ j ≤ p true := by omega
          simpa only [h1, h2, h4, ite_false, Bool.not_false] using
            (hc false _ h3).1 (m - j) (by omega)

/-- Every chain is a mixed ladder (for the colour `false`, in reversed order). -/
theorem MixedLadderBound.chainBound (hK : MixedLadderBound c H K) (hL : ∀ u ∈ L, u.length = H) :
    ∀ e, ChainBound c e S L K
  | true => fun m s v _ hv hc => hK m s v (fun j hj => hL _ (hv j hj)) fun i hi => Or.inl (hc i hi)
  | false => fun m s v _ hv hc =>
    hK m (fun i => s (m - 1 - i)) (fun j => v (m - j)) (fun j _ => hL _ (hv _ (Nat.sub_le m j)))
      fun i hi => Or.inr ⟨fun j hj => (hc (m - 1 - i) (by omega)).2 (m - j) (by omega) (by omega),
        fun j hj hij => (hc (m - 1 - i) (by omega)).1 (m - j) (by omega)⟩

end P0144
