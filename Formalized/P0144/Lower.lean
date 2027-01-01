module

public import Formalized.P0144

/-!
# P0144: a lower bound for the height

Let `T(k)` be the least height `t` such that every function with a `(t, 2δ)`-tree has a
`(k, δ)`-ladder (`P0144.T`). The file `Formalized.P0144` proves that `T(k)` is at most
`2 ^ k + O(k ^ 3 2 ^ (k / 2))`. This file proves that the growth of `T(k)` is indeed exponential:

* `P0144.two_rpow_le_T`: `T(k) ≥ 2 ^ ((k - 6) / 8)` for all `k ≥ 1`, where the exponent is a real
  number.

This is Theorem 1.4 of the paper on P0144, *Real-valued functions with a tree of height `O(2 ^ k)`
have a ladder of length `k`*. For relations it does not hold: there a height of the order of `k ^ 6`
is enough (C. Terry, *A polynomial bound on Shelah 2-rank*, arXiv:2612.17912v1, Theorem 1.1).

## The proof

The proof follows Section 7 of the paper. Let `χ` be a function on pairs of numbers with values `0`
and `1`. We define a function on the nodes and leaves of the binary tree of height `t`. Its value is
`0` or `1` if the node lies on the path to the leaf, and otherwise it is `1 / 3` or `2 / 3`. In this
case it depends only on `χ (m, n)`, where `n` is the length of the node and `m` is the length of the
longest common initial segment of the node and the leaf (`P0144.value`). This function has a tree of
height `t` and scale `1` (`P0144.hasTree_value`).

Suppose that it has a ladder of length `2 q` and scale `1 / 2`. Since all values are multiples of
`1 / 3`, every row of the ladder, except the first one, is of one of two types: on one side of the
row all values are `0` and on the other side all values are at least `2 / 3`, or all values are at
most `1 / 3` on one side and `1` on the other side. There are `q` rows of the same type. They give
numbers `p₁ ≤ n₁ < p₂ ≤ n₂ < … < p_q ≤ n_q < t` such that all values `χ (p_i, n_j)` with `i < j` are
equal (`P0144.exists_pattern`). But for a suitable `χ` there are no such numbers if
`2 t ^ (2 q) < 2 ^ (q (q - 1) / 2)`. This is shown by counting all functions `χ` on the pairs of
numbers less than `t` (`P0144.exists_no_pattern`).

There are two differences from the paper. Here nodes and leaves are infinite sequences, of which
only the first bits matter. This is possible because the definition of `T(k)` allows arbitrary sets
`X` and `Y`. The paper counts only `2 q - 2` of the numbers `p_i` and `n_i`, because `p_q` and `n₁`
do not occur in the condition. This is not needed for the bound in the theorem.
-/

@[expose] public section

universe u v

namespace P0144

open Finset

/-! ### A function on pairs of numbers without a large pattern -/

/-- Suppose that `2 * t ^ (2 * q) < 2 ^ (q * (q - 1) / 2)`. Then there is a function `χ` on pairs of
numbers with values `0` and `1` such that, for all increasing sequences `p₁ < … < p_q` and
`n₁ < … < n_q` of numbers less than `t`, the values `χ (p i) (n j)` with `i < j` are not all equal.
The proof counts the functions on the pairs of numbers less than `t`. -/
theorem exists_no_pattern {t q : ℕ} (h : 2 * t ^ (2 * q) < 2 ^ ∑ j ∈ range q, j) :
    ∃ χ : ℕ → ℕ → Bool, ∀ (e : Bool) (p n : Fin q → ℕ), StrictMono p → StrictMono n →
      (∀ i, p i < t) → (∀ i, n i < t) → ∃ i j, i < j ∧ χ (p i) (n j) ≠ e := by
  classical
  suffices H : ∃ χ : Fin t × Fin t → Bool, ∀ (e : Bool) (p n : Fin q → Fin t), StrictMono p →
      StrictMono n → ∃ i j, i < j ∧ χ (p i, n j) ≠ e by
    obtain ⟨χ, hχ⟩ := H
    refine ⟨fun a b => if hab : a < t ∧ b < t then χ (⟨a, hab.1⟩, ⟨b, hab.2⟩) else false,
      fun e p n hp hn hpt hnt => ?_⟩
    obtain ⟨i, j, hij, hne⟩ := hχ e (fun i => ⟨p i, hpt i⟩) (fun i => ⟨n i, hnt i⟩) hp hn
    exact ⟨i, j, hij, by simpa [hpt i, hnt j] using hne⟩
  by_contra! H
  choose e p n hp hn hχ using H
  set s := ∑ j ∈ range q, j with hs
  -- For a given pattern and a given value there are at most `2 ^ (t * t - s)` functions.
  have key : ∀ c : Bool × (Fin q → Fin t) × (Fin q → Fin t),
      #{χ | (e χ, p χ, n χ) = c} * 2 ^ s ≤ 2 ^ (t * t) := by
    rintro ⟨e₀, p₀, n₀⟩
    rcases eq_empty_or_nonempty {χ | (e χ, p χ, n χ) = (e₀, p₀, n₀)} with h0 | ⟨χ₀, hχ₀⟩
    · rw [h0]
      simp
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hχ₀
    obtain ⟨rfl, rfl, rfl⟩ := hχ₀
    let g : (Σ j : Fin q, Fin j) → Fin t × Fin t :=
      fun x => (p χ₀ ⟨x.2, x.2.2.trans x.1.2⟩, n χ₀ x.1)
    have hg : Function.Injective g := by
      rintro ⟨j, i⟩ ⟨j', i'⟩ hij
      obtain ⟨h1, h2⟩ := Prod.mk.inj hij
      obtain rfl := (hn χ₀).injective h2
      have h3 := (hp χ₀).injective h1
      simp only [Fin.mk.injEq] at h3
      rw [Fin.ext h3]
    have hS : #(univ.image g) = s := by
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun j => j) q]
    have h1 : ({χ | (e χ, p χ, n χ) = (e χ₀, p χ₀, n χ₀)} : Finset (Fin t × Fin t → Bool)) ⊆
        Fintype.piFinset fun x => if x ∈ univ.image g then {e χ₀} else univ := by
      intro χ h
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at h
      refine Fintype.mem_piFinset.2 fun x => ?_
      split_ifs with hx
      · obtain ⟨⟨j, i⟩, -, rfl⟩ := mem_image.1 hx
        rw [mem_singleton, ← h.1]
        simp only [g, ← h.2.1, ← h.2.2]
        exact hχ χ _ _ i.2
      · exact mem_univ _
    have h2 : #(Fintype.piFinset fun x : Fin t × Fin t =>
        if x ∈ univ.image g then {e χ₀} else (univ : Finset Bool)) * 2 ^ s = 2 ^ (t * t) := by
      rw [Fintype.card_piFinset, ← prod_mul_prod_compl (univ.image g),
        prod_eq_one fun x hx => by simp [hx],
        prod_congr rfl fun x hx => by rw [ite_eq_right (mem_compl.1 hx)], prod_const, card_univ,
        Fintype.card_bool, one_mul, ← pow_add, ← hS, card_compl_add_card]
      simp
    exact (Nat.mul_le_mul_right _ (card_le_card h1)).trans h2.le
  have h1 := card_eq_sum_card_fiberwise (f := fun χ => (e χ, p χ, n χ))
    (s := (univ : Finset (Fin t × Fin t → Bool))) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)
  have h2 : 2 ^ (t * t) * 2 ^ s ≤ 2 * t ^ (2 * q) * 2 ^ (t * t) :=
    calc 2 ^ (t * t) * 2 ^ s = (∑ c, #{χ | (e χ, p χ, n χ) = c}) * 2 ^ s := by
          rw [← h1]
          simp
      _ ≤ ∑ _c : Bool × (Fin q → Fin t) × (Fin q → Fin t), 2 ^ (t * t) := by
          rw [sum_mul]
          exact sum_le_sum fun c _ => key c
      _ = _ := by
          simp [two_mul, pow_add]
  rw [mul_comm] at h2
  exact absurd (Nat.le_of_mul_le_mul_right h2 (by positivity)) (not_le.2 h)

/-! ### A function with a high tree and without a long ladder

A node of the tree is given by its level `n < t` and by a sequence `s` of bits, of which only the
first `n` matter. A leaf is a sequence `u` of bits, of which only the first `t` matter. The node
`(n, s)` lies on the path to `u` if `s` and `u` agree below `n`. -/

section Ladder

variable {t q : ℕ} (χ : ℕ → ℕ → Bool)

open Classical in
/-- The colour of the node `x = (n, s)` and the leaf `u`. If the node lies on the path to `u`, then
the colour is the direction in which this path continues. Otherwise it is `χ m n`, where `m` is the
first place in which `s` and `u` are different. -/
noncomputable def colour (x : Fin t × (ℕ → Bool)) (u : ℕ → Bool) : Bool :=
  if ∀ l < (x.1 : ℕ), x.2 l = u l then u x.1 else χ (sInf {l | x.2 l ≠ u l}) x.1

open Classical in
/-- The function with the values `0`, `1 / 3`, `2 / 3` and `1`. The value is `0` or `1` if the node
lies on the path to the leaf, and `1 / 3` or `2 / 3` otherwise. In both cases it is the smaller of
the two values if the colour is `0`. -/
noncomputable def value (x : Fin t × (ℕ → Bool)) (u : ℕ → Bool) : ℝ :=
  if ∀ l < (x.1 : ℕ), x.2 l = u l then (if colour χ x u then 1 else 0)
  else if colour χ x u then 2 / 3 else 1 / 3

variable {χ} {x : Fin t × (ℕ → Bool)} {u : ℕ → Bool}

theorem value_mem_Icc : value χ x u ∈ Set.Icc 0 1 := by
  unfold value
  split_ifs <;> norm_num

theorem colour_eq_true (h : 1 / 2 ≤ value χ x u) : colour χ x u = true := by
  unfold value at h
  split_ifs at h with h1 h2 h2 <;> first | exact h2 | norm_num at h

theorem colour_eq_false (h : value χ x u ≤ 1 / 2) : colour χ x u = false := by
  unfold value at h
  split_ifs at h with h1 h2 h2 <;> first | exact Bool.eq_false_iff.2 h2 | norm_num at h

theorem onPath_of_value_lt (h : value χ x u < 1 / 3) :
    (∀ l < (x.1 : ℕ), x.2 l = u l) ∧ u x.1 = false := by
  have h0 : colour χ x u = false := colour_eq_false (by linarith)
  have h1 : ∀ l < (x.1 : ℕ), x.2 l = u l := by
    by_contra h1
    rw [value, ite_eq_right h1, h0] at h
    norm_num at h
  exact ⟨h1, by rwa [colour, ite_eq_left h1] at h0⟩

theorem onPath_of_lt_value (h : 2 / 3 < value χ x u) :
    (∀ l < (x.1 : ℕ), x.2 l = u l) ∧ u x.1 = true := by
  have h0 : colour χ x u = true := colour_eq_true (by linarith)
  have h1 : ∀ l < (x.1 : ℕ), x.2 l = u l := by
    by_contra h1
    rw [value, ite_eq_right h1, h0] at h
    norm_num at h
  exact ⟨h1, by rwa [colour, ite_eq_left h1] at h0⟩

/-- **Levels.** Let `x i` be nodes, and let `z i` and `v` be leaves, with the following properties.
Every node `x i` lies on the path to `v`, which continues in the direction `e`. The same is true for
`x i` and `z j` if `i < j`, and `x j` has the other colour at `z i` if `i ≤ j`. Let `n i` be the
level of `x i`, and let `p i` be the first place in which `z i` and `v` are different. Then
`p 0 ≤ n 0 < p 1 ≤ n 1 < …`, and `χ (p i) (n j)` is the colour of `x j` at `z i` for `i < j`. -/
theorem exists_pattern (e : Bool) (x : Fin q → Fin t × (ℕ → Bool)) (z : Fin q → ℕ → Bool)
    (v : ℕ → Bool) (h1 : ∀ i, (∀ l < ((x i).1 : ℕ), (x i).2 l = v l) ∧ v (x i).1 = e)
    (h2 : ∀ i j, i < j → (∀ l < ((x i).1 : ℕ), (x i).2 l = z j l) ∧ z j (x i).1 = e)
    (h3 : ∀ i j, i ≤ j → colour χ (x j) (z i) = !e) :
    ∃ p n : Fin q → ℕ, StrictMono p ∧ StrictMono n ∧ (∀ i, p i < t) ∧ (∀ i, n i < t) ∧
      ∀ i j, i < j → χ (p i) (n j) = !e := by
  let p : Fin q → ℕ := fun i => sInf {l | z i l ≠ v l}
  have hne (i) : ∃ l ≤ ((x i).1 : ℕ), z i l ≠ v l := by
    have h := h3 i i le_rfl
    unfold colour at h
    split_ifs at h with h4
    · exact ⟨_, le_rfl, by rw [h, (h1 i).2]; simp⟩
    · push Not at h4
      obtain ⟨l, hl, hl'⟩ := h4
      exact ⟨l, hl.le, fun h5 => hl' (((h1 i).1 l hl).trans h5.symm)⟩
  have hp (i) : z i (p i) ≠ v (p i) := by
    obtain ⟨l, -, hl⟩ := hne i
    exact Nat.sInf_mem (s := {l | z i l ≠ v l}) ⟨l, hl⟩
  have hpn (i) : p i ≤ (x i).1 := by
    obtain ⟨l, hl, hl'⟩ := hne i
    exact (Nat.sInf_le hl').trans hl
  have hnp (i j) (hij : i < j) : ((x i).1 : ℕ) < p j := by
    by_contra! h
    rcases h.lt_or_eq with h | h
    · exact hp j (((h2 i j hij).1 _ h).symm.trans ((h1 i).1 _ h))
    · exact hp j (by rw [h, (h2 i j hij).2, (h1 i).2])
  refine ⟨p, fun i => (x i).1, fun i j hij => (hpn i).trans_lt (hnp i j hij),
    fun i j hij => (hnp i j hij).trans_le (hpn j), fun i => (hpn i).trans_lt (x i).1.2,
    fun i => (x i).1.2, fun i j hij => ?_⟩
  have h4 : p i < (x j).1 := (hpn i).trans_lt ((hnp i j hij).trans_le (hpn j))
  have h5 : (x j).2 (p i) ≠ z i (p i) := by
    rw [(h1 j).1 _ h4]
    exact (hp i).symm
  have h6 : sInf {l | (x j).2 l ≠ z i l} = p i := by
    refine le_antisymm (Nat.sInf_le h5) (Nat.sInf_le ?_)
    have h7 := Nat.sInf_mem (s := {l | (x j).2 l ≠ z i l}) ⟨_, h5⟩
    have h8 := (Nat.sInf_le (s := {l | (x j).2 l ≠ z i l}) h5).trans_lt h4
    rw [Set.mem_ofPred_eq, (h1 j).1 _ h8] at h7
    exact h7.symm
  have h7 := h3 i j hij.le
  rwa [colour, ite_eq_right fun h => h5 (h _ h4), h6] at h7

/-- If all patterns of `χ` have a length less than `q`, then the function has no `(2q, 1/2)`-ladder.
Every row of a ladder, except the first one, is of one of two types. Among `2q - 1` rows there are
`q` rows of the same type, and they give a pattern of length `q`. -/
theorem not_hasLadder_value (hq : 1 ≤ q)
    (hχ : ∀ (e : Bool) (p n : Fin q → ℕ), StrictMono p → StrictMono n → (∀ i, p i < t) →
      (∀ i, n i < t) → ∃ i j, i < j ∧ χ (p i) (n j) ≠ e) :
    ¬ HasLadder (value (t := t) χ) (2 * q) (1 / 2) := by
  classical
  rintro ⟨x, y, r, hr, hle, hlt⟩
  -- `q` rows have the same type `e`
  obtain ⟨e, S, hS, hSe⟩ : ∃ (e : Bool) (S : Finset (Fin (2 * q))), #S = q ∧
      ∀ i ∈ S, 0 < (i : ℕ) ∧ decide (1 / 3 ≤ r i) = e := by
    let P : Bool → Finset (Fin (2 * q)) := fun e => {i | 0 < (i : ℕ) ∧ decide (1 / 3 ≤ r i) = e}
    have h1 : #(univ.erase (⟨0, by omega⟩ : Fin (2 * q))) ≤ #(P true) + #(P false) := by
      refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
      have h2 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => ne_of_mem_erase hi (Fin.ext h)
      cases h3 : decide (1 / 3 ≤ r i)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2, h3⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h2, h3⟩)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    obtain ⟨e, he⟩ : ∃ e, q ≤ #(P e) := by
      by_contra! h
      have := h true
      have := h false
      omega
    obtain ⟨S, hSP, hS⟩ := exists_subset_card_eq he
    exact ⟨e, S, hS, fun i hi => (mem_filter.1 (hSP hi)).2⟩
  let g : Fin q ↪o Fin (2 * q) := S.orderEmbOfFin hS
  have hg (i) : 0 < (g i : ℕ) ∧ decide (1 / 3 ≤ r (g i)) = e := hSe _ (S.orderEmbOfFin_mem hS i)
  suffices H : ∃ p n : Fin q → ℕ, StrictMono p ∧ StrictMono n ∧ (∀ i, p i < t) ∧ (∀ i, n i < t) ∧
      ∀ i j, i < j → χ (p i) (n j) = !e by
    obtain ⟨p, n, hp, hn, hpt, hnt, h⟩ := H
    obtain ⟨i, j, hij, hne⟩ := hχ (!e) p n hp hn hpt hnt
    exact hne (h i j hij)
  cases e with
  | true =>
    have h1 (i j) (hij : g i ≤ j) := onPath_of_lt_value (χ := χ) (x := x (g i)) (u := y j) (by
      linarith [hle _ _ hij, of_decide_eq_true (hg i).2])
    have h2 (i j) (hij : j < g i) : colour χ (x (g i)) (y j) = false := by
      have := hle (g i) (g i) le_rfl
      have := (value_mem_Icc (χ := χ) (x := x (g i)) (u := y (g i))).2
      exact colour_eq_false (by linarith [hlt _ _ hij])
    refine exists_pattern true (fun i => x (g i))
      (fun i => y ⟨g i - 1, (Nat.sub_le _ _).trans_lt (g i).2⟩) (y ⟨2 * q - 1, by omega⟩)
      (fun i => h1 i _ (Nat.le_sub_one_of_lt (g i).2)) (fun i j hij => h1 i _ ?_)
      fun i j hij => h2 j _ ?_
    · exact Nat.le_sub_one_of_lt (g.lt_iff_lt.2 hij)
    · have h3 : (g i : ℕ) ≤ g j := g.le_iff_le.2 hij
      have := (hg i).1
      exact Fin.lt_def.2 (by simp only; omega)
  | false =>
    have h1 (i j) (hij : j < g i) := onPath_of_value_lt (χ := χ) (x := x (g i)) (u := y j) (by
      linarith [hlt _ _ hij, not_le.1 (of_decide_eq_false (hg i).2)])
    have h2 (i j) (hij : g i ≤ j) : colour χ (x (g i)) (y j) = true :=
      colour_eq_true (by linarith [hle _ _ hij, (hr (g i)).1])
    refine exists_pattern false (fun i => x (g i.rev)) (fun i => y (g i.rev)) (y ⟨0, by omega⟩)
      (fun i => h1 _ _ (Fin.lt_def.2 (hg _).1))
      (fun i j hij => h1 _ _ (g.lt_iff_lt.2 (Fin.rev_lt_rev.2 hij)))
      fun i j hij => h2 _ _ (g.le_iff_le.2 (Fin.rev_le_rev.2 hij))

end Ladder

/-- The function has a `(t, 1)`-tree. -/
theorem hasTree_value (χ : ℕ → ℕ → Bool) (t : ℕ) : HasTree (value (t := t) χ) t 1 := by
  refine ⟨fun σ => (⟨σ.1.length, σ.2⟩, fun l => σ.1.getD l false), fun _ => 0,
    fun η l => η.1.getD l false, fun _ => by simp, fun σ η => ?_⟩
  have key (b : Bool) (h : σ.1 ++ [b] <+: η.1) :
      value χ ((⟨σ.1.length, σ.2⟩ : Fin t), fun l => σ.1.getD l false) (fun l => η.1.getD l false) =
        if b then 1 else 0 := by
    obtain ⟨w, hw⟩ := h
    have h1 : ∀ l < σ.1.length, σ.1.getD l false = η.1.getD l false := fun l hl => by
      simp [← hw, List.getElem?_append_left, hl]
    have h2 : η.1.getD σ.1.length false = b := by simp [← hw]
    rw [value, ite_eq_left h1, colour, ite_eq_left h1, h2]
  exact ⟨fun h => by rw [key _ h]; simp, fun h => by rw [key _ h]; simp⟩

/-- If `2 * t ^ (2 * q) < 2 ^ (q * (q - 1) / 2)`, then a tree of height `t` is not enough for a
ladder of length `2 * q`. -/
theorem not_treeGivesLadder {t q : ℕ} (hq : 1 ≤ q)
    (h : 2 * t ^ (2 * q) < 2 ^ ∑ j ∈ range q, j) : ¬ TreeGivesLadder.{u, v} t (2 * q) := by
  rw [treeGivesLadder_iff_zero]
  intro H
  obtain ⟨χ, hχ⟩ := exists_no_pattern h
  exact not_hasLadder_value hq hχ (H _ _ _ (fun _ _ => value_mem_Icc) (1 / 2) (by norm_num)
    (by simpa using hasTree_value χ t))

/-- A ladder contains ladders of all smaller lengths. -/
theorem HasLadder.of_le {X : Type u} {Y : Type v} {f : X → Y → ℝ} {k k' : ℕ} {δ : ℝ}
    (h : HasLadder f k' δ) (hk : k ≤ k') : HasLadder f k δ := by
  obtain ⟨x, y, r, hr, h1, h2⟩ := h
  exact ⟨fun i => x (i.castLE hk), fun j => y (j.castLE hk), fun i => r (i.castLE hk),
    fun i => hr _, fun i j hij => h1 _ _ hij, fun i j hij => h2 _ _ hij⟩

/-- **The lower bound.** For all `k ≥ 1` we have `T(k) ≥ 2 ^ ((k - 6) / 8)`, where the exponent is a
real number. So the growth of `T(k)` is exponential. -/
theorem two_rpow_le_T {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ^ (((k : ℝ) - 6) / 8) ≤ T.{u, v} k := by
  by_contra! h
  set t := T.{u, v} k with ht
  have ht1 : 1 ≤ t := hk.trans (le_T k)
  -- we have `t ^ 8 < 2 ^ (k - 6)`, and so `k ≥ 7`
  have h1 : (t : ℝ) ^ 8 < 2 ^ ((k : ℝ) - 6) := by
    have h2 := pow_lt_pow_left₀ h (by positivity) (n := 8) (by norm_num)
    rwa [← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul (by norm_num),
      show ((k : ℝ) - 6) / 8 * (8 : ℕ) = k - 6 by push_cast; ring] at h2
  have hk7 : 7 ≤ k := by
    by_contra! h2
    have h3 : (2 : ℝ) ^ ((k : ℝ) - 6) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : (k : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.1 h2
      linarith)
    have h4 : (1 : ℝ) ≤ (t : ℝ) ^ 8 := one_le_pow₀ (by exact_mod_cast ht1)
    linarith
  have h2 : t ^ 8 < 2 ^ (k - 6) := by
    have : ((k - 6 : ℕ) : ℝ) = k - 6 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← this, Real.rpow_natCast] at h1
    exact_mod_cast h1
  -- a tree of height `t` gives a ladder of length `2 * q`, where `q = k / 2`
  obtain ⟨q, hq, hqk, hkq⟩ : ∃ q, 3 ≤ q ∧ 2 * q ≤ k ∧ k ≤ 2 * q + 1 := ⟨k / 2, by omega⟩
  refine not_treeGivesLadder.{u, v} (t := t) (q := q) (by omega) ?_ fun X Y f hf δ hδ hT =>
    ((isLeast_T.{u, v} k).1 X Y f hf δ hδ hT).of_le hqk
  -- it remains to compare the numbers
  have h3 : 4 + (k - 6) * q ≤ (∑ j ∈ range q, j) * 4 := by
    have h4 := sum_range_id_mul_two q
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hq
    have h5 : (k - 6) * (p + 3) ≤ (2 * p + 1) * (p + 3) := Nat.mul_le_mul_right _ (by omega)
    have h6 : p + 3 - 1 = p + 2 := rfl
    rw [h6] at h4
    nlinarith
  refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
  calc (2 * t ^ (2 * q)) ^ 4 = 2 ^ 4 * (t ^ 8) ^ q := by ring
    _ < 2 ^ 4 * (2 ^ (k - 6)) ^ q := by
      have := pow_lt_pow_left₀ h2 (Nat.zero_le _) (n := q) (by omega)
      omega
    _ = 2 ^ (4 + (k - 6) * q) := by rw [pow_add, pow_mul]
    _ ≤ (2 ^ ∑ j ∈ range q, j) ^ 4 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) h3

end P0144
