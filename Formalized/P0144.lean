module

public import Formalized.P0144.Height
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P0144: from trees to ladders in real-valued functions

Let `f : X × Y → [0, 1]` be a function, and let `δ > 0`. G. Conant and C. Terry (*Encoding orders
and trees in real-valued functions*, arXiv:2607.21761v1, Definitions 1.4 (1) and 1.2) consider two
configurations.

* A `(k, δ)`-*ladder* for `f` consists of `x_1, …, x_k ∈ X`, `y_1, …, y_k ∈ Y` and
  `r_1, …, r_k ∈ [0, 1]` such that `f (x_i, y_j) ≥ r_i + δ` for `i ≤ j`, and `f (x_i, y_j) ≤ r_i`
  for `i > j`.
* A `(t, δ)`-*tree* for `f` consists of `x_σ ∈ X` and `r_σ ∈ [0, 1]` for all binary sequences `σ` of
  length less than `t`, and of `y_η ∈ Y` for all binary sequences `η` of length `t`, such that
  `f (x_σ, y_η) ≤ r_σ` if `σ0` is an initial segment of `η`, and `f (x_σ, y_η) ≥ r_σ + δ` if `σ1` is
  an initial segment of `η`.

Let `T(k)` be the least `t` such that every function with a `(t, 2δ)`-tree has a `(k, δ)`-ladder,
for all `X`, `Y` and `δ`. (The notation `T(k)` is ours.) Conant and Terry proved that
`T(k) ≤ choose (2 k) k - 1` (Theorem 1.11). This number is of order `4 ^ k / √k`. Their Question 3.3
is whether the height in this theorem can be bounded on the order of `2 ^ k`, that is, whether
`T(k) = O(2 ^ k)`.

The answer is yes. We even have `T(k) ≤ 2 ^ k + O(k ^ 3 2 ^ (k / 2))`.

## The notions in Lean

The definitions are in `Formalized.P0144.Defs`. They follow the definitions above literally.

* `P0144.HasLadder f k δ` and `P0144.HasTree f t δ` say that the function `f : X → Y → ℝ` has a
  `(k, δ)`-ladder and a `(t, δ)`-tree, respectively. The indices `1, …, k` are replaced by the
  elements `0, …, k - 1` of `Fin k`. A binary sequence is a list of elements of `Bool`, where
  `false` is `0` and `true` is `1`. That `σ0` is an initial segment of `η` is written as
  `σ ++ [false] <+: η`.
* `P0144.TreeGivesLadder t k` says that for all types `X` and `Y`, all functions `f : X → Y → ℝ`
  with values in `[0, 1]` and all real numbers `δ > 0`, a `(t, 2δ)`-tree for `f` gives a
  `(k, δ)`-ladder for `f`.
* `P0144.T k` is the infimum of the set of all `t` with `P0144.TreeGivesLadder t k`. In Lean, the
  infimum of the empty set of natural numbers is `0`. Therefore we also prove that the set is not
  empty, so that `T k` is indeed its least element (`P0144.isLeast_T`).

The types `X` and `Y` belong to two arbitrary universes, but `T k` does not depend on them
(`P0144.T_eq_T_zero`). Every `t ≥ T k` has the property in the question, because a tree contains
trees of all smaller heights (`P0144.treeGivesLadder_iff`). The definition is not degenerate: `T k`
is at least `k` (`P0144.le_T`). In particular, `T k` is at least `1` for `k ≥ 1`, and so it does not
matter whether one also allows trees of height `0`.

## Main results

* `P0144.question_3_3`: there is a constant `C` such that for all `k` we have `T k ≤ C * 2 ^ k`, and
  every function with a `(t, 2δ)`-tree has a `(k, δ)`-ladder if `t ≥ C * 2 ^ k`. The proof gives the
  constant `2 ^ 22`; no attempt was made to find a small one.
* `P0144.isBigO_T`: the same in the usual notation, `T(k) = O(2 ^ k)`.
* `P0144.T_le_two_pow_add`: there is a constant `C` such that
  `T k ≤ 2 ^ k + C * k ^ 3 * 2 ^ (k / 2)` for all `k`, where `k / 2` is a real number.
* `P0144.HasTree.le_of_not_hasLadder`: the explicit bound from which the other results follow. If
  `f` has a `(t, 2δ)`-tree but no `(k, δ)`-ladder, then
  `t ≤ 1 + (1 + 2 η) 2 ^ k + 12 (2 / η + 10) k ^ 6` for all `η` with `0 < η ≤ 1 / 2`.

## The proof

The proof follows the paper on P0144, *Real-valued functions with a tree of height `O(2 ^ k)` have a
ladder of length `k`*. It is divided into the following files.

* `Formalized.P0144.Defs`: the definitions, and the reduction to colourings of the binary tree. We
  colour the pairs of a node `s` and a leaf `u` with `1` if `f (x_s, y_u) ≥ r_s + δ`, and with `0`
  otherwise. In a *mixed ladder*, rows of two types may occur, and for both types the values of `f`
  on the two sides of the row differ by at least `δ`.
* `Formalized.P0144.Paths`, `Formalized.P0144.Density`: paths and dense sets of leaves.
* `Formalized.P0144.Predict`: if the mixed ladders with rows of the first type have length at most
  `a` and those with rows of the second type have length at most `b`, then the paths to the leaves
  can be predicted with at most `2 * choose (a + b) a - 2` errors.
* `Formalized.P0144.Choice`: the simultaneous choice of two ladders that can be joined to a mixed
  ladder.
* `Formalized.P0144.Split`: if all mixed ladders have length at most `K` and `a + b > K`, then a
  piece of the tree with the parameters `a` and `b` can be split into two pieces, with the
  parameters `a', b` and `a, b'`, where `a' + b' = K - 1`.
* `Formalized.P0144.Height`: at the end of the recursion, we have at most one piece with the
  parameters `j` and `K - j` for each `j ≤ K`, and the sum of the numbers `2 * (2 * choose K j)` is
  `4 * 2 ^ K`. With `K = k - 2` this is `2 ^ k`.

There are the following differences from this paper.

* In the proof, the nodes of the tree are lists with the last bit first (`P0144.Node`), whereas in
  the definition `P0144.HasTree` the first bit comes first. The ladders of the two types are treated
  at the same time, as *chains* of colour `e` for a bit `e` (`P0144.IsChain`).
* The paper bounds the height of a piece by an estimate for binomial coefficients and the
  exponential function. Here we use a product of factors `1 + η` and `1 - η` along each path, whose
  mean value is `1` (`P0144.le_of_errors_le`). The same estimate is used in two further places,
  where the paper argues in another way: for the first bound for the height of the tree, and for the
  number of nodes that a path meets before its first exit.
* The paper chooses elements and leaves at random. Here we choose them one after the other
  (`P0144.exists_no_common`), or we compare mean values (`P0144.exists_pair`).
* The constants in the error terms are different.

The paper also proves the lower bound `T(k) ≥ 2 ^ ((k - 6) / 8)`, which is not part of the question.
It is proved in `Formalized.P0144.Lower`.
-/

@[expose] public section

open Filter Asymptotics

universe u v

namespace P0144

/-! ### The height of a tree without long ladders -/

section Reduction

variable {X : Type u} {Y : Type v} {f : X → Y → ℝ} {k t : ℕ} {δ : ℝ}

/-- **The height of a tree without long ladders.** If `f` has a `(t, 2δ)`-tree but no
`(k, δ)`-ladder, then `t ≤ 1 + (1 + 2 η) 2 ^ k + 12 (2 / η + 10) k ^ 6` for all `η` with
`0 < η ≤ 1 / 2`. -/
theorem HasTree.le_of_not_hasLadder (hf : ∀ x y, f x y ∈ Set.Icc 0 1) (hδ : 0 < δ)
    (hT : HasTree f t (2 * δ)) (hL : ¬ HasLadder f k δ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2) :
    (t : ℝ) ≤ 1 + (1 + 2 * η) * 2 ^ k + 12 * (2 / η + 10) * k ^ 6 := by
  have h0 : 0 ≤ (1 + 2 * η) * 2 ^ k := by positivity
  have h1 : 0 ≤ 12 * (2 / η + 10) * (k : ℝ) ^ 6 := by positivity
  rcases t with _ | H
  · push_cast
    linarith
  rcases k with _ | _ | K
  · exact absurd (hasLadder_zero f δ) hL
  · -- for a ladder of length `1`, the root is sufficient
    refine absurd ?_ hL
    obtain ⟨x, r, y, hr, hxy⟩ := hT
    let σ : {σ : List Bool // σ.length < H + 1} := ⟨[], Nat.succ_pos H⟩
    let ν : {η : List Bool // η.length = H + 1} := ⟨true :: List.replicate H true, by simp⟩
    have h2 : r σ + 2 * δ ≤ f (x σ) (y ν) := (hxy σ ν).2 (by simp [σ, ν])
    exact ⟨fun _ => x σ, fun _ => y ν, fun _ => r σ, fun _ => hr _, fun _ _ _ => by linarith,
      fun i j hij => absurd hij (by omega)⟩
  · obtain ⟨c, hc, hK⟩ := hT.exists_colouring hf hδ hL
    have h2 := height_le hc hK hη hη'
    have h3 : 12 * (2 / η + 10) * ((K : ℝ) + 1) ^ 6 ≤
        12 * (2 / η + 10) * ((K + 1 + 1 : ℕ) : ℝ) ^ 6 := by
      have : (K : ℝ) + 1 ≤ ((K + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      gcongr
    have h4 : (1 + 2 * η) * (2 : ℝ) ^ (K + 1 + 1) = (4 + 8 * η) * 2 ^ K := by ring
    rw [h4]
    push_cast at h3 ⊢
    linarith

end Reduction

/-! ### The least height -/

section Least

variable {k t : ℕ}

/-- A height is sufficient if it exceeds the bound of `HasTree.le_of_not_hasLadder`. -/
theorem treeGivesLadder_of_lt {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (ht : 1 + (1 + 2 * η) * 2 ^ k + 12 * (2 / η + 10) * k ^ 6 < (t : ℝ)) :
    TreeGivesLadder.{u, v} t k := fun _ _ _ hf _ hδ hT => by
  by_contra hL
  exact absurd (hT.le_of_not_hasLadder hf hδ hL hη hη') (not_le.2 ht)

/-- The polynomial `k ^ 6` is bounded by a multiple of `2 ^ k`. -/
theorem pow_six_le (k : ℕ) : k ^ 6 ≤ 23040 * 2 ^ k :=
  calc k ^ 6 ≤ k.ascFactorial 6 := Nat.pow_succ_le_ascFactorial k 6
    _ = Nat.factorial 6 * (k + 6 - 1).choose 6 := Nat.ascFactorial_eq_factorial_mul_choose' k 6
    _ ≤ Nat.factorial 6 * 2 ^ (k + 5) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
    _ = 23040 * 2 ^ k := by
      rw [pow_add, show Nat.factorial 6 = 720 from rfl]
      ring

/-- Every function with a `(t, 2δ)`-tree has a `(k, δ)`-ladder if `t ≥ 2 ^ (k + 22)`. -/
theorem treeGivesLadder_of_two_pow_le (h : 2 ^ (k + 22) ≤ t) : TreeGivesLadder.{u, v} t k := by
  refine treeGivesLadder_of_lt (η := 1 / 2) (by norm_num) le_rfl ?_
  have h1 : (k : ℝ) ^ 6 ≤ 23040 * 2 ^ k := by exact_mod_cast pow_six_le k
  have h2 : (2 : ℝ) ^ k * 2 ^ 22 ≤ t := by rw [← pow_add]; exact_mod_cast h
  have h3 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  norm_num at h2 ⊢
  linarith

/-- There is a number `t` with the property in the question, and `T k` is the least one. -/
theorem isLeast_T (k : ℕ) : IsLeast {t | TreeGivesLadder.{u, v} t k} (T.{u, v} k) :=
  ⟨Nat.sInf_mem ⟨_, treeGivesLadder_of_two_pow_le le_rfl⟩, fun _ ht => Nat.sInf_le ht⟩

/-- Exactly the numbers `t ≥ T k` have the property in the question. -/
theorem treeGivesLadder_iff : TreeGivesLadder.{u, v} t k ↔ T.{u, v} k ≤ t :=
  ⟨fun h => (isLeast_T k).2 h, fun h => (isLeast_T k).1.of_le h⟩

/-- A simple lower bound, which shows that the definition of `T k` is not degenerate. In particular,
`T k ≥ 1` for `k ≥ 1`. -/
theorem le_T (k : ℕ) : k ≤ T.{u, v} k := by
  rcases k with _ | k
  · exact Nat.zero_le _
  · by_contra h
    exact not_treeGivesLadder_succ.{u, v} k (treeGivesLadder_iff.2 (by omega))

end Least

/-! ### The answer -/

/-- **Answer to Question 3.3 of Conant and Terry.** There is a constant `C` such that, for all `k`,
every function with a `(t, 2δ)`-tree has a `(k, δ)`-ladder if `t ≥ C 2 ^ k`. So `T(k) ≤ C 2 ^ k`. -/
theorem question_3_3 : ∃ C : ℕ, ∀ k : ℕ, T.{u, v} k ≤ C * 2 ^ k ∧
    ∀ t, C * 2 ^ k ≤ t → TreeGivesLadder.{u, v} t k := by
  have h : ∀ k t, 2 ^ 22 * 2 ^ k ≤ t → TreeGivesLadder.{u, v} t k := fun k t ht =>
    treeGivesLadder_of_two_pow_le (by rwa [Nat.add_comm, pow_add])
  exact ⟨2 ^ 22, fun k => ⟨treeGivesLadder_iff.1 (h k _ le_rfl), h k⟩⟩

/-- The answer in the usual notation: `T(k) = O(2 ^ k)`. -/
theorem isBigO_T : (fun k => (T.{u, v} k : ℝ)) =O[atTop] fun k => (2 : ℝ) ^ k := by
  obtain ⟨C, hC⟩ := question_3_3.{u, v}
  refine IsBigO.of_bound C (Eventually.of_forall fun k => ?_)
  rw [Real.norm_natCast, norm_pow, Real.norm_ofNat]
  exact_mod_cast (hC k).1

/-- A sharper bound: `T(k) ≤ 2 ^ k + O(k ^ 3 * 2 ^ (k / 2))`. -/
theorem T_le_two_pow_add : ∃ C : ℝ, ∀ k : ℕ,
    (T.{u, v} k : ℝ) ≤ 2 ^ k + C * k ^ 3 * 2 ^ ((k : ℝ) / 2) := by
  refine ⟨2 ^ 15, fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : T.{u, v} 0 ≤ 0 := treeGivesLadder_iff.1 fun _ _ f _ δ _ _ => hasLadder_zero f δ
    simp [Nat.le_zero.1 h]
  -- we write `q = 2 ^ (k / 2)` and `m = k ^ 3`
  set q : ℝ := 2 ^ ((k : ℝ) / 2) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ q := Real.one_le_rpow (by norm_num) (by positivity)
  have hq2 : (2 : ℝ) ^ k = q ^ 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  set m : ℝ := (k : ℝ) ^ 3 with hm
  have hm1 : 1 ≤ m := one_le_pow₀ (by exact_mod_cast hk)
  have hm2 : (k : ℝ) ^ 6 = m ^ 2 := by rw [hm, ← pow_mul]
  have hmq : m ≤ 152 * q := by
    have h1 : m ^ 2 ≤ 23040 * q ^ 2 := by
      rw [← hm2, ← hq2]
      exact_mod_cast pow_six_le k
    nlinarith
  -- the choice of `η`
  set η : ℝ := min (1 / 2) (m / q) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have h1 : η * q ≤ m :=
    calc η * q ≤ m / q * q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq0.le
      _ = m := div_mul_cancel₀ m hq0.ne'
  have h2 : 1 / η * m ≤ 2 * m + q := by
    rcases min_choice (1 / 2) (m / q) with h | h
    · rw [hη, h]
      norm_num
      exact hq0.le
    · rw [hη, h, one_div_div, div_mul_cancel₀ q (by positivity)]
      linarith
  set B : ℝ := 1 + (1 + 2 * η) * 2 ^ k + 12 * (2 / η + 10) * k ^ 6 with hB
  have h3 : (T.{u, v} k : ℝ) ≤ B + 1 := by
    have h4 : T.{u, v} k ≤ ⌊B⌋₊ + 1 := treeGivesLadder_iff.1 <|
      treeGivesLadder_of_lt hη0 (min_le_left _ _) (by push_cast; exact Nat.lt_floor_add_one B)
    calc (T.{u, v} k : ℝ) ≤ (⌊B⌋₊ + 1 : ℕ) := by exact_mod_cast h4
      _ ≤ B + 1 := by
        push_cast
        linarith [Nat.floor_le (show 0 ≤ B by positivity)]
  have h4 : B + 1 = 2 + q ^ 2 + 2 * (η * q * q) + 24 * (1 / η * m * m) + 120 * (m * m) := by
    rw [hB, hq2, hm2]
    ring
  have h5 : η * q * q ≤ m * q := mul_le_mul_of_nonneg_right h1 hq0.le
  have h6 : 1 / η * m * m ≤ (2 * m + q) * m := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h7 : m * m ≤ 152 * q * m := mul_le_mul_of_nonneg_right hmq (by positivity)
  have h8 : 1 ≤ m * q := one_le_mul_of_one_le_of_one_le hm1 hq1
  rw [hq2]
  nlinarith

end P0144
