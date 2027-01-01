module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real-valued functions with a tree of height `O(2 ^ k)` have a ladder of length `k`

Let `f : X × Y → [0, 1]` be a function, let `δ > 0` be a real number, and let `k, t ≥ 1` be
integers. G. Conant and C. Terry, *Encoding orders and trees in real-valued functions*,
arXiv:2607.21761v1, consider two configurations (Definitions 1.4(1) and 1.2).

* A *`(k, δ)`-ladder* for `f` consists of `x_1, …, x_k ∈ X`, `y_1, …, y_k ∈ Y` and
  `r_1, …, r_k ∈ [0, 1]` such that `f(x_i, y_j) ≥ r_i + δ` if `i ≤ j`, and `f(x_i, y_j) ≤ r_i` if
  `i > j`.
* A *`(t, δ)`-tree* for `f` consists of `x_σ ∈ X` and `r_σ ∈ [0, 1]` for all binary sequences `σ` of
  length less than `t`, and of `y_η ∈ Y` for all binary sequences `η` of length `t`, such that
  `f(x_σ, y_η) ≤ r_σ` if `σ0` is an initial segment of `η`, and `f(x_σ, y_η) ≥ r_σ + δ` if `σ1` is
  an initial segment of `η`.

**The question.** Theorem 1.11 of Conant and Terry says that every function with a `(t, 2δ)`-tree
has a `(k, δ)`-ladder if `t = binom(2k, k) - 1`, where `binom(a, b)` is the binomial coefficient.
Their Question 3.3 is: *In Theorem 1.11, can t be bounded on the order of `2 ^ k`?*

**What was known.** The number `binom(2k, k) - 1` grows like `4 ^ k / √(π k)`. If `f` is the
characteristic function of a relation, then the height `2 ^ (k + 1) - 2` is enough, by a theorem of
W. Hodges (1981). Conant and Terry ask whether functions behave in the same way. The change of the
scale from `2δ` to `δ` cannot be avoided, by their Proposition 3.4. C. Terry proved for relations
that a height of the order of `k ^ 6` is enough (arXiv:2612.17912v1).

**Why it matters.** For relations, ladders are instances of the order property, and the largest
height of a tree is Shelah's 2-rank. A theorem of S. Shelah (1971) says that a formula has the order
property if and only if there is no finite bound for this rank. Versions of this theorem with
explicit numbers are used in proofs of regularity lemmas and in learning theory, where the largest
height of a tree for a function is known as the sequential fat-shattering dimension. In the
regularity lemmas of Conant and Terry for functions (arXiv:2607.21762v1), the height that gives a
ladder determines the exponent in the bound for the number of parts.

**The answer is yes.** Let `T(k)` be the least `t` such that every function with a `(t, 2δ)`-tree
has a `(k, δ)`-ladder, for all `X`, `Y` and `δ`. The theorems give an upper bound and a lower bound
for `T(k)`. By the lower bound, the growth of `T(k)` is exponential. So functions do not behave like
relations in this respect.

* `P0144.exists_treeGivesLadder`: there is a constant `C` such that for all `k` and all
  `t ≥ C * 2 ^ k`, every function with a `(t, 2δ)`-tree has a `(k, δ)`-ladder.
* `P0144.T_isLeast`: for every `k` there is a height that is enough, so `T(k)` is well defined.
* `P0144.exists_T_le_two_pow_add`: there is a constant `C` such that
  `T(k) ≤ 2 ^ k + C * k ^ 3 * 2 ^ (k / 2)` for all `k`.
* `P0144.T_ge_two_rpow`: we have `T(k) ≥ 2 ^ ((k - 6) / 8)` for all `k ≥ 1`.

## Conventions

* `f : X → Y → ℝ` is a function of two variables `x ∈ X` and `y ∈ Y` with real values, and `f x y`
  is its value at `(x, y)`. `Set.Icc 0 1` is the closed interval `[0, 1]`. That the values of `f`
  lie in this interval is a condition in the definition of `T(k)`.
* `Fin k` is the set `{0, …, k - 1}`, so `x : Fin k → X` is a sequence of `k` elements of `X`. The
  indices `1, …, k` of a ladder are replaced by `0, …, k - 1`.
* `List Bool` is the set of all finite sequences with entries in `{false, true}`. Here `false`
  stands for `0`, and `true` stands for `1`. `σ.length` is the length of the sequence `σ`,
  `σ ++ [true]` is `σ` with one more entry `1`, and `σ <+: η` says that `σ` is an initial segment of
  `η`.
* `{σ : List Bool // σ.length < t}` is the set of all these sequences of length less than `t`. If
  `σ` is an element of this set, then `σ.1` is the same sequence, considered as an element of
  `List Bool`.
* `sInf S` is the infimum of a set `S` of natural numbers. In Lean the infimum of the empty set is
  `0`. The second theorem says that this does not occur here: `IsLeast S a` says that `a` is the
  least element of `S`.
* `(T k : ℝ)` is the natural number `T k`, considered as a real number. So `2 ^ ((k : ℝ) / 2)` is a
  power with a real exponent, and so is `2 ^ (((k : ℝ) - 6) / 8)`.
* The letters `u` and `v` in `Type u`, `Type v` and `.{u, v}` are parameters of Lean for the size of
  the sets `X` and `Y`. They are arbitrary, and `T(k)` does not depend on them, because a tree uses
  only finitely many elements of `X` and `Y`.
* The definitions here allow `k = 0` and `t = 0`. This makes no difference. Every function has a
  ladder of length `0`. If `k ≥ 1`, then a tree of height `0` is not enough for a ladder of length
  `k`, because a tree of height `0` is only an element of `Y`.
-/

@[expose] public section

universe u v

namespace P0144

/-! ### Ladders and trees -/

section Definitions

variable {X : Type u} {Y : Type v}

/-- The function `f` has a **`(k, δ)`-ladder**: there are `x_0, …, x_{k-1} ∈ X`,
`y_0, …, y_{k-1} ∈ Y` and `r_0, …, r_{k-1} ∈ [0, 1]` such that `f(x_i, y_j) ≥ r_i + δ` if `i ≤ j`,
and `f(x_i, y_j) ≤ r_i` if `i > j`. (G. Conant and C. Terry, Definition 1.4(1).) -/
def HasLadder (f : X → Y → ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (x : Fin k → X) (y : Fin k → Y) (r : Fin k → ℝ), (∀ i, r i ∈ Set.Icc 0 1) ∧
    (∀ i j, i ≤ j → r i + δ ≤ f (x i) (y j)) ∧ ∀ i j, j < i → f (x i) (y j) ≤ r i

/-- The function `f` has a **`(t, δ)`-tree**: there are `x_σ ∈ X` and `r_σ ∈ [0, 1]` for all binary
sequences `σ` of length less than `t`, and `y_η ∈ Y` for all binary sequences `η` of length `t`,
such that `f(x_σ, y_η) ≤ r_σ` if `σ0` is an initial segment of `η`, and `f(x_σ, y_η) ≥ r_σ + δ` if
`σ1` is an initial segment of `η`. (G. Conant and C. Terry, Definition 1.2.) -/
def HasTree (f : X → Y → ℝ) (t : ℕ) (δ : ℝ) : Prop :=
  ∃ (x : {σ : List Bool // σ.length < t} → X) (r : {σ : List Bool // σ.length < t} → ℝ)
    (y : {η : List Bool // η.length = t} → Y), (∀ σ, r σ ∈ Set.Icc 0 1) ∧
    ∀ σ η, (σ.1 ++ [false] <+: η.1 → f (x σ) (y η) ≤ r σ) ∧
      (σ.1 ++ [true] <+: η.1 → r σ + δ ≤ f (x σ) (y η))

end Definitions

/-- A tree of height `t` is enough for a ladder of length `k`: for all sets `X` and `Y`, all
functions `f : X × Y → [0, 1]` and all real numbers `δ > 0`, if `f` has a `(t, 2δ)`-tree, then `f`
has a `(k, δ)`-ladder. (Theorem 1.11 of G. Conant and C. Terry says this for
`t = binom(2k, k) - 1`.) -/
def TreeGivesLadder (t k : ℕ) : Prop :=
  ∀ (X : Type u) (Y : Type v) (f : X → Y → ℝ), (∀ x y, f x y ∈ Set.Icc 0 1) →
    ∀ δ : ℝ, 0 < δ → HasTree f t (2 * δ) → HasLadder f k δ

/-- The number `T(k)`: the least height `t` that is enough for a ladder of length `k`. (Question 3.3
of G. Conant and C. Terry asks for the size of this number. They have no letter for it.) -/
noncomputable def T (k : ℕ) : ℕ := sInf {t | TreeGivesLadder.{u, v} t k}

/-! ### The theorems -/

/-- **The answer to Question 3.3 of Conant and Terry is yes.** There is a constant `C` such that the
following holds for all `k` and all `t ≥ C * 2 ^ k`: every function `f : X × Y → [0, 1]` with a
`(t, 2δ)`-tree has a `(k, δ)`-ladder, for all `X`, `Y` and `δ > 0`. -/
theorem exists_treeGivesLadder :
    ∃ C : ℕ, ∀ k t : ℕ, C * 2 ^ k ≤ t → TreeGivesLadder.{u, v} t k := by
  sorry

/-- For every `k` there is a height that is enough for a ladder of length `k`, and `T(k)` is the
least one. (That there is one was known, by Theorem 1.11 of Conant and Terry.) -/
theorem T_isLeast (k : ℕ) : IsLeast {t | TreeGivesLadder.{u, v} t k} (T.{u, v} k) := by
  sorry

/-- **A sharper bound.** There is a constant `C` such that `T(k) ≤ 2 ^ k + C * k ^ 3 * 2 ^ (k / 2)`
for all `k`. So `T(k)` is at most `(1 + o(1)) * 2 ^ k`. -/
theorem exists_T_le_two_pow_add :
    ∃ C : ℝ, ∀ k : ℕ, (T.{u, v} k : ℝ) ≤ 2 ^ k + C * k ^ 3 * 2 ^ ((k : ℝ) / 2) := by
  sorry

/-- **A lower bound.** For all `k ≥ 1` we have `T(k) ≥ 2 ^ ((k - 6) / 8)`. So the growth of `T(k)`
is exponential. (For relations it is not, by the theorem of C. Terry.) -/
theorem T_ge_two_rpow (k : ℕ) (hk : 1 ≤ k) : (2 : ℝ) ^ (((k : ℝ) - 6) / 8) ≤ T.{u, v} k := by
  sorry

end P0144
