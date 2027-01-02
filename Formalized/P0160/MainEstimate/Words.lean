module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The number of words far from the mean

Let `a j : ι → ℝ`, for `j < n`, be functions on a finite set with `r` elements that have the sum `0`
and absolute values of at most `1`. Among the `r ^ n` words `l` of length `n` there are at most
`r ^ n * exp (- ε ^ 2 * n / 4)` words with `∑ j, a j (l j) ≥ ε * n` (`P0160.card_words_le`). This is
a form of the inequality of Hoeffding.

In particular few words contain a letter more than `(1 / r + ε) * n` times
(`P0160.card_unbalanced_le`).
-/

@[expose] public section

namespace P0160

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem sum_exp_le {a : ι → ℝ} (h0 : ∑ i, a i = 0) (h1 : ∀ i, |a i| ≤ 1) {s : ℝ} (hs : 0 ≤ s)
    (hs1 : s ≤ 1) : ∑ i, Real.exp (s * a i) ≤ Fintype.card ι * Real.exp (s ^ 2) := by
  have h2 (i) : Real.exp (s * a i) ≤ 1 + s * a i + s ^ 2 := by
    have h3 : |s * a i| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs]
      exact (mul_le_mul hs1 (h1 i) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h4 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le h3)).2
    have h5 : (a i) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (h1 i)
    nlinarith [sq_nonneg s]
  calc ∑ i, Real.exp (s * a i) ≤ ∑ i, (1 + s * a i + s ^ 2) := Finset.sum_le_sum fun i _ => h2 i
    _ = Fintype.card ι * (1 + s ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
        simp
        ring
    _ ≤ Fintype.card ι * Real.exp (s ^ 2) := by
        gcongr
        linarith [Real.add_one_le_exp (s ^ 2)]

/-- **The inequality of Hoeffding for words.** -/
theorem card_words_le [DecidableEq ι] {a : Fin n → ι → ℝ} (h0 : ∀ j, ∑ i, a j i = 0)
    (h1 : ∀ j i, |a j i| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ((Finset.univ.filter fun l : Fin n → ι => ε * n ≤ ∑ j, a j (l j)).card : ℝ) ≤
      (Fintype.card ι : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)) := by
  set T := Finset.univ.filter fun l : Fin n → ι => ε * n ≤ ∑ j, a j (l j) with hT
  have h2 : ∑ l : Fin n → ι, Real.exp (ε / 2 * ∑ j, a j (l j)) ≤
      (Fintype.card ι * Real.exp ((ε / 2) ^ 2)) ^ n := by
    calc ∑ l : Fin n → ι, Real.exp (ε / 2 * ∑ j, a j (l j))
        = ∑ l : Fin n → ι, ∏ j, Real.exp (ε / 2 * a j (l j)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ j, ∑ i, Real.exp (ε / 2 * a j i) :=
          (Fintype.prod_sum fun j i => Real.exp (ε / 2 * a j i)).symm
      _ ≤ ∏ _j : Fin n, (Fintype.card ι * Real.exp ((ε / 2) ^ 2)) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
            fun j _ => sum_exp_le (h0 j) (h1 j) (by positivity) (by linarith)
      _ = _ := by simp
  have h3 : T.card * Real.exp (ε / 2 * (ε * n)) ≤
      ∑ l : Fin n → ι, Real.exp (ε / 2 * ∑ j, a j (l j)) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum T _ _ fun l hl => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun l _ _ =>
        (Real.exp_pos _).le)
    have h4 : ε * n ≤ ∑ j, a j (l j) := (Finset.mem_filter.1 hl).2
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 (by positivity))
  have h5 := h3.trans h2
  rw [mul_pow, ← Real.exp_natCast_mul] at h5
  have h6 : Real.exp (-(ε ^ 2 * n / 4)) =
      Real.exp (n * (ε / 2) ^ 2) / Real.exp (ε / 2 * (ε * n)) := by
    rw [← Real.exp_sub]
    ring_nf
  rw [h6, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
  exact h5

/-- The number of times that the letter `i` occurs in the word `l`. -/
def letterCount [DecidableEq ι] (l : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun j => l j = i).card

/-- A word is balanced up to `ε` if no letter occurs more than `(1 / r + ε) * n` times. -/
def IsBalanced [DecidableEq ι] (ε : ℝ) (l : Fin n → ι) : Prop :=
  ∀ i, (letterCount l i : ℝ) ≤ (1 / Fintype.card ι + ε) * n

/-- Sums over a balanced word are at most slightly greater than the mean. -/
theorem IsBalanced.sum_le [DecidableEq ι] {ε : ℝ} {l : Fin n → ι} (hl : IsBalanced ε l)
    {β : ι → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    ∑ j, β (l j) ≤ n * ((∑ i, β i) / Fintype.card ι) + ε * n * ∑ i, β i := by
  have h1 : ∑ j, β (l j) = ∑ i, letterCount l i * β i := by
    rw [← Finset.sum_fiberwise Finset.univ l fun j => β (l j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2], Finset.sum_const,
      nsmul_eq_mul]
    rfl
  rw [h1]
  calc ∑ i, letterCount l i * β i ≤ ∑ i, (1 / Fintype.card ι + ε) * n * β i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (hβ i)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-- Few words are not balanced. -/
theorem card_unbalanced_le [DecidableEq ι] [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {T : Finset (Fin n → ι)} (hT : ∀ l ∈ T, ¬ IsBalanced ε l) :
    (T.card : ℝ) ≤ Fintype.card ι * ((Fintype.card ι : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4))) := by
  have hr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let a (i : ι) (_ : Fin n) (k : ι) : ℝ := (if k = i then 1 else 0) - 1 / Fintype.card ι
  have ha0 (i j) : ∑ k, a i j k = 0 := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [hr.ne']
  have ha1 (i j k) : |a i j k| ≤ 1 := by
    have h1 : 0 ≤ 1 / (Fintype.card ι : ℝ) := by positivity
    have h2 : 1 / (Fintype.card ι : ℝ) ≤ 1 := (div_le_one hr).2 hr1
    simp only [a]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith
  have h1 : T ⊆ Finset.univ.biUnion fun i =>
      Finset.univ.filter fun l : Fin n → ι => ε * n ≤ ∑ j, a i j (l j) := by
    intro l hl
    have h2 := hT l hl
    simp only [IsBalanced, not_forall, not_le] at h2
    obtain ⟨i, hi⟩ := h2
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    have h3 : ∑ j, a i j (l j) = letterCount l i - n * (1 / Fintype.card ι) := by
      simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, letterCount, Finset.sum_boole]
    rw [h3]
    nlinarith
  calc (T.card : ℝ) ≤ ∑ i, ((Finset.univ.filter fun l : Fin n → ι =>
        ε * n ≤ ∑ j, a i j (l j)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ) ^ n * Real.exp (-(ε ^ 2 * n / 4)) :=
        Finset.sum_le_sum fun i _ => card_words_le (ha0 i) (ha1 i) hε hε1
    _ = _ := by simp

end P0160
